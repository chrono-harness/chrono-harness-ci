//! Read a fixed host check and retain the files its landing workflow can upload.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum PythonArguments { MissingBoth, MissingCandidate, Range, DuplicatePaths }

pub fn python_arguments(count: usize) -> (kind: PythonArguments)
    ensures kind == (if count == 0 { PythonArguments::MissingBoth }
        else if count == 1 { PythonArguments::MissingCandidate }
        else if count == 2 { PythonArguments::Range }
        else { PythonArguments::DuplicatePaths }),
{
    match count {
        0 => PythonArguments::MissingBoth,
        1 => PythonArguments::MissingCandidate,
        2 => PythonArguments::Range,
        _ => PythonArguments::DuplicatePaths,
    }
}

pub fn charge_original(remaining: u64, size: u64) -> (left: Option<u64>)
    ensures left.is_some() == (size <= remaining),
        left.is_some() ==> left.unwrap() as int + size as int == remaining as int,
{
    if size > remaining { None } else { Some(remaining - size) }
}

pub fn artifact_name(bytes: &[u8]) -> (literal: bool)
    ensures literal == (forall|i: int| 0 <= i < bytes.len() ==>
        !(#[trigger] bytes@[i] == 13 || bytes@[i] == 10 || bytes@[i] == 42
        || bytes@[i] == 63 || bytes@[i] == 91 || bytes@[i] == 93 || bytes@[i] == 33
        || bytes@[i] == 123 || bytes@[i] == 125)),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==>
            !(#[trigger] bytes@[j] == 13 || bytes@[j] == 10 || bytes@[j] == 42
            || bytes@[j] == 63 || bytes@[j] == 91 || bytes@[j] == 93 || bytes@[j] == 33
            || bytes@[j] == 123 || bytes@[j] == 125),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if b == 13 || b == 10 || b == 42 || b == 63 || b == 91 || b == 93
            || b == 33 || b == 123 || b == 125 { return false; }
        i += 1;
    }
    true
}

pub fn confirms_range(base: bool, candidate: bool, request: bool, judge: bool,
    publication: bool, no_failure: bool, joined: bool, passed: bool) -> (ok: bool)
    ensures ok == (base && candidate && request && judge && publication && no_failure && joined && passed),
{
    base && candidate && request && judge && publication && no_failure && joined && passed
}

/// Full owner reports allow an advisory verdict after all scheduled judges have joined.
pub fn full_verdict(warning: bool, passed: bool, observed_warning: bool, complete: bool) -> (ok: bool)
    ensures ok == (complete && ((observed_warning && warning) || (!observed_warning && passed))),
{
    complete && if observed_warning { warning } else { passed }
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use serde_json::{Value, json};
    use std::{
        collections::HashSet,
        fs,
        io::Write,
        path::{Component, Path, PathBuf},
    };

    /// Native callers retain the CLI text. The Python entry also receives the original
    /// error kind and arguments, so its interpreter can display the exception.
    struct ReportError {
        native: String,
        python: Value,
    }

    impl From<String> for ReportError {
        fn from(native: String) -> Self {
            Self {
                python: json!({"kind": "ValueError", "args": [&native]}),
                native,
            }
        }
    }

    impl From<&str> for ReportError {
        fn from(native: &str) -> Self {
            native.to_owned().into()
        }
    }

    impl ReportError {
        fn key(native: &str, key: &str) -> Self {
            Self {
                native: native.into(),
                python: json!({"kind": "KeyError", "args": [key]}),
            }
        }

        fn file(path: &Path, error: std::io::Error) -> Self {
            Self {
                native: format!("{}: {error}", path.display()),
                python: json!({"kind": "OSError", "errno": error.raw_os_error(), "file": path}),
            }
        }
    }

    fn read_json(root: &Path, path: &Path) -> Result<Value, ReportError> {
        let relative = path.strip_prefix(root).unwrap_or(path);
        let bytes = fs::read(path).map_err(|error| {
            let native = format!("{}: {error}", path.display());
            ReportError {
                native,
                ..ReportError::file(relative, error)
            }
        })?;
        parse_json(&bytes)
    }

    fn diagnostic_text(bytes: &[u8]) -> Value {
        match std::str::from_utf8(bytes) {
            Ok(text) => Value::String(text.to_owned()),
            Err(_) => {
                use std::fmt::Write;
                let mut hex = String::with_capacity(bytes.len().saturating_mul(2));
                for byte in bytes {
                    write!(&mut hex, "{byte:02x}").unwrap();
                }
                json!({"hex":hex})
            }
        }
    }

    fn parse_json(bytes: &[u8]) -> Result<Value, ReportError> {
        serde_json::from_slice(bytes).map_err(|error| ReportError {
            native: error.to_string(),
            python: json!({"kind": "JSONDecodeError", "document": diagnostic_text(bytes)}),
        })
    }

    fn field<'a>(object: &'a Value, key: &str) -> Result<&'a Value, ReportError> {
        object
            .get(key)
            .ok_or_else(|| ReportError::key("missing report field", key))
    }

    fn text(value: &Value) -> Result<&str, String> {
        value
            .as_str()
            .ok_or_else(|| "expected a JSON string".into())
    }

    fn decode(value: Value) -> Result<Value, ReportError> {
        parse_json(text(&value)?.as_bytes())
    }

    fn path(root: &Path, name: &str) -> Result<PathBuf, String> {
        let p = Path::new(name);
        let invalid = || format!("invalid landed check artifact path: {name}");
        // Path equality on Unix normalizes repeated separators. Compare original bytes.
        let parts: PathBuf = p.components().collect();
        if !p.starts_with(".chrono-harness/state")
            || parts.as_os_str() != p.as_os_str()
            || p.components().any(|part| part == Component::ParentDir)
            || !artifact_name(name.as_bytes())
            || p.ancestors().any(|part| root.join(part).is_symlink())
        {
            return Err(invalid());
        }
        Ok(p.into())
    }

    fn original(
        root: &Path,
        reference: &Value,
        operation: &str,
        remaining: &mut u64,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<Value, ReportError> {
        let p = path(root, text(field(reference, "path")?)?)?;
        paths.push(p.clone());
        let size = fs::metadata(root.join(&p))
            .map_err(|error| ReportError::file(&p, error))?
            .len();
        *remaining = charge_original(*remaining, size)
            .ok_or("landed report exceeds the registered byte limit")?;
        read(json!({"operation":operation,"original":reference}))
    }

    fn retained(
        root: &Path,
        check: &Value,
        slot: &Path,
        mut limit: u64,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<(Value, Value), ReportError> {
        if field(&check, "schema")? != "chrono-check-reference/v1" {
            return Err("expected a retained check reference".into());
        }
        let reference = field(check, "original")?;
        let source = path(root, text(field(reference, "path")?)?)?;
        paths.push(source.clone());
        let report = decode(original(
            root,
            reference,
            "read-original",
            &mut limit,
            paths,
            read,
        )?)?;
        if field(&report, "schema")? != "chrono-check-report/v2"
            || field(&report, "retained_report")? != &json!(source)
            || report.get("response").is_some()
            || field(field(&report, "publication")?, "slot")? != &json!(slot)
        {
            return Err("unexpected retained check publication".into());
        }
        for name in field(field(&report, "publication")?, "originals")?
            .as_array()
            .ok_or("expected publication originals")?
        {
            let name = text(name)?;
            let p = path(root, name)?;
            if !root.join(&p).is_file() {
                return Err(format!("missing publication original: {name}").into());
            }
            if !p.starts_with(slot.parent().unwrap()) {
                paths.push(p);
            }
        }
        let judge = field(&report, "judge")?;
        if ["stdout", "stderr", "stdout_bytes", "stderr_bytes"]
            .iter()
            .any(|key| judge.get(key).is_some())
        {
            return Err("retained process contains a second stream representation".into());
        }
        let mut stream = |name: &str, operation: &str| {
            let reference = field(judge, &format!("{name}_original"))?;
            if field(judge, &format!("{name}_complete"))? != true
                || field(reference, "sha256")? != field(judge, &format!("{name}_sha256"))?
            {
                return Err(format!("incomplete or mismatched judge {name}").into());
            }
            original(root, reference, operation, &mut limit, paths, read)
        };
        let response = decode(stream("stdout", "read-original")?)?;
        stream("stderr", "verify-original")?;
        if let Some(launch) = judge.get("launch_original").filter(|v| !v.is_null()) {
            original(root, launch, "verify-original", &mut limit, paths, read)?;
        }
        Ok((report, response))
    }

    // The local, unscoped runner publishes one slot. CI unit and collection reports
    // use their own paths and have different evidence contracts.
    const LOCAL_SLOT: &str = ".chrono-harness/state/report.json";
    const HOST_CONFIG: &str = ".chrono-harness/config.json";

    fn snapshot_contents(dir: &Path) -> Result<(), String> {
        let mut dirs = vec![dir.to_owned()];
        while let Some(current) = dirs.pop() {
            for entry in fs::read_dir(current).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let kind = entry.file_type().map_err(|e| e.to_string())?;
                if kind.is_dir() {
                    dirs.push(entry.path());
                } else if !kind.is_file() {
                    let target = entry.path().canonicalize().map_err(|e| e.to_string())?;
                    if !kind.is_symlink() || !target.starts_with(dir) || !target.is_file() {
                        return Err(format!(
                            "unsupported published snapshot member: {}",
                            entry.path().display()
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn full_report(
        root: &Path,
        settings: &Value,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<(), ReportError> {
        let slot = path(root, LOCAL_SLOT)?;
        paths.push(slot.clone());
        let bytes = read(json!({"operation":"read-bounded-text","path":slot,"limit":64 << 20}))?;
        let raw = text(&bytes)?;
        let report: Value = serde_json::from_str(raw).map_err(|e| e.to_string())?;
        let receipt = &report["publication"];
        let request = &report["request"];
        if report["schema_version"] != 1
            || report["scope"] != "configured-judges"
            || receipt["schema"] != "chrono-report-publication/v1"
            || receipt["slot"] != LOCAL_SLOT
            || report["preparation"]["request"]["source"] != "local"
            || request["observations"]["report_path"] != report["report_path"]
        {
            return Err("unexpected local full report publication".into());
        }
        let original = path(root, text(&report["report_path"])?)?;
        if original == slot {
            return Err("expected a distinct retained full report".into());
        }
        paths.push(original.clone());
        read(
            json!({"operation":"verify-original","original":{"path":original,"sha256":crate::files::sha256(raw.as_bytes())}}),
        )?;
        let mut seen = HashSet::new();
        for name in receipt["originals"]
            .as_array()
            .ok_or("expected publication originals")?
        {
            let name = text(name)?;
            if !seen.insert(name) {
                continue;
            }
            let p = path(root, name)?;
            let target = root.join(&p);
            if target.is_dir() {
                if json!(target) != report["base_snapshot"]
                    || report["base_snapshot"] != request["base"]["root"]
                    || p == Path::new(".chrono-harness/state")
                {
                    return Err(format!("unexpected publication directory: {name}").into());
                }
                snapshot_contents(&target)?;
            } else if !target.is_file() {
                return Err(format!("missing publication original: {name}").into());
            }
            paths.push(p);
        }
        let registry =
            crate::files::no_symlink_parents(root, text(&settings["registries"]["judges"])?)?;
        let bindings = read_json(root, &registry)?;
        let bindings = bindings["judges"]
            .as_array()
            .ok_or("expected configured judges")?;
        let judges = report["judges"]
            .as_array()
            .ok_or("expected full judge results")?;
        let mut executed = HashSet::new();
        let mut warning = false;
        for judge in judges {
            let response = &judge["response"];
            let process = &judge["process"];
            let id = text(&judge["id"])?;
            let verdict = text(&response["status"])?;
            warning |= verdict == "warn";
            if !executed.insert(id)
                || !bindings
                    .iter()
                    .any(|b| b["id"] == id && b == &judge["binding"])
                || response["judge_id"] != id
                || judge["state"] != "executed"
                || !confirms_range(
                    report["base"] == base && request["base"]["commit"] == base,
                    report["candidate"] == candidate && request["candidate"]["commit"] == candidate,
                    judge["request_id"].is_string()
                        && judge["request_id"] == response["request_id"],
                    judge["exit_code"] == 0 && process["exit_code"] == 0,
                    receipt["exit_code"] == 0
                        && receipt.get("snapshot_failure") == Some(&Value::Null),
                    process.get("failure") == Some(&Value::Null),
                    process["owned_work_joined"] == true,
                    matches!(verdict, "pass" | "warn"),
                )
            {
                return Err(format!("full check does not confirm landed judge {id}").into());
            }
        }
        if !full_verdict(
            report["status"] == "warn",
            report["status"] == "pass",
            warning,
            !judges.is_empty() && executed.len() == bindings.len(),
        ) {
            return Err("full check does not confirm the configured verdict".into());
        }
        Ok(())
    }

    pub fn collect(
        root: &Path,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        mut read: impl FnMut(Value) -> Result<Value, String>,
        mut select: impl FnMut(&str) -> Result<Value, String>,
    ) -> Result<(), String> {
        collect_report(
            root,
            base,
            candidate,
            paths,
            |value| read(value).map_err(Into::into),
            |file| select(file).map_err(Into::into),
        )
        .map_err(|error| error.native)
    }

    fn collect_report(
        root: &Path,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        mut read: impl FnMut(Value) -> Result<Value, ReportError>,
        mut select: impl FnMut(&str) -> Result<Value, ReportError>,
    ) -> Result<(), ReportError> {
        let mut config = |file: &str| {
            let raw = read_json(root, &crate::files::no_symlink_parents(root, file)?)?;
            if raw["schema"]
                .as_str()
                .is_some_and(|id| id.starts_with("chrono-git-configs/"))
            {
                select(file)
            } else {
                Ok(raw)
            }
        };
        let host = config(HOST_CONFIG)?;
        let canonical = host
            .get("canonical_check")
            .ok_or_else(|| ReportError::key("expected a JSON string", "canonical_check"))?;
        let profile_file = text(
            canonical
                .get("profile")
                .ok_or_else(|| ReportError::key("expected a JSON string", "profile"))?,
        )?;
        // Full profiles run without the older scoped runner capability. Defer a
        // file error until the scoped reader has reported and retained its slot.
        let other = (profile_file != HOST_CONFIG).then(|| config(profile_file));
        let settings = match &other {
            None => Some(&host),
            Some(result) => result.as_ref().ok(),
        };
        if let Some(settings) =
            settings.filter(|s| matches!(s["schema_version"].as_u64(), Some(3 | 4)))
        {
            return full_report(root, settings, base, candidate, paths, &mut read);
        }
        let profile = read(json!({"operation":"scoped-check-profile","path":profile_file}))?;
        let slot = path(root, text(field(&profile, "report_path")?)?)?;
        paths.push(slot.parent().unwrap().into());
        let settings = match other {
            Some(result) => result?,
            None => host,
        };
        let policy = field(&settings, "policy")?;
        let limit = match policy
            .get("collection_limits")
            .and_then(|limits| limits.get("report_bytes"))
        {
            None => 64 << 20,
            Some(limit) => limit.as_u64().ok_or("invalid report byte limit")?,
        };
        let check = decode(read(
            json!({"operation":"read-bounded-text","path":slot,"limit":limit}),
        )?)?;
        let (report, response) = match field(&profile, "retained_reference")?
            .as_bool()
            .ok_or("missing retained_reference")?
        {
            true => retained(root, &check, &slot, limit, paths, &mut read)?,
            false => {
                if field(&check, "schema")? != "chrono-check-report/v1" {
                    return Err("expected an inline check report".into());
                }
                let response = field(&check, "response")?.clone();
                (check, response)
            }
        };
        // Python's ordered conjunction stops before looking up the next missing field.
        let q = field(&report, "request")?;
        let base_ok = field(q, "base")? == base;
        let candidate_ok = base_ok && field(q, "candidate")? == candidate;
        let linked = candidate_ok && field(q, "request_id")? == field(&response, "request_id")?;
        let judge_ok = linked && field(field(&report, "judge")?, "exit_code")?.as_i64() == Some(0);
        let published =
            judge_ok && field(field(&report, "publication")?, "exit_code")?.as_i64() == Some(0);
        let completed = published && field(field(&report, "judge")?, "failure")?.is_null();
        let joined = completed && field(field(&report, "judge")?, "owned_work_joined")? == true;
        let passed = joined && field(&response, "status")? == "passed";
        if !confirms_range(
            base_ok,
            candidate_ok,
            linked,
            judge_ok,
            published,
            completed,
            joined,
            passed,
        ) {
            return Err("check result does not confirm the selected landed range".into());
        }
        Ok(())
    }

    fn retained_query(root: &Path, runner: &str, input: Value) -> Result<Value, ReportError> {
        use std::os::unix::process::ExitStatusExt;
        use std::process::Stdio;
        let capability = "retained-artifacts-v1";
        let path = crate::units::installed_runner_path(root, runner)?;
        let mut command = crate::storage::command(&path)?;
        let mut child = command
            .current_dir(root)
            .arg(capability)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| ReportError::file(Path::new(runner), e))?;
        let mut request = serde_json::to_vec(&input).expect("a JSON value");
        request.push(b'\n');
        let written = child.stdin.take().expect("piped stdin").write_all(&request);
        let output = child.wait_with_output().map_err(|e| e.to_string())?;
        if let Err(error) = written {
            if error.kind() != std::io::ErrorKind::BrokenPipe {
                return Err(error.to_string().into());
            }
        }
        if !output.status.success() {
            let code = output
                .status
                .code()
                .unwrap_or_else(|| -output.status.signal().unwrap_or(1));
            return Err(ReportError {
                native: format!("{capability} exited {code}"),
                python: json!({"kind":"CalledProcessError","code":code,"argv":[runner,capability],
                    "stdout":diagnostic_text(&output.stdout),"stderr":diagnostic_text(&output.stderr)}),
            });
        }
        let reply = parse_json(&output.stdout)?;
        if let Some(value) = reply.get("Ok") {
            return Ok(value.clone());
        }
        let detail = field(&reply, "Err")?;
        Err(ReportError {
            native: detail.to_string(),
            python: json!({"kind":"ValueError","args":[detail]}),
        })
    }

    fn publish_paths(prefix: &str, paths: Vec<PathBuf>) -> Result<(), ReportError> {
        if paths.is_empty() {
            return Ok(());
        }
        let target = std::env::var_os("GITHUB_OUTPUT")
            .ok_or_else(|| ReportError::key("GITHUB_OUTPUT is required", "GITHUB_OUTPUT"))?;
        let target = Path::new(&target);
        let mut output = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(target)
            .map_err(|e| ReportError::file(target, e))?;
        let mut record = String::from("paths<<LANDED_CHECK_PATHS\n");
        let mut seen = HashSet::new();
        for path in paths {
            if seen.insert(path.clone()) {
                record.push_str(&format!("{prefix}/{}\n", path.display()));
            }
        }
        record.push_str("LANDED_CHECK_PATHS\n");
        output
            .write_all(record.as_bytes())
            .map_err(|e| ReportError::file(target, e))
    }

    fn run(
        root: &Path,
        base: &str,
        candidate: &str,
        runner: &str,
        prefix: &str,
        python: bool,
    ) -> Result<(), ReportError> {
        let mut paths = vec![];
        let result = collect_report(
            root,
            base,
            candidate,
            &mut paths,
            |input| {
                if python {
                    retained_query(root, runner, input)
                } else {
                    crate::runtime_session::Session::query(
                        root,
                        runner,
                        "retained-artifacts-v1",
                        input,
                    )
                    .map_err(Into::into)
                }
            },
            |file| {
                crate::runtime_session::Session::selected_config(root, runner, file)
                    .map_err(Into::into)
            },
        );
        if let Err(mut publication) = publish_paths(prefix, paths) {
            if let Err(cause) = result {
                publication.python["context"] = cause.python;
            }
            return Err(publication);
        }
        result
    }

    pub fn python_command(root: &Path, args: &[String]) -> Result<(), Value> {
        let message = match python_arguments(args.len()) {
            PythonArguments::MissingBoth => {
                "landed_report() missing 2 required positional arguments: 'base' and 'candidate'"
            }
            PythonArguments::MissingCandidate => {
                "landed_report() missing 1 required positional argument: 'candidate'"
            }
            PythonArguments::DuplicatePaths => {
                "landed_report() got multiple values for argument 'paths'"
            }
            PythonArguments::Range => {
                return run(
                    root,
                    &args[0],
                    &args[1],
                    ".chrono-harness/bin/chrono-harness",
                    "host",
                    true,
                )
                .map_err(|error| error.python);
            }
        };
        Err(json!({"kind": "TypeError", "args": [message]}))
    }

    pub fn command(args: &[String]) -> Result<String, String> {
        let [_, base, candidate, runner_flag, runner, prefix_flag, prefix] = args else {
            return Err(
                "usage: landed-report BASE CANDIDATE --runner PATH --upload-prefix DIR".into(),
            );
        };
        if runner_flag != "--runner" || prefix_flag != "--upload-prefix" {
            return Err("expected --runner PATH --upload-prefix DIR".into());
        }
        crate::files::relative_path(prefix)?;
        if !artifact_name(prefix.as_bytes()) {
            return Err("invalid landed report upload prefix".into());
        }
        let root = std::env::current_dir().map_err(|e| e.to_string())?;
        run(&root, base, candidate, runner, prefix, false)
            .map(|()| String::new())
            .map_err(|error| error.native)
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{collect, command, python_command};
