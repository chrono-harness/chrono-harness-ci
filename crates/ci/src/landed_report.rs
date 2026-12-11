//! Read a fixed host check and retain the files its landing workflow can upload.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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

    fn read_json(path: &Path) -> Result<Value, String> {
        let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
        serde_json::from_slice(&bytes).map_err(|error| error.to_string())
    }

    fn text(value: &Value) -> Result<&str, String> {
        value
            .as_str()
            .ok_or_else(|| "expected a JSON string".into())
    }

    fn decode(value: Value) -> Result<Value, String> {
        serde_json::from_str(text(&value)?).map_err(|error| error.to_string())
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
        read: &mut impl FnMut(Value) -> Result<Value, String>,
    ) -> Result<Value, String> {
        let p = path(root, text(&reference["path"])?)?;
        paths.push(p.clone());
        let size = fs::metadata(root.join(p))
            .map_err(|error| error.to_string())?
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
        read: &mut impl FnMut(Value) -> Result<Value, String>,
    ) -> Result<(Value, Value), String> {
        if check["schema"] != "chrono-check-reference/v1" {
            return Err("expected a retained check reference".into());
        }
        let reference = &check["original"];
        let source = path(root, text(&reference["path"])?)?;
        paths.push(source.clone());
        let report = decode(original(
            root,
            reference,
            "read-original",
            &mut limit,
            paths,
            read,
        )?)?;
        if report["schema"] != "chrono-check-report/v2"
            || report["retained_report"] != json!(source)
            || report.get("response").is_some()
            || report["publication"]["slot"] != json!(slot)
        {
            return Err("unexpected retained check publication".into());
        }
        for name in report["publication"]["originals"]
            .as_array()
            .ok_or("expected publication originals")?
        {
            let name = text(name)?;
            let p = path(root, name)?;
            if !root.join(&p).is_file() {
                return Err(format!("missing publication original: {name}"));
            }
            if !p.starts_with(slot.parent().unwrap()) {
                paths.push(p);
            }
        }
        let judge = &report["judge"];
        if ["stdout", "stderr", "stdout_bytes", "stderr_bytes"]
            .iter()
            .any(|key| judge.get(key).is_some())
        {
            return Err("retained process contains a second stream representation".into());
        }
        let mut stream = |name: &str, operation: &str| {
            let reference = &judge[format!("{name}_original")];
            if judge[format!("{name}_complete")] != true
                || reference.get("sha256").is_none()
                || reference["sha256"] != judge[format!("{name}_sha256")]
            {
                return Err(format!("incomplete or mismatched judge {name}"));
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

    pub fn collect(
        root: &Path,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        mut read: impl FnMut(Value) -> Result<Value, String>,
    ) -> Result<(), String> {
        let host = read_json(&root.join(".chrono-harness/config.json"))?;
        let profile_file = text(&host["canonical_check"]["profile"])?;
        let profile = read(json!({"operation":"scoped-check-profile","path":profile_file}))?;
        let slot = path(root, text(&profile["report_path"])?)?;
        paths.push(slot.parent().unwrap().into());
        let settings = read_json(&root.join(profile_file))?;
        let limit = match settings["policy"]["collection_limits"].get("report_bytes") {
            None => 64 << 20,
            Some(limit) => limit.as_u64().ok_or("invalid report byte limit")?,
        };
        let check = decode(read(
            json!({"operation":"read-bounded-text","path":slot,"limit":limit}),
        )?)?;
        let (report, response) = match profile["retained_reference"]
            .as_bool()
            .ok_or("missing retained_reference")?
        {
            true => retained(root, &check, &slot, limit, paths, &mut read)?,
            false => {
                if check["schema"] != "chrono-check-report/v1" {
                    return Err("expected an inline check report".into());
                }
                let response = check
                    .get("response")
                    .ok_or("expected check response")?
                    .clone();
                (check, response)
            }
        };
        let q = &report["request"];
        let judge = &report["judge"];
        let linked =
            q.get("request_id").is_some() && q.get("request_id") == response.get("request_id");
        if !confirms_range(
            q["base"] == base,
            q["candidate"] == candidate,
            linked,
            judge["exit_code"].as_i64() == Some(0),
            report["publication"]["exit_code"].as_i64() == Some(0),
            judge.get("failure").is_some_and(Value::is_null),
            judge["owned_work_joined"] == true,
            response["status"] == "passed",
        ) {
            return Err("check result does not confirm the selected landed range".into());
        }
        Ok(())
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
        let mut paths = vec![];
        let result = collect(&root, base, candidate, &mut paths, |input| {
            crate::runtime_session::Session::query(&root, runner, "retained-artifacts-v1", input)
        });
        if !paths.is_empty() {
            let target = std::env::var_os("GITHUB_OUTPUT").ok_or("GITHUB_OUTPUT is required")?;
            let mut output = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(target)
                .map_err(|e| e.to_string())?;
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
                .map_err(|e| e.to_string())?;
        }
        result.map(|_| String::new())
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{collect, command};
