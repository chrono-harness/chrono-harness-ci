//! Compare a single declared operation through the independent routes and projects judges.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn consistent_process(exit:i64, passed:bool, failed:bool, diagnostics_clear:bool,
        unblocked:bool, operation:bool) -> (ok:bool)
    ensures ok == (diagnostics_clear && unblocked && operation &&
        ((exit == 0 && passed) || (exit != 0 && failed))),
{
    diagnostics_clear && unblocked && operation && if exit == 0 { passed } else { failed }
}

/// Selection and process observations must describe the same native outcome.
pub fn scoped_comparison(selected: bool, skipped: bool, success: bool, failure: bool,
        correct_unit: bool, process: Option<i64>) -> (agrees: bool)
    ensures agrees == (if !selected { skipped && process.is_none() }
        else { match process {
            Some(code) => (code == 0 && success && correct_unit) || (code != 0 && failure),
            None => false,
        } }),
{
    if !selected { return skipped && process.is_none(); }
    match process {
        Some(code) => (code == 0 && success && correct_unit) || (code != 0 && failure),
        None => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::dispatch;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{codec, files, runtime_session::command_reply, units, verified_literals};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;
    use std::fs;
    use std::io::Write;
    use std::path::Path;
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, String>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Registration {
        unit: String,
        operation: String,
        program: String,
        args: Vec<String>,
        version_args: Vec<String>,
        contract: String,
        evidence: String,
        timeout_seconds: u64,
        output_limit_bytes: usize,
        environment: BTreeMap<String, String>,
        inherit: Vec<String>,
    }

    // verus-boundary 18ec08159c449791d7dedadd63af20cd7826653758018e1ffc3c77dc26708969 Supplies the judge pipe write, wait, exit formatter and JSON decoder to command_reply.
    fn query(root: &Path, executable: &Path, operation: &str, request: &Value) -> Result<Value> {
        let mut child = Command::new(executable)
            .arg(operation)
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("{operation}: {e}"))?;
        let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        let sent = child.stdin.take().unwrap().write_all(&bytes);
        let waited = child
            .wait_with_output()
            .map(|reply| {
                (reply.status.success(), reply.stdout, move || {
                    format!("{operation} exited {}", reply.status)
                })
            })
            .map_err(|e| e.to_string());
        command_reply(waited, sent.map_err(|e| e.to_string()), |bytes| {
            codec::json(&bytes)
        })
    }

    // verus-boundary 13902571a28725228646a7758a5433f633adbbbeafe9b9d781b9e6e84b55c30d Serializes and writes scoped evidence at the requested path.
    fn retain(dir: &Path, name: &str, value: &Value) -> Result<()> {
        fs::write(
            dir.join(name),
            serde_json::to_vec(value).map_err(|e| e.to_string())?,
        )
        .map_err(|e| format!("write {name}: {e}"))
    }

    // verus-boundary 91d42464c5f302eda71d66a8f55d280958b627425f7fb25ac2a365f7cf304a07 Supplies the Git output, missing-commit diagnostic and trimmed UTF-8 decoder to command_reply.
    fn git_commit(root: &Path, revision: &str) -> Result<String> {
        let waited = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["rev-parse", "--verify", "--end-of-options"])
            .arg(format!("{revision}^{{commit}}"))
            .output()
            .map(|out| {
                (out.status.success(), out.stdout, || {
                    format!("absent Git commit {revision}")
                })
            })
            .map_err(|e| e.to_string());
        command_reply(waited, Ok(()), |stdout| {
            String::from_utf8(stdout)
                .map(|s| s.trim().to_owned())
                .map_err(|e| e.to_string())
        })
    }

    // verus-boundary 3865d1df8b54f2410508ec5f1ed80a15838cd32d224280cf40799c62916b0d08 Retains judge plans and receipts, feeding the original process and native status to consistent_process and scoped_comparison.
    pub(crate) fn dispatch(args: &[String]) -> Result<String> {
        let [
            _,
            config,
            base,
            candidate,
            run,
            selection,
            native,
            native_unit,
        ] = args
        else {
            return Err(
                "compare-scoped-unit CONFIG BASE CANDIDATE RUN SELECTED NATIVE_STATUS NATIVE_UNIT"
                    .into(),
            );
        };
        let root = std::env::current_dir().map_err(|e| e.to_string())?;
        if !verified_literals::full_oid(base)
            || !verified_literals::full_oid(candidate)
            || git_commit(&root, "HEAD")? != *candidate
            || git_commit(&root, base)? != *base
            || run.is_empty()
        {
            return Err("invalid scoped CI endpoint or run".into());
        }
        let reg: Registration = codec::decode(
            &fs::read(files::no_symlink_parents(&root, config)?).map_err(|e| e.to_string())?,
        )?;
        if !units::valid_id(&reg.unit)
            || reg.operation.is_empty()
            || !reg.evidence.starts_with(".chrono-harness/state/")
        {
            return Err("invalid scoped unit or evidence directory".into());
        }
        let selected = selection.parse::<bool>().map_err(|e| e.to_string())?;
        let contract = files::file_identity(&files::no_symlink_parents(&root, &reg.contract)?)?.0;
        let output = files::no_symlink_parents(&root, &reg.evidence)?;
        fs::create_dir_all(output.parent().ok_or("missing evidence parent")?)
            .map_err(|e| e.to_string())?;
        // A previous incomplete or stale run cannot supply evidence for this request.
        fs::create_dir(&output).map_err(|e| format!("creating new evidence directory: {e}"))?;
        let binding = json!({"base":base,"candidate":candidate,"unit":reg.unit,"run":run,"contract_sha256":contract});
        retain(&output, "binding.json", &binding)?;
        let report_path = format!("{}/check.json", reg.evidence);
        let mut environment = reg.environment;
        for key in reg.inherit {
            let value =
                std::env::var(&key).map_err(|_| format!("missing inherited variable {key}"))?;
            if environment.insert(key.clone(), value).is_some() {
                return Err(format!("duplicated environment variable {key}"));
            }
        }
        let routes = files::resolve_program(&root, "chrono-judge-routes", None)?;
        let projects = files::resolve_program(&root, "chrono-judge-projects", None)?;
        let names = if selected {
            vec![reg.unit.as_str()]
        } else {
            vec![]
        };
        let plan = query(
            &root,
            &routes,
            "prepare-scoped-plan-v1",
            &json!({
        "graph":{"selected":names,"plans":{(&reg.unit):{"operations":[reg.operation],"timeout_seconds":reg.timeout_seconds,"output_limit_bytes":reg.output_limit_bytes}},
            "methods":{(&reg.operation):[{"owner":reg.unit,"operation":reg.operation,"tool":reg.program,"argv":reg.args}]},"execute":{(&reg.unit):reg.operation}},
        "binding":binding,"report_path":report_path,"declarations":[{"id":reg.program,"program":reg.program,"version_argv":reg.version_args}],
        "environment":environment,"reused":{},"scheduling":null}),
        )?;
        retain(&output, "plan.json", &plan)?;
        let identity = query(
            &root,
            &routes,
            "check-scoped-plan-v1",
            &json!({"plan":plan,"binding":binding,"report_path":report_path}),
        )?;
        retain(&output, "identity.json", &identity)?;
        let code = if selected {
            let results = query(
                &root,
                &projects,
                "execute-plan-v1",
                &json!({"plan":plan,"routes":{
            "executable":routes,"sha256":files::file_identity(&routes)?.0,"timeout_seconds":120,"output_limit_bytes":8388608}}),
            )?;
            retain(&output, "check.json", &results)?;
            let rows = results["results"]["executed"]
                .as_array()
                .ok_or("missing executed rows")?;
            let [row] = rows.as_slice() else {
                return Err("expected exactly one executed operation".into());
            };
            let exit = row["receipt"]["process"]["exit_code"]
                .as_i64()
                .ok_or("missing process exit")?;
            if !super::consistent_process(
                exit,
                results["results"]["tests"] == json!({(&reg.unit):"passed"}),
                results["results"]["tests"] == json!({(&reg.unit):"failed"}),
                results["diagnostic_error"] == Value::Null,
                results["results"]["blocked"] == json!([]),
                row["operation"] == reg.operation,
            ) {
                return Err("scoped execution status differs from its process".into());
            }
            let checked = query(
                &root,
                &routes,
                "check-plan-receipts-v1",
                &json!({"plan":plan,"receipts":{(&reg.operation):row["receipt"]}}),
            )?;
            retain(&output, "receipt-check.json", &checked)?;
            verified_literals::require_all(
                &[
                    checked["plan"] == identity["plan"],
                    checked["operations"] == json!({(&reg.operation):null}),
                ],
                "scoped receipt differs from the plan",
            )?;
            Some(exit)
        } else {
            verified_literals::require_all(
                &[
                    plan["selected"] == json!({}),
                    plan["operations"] == json!([]),
                ],
                "unselected plan is not empty",
            )?;
            None
        };
        if !super::scoped_comparison(
            selected,
            native == "skipped",
            native == "success",
            native == "failure",
            native_unit == &reg.unit,
            code,
        ) {
            return Err("scoped process outcome differs from native unit".into());
        }
        Ok(format!("{} {}\n", reg.unit, identity["plan"]))
    }
}
