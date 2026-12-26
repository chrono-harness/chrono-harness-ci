//! Compare a single declared operation through the independent routes and projects judges.
#[cfg(verus_keep_ghost)]
use super::{require_all, text_is};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::{require_all, text_is};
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

/// Bind serialization and the one write to the caller's actual evidence.
pub(crate) fn write_evidence<'a, V, Encode, Write>(
    name:&'a str, value:&'a V, encode:Encode, write:Write,
) -> (out:Result<(),String>)
    where Encode:FnOnce(&'a V)->Result<Vec<u8>,String>,
          Write:FnOnce(&'a str,Vec<u8>)->Result<(),String>,
    requires encode.requires((value,)),
        forall|bytes:Vec<u8>| encode.ensures((value,),Ok(bytes))
            ==> #[trigger] write.requires((name,bytes)),
    ensures
        (out is Err && encode.ensures((value,),Err(out->Err_0))) ||
        exists|bytes:Vec<u8>| encode.ensures((value,),Ok(bytes)) &&
            #[trigger] write.ensures((name,bytes),out),
{
    let bytes = encode(value)?;
    write(name,bytes)
}

pub(crate) struct Process<'a> {
    pub exit:i64,
    pub passed:bool,
    pub failed:bool,
    pub diagnostics_clear:bool,
    pub unblocked:bool,
    pub operation:Option<&'a str>,
}

pub(crate) open spec fn consistent(p:Process, operation:&str) -> bool {
    &&& p.diagnostics_clear && p.unblocked
    &&& p.operation is Some && (p.operation->Some_0)@ == operation@
    &&& if p.exit == 0 { p.passed } else { p.failed }
}

/// Only the unique, consistent row may be replayed. A nonzero exit is
/// evidence of a failed operation and still needs a valid receipt.
pub(crate) fn replay_exit<'a, Row, Read, Check>(
    rows:Option<&'a [Row]>, operation:&str, read:Read, check:Check,
) -> (out:Result<i64,String>)
    where Read:FnOnce(&'a Row)->Option<Process<'a>>,
          Check:FnOnce(&'a Row)->Result<(bool,bool),String>,
    requires match rows {
        Some(s) if s.len() == 1 => read.requires((&s[0],)) &&
            (forall|p:Process| #[trigger] read.ensures((&s[0],),Some(p)) && consistent(p,operation)
                ==> check.requires((&s[0],))),
        _ => true,
    },
    ensures match rows {
        None => out matches Err(e) && e@ == "missing executed rows"@,
        Some(s) => if s.len() != 1 {
            out matches Err(e) && e@ == "expected exactly one executed operation"@
        } else {
            exists|seen:Option<Process>| #[trigger] read.ensures((&s[0],),seen) && match seen {
                None => out matches Err(e) && e@ == "missing process exit"@,
                Some(p) => if !consistent(p,operation) {
                    out matches Err(e) && e@ == "scoped execution status differs from its process"@
                } else {
                    exists|reply:Result<(bool,bool),String>| #[trigger] check.ensures((&s[0],),reply)
                        && match reply {
                            Err(e) => out == Err::<i64,String>(e),
                            Ok((true,true)) => out == Ok::<i64,String>(p.exit),
                            _ => out matches Err(e) && e@ == "scoped receipt differs from the plan"@,
                        }
                },
            }
        },
    },
{
    let Some(rows) = rows else { return Err("missing executed rows".to_string()); };
    if rows.len() != 1 { return Err("expected exactly one executed operation".to_string()); }
    let row = &rows[0];
    let seen = read(row);
    assert(read.ensures((row,),seen));
    let Some(p) = seen else { return Err("missing process exit".to_string()); };
    if !consistent_process(p.exit,p.passed,p.failed,p.diagnostics_clear,p.unblocked,
        text_is(p.operation,operation)) {
        return Err("scoped execution status differs from its process".to_string());
    }
    let reply = check(row);
    assert(check.ensures((row,),reply));
    let (plan,operations) = reply?;
    if let Err(e) = require_all(&[plan,operations],"scoped receipt differs from the plan") {
        return Err(e.to_string());
    }
    Ok(p.exit)
}

/// A selected job must replay before comparison. A skipped job must not run.
pub(crate) fn compare_unit<Execute,Empty>(
    selected:bool, native:&str, native_unit:&str, unit:&str, execute:Execute, empty:Empty,
) -> (out:Result<(),String>)
    where Execute:FnOnce()->Result<i64,String>, Empty:FnOnce()->(bool,bool),
    requires selected ==> execute.requires(()), !selected ==> empty.requires(()),
    ensures if selected {
        exists|reply:Result<i64,String>| #[trigger] execute.ensures((),reply) && match reply {
            Err(e) => out == Err::<(),String>(e),
            Ok(code) => if (code == 0 && native@ == "success"@ && native_unit@ == unit@)
                || (code != 0 && native@ == "failure"@) {
                out is Ok
            } else { out matches Err(e) && e@ == "scoped process outcome differs from native unit"@ },
        }
    } else {
        exists|fields:(bool,bool)| #[trigger] empty.ensures((),fields) &&
            if !fields.0 || !fields.1 {
                out matches Err(e) && e@ == "unselected plan is not empty"@
            } else if native@ == "skipped"@ { out is Ok }
            else { out matches Err(e) && e@ == "scoped process outcome differs from native unit"@ }
    },
{
    let code = if selected {
        let result = execute();
        assert(execute.ensures((),result));
        Some(result?)
    } else {
        let fields = empty();
        assert(empty.ensures((),fields));
        if let Err(e) = require_all(&[fields.0,fields.1],"unselected plan is not empty") {
            return Err(e.to_string());
        }
        None
    };
    if !scoped_comparison(selected,native == "skipped",native == "success",
        native == "failure",str::eq(native_unit,unit),code) {
        return Err("scoped process outcome differs from native unit".to_string());
    }
    Ok(())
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

    // verus-boundary 9778d2cccf961fc71314f801be40d956161f66beed51c2a581e29373973a9436 Supplies JSON serialization and filesystem writes to write_evidence.
    fn retain(dir: &Path, name: &str, value: &Value) -> Result<()> {
        super::write_evidence(
            name,
            value,
            |v| serde_json::to_vec(v).map_err(|e| e.to_string()),
            |file, bytes| {
                fs::write(dir.join(file), bytes).map_err(|e| format!("write {file}: {e}"))
            },
        )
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

    // verus-boundary d60da8e2b6a3eecc54ebaa3c199dc9416dceb22484239c10995272a4d0606e41 Reads endpoints, registration and environment, runs judges and supplies retained JSON projections to replay_exit and compare_unit.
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
        super::compare_unit(
            selected,
            native,
            native_unit,
            &reg.unit,
            || {
                let results = query(
                    &root,
                    &projects,
                    "execute-plan-v1",
                    &json!({"plan":plan,"routes":{
                        "executable":routes,"sha256":files::file_identity(&routes)?.0,"timeout_seconds":120,"output_limit_bytes":8388608}}),
                )?;
                retain(&output, "check.json", &results)?;
                super::replay_exit(
                    results["results"]["executed"].as_array().map(Vec::as_slice),
                    &reg.operation,
                    |row| {
                        Some(super::Process {
                            exit: row["receipt"]["process"]["exit_code"].as_i64()?,
                            passed: results["results"]["tests"] == json!({(&reg.unit):"passed"}),
                            failed: results["results"]["tests"] == json!({(&reg.unit):"failed"}),
                            diagnostics_clear: results["diagnostic_error"] == Value::Null,
                            unblocked: results["results"]["blocked"] == json!([]),
                            operation: row["operation"].as_str(),
                        })
                    },
                    |row| {
                        let checked = query(
                            &root,
                            &routes,
                            "check-plan-receipts-v1",
                            &json!({"plan":plan,"receipts":{(&reg.operation):row["receipt"]}}),
                        )?;
                        retain(&output, "receipt-check.json", &checked)?;
                        Ok((
                            checked["plan"] == identity["plan"],
                            checked["operations"] == json!({(&reg.operation):null}),
                        ))
                    },
                )
            },
            || {
                (
                    plan["selected"] == json!({}),
                    plan["operations"] == json!([]),
                )
            },
        )?;
        Ok(format!("{} {}\n", reg.unit, identity["plan"]))
    }
}
