//! Compare a single declared operation through the independent routes and projects judges.
#[cfg(verus_keep_ghost)]
use super::{full_oid, incremental_receipts, require_all, text_is, units};
#[cfg(not(verus_keep_ghost))]
use crate::{
    incremental_receipts, units,
    verified_literals::{full_oid, require_all, text_is},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{identifier_byte, object_id, selected_jobs::key_texts};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// Check the two supplied IDs before Git. An absent base still takes precedence over an empty run.
pub(crate) fn endpoints<'a,Lookup:Fn(&'a str)->Result<String,String>>(
    base:&'a str, candidate:&str, run:&str, lookup:Lookup,
) -> (out:Result<(),String>)
    requires
        object_id(base.spec_bytes()) && object_id(candidate.spec_bytes()) ==> lookup.requires(("HEAD",)),
        forall|head:String| object_id(base.spec_bytes()) && object_id(candidate.spec_bytes())
            && #[trigger] lookup.ensures(("HEAD",),Ok(head)) && head@ == candidate@
            ==> lookup.requires((base,)),
    ensures ({
        let bad = out matches Err(e) && e@ == "invalid scoped CI endpoint or run"@;
        if !object_id(base.spec_bytes()) || !object_id(candidate.spec_bytes()) { bad }
        else {
            exists|head:Result<String,String>| #[trigger] lookup.ensures(("HEAD",),head) &&
                match head {
                    Err(e) => out == Err::<(),String>(e),
                    Ok(h) => if h@ != candidate@ { bad } else {
                        exists|resolved:Result<String,String>| #[trigger] lookup.ensures((base,),resolved) &&
                            match resolved {
                                Err(e) => out == Err::<(),String>(e),
                                Ok(b) => if b@ == base@ && run@.len() > 0 { out is Ok } else { bad },
                            }
                    },
                }
        }
    }),
{
    let invalid = "invalid scoped CI endpoint or run";
    if !full_oid(base) || !full_oid(candidate) {
        return Err(invalid.to_string());
    }
    let head = lookup("HEAD");
    assert(lookup.ensures(("HEAD",),head));
    if head?.as_str() != candidate { return Err(invalid.to_string()); }
    let resolved = lookup(base);
    assert(lookup.ensures((base,),resolved));
    if resolved?.as_str() != base || run.is_empty() { return Err(invalid.to_string()); }
    Ok(())
}

pub(crate) fn registration(unit:&str, operation:&str, evidence:&str) -> (out:Result<(),&'static str>)
    ensures ({
        let prefix = ".chrono-harness/state/".spec_bytes();
        let bytes = unit.spec_bytes();
        if bytes.len() > 0 && (forall|i:int| 0 <= i < bytes.len() ==> identifier_byte(#[trigger] bytes[i],false))
            && operation@.len() > 0 && evidence.spec_bytes().len() >= prefix.len()
            && evidence.spec_bytes().take(prefix.len() as int) == prefix
        { out is Ok } else { out matches Err(e) && e@ == "invalid scoped unit or evidence directory"@ }
    }),
{
    let prefix = ".chrono-harness/state/".as_bytes();
    let bytes = evidence.as_bytes();
    if !units::valid_id(unit) || operation.is_empty() || bytes.len() < prefix.len()
        || !incremental_receipts::equal_bytes(bytes.split_at(prefix.len()).0,prefix) {
        return Err("invalid scoped unit or evidence directory");
    }
    Ok(())
}

pub(crate) struct PlanInputs<'a> {
    pub names: Vec<&'a str>,
    pub report_path: String,
    pub environment: BTreeMap<String,String>,
}

#[verifier::prophetic]
pub(crate) open spec fn inherited_step<'a,Read:Fn(&'a String)->Option<String>>(
    key:&'a String, read:Read, before:Map<String,String>, after:Map<String,String>,
) -> bool {
    &&& !key_texts(before).contains(key@)
    &&& exists|k:String,v:String| k@ == key@ && #[trigger] read.ensures((key,),Some(v))
        && after == #[trigger] before.insert(k,v)
}

#[verifier::prophetic]
pub(crate) open spec fn inherited_prefix<'a,Read:Fn(&'a String)->Option<String>>(
    initial:Map<String,String>, keys:&'a [String], read:Read, end:int,
    trace:Seq<Map<String,String>>,
) -> bool {
    &&& 0 <= end <= keys.len() && trace.len() == end+1 && trace[0] == initial
    &&& forall|i:int| 0 <= i < end ==>
        inherited_step(&keys[i],read,#[trigger] trace[i],trace[i+1])
}

#[verifier::prophetic]
pub(crate) open spec fn planned<'a,Read:Fn(&'a String)->Option<String>>(
    unit:&str, selected:bool, evidence:&str, initial:Map<String,String>, keys:&'a [String],
    read:Read, end:int, trace:Seq<Map<String,String>>, out:Result<PlanInputs,String>,
) -> bool {
    &&& inherited_prefix(initial,keys,read,end,trace)
    &&& match out {
        Ok(p) => end == keys.len() && p.environment@ == trace[end]
            && p.report_path@ == evidence@ + "/check.json"@
            && p.names@ == (if selected { seq![unit] } else { seq![] }),
        Err(e) => end < keys.len() && (
            (read.ensures((&keys[end],),None) && e@ == "missing inherited variable "@ + keys[end]@)
            || ((exists|v:String| #[trigger] read.ensures((&keys[end],),Some(v)))
                && key_texts(trace[end]).contains(keys[end]@)
                && e@ == "duplicated environment variable "@ + keys[end]@)),
    }
}

/// Read before detecting a collision, including a collision with an explicit declaration.
pub(crate) fn plan_inputs<'a,Read:Fn(&'a String)->Option<String>>(
    unit:&'a str, selected:bool, evidence:&str, initial:BTreeMap<String,String>,
    keys:&'a [String], read:Read,
) -> (out:Result<PlanInputs<'a>,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(&initial),
        forall|j:int,t:Seq<Map<String,String>>| j < keys.len()
            && #[trigger] inherited_prefix(initial@,keys,read,j,t) ==> read.requires((&keys[j],)),
    ensures exists|end:int,trace:Seq<Map<String,String>>|
        #[trigger] planned(unit,selected,evidence,initial@,keys,read,end,trace,out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut environment = initial;
    let mut i = 0;
    let ghost mut trace = seq![initial@];
    while i < keys.len()
        invariant
            i <= keys.len(), vstd::laws_cmp::obeys_cmp::<String>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(), btree_map_inv(&environment),
            inherited_prefix(initial@,keys,read,i as int,trace), environment@ == trace[i as int],
            forall|j:int,t:Seq<Map<String,String>>| j < keys.len()
                && #[trigger] inherited_prefix(initial@,keys,read,j,t) ==> read.requires((&keys[j],)),
        decreases keys.len()-i,
    {
        let key = &keys[i];
        assert(read.requires((key,)));
        let observed = read(key);
        assert(read.ensures((key,),observed));
        let Some(value) = observed else {
            let mut msg = "missing inherited variable ".to_string();
            msg.push_str(key.as_str());
            let out = Err(msg);
            assert(planned(unit,selected,evidence,initial@,keys,read,i as int,trace,out));
            return out;
        };
        let stored = key.clone();
        if environment.insert(stored,value).is_some() {
            let mut msg = "duplicated environment variable ".to_string();
            msg.push_str(key.as_str());
            let out = Err(msg);
            assert(planned(unit,selected,evidence,initial@,keys,read,i as int,trace,out));
            return out;
        }
        proof {
            assert(environment@ == trace[i as int].insert(stored,value));
            assert(!key_texts(trace[i as int]).contains(key@));
            assert(inherited_step(key,read,trace[i as int],environment@));
            trace = trace.push(environment@);
            assert(inherited_prefix(initial@,keys,read,i+1,trace));
        }
        i += 1;
    }
    let mut names = Vec::new();
    if selected { names.push(unit); }
    let mut report_path = evidence.to_string();
    report_path.push_str("/check.json");
    let out = Ok(PlanInputs {names,report_path,environment});
    assert(planned(unit,selected,evidence,initial@,keys,read,i as int,trace,out));
    out
}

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
    use crate::{codec, files, runtime_session::command_reply};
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

    // verus-boundary 779377bef1b562d2ed909acabbaec545e856d1612d77955d6fd071f0048a2e7a Supplies Git, filesystem, JSON, environment and judge I/O to endpoints, registration, plan_inputs, replay_exit and compare_unit.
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
        super::endpoints(base, candidate, run, |revision| git_commit(&root, revision))?;
        let reg: Registration = codec::decode(
            &fs::read(files::no_symlink_parents(&root, config)?).map_err(|e| e.to_string())?,
        )?;
        super::registration(&reg.unit, &reg.operation, &reg.evidence)?;
        let selected = selection.parse::<bool>().map_err(|e| e.to_string())?;
        let contract = files::file_identity(&files::no_symlink_parents(&root, &reg.contract)?)?.0;
        let output = files::no_symlink_parents(&root, &reg.evidence)?;
        fs::create_dir_all(output.parent().ok_or("missing evidence parent")?)
            .map_err(|e| e.to_string())?;
        // A previous incomplete or stale run cannot supply evidence for this request.
        fs::create_dir(&output).map_err(|e| format!("creating new evidence directory: {e}"))?;
        let binding = json!({"base":base,"candidate":candidate,"unit":reg.unit,"run":run,"contract_sha256":contract});
        retain(&output, "binding.json", &binding)?;
        let super::PlanInputs {
            names,
            report_path,
            environment,
        } = super::plan_inputs(
            &reg.unit,
            selected,
            &reg.evidence,
            reg.environment,
            &reg.inherit,
            |key| std::env::var(key).ok(),
        )?;
        let routes = files::resolve_program(&root, "chrono-judge-routes", None)?;
        let projects = files::resolve_program(&root, "chrono-judge-projects", None)?;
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
