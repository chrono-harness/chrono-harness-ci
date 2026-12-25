//! Verify a host's selected jobs and their declared prerequisite outputs.
#[cfg(verus_keep_ghost)]
use super::{optional_text_is, text_is, visit, visited};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::{text_is, visit};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn observed_result(status:Option<&str>, required:bool) -> (result:Option<u8>)
    ensures result == match status {
        Some(s) if s@ == "success"@ => Some(1u8),
        Some(s) if s@ == "skipped"@ => Some(2u8),
        Some(s) if s@ == "failure"@ || s@ == "cancelled"@ => Some(3u8),
        _ => if required { Some(0u8) } else { None },
    },
{
    if let Some(s) = status {
        if s == "success" { return Some(1); }
        if s == "skipped" { return Some(2); }
        if s == "failure" || s == "cancelled" { return Some(3); }
    }
    if required { Some(0) } else { None }
}

pub fn admitted_job(name:&str,detector:&str,excluded:bool,dependency:bool) -> (ok:bool)
    ensures ok == (name@ != ""@ && name@ != detector@ && !excluded && !dependency),
{
    name != "" && name != detector && !excluded && !dependency
}

pub fn admitted_dependency(name:&str, excluded:bool, unit:&str, detector:&str, always:bool,
    omitted:bool, nested:bool) -> (ok:bool)
    ensures ok == (name@ != ""@ && !excluded && unit@ != ""@ && unit@ != detector@
        && !always && !omitted && !nested),
{
    name != "" && !excluded && !always && admitted_job(unit,detector,omitted,nested)
}

pub fn after_detection<F,G,T>(result:u8, evaluate:F, failure:G) -> (out:T)
    where F: FnOnce()->T,G:FnOnce()->T,
    requires result == 1 ==> evaluate.requires(()), result != 1 ==> failure.requires(()),
    ensures if result == 1 { evaluate.ensures((),out) } else { failure.ensures((),out) },
{
    if result == 1 { evaluate() } else { failure() }
}

pub fn job_label(accepted:bool, hit:Option<bool>) -> (out:(&'static str,&'static str))
    ensures out.0@ == if accepted { "CI_REQUIRED"@ } else { "CI_REQUIRED_RED"@ },
        out.1@ == match hit { Some(true) => "true"@, Some(false) => "false"@, None => "missing"@ },
{
    (if accepted { "CI_REQUIRED" } else { "CI_REQUIRED_RED" },
        match hit { Some(true) => "true",Some(false) => "false", None => "missing" })
}

/// Result codes are 0 for missing, 1 for success, 2 for skipped and 3 for a failing result.
pub fn selected_job_passes(hit: Option<bool>, result: u8, outputs_match: bool) -> (ok: bool)
    ensures ok == match hit {
        None => result == 0,
        Some(false) => result == 2,
        Some(true) => result == 1 && outputs_match,
    },
{
    match hit {
        None => result == 0,
        Some(false) => result == 2,
        Some(true) => result == 1 && outputs_match,
    }
}

/// A map cursor supplies the next cursor, observed string and declared string.
#[verifier::prophetic]
pub open spec fn output_step<'a,S,F: Copy + Fn(S) -> Option<(S,Option<&'a str>,&'a str)>>(
    read: F, state: S, result: Result<S,()>,
) -> bool {
    exists|item: Option<(S,Option<&'a str>,&'a str)>| #[trigger] read.ensures((state,),item)
        && result == match item {
            Some((next,actual,expected)) if optional_text_is(actual,expected) => Ok(next),
            _ => Err(()),
        }
}

/// An absent job fails even for an empty declaration. Stop at the first missing or unequal output.
pub fn prerequisite_matches<'a,S,F: Copy + Fn(S) -> Option<(S,Option<&'a str>,&'a str)>>(
    present: bool, start: S, count: usize, read: F,
) -> (ok: bool)
    requires forall|s:S| read.requires((s,)),
    ensures if !present { !ok } else {
        exists|states: Seq<S>| states.len() > 0 && #[trigger] states[0] == start
            && (forall|i: int| 0 <= i < states.len()-1 ==>
                output_step(read, #[trigger] states[i], Ok(states[i+1])))
            && if ok { states.len() == count+1 }
               else { states.len() <= count && output_step(read,states.last(),Err(())) }
    },
{
    if !present { return false; }
    let step = |state:S, _i:usize| -> (out:Result<S,()>)
        ensures output_step(read,state,out),
    {
        let item = read(state);
        assert(read.ensures((state,),item));
        match item {
            Some((next,actual,expected)) => if text_is(actual,expected) { Ok(next) } else { Err(()) },
            None => Err(()),
        }
    };
    let result = visit(start,count,step);
    proof {
        let states = choose|states: Seq<S>| #[trigger] visited(step,start,states) && match result {
            Ok(last) => states.len() == count+1 && last == states.last(),
            Err(e) => states.len() <= count && step.ensures((states.last(),(states.len()-1) as usize),Err(e)),
        };
        assert forall|i:int| 0 <= i < states.len()-1 implies
            output_step(read, #[trigger] states[i], Ok(states[i+1])) by {
            assert(step.ensures((states[i],i as usize),Ok(states[i+1])));
        }
    }
    result.is_ok()
}

pub open spec fn all_jobs_pass(rows: &[(Option<bool>, u8, bool)]) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> match (#[trigger] rows@[i]).0 {
        None => rows@[i].1 == 0,
        Some(false) => rows@[i].1 == 2,
        Some(true) => rows@[i].1 == 1 && rows@[i].2,
    }
}

/// The adapter supplies one row per prerequisite and per key in the union of jobs and selections.
pub fn selected_jobs_pass(rows: &[(Option<bool>, u8, bool)]) -> (ok: bool)
    ensures ok == all_jobs_pass(rows),
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j: int| 0 <= j < i ==> match (#[trigger] rows@[j]).0 {
                None => rows@[j].1 == 0,
                Some(false) => rows@[j].1 == 2,
                Some(true) => rows@[j].1 == 1 && rows@[j].2,
            },
        decreases rows.len() - i,
    {
        let (hit, result, outputs_match) = rows[i];
        if !selected_job_passes(hit, result, outputs_match) { return false; }
        i += 1;
    }
    true
}

pub fn selected_jobs_exit(rows: &[(Option<bool>, u8, bool)]) -> (code: u8)
    ensures code == if all_jobs_pass(rows) { 0u8 } else { 1u8 },
{
    if selected_jobs_pass(rows) { 0 } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::{check, evaluate};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        admitted_dependency, admitted_job, after_detection, job_label, observed_result,
        prerequisite_matches, selected_job_passes, selected_jobs_exit, text_is,
    };
    use crate::codec;
    use crate::verified_literals::{require_all, visit};
    use serde::Deserialize;
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Policy {
        detector: String,
        identity_output: String,
        #[serde(default)]
        prerequisites: BTreeMap<String, Prerequisite>,
        #[serde(default)]
        excluded: BTreeSet<String>,
        #[serde(default)]
        required: BTreeSet<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Prerequisite {
        unit: String,
        outputs: BTreeMap<String, String>,
    }

    // verus-boundary ee2f2d6608b92b546d8460d5884d3e920b2e8d787681c5ee3a2b3351a77da05c Read a named environment value as Unicode for the JSON decoder.
    fn env(name: &str) -> Result<String, String> {
        std::env::var(name).map_err(|_| format!("{name} must be set to JSON"))
    }

    struct Job {
        result: u8,
        outputs: Value,
    }

    // verus-boundary 88443e438594b03c0260fb6130e36dd381f2db19879b800afd9a6c8778a11d9f Extract the provider result for observed_result and retain the original outputs.
    fn observe(name: &str, job: &Value, required: bool) -> Result<Job, String> {
        let result = observed_result(job["result"].as_str(), required)
            .ok_or_else(|| format!("NEEDS job {name} has no valid result"))?;
        Ok(Job {
            result,
            outputs: job["outputs"].clone(),
        })
    }

    // verus-boundary 4d92efd4533d23f516d017f07417fa2563d825f2376e3cdbdeac14991ab48d64 Read the three registered job inputs from the environment after validating argument count.
    pub fn check(args: &[String]) -> Result<(u8, String), String> {
        require_all(
            &[args.is_empty()],
            "check-selected-jobs reads its policy, needs and selection from the environment",
        )?;
        evaluate(
            &env("CHRONO_JOB_POLICY")?,
            &env("CHRONO_CI_NEEDS")?,
            std::env::var("CHRONO_UNIT_SELECTION").ok().as_deref(),
        )
    }

    // verus-boundary 781866b64af0b8e36ea11dab092050c98a8b0225734ac2d58cd958b55399e8d7 Decode policy and NEEDS maps, project declaration cursors and the union of job and selection keys, and format rows for the verified output and exit decisions.
    pub fn evaluate(
        policy: &str,
        needs: &str,
        selection: Option<&str>,
    ) -> Result<(u8, String), String> {
        let policy: Policy = codec::decode(policy.as_bytes())?;
        require_all(
            &[
                !policy.detector.is_empty(),
                !policy.identity_output.is_empty(),
                !policy.excluded.contains(&policy.detector),
                !policy.prerequisites.contains_key(&policy.detector),
            ],
            "invalid detector or identity output in job policy",
        )?;
        let required: Vec<_> = policy.required.iter().collect();
        visit((), required.len(), |(), i| {
            let name = required[i];
            require_all(
                &[admitted_job(
                    name,
                    &policy.detector,
                    policy.excluded.contains(name),
                    policy.prerequisites.contains_key(name),
                )],
                "invalid unconditional job",
            )
            .map_err(|e| format!("{e} {name}"))
        })?;
        let prerequisites: Vec<_> = policy.prerequisites.iter().collect();
        visit((), prerequisites.len(), |(), i| {
            let (name, prerequisite) = prerequisites[i];
            let unit = &prerequisite.unit;
            require_all(
                &[admitted_dependency(
                    name,
                    policy.excluded.contains(name),
                    unit,
                    &policy.detector,
                    policy.required.contains(unit),
                    policy.excluded.contains(unit),
                    policy.prerequisites.contains_key(unit),
                )],
                "invalid prerequisite",
            )
            .map_err(|e| format!("{e} {name} for {unit}"))
        })?;
        let needs: BTreeMap<String, Value> = codec::decode(needs.as_bytes())?;
        let entries: Vec<_> = needs
            .iter()
            .filter(|(n, _)| !policy.excluded.contains(*n))
            .collect();
        let mut jobs = visit(BTreeMap::new(), entries.len(), |mut jobs, i| {
            let (name, value) = entries[i];
            jobs.insert(
                name.clone(),
                observe(name, value, policy.required.contains(name))?,
            );
            Ok::<_, String>(jobs)
        })?;
        let detector = jobs
            .remove(&policy.detector)
            .ok_or_else(|| format!("missing detector {}", policy.detector))?;
        after_detection(
            detector.result,
            || {
                let hits: BTreeMap<String, bool> = codec::decode(
                    selection
                        .ok_or("CHRONO_UNIT_SELECTION must be set to JSON")?
                        .as_bytes(),
                )?;
                require_all(&[!hits.is_empty()], "empty unit selection")?;

                let mut rows = Vec::new();
                let mut output = String::new();
                let mut record = |name: &str,
                                  hit: Option<bool>,
                                  job: Option<&Job>,
                                  outputs_match: bool| {
                    let result = job.map_or(0, |job| job.result);
                    let accepted = selected_job_passes(hit, result, outputs_match);
                    let (label, selection) = job_label(accepted, hit);
                    let status = needs
                        .get(name)
                        .and_then(|value| value["result"].as_str())
                        .unwrap_or("missing");
                    output.push_str(&format!("{label} unit={name} hit={selection} result={status} outputs_match={outputs_match}\n"));
                    rows.push((hit, result, outputs_match));
                };
                visit(
                    (&mut jobs, &mut record),
                    required.len(),
                    |(jobs, record), i| {
                        let name = required[i];
                        require_all(&[!hits.contains_key(name)], "unconditional job")
                            .map_err(|e| format!("{e} {name} is also a selectable unit"))?;
                        let job = jobs.remove(name);
                        record(name, Some(true), job.as_ref(), true);
                        Ok::<_, String>((jobs, record))
                    },
                )?;
                visit(
                    (&mut jobs, &mut record),
                    prerequisites.len(),
                    |(jobs, record), i| {
                        let (name, prerequisite) = prerequisites[i];
                        let job = jobs.remove(name);
                        let matched = prerequisite_matches(
                            job.is_some(),
                            prerequisite.outputs.iter(),
                            prerequisite.outputs.len(),
                            |mut fields| {
                                let (key, expected) = fields.next()?;
                                let actual = job.as_ref()?.outputs.get(key).and_then(Value::as_str);
                                Some((fields, actual, expected.as_str()))
                            },
                        );
                        record(
                            name,
                            hits.get(&prerequisite.unit).copied(),
                            job.as_ref(),
                            matched,
                        );
                        Ok::<_, String>((jobs, record))
                    },
                )?;
                let names: Vec<_> = jobs
                    .keys()
                    .chain(hits.keys())
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect();
                visit(&mut record, names.len(), |record, i| {
                    let name = names[i];
                    let job = jobs.get(name);
                    let identity = job
                        .and_then(|j| j.outputs.get(&policy.identity_output))
                        .and_then(Value::as_str);
                    record(name, hits.get(name).copied(), job, text_is(identity, name));
                    Ok::<_, String>(record)
                })?;
                Ok((selected_jobs_exit(&rows), output))
            },
            || {
                Ok((
                    1,
                    format!(
                        "CI_REQUIRED_RED {} result={}\n",
                        policy.detector, needs[&policy.detector]["result"]
                    ),
                ))
            },
        )
    }
}
