//! Verify a host's selected jobs and their declared prerequisite outputs.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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

/// The adapter supplies one row per prerequisite and per key in the union of jobs and selections.
pub fn selected_jobs_pass(rows: &[(Option<bool>, u8, bool)]) -> (ok: bool)
    ensures ok == (forall|i: int| 0 <= i < rows.len() ==> match (#[trigger] rows@[i]).0 {
        None => rows@[i].1 == 0,
        Some(false) => rows@[i].1 == 2,
        Some(true) => rows@[i].1 == 1 && rows@[i].2,
    }),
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
}

#[cfg(not(verus_keep_ghost))]
pub use native::{check, evaluate};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{selected_job_passes, selected_jobs_pass};
    use crate::codec;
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

    fn env(name: &str) -> Result<String, String> {
        std::env::var(name).map_err(|_| format!("{name} must be set to JSON"))
    }

    struct Job {
        result: u8,
        outputs: Value,
    }

    fn observe(name: &str, job: &Value, required: bool) -> Result<Job, String> {
        let result = match job["result"].as_str() {
            Some("success") => 1,
            Some("skipped") => 2,
            Some("failure" | "cancelled") => 3,
            _ if required => 0,
            _ => return Err(format!("NEEDS job {name} has no valid result")),
        };
        Ok(Job {
            result,
            outputs: job["outputs"].clone(),
        })
    }

    pub fn check(args: &[String]) -> Result<(u8, String), String> {
        if !args.is_empty() {
            return Err(
                "check-selected-jobs reads its policy, needs and selection from the environment"
                    .into(),
            );
        }
        evaluate(
            &env("CHRONO_JOB_POLICY")?,
            &env("CHRONO_CI_NEEDS")?,
            std::env::var("CHRONO_UNIT_SELECTION").ok().as_deref(),
        )
    }

    pub fn evaluate(
        policy: &str,
        needs: &str,
        selection: Option<&str>,
    ) -> Result<(u8, String), String> {
        let policy: Policy = codec::decode(policy.as_bytes())?;
        if policy.detector.is_empty()
            || policy.identity_output.is_empty()
            || policy.excluded.contains(&policy.detector)
            || policy.prerequisites.contains_key(&policy.detector)
        {
            return Err("invalid detector or identity output in job policy".into());
        }
        for name in &policy.required {
            if name.is_empty()
                || name == &policy.detector
                || policy.excluded.contains(name)
                || policy.prerequisites.contains_key(name)
            {
                return Err(format!("invalid unconditional job {name}"));
            }
        }
        for (name, prerequisite) in &policy.prerequisites {
            if name.is_empty()
                || policy.excluded.contains(name)
                || prerequisite.unit.is_empty()
                || prerequisite.unit == policy.detector
                || policy.required.contains(&prerequisite.unit)
                || policy.excluded.contains(&prerequisite.unit)
                || policy.prerequisites.contains_key(&prerequisite.unit)
            {
                return Err(format!(
                    "invalid prerequisite {name} for {}",
                    prerequisite.unit
                ));
            }
        }
        let needs: BTreeMap<String, Value> = codec::decode(needs.as_bytes())?;
        let mut jobs = BTreeMap::new();
        for (name, value) in &needs {
            if !policy.excluded.contains(name) {
                jobs.insert(
                    name.clone(),
                    observe(name, value, policy.required.contains(name))?,
                );
            }
        }
        let detector = jobs
            .remove(&policy.detector)
            .ok_or_else(|| format!("missing detector {}", policy.detector))?;
        if detector.result != 1 {
            return Ok((
                1,
                format!(
                    "CI_REQUIRED_RED {} result={}\n",
                    policy.detector, needs[&policy.detector]["result"]
                ),
            ));
        }
        let hits: BTreeMap<String, bool> = codec::decode(
            selection
                .ok_or("CHRONO_UNIT_SELECTION must be set to JSON")?
                .as_bytes(),
        )?;
        if hits.is_empty() {
            return Err("empty unit selection".into());
        }

        let mut rows = Vec::new();
        let mut output = String::new();
        let mut record = |name: &str, hit: Option<bool>, job: Option<&Job>, outputs_match: bool| {
            let result = job.map_or(0, |job| job.result);
            let accepted = selected_job_passes(hit, result, outputs_match);
            let label = if accepted {
                "CI_REQUIRED"
            } else {
                "CI_REQUIRED_RED"
            };
            let selection = hit.map_or(
                "missing",
                |selected| if selected { "true" } else { "false" },
            );
            let status = needs
                .get(name)
                .and_then(|value| value["result"].as_str())
                .unwrap_or("missing");
            output.push_str(&format!("{label} unit={name} hit={selection} result={status} outputs_match={outputs_match}\n"));
            rows.push((hit, result, outputs_match));
        };
        for name in &policy.required {
            if hits.contains_key(name) {
                return Err(format!(
                    "unconditional job {name} is also a selectable unit"
                ));
            }
            let job = jobs.remove(name);
            record(name, Some(true), job.as_ref(), true);
        }
        for (name, prerequisite) in &policy.prerequisites {
            let job = jobs.remove(name);
            let matched = job.as_ref().is_some_and(|job| {
                prerequisite.outputs.iter().all(|(key, value)| {
                    job.outputs.get(key).and_then(Value::as_str) == Some(value.as_str())
                })
            });
            record(
                name,
                hits.get(&prerequisite.unit).copied(),
                job.as_ref(),
                matched,
            );
        }
        let names: BTreeSet<_> = jobs.keys().chain(hits.keys()).collect();
        for name in names {
            let job = jobs.get(name);
            let matched = job
                .and_then(|j| j.outputs.get(&policy.identity_output))
                .and_then(Value::as_str)
                == Some(name.as_str());
            record(name, hits.get(name).copied(), job, matched);
        }
        Ok((u8::from(!selected_jobs_pass(&rows)), output))
    }
}
