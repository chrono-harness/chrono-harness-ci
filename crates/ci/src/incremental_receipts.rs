//! Verify both provenance and successful completion of every scheduled CI unit.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn equal_bytes(expected: &[u8], observed: &[u8]) -> (equal: bool)
    ensures equal == (expected@ == observed@),
{
    if expected.len() != observed.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len(), expected.len() == observed.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j]) == observed@[j],
        decreases expected.len() - i,
    {
        if expected[i] != observed[i] { return false; }
        i += 1;
    }
    assert(expected@ =~= observed@);
    true
}

/// The adapter encodes (base, head, plan digest, run/attempt, unit) for each row.
/// The expected rows are distinct in unit order. Each observation carries its exit code.
pub fn required_passes(expected: &[Vec<u8>], observed: &[(Vec<u8>, i32)]) -> (accepted: bool)
    ensures accepted == (expected.len() == observed.len() &&
        forall|i: int| 0 <= i < expected.len() ==> (#[trigger] expected@[i])@ == observed@[i].0@
            && observed@[i].1 == 0),
{
    if expected.len() != observed.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len(), expected.len() == observed.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j])@ == observed@[j].0@
                && observed@[j].1 == 0,
        decreases expected.len() - i,
    {
        if !equal_bytes(&expected[i], &observed[i].0) || observed[i].1 != 0 {
            return false;
        }
        assert forall|j: int| 0 <= j < i + 1 implies
            (#[trigger] expected@[j])@ == observed@[j].0@ && observed@[j].1 == 0 by {
            if j != i { assert(0 <= j < i); }
        }
        i += 1;
    }
    true
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::dispatch;
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::required_passes;
    use crate::{codec, files, units, verified_literals};
    use serde_json::{Value, json};
    use std::path::Path;
    type Result<T> = std::result::Result<T, String>;
    use serde::{Deserialize, Serialize};
    use std::collections::BTreeMap;

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Binding {
        base: String,
        candidate: String,
        plan: String,
        run: String,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Receipt {
        binding: Binding,
        unit: String,
        exit_code: i32,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        binding: Binding,
        selected: BTreeMap<String, bool>,
        receipts: Vec<Receipt>,
    }

    impl Binding {
        fn validate(&self) -> Result<()> {
            let Some((run, attempt)) = self.run.split_once('-') else {
                return Err("expected a run ID and attempt".into());
            };
            if !verified_literals::full_oid(&self.base)
                || !verified_literals::full_oid(&self.candidate)
                || !codec::is_digest(&self.plan)
                || ![run, attempt]
                    .iter()
                    .all(|s| s.parse::<u64>().is_ok_and(|n| n > 0 && n.to_string() == *s))
            {
                return Err("invalid CI receipt binding".into());
            }
            Ok(())
        }

        // verus-boundary 51c0c5284d13112d376cfafd480874c2836184b1be0496366f3d24342b3a1ad9 Serializes the exact unit and binding tuple for required_passes.
        fn identity(&self, unit: &str) -> Result<Vec<u8>> {
            serde_json::to_vec(&(self, unit)).map_err(|e| e.to_string())
        }
    }

    fn check(mut request: Request) -> Result<()> {
        request.binding.validate()?;
        if request.selected.is_empty() || !request.selected.keys().all(|unit| units::valid_id(unit))
        {
            return Err("expected a nonempty CI unit registry".into());
        }
        let expected = request
            .selected
            .iter()
            .filter(|(_, hit)| **hit)
            .map(|(unit, _)| request.binding.identity(unit))
            .collect::<Result<Vec<_>>>()?;
        request.receipts.sort_by(|a, b| a.unit.cmp(&b.unit));
        let observed = request
            .receipts
            .iter()
            .map(|row| Ok((row.binding.identity(&row.unit)?, row.exit_code)))
            .collect::<Result<Vec<_>>>()?;
        if !required_passes(&expected, &observed) {
            return Err("missing, extra, unsuccessful or mismatched CI unit receipt".into());
        }

        Ok(())
    }

    pub(crate) fn dispatch(args: &[String]) -> Result<String> {
        let env = |name: &str| std::env::var(name).map_err(|_| format!("missing {name}"));
        match args {
            [op, contract, paths, base, candidate, run, selected] if op == "bind-units" => {
                let units: BTreeMap<String, bool> = codec::decode(selected.as_bytes())?;
                if units.is_empty() || !units.keys().all(|id| units::valid_id(id)) {
                    return Err("invalid selected units".into());
                }
                let plan = codec::digest(
                    &json!({"units":units,"contract":files::file_identity(Path::new(contract))?.0,"paths":files::file_identity(Path::new(paths))?.0}),
                )?;
                let binding = Binding {
                    base: base.clone(),
                    candidate: candidate.clone(),
                    run: run.clone(),
                    plan,
                };
                binding.validate()?;
                Ok(serde_json::to_string(&binding).map_err(|e| e.to_string())? + "\n")
            }
            [op, unit, code] if op == "record-unit" => {
                let binding: Binding = codec::decode(env("CHRONO_UNIT_BINDING")?.as_bytes())?;
                binding.validate()?;
                if !units::valid_id(unit) {
                    return Err("invalid receipt unit".into());
                }
                let exit_code = code.parse().map_err(|_| "invalid unit exit")?;
                Ok(serde_json::to_string(&Receipt {
                    binding,
                    unit: unit.clone(),
                    exit_code,
                })
                .map_err(|e| e.to_string())?
                    + "\n")
            }
            [op] if op == "check-unit-receipts" => {
                let binding: Binding = codec::decode(env("CHRONO_UNIT_BINDING")?.as_bytes())?;
                let selected: BTreeMap<String, bool> =
                    codec::decode(env("CHRONO_UNIT_SELECTION")?.as_bytes())?;
                let jobs: BTreeMap<String, Value> =
                    codec::decode(env("CHRONO_CI_NEEDS")?.as_bytes())?;
                let mut receipts = Vec::new();
                for (job, observation) in jobs {
                    let Some(raw) = observation.pointer("/outputs/receipt") else {
                        continue;
                    };
                    let raw = raw.as_str().ok_or("receipt must be JSON text")?;
                    if raw.is_empty() {
                        continue;
                    }
                    if observation["result"] != "success" {
                        return Err(format!("receipt from unsuccessful job {job}"));
                    }
                    receipts.push(codec::decode(raw.as_bytes())?);
                }
                check(Request {
                    binding,
                    selected,
                    receipts,
                })?;
                Ok("required CI receipts accepted\n".into())
            }
            _ => Err("invalid incremental CI receipt arguments".into()),
        }
    }
}
