//! Verify both provenance and successful completion of every scheduled CI unit.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Missing or empty receipts are left for the exact set comparison. A failed job
/// cannot contribute a nonempty receipt, even if its recorded exit code is zero.
pub fn supplied_receipt<'a>(raw:&'a str,success:bool) -> (selected:Result<Option<&'a str>,()>)
    ensures selected == if raw@ == ""@ { Ok(None) } else if success { Ok(Some(raw)) } else { Err(()) },
{
    if raw == "" { Ok(None) } else if success { Ok(Some(raw)) } else { Err(()) }
}

pub fn binding(base:bool, candidate:bool, digest:bool, run:Option<u64>, attempt:Option<u64>) -> (ok:bool)
    ensures ok == (base && candidate && digest && run is Some && run.unwrap() > 0 &&
        attempt is Some && attempt.unwrap() > 0),
{
    match (run,attempt) { (Some(r),Some(a)) => base && candidate && digest && r > 0 && a > 0, _ => false }
}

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
        // verus-boundary 46da4f410df571b9319518ffab7e6c2ce601cfb8d62d300e2fa534c35f8f84cb Converts canonical run-attempt text and endpoint identities into binding observations.
        fn validate(&self) -> Result<()> {
            let Some((run, attempt)) = self.run.split_once('-') else {
                return Err("expected a run ID and attempt".into());
            };
            let canonical = |s: &str| s.parse::<u64>().ok().filter(|n| n.to_string() == s);
            super::binding(
                verified_literals::full_oid(&self.base),
                verified_literals::full_oid(&self.candidate),
                codec::is_digest(&self.plan),
                canonical(run),
                canonical(attempt),
            )
            .then_some(())
            .ok_or_else(|| "invalid CI receipt binding".into())
        }

        // verus-boundary 51c0c5284d13112d376cfafd480874c2836184b1be0496366f3d24342b3a1ad9 Serializes the exact unit and binding tuple for required_passes.
        fn identity(&self, unit: &str) -> Result<Vec<u8>> {
            serde_json::to_vec(&(self, unit)).map_err(|e| e.to_string())
        }
    }

    // verus-boundary c5cab8fd600a4dbf3064aef877ebd7574b4141a71eed8157f191b6da685c5462 Orders JSON unit receipts and encodes the exact selected identities and exits for required_passes.
    fn check(mut request: Request) -> Result<()> {
        request.binding.validate()?;
        verified_literals::require_all(
            &[
                !request.selected.is_empty(),
                request.selected.keys().all(|unit| units::valid_id(unit)),
            ],
            "expected a nonempty CI unit registry",
        )?;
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

    // verus-boundary 35c363af793b12ee815874caffe420cf26459b5730cc0a1698925bb744033a98 Receives bindings, selections and job outputs through CLI and environment, decoding only supplied_receipt admissions.
    pub(crate) fn dispatch(args: &[String]) -> Result<String> {
        let env = |name: &str| std::env::var(name).map_err(|_| format!("missing {name}"));
        match args {
            [op, contract, paths, base, candidate, run, selected] if op == "bind-units" => {
                let units: BTreeMap<String, bool> = codec::decode(selected.as_bytes())?;
                verified_literals::require_all(
                    &[
                        !units.is_empty(),
                        units.keys().all(|id| units::valid_id(id)),
                    ],
                    "invalid selected units",
                )?;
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
                let receipts = jobs
                    .iter()
                    .filter_map(|(job, row)| row.pointer("/outputs/receipt").map(|v| (job, row, v)))
                    .map(|(job, row, v)| {
                        let text = v.as_str().ok_or("receipt must be JSON text")?;
                        let raw = super::supplied_receipt(text, row["result"] == "success")
                            .map_err(|_| format!("receipt from unsuccessful job {job}"))?;
                        verified_literals::optional(raw, |s| codec::decode(s.as_bytes()))
                    })
                    .collect::<Result<Vec<_>>>()?
                    .into_iter()
                    .flatten()
                    .collect();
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
