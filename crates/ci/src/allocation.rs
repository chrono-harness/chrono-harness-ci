//! Integer allowances and ordering for batches that share a compute budget.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Return the first maximum strictly above the incumbent's weight.
pub fn first_above(weights: &[u64], baseline: u64) -> (winner: Option<usize>)
    ensures match winner {
        None => forall|k: int| 0 <= k < weights.len() ==> weights[k] <= baseline,
        Some(i) => i < weights.len() && weights[i as int] > baseline
            && (forall|k: int| 0 <= k < i ==> weights[k] < weights[i as int])
            && (forall|k: int| 0 <= k < weights.len() ==> weights[k] <= weights[i as int]),
    },
{
    let mut winner: Option<usize> = None;
    let mut highest = baseline;
    let mut i = 0;
    while i < weights.len()
        invariant
            i <= weights.len(),
            forall|k: int| 0 <= k < i ==> weights[k] <= highest,
            match winner {
                None => highest == baseline,
                Some(w) => w < i && highest == weights[w as int] && highest > baseline
                    && (forall|k: int| 0 <= k < w ==> weights[k] < highest),
            },
        decreases weights.len() - i,
    {
        if weights[i] > highest {
            highest = weights[i];
            winner = Some(i);
        }
        i += 1;
    }
    winner
}

/// The connected tail can shed its extra cost only while it keeps the last slot.
pub fn batch_terms(size: u32, load: u32, stage: u32, displaced_stage: u32,
                   connected: bool, deferred: bool) -> (terms: (u64, u32))
    ensures
        terms.0 == size as int + (if connected && deferred { 0 } else { load as int }),
        terms.1 == (if deferred { 0 } else if connected && stage < displaced_stage {
            displaced_stage
        } else { stage }),
{
    let weight = if connected && deferred { size as u64 } else { size as u64 + load as u64 };
    let effective_stage = if deferred { 0 } else if connected && stage < displaced_stage {
        displaced_stage
    } else { stage };
    (weight, effective_stage)
}

/// Widen before multiplication so a large allowance cannot wrap a prefix cut.
pub fn cumulative_seconds(prefix: u64, total: u64, seconds: u32) -> (cut: u128)
    requires total > 0, prefix <= total,
    ensures cut == (prefix as int * seconds as int) / total as int,
{
    assert(prefix as int * seconds as int <= u128::MAX) by (nonlinear_arith)
        requires 0 <= prefix as int <= u64::MAX, 0 <= seconds as int <= u32::MAX;
    (prefix as u128 * seconds as u128) / total as u128
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{batch_terms, cumulative_seconds, first_above};
    use serde::{Deserialize, Serialize};
    use std::collections::BTreeMap;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        seconds: u32,
        minimum_batch_size: u32,
        displaced_stage: u32,
        waves: Vec<Vec<Batch>>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Batch {
        id: String,
        size: u32,
        load: u32,
        stage: u32,
        tail_weight: u64,
    }

    #[derive(Serialize)]
    struct Allocation {
        seconds: u32,
        stage: u32,
        deferred: bool,
    }

    fn allocate(request: Request) -> Result<BTreeMap<String, Allocation>, String> {
        if request.seconds == 0 {
            return Err("expected a positive compute allowance".into());
        }
        let batches = request.waves.iter().flatten();
        let total_size = batches.clone().try_fold(0u64, |total, batch| {
            if batch.size == 0 || batch.id.is_empty() {
                return Err("empty batch or batch ID");
            }
            total
                .checked_add(u64::from(batch.size))
                .ok_or("too many units")
        })?;
        let count = batches.count() as u64;
        let mut output = BTreeMap::new();
        if count == 0 {
            return Ok(output);
        }
        let setup = total_size.div_ceil(count);
        let threshold = total_size.isqrt().max(request.minimum_batch_size.into());
        let mut ordered = Vec::new();
        let mut total_weight = 0u64;
        for wave in request.waves {
            let sizes: Vec<_> = wave.iter().map(|b| u64::from(b.size)).collect();
            let connected = if wave.len() > 1 {
                first_above(&sizes, threshold)
            } else {
                None
            };
            let incumbent = connected.map_or(0, |i| sizes[i] + u64::from(wave[i].load));
            let tails: Vec<_> = wave.iter().map(|b| b.tail_weight).collect();
            let deferred = first_above(&tails, incumbent).or(connected);
            for (i, batch) in wave.into_iter().enumerate() {
                let last = deferred == Some(i);
                let (weight, stage) = batch_terms(
                    batch.size,
                    batch.load,
                    batch.stage,
                    request.displaced_stage,
                    connected == Some(i),
                    last,
                );
                total_weight = total_weight
                    .checked_add(weight)
                    .and_then(|total| total.checked_add(setup))
                    .ok_or("batch weights overflow")?;
                ordered.push((batch.id, total_weight, stage, last));
            }
        }
        let mut previous = 0;
        for (id, prefix, stage, deferred) in ordered {
            let cut = cumulative_seconds(prefix, total_weight, request.seconds);
            let seconds = u32::try_from(cut - previous).map_err(|_| "share exceeds allowance")?;
            if seconds == 0 {
                return Err(format!("insufficient allowance for batch {id}"));
            }
            if output
                .insert(
                    id,
                    Allocation {
                        seconds,
                        stage,
                        deferred,
                    },
                )
                .is_some()
            {
                return Err("duplicate batch ID".into());
            }
            previous = cut;
        }
        Ok(output)
    }

    pub(super) fn run() -> Result<String, String> {
        let request =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        serde_json::to_string(&allocate(request)?).map_err(|e| e.to_string())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    if args.len() != 1 {
        return Err("allocate-batches reads its request on stdin".into());
    }
    native::run()
}
