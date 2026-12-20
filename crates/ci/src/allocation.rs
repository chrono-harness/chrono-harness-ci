//! Integer allowances and ordering for batches that share a compute budget.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn accumulate_weight(total:u64, weight:u64, setup:u64) -> (next:Option<u64>)
    ensures next.is_some() == (total as int + weight + setup <= u64::MAX),
        next.is_some() ==> next.unwrap() == total as int + weight + setup,
{
    match total.checked_add(weight) { None => None, Some(sum) => sum.checked_add(setup) }
}

pub fn dependency_flags(later:bool, prerequisite:bool, order:i8, names:bool)
        -> (flags:(bool,bool))
    ensures flags.0 == (later || order > 0), flags.1 == (prerequisite || names),
{
    (later || order > 0, prerequisite || names)
}

/// Compare the two ordered levels of scheduled work.
pub fn phase_order(wave: u32, stage: u32, selected_wave: u32, selected_stage: u32) -> (order: i8)
    ensures
        (order == -1) == (wave < selected_wave || (wave == selected_wave && stage < selected_stage)),
        (order == 0) == (wave == selected_wave && stage == selected_stage),
        (order == 1) == (wave > selected_wave || (wave == selected_wave && stage > selected_stage)),
        -1 <= order <= 1,
{
    if wave < selected_wave || (wave == selected_wave && stage < selected_stage) {
        -1
    } else if wave == selected_wave && stage == selected_stage {
        0
    } else {
        1
    }
}

pub fn names_batch(inputs: &[String], selected: &str) -> (found: bool)
    ensures found == exists|i: int| 0 <= i < inputs.len() && #[trigger] inputs@[i]@ == selected@,
{
    let mut i = 0;
    while i < inputs.len()
        invariant i <= inputs.len(), forall|j: int| 0 <= j < i ==> #[trigger] inputs@[j]@ != selected@,
        decreases inputs.len() - i,
    {
        if str::eq(inputs[i].as_str(), selected) {
            return true;
        }
        i += 1;
    }
    false
}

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
    ensures
        cut == (prefix as int * seconds as int) / total as int,
        cut <= seconds,
        prefix == total ==> cut == seconds,
{
    assert(prefix as int * seconds as int <= u128::MAX) by (nonlinear_arith)
        requires 0 <= prefix as int <= u64::MAX, 0 <= seconds as int <= u32::MAX;
    proof {
        vstd::arithmetic::mul::lemma_mul_inequality(prefix as int, total as int, seconds as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(prefix as int * seconds as int,
            total as int * seconds as int, total as int);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(seconds as int, total as int);
    }
    (prefix as u128 * seconds as u128) / total as u128
}

spec fn paid_at(prefixes: Seq<u64>, count: int, seconds: u32) -> int
    recommends 0 <= count <= prefixes.len(), prefixes.len() > 0, prefixes.last() > 0,
{
    if count == 0 { 0 } else { (prefixes[count - 1] as int * seconds as int) / prefixes.last() as int }
}

spec fn sum_shares(shares: Seq<u32>) -> int
    decreases shares.len(),
{
    if shares.len() == 0 { 0 } else { sum_shares(shares.drop_last()) + shares.last() as int }
}

/// Return shares up to the first batch whose rounded allowance is not positive.
/// The caller consumes that prefix in order so earlier duplicate IDs keep their diagnostic.
fn whole_seconds(prefixes: &[u64], seconds: u32) -> (shares: Vec<u32>)
    ensures
        shares.len() <= prefixes.len(),
        forall|i: int| 0 <= i < shares.len() ==> #[trigger] shares[i] > 0
            && shares[i] as int == paid_at(prefixes@, i + 1, seconds) - paid_at(prefixes@, i, seconds),
        0 < prefixes.len() && shares.len() == prefixes.len() ==> sum_shares(shares@) == seconds,
        shares.len() < prefixes.len() ==> prefixes@.last() == 0
            || prefixes[shares.len() as int] > prefixes@.last()
            || paid_at(prefixes@, shares.len() as int + 1, seconds) <= paid_at(prefixes@, shares.len() as int, seconds),
{
    let mut shares = Vec::<u32>::new();
    if prefixes.len() == 0 { return shares; }
    let total = prefixes[prefixes.len() - 1];
    if total == 0 { return shares; }
    let mut paid: u32 = 0;
    while shares.len() < prefixes.len()
        invariant
            total > 0, total == prefixes@.last(),
            shares.len() <= prefixes.len(),
            paid == sum_shares(shares@),
            paid == paid_at(prefixes@, shares.len() as int, seconds),
            shares.len() == prefixes.len() ==> paid == seconds,
            forall|i: int| 0 <= i < shares.len() ==> #[trigger] shares[i] > 0
                && shares[i] as int == paid_at(prefixes@, i + 1, seconds) - paid_at(prefixes@, i, seconds),
        decreases prefixes.len() - shares.len(),
    {
        let i = shares.len();
        let prefix = prefixes[i];
        if prefix > total { return shares; }
        let cut = cumulative_seconds(prefix, total, seconds) as u32;
        if cut <= paid { return shares; }
        let ghost prior = shares@;
        shares.push(cut - paid);
        assert(shares@.drop_last() =~= prior);
        paid = cut;
    }
    shares
}

spec fn weight_sum(weights: Seq<u32>, count: nat) -> int
    recommends count <= weights.len(),
    decreases count,
{
    if count == 0 { 0 } else { weight_sum(weights, (count - 1) as nat) + weights[count - 1] as int }
}

spec fn exact_prefixes(weights: Seq<u32>, prefixes: Seq<u64>) -> bool
    recommends prefixes.len() <= weights.len(),
    decreases prefixes.len(),
{
    if prefixes.len() == 0 { true } else {
        exact_prefixes(weights, prefixes.drop_last()) &&
            weights[prefixes.len() - 1] > 0 &&
            prefixes.last() as int == weight_sum(weights, prefixes.len())
    }
}

/// Preserve the caller's order and record each exact prefix used by whole_seconds.
fn weight_prefixes(weights: &[u32]) -> (result: Option<Vec<u64>>)
    ensures match result {
        Some(prefixes) => prefixes.len() == weights.len() && exact_prefixes(weights@, prefixes@),
        None => exists|i: int| 0 <= i < weights.len() &&
            (weights[i] == 0 || #[trigger] weight_sum(weights@, (i + 1) as nat) > u64::MAX),
    },
{
    let mut prefixes = Vec::new();
    let mut total = 0u64;
    while prefixes.len() < weights.len()
        invariant
            prefixes.len() <= weights.len(),
            total == weight_sum(weights@, prefixes.len() as nat),
            exact_prefixes(weights@, prefixes@),
        decreases weights.len() - prefixes.len(),
    {
        let i = prefixes.len();
        let weight = weights[i];
        assert(weight_sum(weights@, (i + 1) as nat) == total as int + weight as int);
        if weight == 0 { return None; }
        match total.checked_add(weight as u64) {
            None => return None,
            Some(next) => {
                let ghost previous = prefixes@;
                total = next;
                prefixes.push(next);
                assert(prefixes@.drop_last() =~= previous);
            }
        }
    }
    Some(prefixes)
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{batch_terms, first_above, weight_prefixes, whole_seconds};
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

    // verus-boundary 93a2bbaee47c0d9d5876ab797a8ea82350b9e5bf776650a1aef0369429e80045 Projects decoded waves into first_above, batch_terms, accumulate_weight and whole_seconds and indexes results by unique IDs.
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
        let mut prefixes = Vec::new();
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
                total_weight = super::accumulate_weight(total_weight, weight, setup)
                    .ok_or("batch weights overflow")?;
                ordered.push((batch.id, stage, last));
                prefixes.push(total_weight);
            }
        }
        let mut shares = whole_seconds(&prefixes, request.seconds).into_iter();
        for (id, stage, deferred) in ordered {
            let seconds = shares
                .next()
                .ok_or_else(|| format!("insufficient allowance for batch {id}"))?;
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
        }
        Ok(output)
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct WeightedSeconds {
        seconds: u32,
        weights: Vec<u32>,
    }

    // verus-boundary 5d493dd0e038c9fa46651b66a6dcb3e43747ae313108b05c0eeacdef15d7be6e Deserializes weights on stdin and serializes only a complete result from weight_prefixes and whole_seconds.
    pub(super) fn weighted_seconds() -> Result<String, String> {
        let request: WeightedSeconds =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let prefixes = weight_prefixes(&request.weights)
            .ok_or("weights must be positive and their sum must fit in u64")?;
        let shares = whole_seconds(&prefixes, request.seconds);
        if shares.len() != prefixes.len() {
            return Err(format!(
                "insufficient allowance for weight at index {}",
                shares.len()
            ));
        }
        serde_json::to_string(&shares).map_err(|e| e.to_string())
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct ScheduledBatch {
        id: String,
        phase: [u32; 2],
        inputs: Vec<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct DependencyRequest {
        selected: String,
        batches: Vec<ScheduledBatch>,
    }

    // verus-boundary 6187dab452e2032e544fa696484b5ac3d17e523d366aeee1ff7694fba57094e6 Indexes deserialized batch IDs and projects phase_order and dependency_flags into the selected batch JSON.
    pub(super) fn dependencies() -> Result<String, String> {
        let request: DependencyRequest =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let mut indexed = BTreeMap::new();
        for batch in &request.batches {
            if indexed.insert(&batch.id, batch).is_some() {
                return Err(format!("duplicate batch ID {}", batch.id));
            }
        }
        let selected = indexed
            .get(&request.selected)
            .ok_or("unknown selected batch")?;
        let mut prior = Vec::new();
        let mut has_later = false;
        let mut is_prerequisite = false;
        for batch in &request.batches {
            let order = super::phase_order(
                batch.phase[0],
                batch.phase[1],
                selected.phase[0],
                selected.phase[1],
            );
            if order < 0 {
                prior.push(&batch.id);
            }
            (has_later, is_prerequisite) = super::dependency_flags(
                has_later,
                is_prerequisite,
                order,
                super::names_batch(&batch.inputs, &request.selected),
            );
        }
        Ok(serde_json::json!({
            "inputs": selected.inputs,
            "prior": prior,
            "has_later": has_later,
            "is_prerequisite": is_prerequisite,
        })
        .to_string())
    }

    // verus-boundary 574b25a0431bf57542a3f6e9a64d5db33f554292bde72358cc15570ba5a65a39 Decodes the stdin JSON request and serializes the computed allocations.
    pub(super) fn run() -> Result<String, String> {
        let request =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        serde_json::to_string(&allocate(request)?).map_err(|e| e.to_string())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 95748864e15d5dea50336bb8d96be96d763de5464af83a4d2224e025a1c17d1e Maps allocation subcommand spellings and exact stdin-only arity to native readers.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    match args {
        [command] if command == "allocate-weighted-seconds" => native::weighted_seconds(),
        [command] if command == "allocate-batches" => native::run(),
        [command] if command == "batch-dependencies" => native::dependencies(),
        [command, ..] => Err(format!("{command} reads its request on stdin")),
        [] => Err("missing allocation command".into()),
    }
}
