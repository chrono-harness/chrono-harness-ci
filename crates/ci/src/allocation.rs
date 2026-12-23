//! Integer allowances and ordering for batches that share a compute budget.
use std::collections::BTreeSet;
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

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Batch {
    pub id: String,
    pub size: u32,
    pub load: u32,
    pub stage: u32,
    pub tail_weight: u64,
}

pub(crate) open spec fn weight(row: Batch, tail: bool) -> int {
    if tail { row.tail_weight as int } else { row.size as int }
}

pub(crate) open spec fn best(rows: Seq<Batch>, tail: bool, baseline: int, winner: Option<usize>) -> bool {
    match winner {
        None => forall|k: int| 0 <= k < rows.len() ==> weight(#[trigger] rows[k],tail) <= baseline,
        Some(i) => i < rows.len() && weight(rows[i as int],tail) > baseline
            && (forall|k: int| 0 <= k < i ==> weight(#[trigger] rows[k],tail) < weight(rows[i as int],tail))
            && (forall|k: int| 0 <= k < rows.len() ==> weight(#[trigger] rows[k],tail) <= weight(rows[i as int],tail)),
    }
}

/// Return the first maximum strictly above the incumbent, without allocating score arrays.
fn first_above(rows: &[Batch], tail: bool, baseline: u64) -> (winner: Option<usize>)
    ensures best(rows@,tail,baseline as int,winner),
{
    let mut winner: Option<usize> = None;
    let mut highest = baseline;
    let mut i = 0;
    while i < rows.len()
        invariant
            i <= rows.len(),
            forall|k: int| 0 <= k < i ==> weight(#[trigger] rows@[k],tail) <= highest,
            match winner {
                None => highest == baseline,
                Some(w) => w < i && highest == weight(rows@[w as int],tail) && highest > baseline
                    && (forall|k: int| 0 <= k < w ==> weight(#[trigger] rows@[k],tail) < highest),
            },
        decreases rows.len() - i,
    {
        let score = if tail { rows[i].tail_weight } else { rows[i].size as u64 };
        if score > highest {
            highest = score;
            winner = Some(i);
        }
        i += 1;
    }
    winner
}

pub(crate) open spec fn incumbent(rows: Seq<Batch>, connected: Option<usize>) -> int {
    match connected {
        Some(i) => rows[i as int].size as int + rows[i as int].load,
        None => 0,
    }
}

/// A tied tail keeps the connected batch. Singleton waves never start with an incumbent.
pub(crate) fn choose_tail(rows: &[Batch], threshold: u64)
    -> (out: (Option<usize>, Option<usize>))
    ensures
        if rows.len() > 1 { best(rows@,false,threshold as int,out.0) } else { out.0.is_none() },
        out.1 == out.0 && best(rows@,true,incumbent(rows@,out.0),None)
            || best(rows@,true,incumbent(rows@,out.0),out.1) && out.1.is_some(),
{
    let connected = if rows.len() > 1 { first_above(rows,false,threshold) } else { None };
    let floor = match connected {
        None => 0,
        Some(i) => rows[i].size as u64 + rows[i].load as u64,
    };
    let winner = first_above(rows,true,floor);
    let deferred = match winner { Some(_) => winner, None => connected };
    (connected,deferred)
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

/// Derive both flags from the same wave positions that choose_tail returned.
pub(crate) fn append_weight(row: &Batch, position: usize, chosen: (Option<usize>,Option<usize>),
    displaced: u32, total: u64, setup: u64) -> (out: Option<(u64,u32,bool)>)
    ensures ({
        let connected = chosen.0 == Some(position);
        let deferred = chosen.1 == Some(position);
        let amount = total as int + setup + row.size
            + if connected && deferred { 0int } else { row.load as int };
        let stage = if deferred { 0int } else if connected && row.stage < displaced {
            displaced as int
        } else { row.stage as int };
        match out {
            None => amount > u64::MAX,
            Some((next,s,d)) => next == amount && s == stage && d == deferred,
        }
    }),
{
    let last = chosen.1 == Some(position);
    let (weight, stage) = batch_terms(row.size, row.load, row.stage, displaced,
        chosen.0 == Some(position), last);
    match accumulate_weight(total, weight, setup) {
        None => None,
        Some(next) => Some((next,stage,last)),
    }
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

pub(crate) open spec fn paid_at(prefixes: Seq<u64>, count: int, seconds: u32) -> int
    recommends 0 <= count <= prefixes.len(), prefixes.len() > 0, prefixes.last() > 0,
{
    if count == 0 { 0 } else { (prefixes[count - 1] as int * seconds as int) / prefixes.last() as int }
}

pub(crate) open spec fn sum_shares(shares: Seq<u32>) -> int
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

pub(crate) open spec fn weight_sum(weights: Seq<u32>, count: nat) -> int
    recommends count <= weights.len(),
    decreases count,
{
    if count == 0 { 0 } else { weight_sum(weights, (count - 1) as nat) + weights[count - 1] as int }
}

pub(crate) open spec fn exact_prefixes(weights: Seq<u32>, prefixes: Seq<u64>) -> bool
    recommends prefixes.len() <= weights.len(),
    decreases prefixes.len(),
{
    if prefixes.len() == 0 { true } else {
        exact_prefixes(weights, prefixes.drop_last()) &&
            weights[prefixes.len() - 1] > 0 &&
            prefixes.last() as int == weight_sum(weights, prefixes.len())
    }
}

pub(crate) open spec fn invalid_weights(weights: Seq<u32>) -> bool {
    exists|i: int| 0 <= i < weights.len() &&
        (weights[i] == 0 || #[trigger] weight_sum(weights, (i + 1) as nat) > u64::MAX)
}

/// Preserve the caller's order and record each exact prefix used by whole_seconds.
fn weight_prefixes(weights: &[u32]) -> (result: Option<Vec<u64>>)
    ensures match result {
        Some(prefixes) => prefixes.len() == weights.len() && exact_prefixes(weights@, prefixes@),
        None => invalid_weights(weights@),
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

pub enum ShareError { Invalid, Unfunded(usize) }

/// A partial prefix is useful for the per-batch first error, never as a weight allocation.
pub(crate) fn distribute(weights: &[u32], seconds: u32) -> (result: Result<Vec<u32>, ShareError>)
    ensures match result {
        Err(ShareError::Invalid) => invalid_weights(weights@),
        Err(ShareError::Unfunded(i)) => i < weights.len() &&
            exists|p: Seq<u64>| p.len() == weights.len() && #[trigger] exact_prefixes(weights@, p)
                && (p.last() == 0 || p[i as int] > p.last()
                    || paid_at(p, i + 1, seconds) <= paid_at(p, i as int, seconds))
                && forall|j:int| 0 <= j < i ==> #[trigger] paid_at(p,j+1,seconds) > paid_at(p,j,seconds),
        Ok(shares) => shares.len() == weights.len() &&
            exists|p: Seq<u64>| p.len() == weights.len() && #[trigger] exact_prefixes(weights@, p)
                && (p.len() > 0 ==> sum_shares(shares@) == seconds)
                && forall|i:int| 0 <= i < shares.len() ==> #[trigger] shares[i] > 0 &&
                    shares[i] as int == paid_at(p, i + 1, seconds) - paid_at(p, i, seconds),
    },
{
    let Some(prefixes) = weight_prefixes(weights) else { return Err(ShareError::Invalid); };
    let shares = whole_seconds(&prefixes, seconds);
    assert(exact_prefixes(weights@, prefixes@));
    if shares.len() != prefixes.len() {
        assert forall|j:int| 0 <= j < shares.len() implies
            #[trigger] paid_at(prefixes@,j+1,seconds) > paid_at(prefixes@,j,seconds) by {
                assert(shares[j] > 0);
        }
        return Err(ShareError::Unfunded(shares.len()));
    }
    Ok(shares)
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize), serde(deny_unknown_fields))]
pub(crate) struct ScheduledBatch {
    pub id: String,
    pub phase: [u32; 2],
    pub inputs: Vec<String>,
}

pub enum Selection { Found(usize), Duplicate(usize), Missing }

pub(crate) open spec fn before(batches: Seq<ScheduledBatch>, n: int) -> Set<Seq<char>> {
    batches.take(n).map(|_, r: ScheduledBatch| r.id@).to_set()
}

pub(crate) open spec fn repeated(batches: Seq<ScheduledBatch>, i: int) -> bool {
    before(batches,i).contains(batches[i].id@)
}

/// Check every ID before returning even when the selected row appears early.
pub(crate) fn selected(batches: &[ScheduledBatch], wanted: &str) -> (selection: Selection)
    requires vstd::laws_cmp::obeys_cmp::<&String>(),
    ensures
        !(selection is Duplicate) ==> forall|i:int| 0 <= i < batches.len() ==>
            !#[trigger] repeated(batches@,i),
        match selection {
            Selection::Found(i) => i < batches.len() && batches[i as int].id@ == wanted@,
            Selection::Missing => forall|i:int| 0 <= i < batches.len() ==>
                (#[trigger] batches@[i]).id@ != wanted@,
            Selection::Duplicate(i) => i < batches.len() && repeated(batches@, i as int)
                && forall|j:int| 0 <= j < i ==> !#[trigger] repeated(batches@, j),
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    let mut seen: BTreeSet<&String> = BTreeSet::new();
    let mut hit: Option<usize> = None;
    let mut i = 0;
    while i < batches.len()
        invariant
            i <= batches.len(),
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            vstd::std_specs::btree::btree_set_inv(&seen),
            seen.deep_view() == before(batches@, i as int),
            forall|j:int| 0 <= j < i ==> !#[trigger] repeated(batches@,j),
            match hit {
                Some(k) => k < i && batches[k as int].id@ == wanted@,
                None => forall|j:int| 0 <= j < i ==> (#[trigger] batches@[j]).id@ != wanted@,
            },
        decreases batches.len() - i,
    {
        let id = &batches[i].id;
        let duplicate = seen.contains(&id);
        assert(duplicate == seen.deep_view().contains(id@));
        if duplicate { return Selection::Duplicate(i); }
        assert(!repeated(batches@,i as int));
        seen.insert(id);
        proof {
            let a = batches@.take(i as int).map(|_, r: ScheduledBatch| r.id@);
            let b = batches@.take(i + 1).map(|_, r: ScheduledBatch| r.id@);
            assert(b =~= a.push(id@));
            a.lemma_push_to_set_commute(id@);
        }
        if id.as_str() == wanted { hit = Some(i); }
        i += 1;
    }
    match hit { None => Selection::Missing, Some(k) => Selection::Found(k) }
}

pub(crate) open spec fn earlier(a: ScheduledBatch, b: ScheduledBatch) -> bool {
    a.phase[0] < b.phase[0] || (a.phase[0] == b.phase[0] && a.phase[1] < b.phase[1])
}

pub(crate) open spec fn prior_ids<'a>(rows: &'a [ScheduledBatch], at: int, n: int)
    -> Seq<&'a String>
    recommends 0 <= at < rows.len(), 0 <= n <= rows.len(),
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prefix = prior_ids(rows, at, n - 1);
        if earlier(rows@[n-1],rows@[at]) { prefix.push(&rows@[n-1].id) } else { prefix }
    }
}

pub(crate) open spec fn uses(row: ScheduledBatch, name: Seq<char>) -> bool {
    exists|i:int| 0 <= i < row.inputs.len() && #[trigger] row.inputs@[i]@ == name
}

pub(crate) fn dependencies(rows: &[ScheduledBatch], at: usize)
    -> (out: (Vec<&String>,bool,bool))
    requires at < rows.len(),
    ensures
        out.0@ == prior_ids(rows, at as int, rows.len() as int),
        out.1 == exists|j:int| 0 <= j < rows.len() && #[trigger] earlier(rows@[at as int], rows@[j]),
        out.2 == exists|j:int| 0 <= j < rows.len() && #[trigger] uses(rows@[j],rows@[at as int].id@),
{
    let selected = &rows[at];
    let mut prior = Vec::new();
    let mut later = false;
    let mut needed = false;
    let mut i = 0;
    while i < rows.len()
        invariant
            at < rows.len(), i <= rows.len(), *selected == rows@[at as int],
            prior@ == prior_ids(rows, at as int, i as int),
            later == exists|j:int| 0 <= j < i && #[trigger] earlier(*selected, rows@[j]),
            needed == exists|j:int| 0 <= j < i && #[trigger] uses(rows@[j], selected.id@),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        let order = phase_order(row.phase[0],row.phase[1],selected.phase[0],selected.phase[1]);
        if order < 0 { prior.push(&row.id); }
        let names = names_batch(row.inputs.as_slice(), selected.id.as_str());
        assert(names == uses(*row, selected.id@));
        assert((order > 0) == earlier(*selected, *row));
        assert(prior@ == prior_ids(rows, at as int, i + 1));
        let flags = dependency_flags(later,needed,order,names);
        later = flags.0;
        needed = flags.1;
        i += 1;
    }
    (prior,later,needed)
}

pub enum AllocationCommand { Weighted, Batches, Dependencies, Invalid }

pub fn command(args: &[String]) -> (route: AllocationCommand)
    ensures
        (route is Weighted) == (args.len() == 1 && args[0]@ == "allocate-weighted-seconds"@),
        (route is Batches) == (args.len() == 1 && args[0]@ == "allocate-batches"@),
        (route is Dependencies) == (args.len() == 1 && args[0]@ == "batch-dependencies"@),
{
    if args.len() != 1 { return AllocationCommand::Invalid; }
    let name = args[0].as_str();
    if name == "allocate-weighted-seconds" { AllocationCommand::Weighted }
    else if name == "allocate-batches" { AllocationCommand::Batches }
    else if name == "batch-dependencies" { AllocationCommand::Dependencies }
    else { AllocationCommand::Invalid }
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        Batch, ScheduledBatch, Selection, ShareError, append_weight, choose_tail, distribute,
        whole_seconds,
    };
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

    #[derive(Serialize)]
    struct Allocation {
        seconds: u32,
        stage: u32,
        deferred: bool,
    }

    // verus-boundary 632f9751f2a3038b8d92e29060918f53b7028d4f69ace788ff71af09efcf8f1c Compute cross-wave totals and feed choose_tail, append_weight and whole_seconds, then check unique IDs in funding order.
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
            let chosen = choose_tail(&wave, threshold);
            for (i, batch) in wave.into_iter().enumerate() {
                let (next, stage, last) = append_weight(
                    &batch,
                    i,
                    chosen,
                    request.displaced_stage,
                    total_weight,
                    setup,
                )
                .ok_or("batch weights overflow")?;
                total_weight = next;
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

    // verus-boundary 927b296166e0be5514f68f0686f690d68f1e38a94d221a9e6919bb1214b021ae Decode stdin, format distribute errors and serialize the complete shares.
    pub(super) fn weighted_seconds() -> Result<String, String> {
        let request: WeightedSeconds =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let shares =
            distribute(&request.weights, request.seconds).map_err(|error| match error {
                ShareError::Invalid => {
                    "weights must be positive and their sum must fit in u64".to_string()
                }
                ShareError::Unfunded(index) => {
                    format!("insufficient allowance for weight at index {index}")
                }
            })?;
        serde_json::to_string(&shares).map_err(|e| e.to_string())
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct DependencyRequest {
        selected: String,
        batches: Vec<ScheduledBatch>,
    }

    // verus-boundary 05b2b9c13ba1c2505b8b5343495c98b49be9645a05a85ab0ee34ac43b2823880 Decode the schedule and serialize the selected row, prior IDs and both dependency flags from selected and dependencies.
    pub(super) fn dependencies() -> Result<String, String> {
        let request: DependencyRequest =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let at = match super::selected(&request.batches, request.selected.as_str()) {
            Selection::Duplicate(i) => {
                return Err(format!("duplicate batch ID {}", request.batches[i].id));
            }
            Selection::Missing => return Err("unknown selected batch".into()),
            Selection::Found(at) => at,
        };
        let selected = &request.batches[at];
        let (prior, has_later, is_prerequisite) = super::dependencies(&request.batches, at);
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
// verus-boundary 3a427a664324ed47b9a0935afca56da360bf0cf4e14a843b850c09041f378244 Call the stdin handler for the verified command or format its arity error.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    match command(args) {
        AllocationCommand::Weighted => native::weighted_seconds(),
        AllocationCommand::Batches => native::run(),
        AllocationCommand::Dependencies => native::dependencies(),
        AllocationCommand::Invalid => match args.first() {
            Some(name) => Err(format!("{name} reads its request on stdin")),
            None => Err("missing allocation command".into()),
        },
    }
}
