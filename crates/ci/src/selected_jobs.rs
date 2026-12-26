//! Verify a host's selected jobs and their declared prerequisite outputs.
#[cfg(verus_keep_ghost)]
use super::text_is;
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::text_is;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv, increasing_seq};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {
/// Check the command line before reading the environment. Only the evaluator
/// knows whether detection succeeded and selection is therefore mandatory.
pub fn check_inputs<R,E>(args: &[String], read: R, evaluate: E) -> (out: Result<(u8,String),String>)
    where R: Fn(&'static str) -> Option<String>,
        E: FnOnce(String, String, Option<String>) -> Result<(u8, String), String>,
    requires
        args.len() == 0 ==> read.requires(("CHRONO_JOB_POLICY",)),
        forall|p:String| args.len() == 0 && #[trigger] read.ensures(("CHRONO_JOB_POLICY",),Some(p))
            ==> read.requires(("CHRONO_CI_NEEDS",)),
        forall|p:String,n:String| args.len() == 0
            && #[trigger] read.ensures(("CHRONO_JOB_POLICY",),Some(p))
            && #[trigger] read.ensures(("CHRONO_CI_NEEDS",),Some(n))
            ==> read.requires(("CHRONO_UNIT_SELECTION",)),
        forall|p:String,n:String,s:Option<String>| args.len() == 0
            && read.ensures(("CHRONO_JOB_POLICY",),Some(p))
            && read.ensures(("CHRONO_CI_NEEDS",),Some(n))
            && read.ensures(("CHRONO_UNIT_SELECTION",),s)
            ==> #[trigger] evaluate.requires((p,n,s)),
    ensures if args.len() != 0 {
        out matches Err(e) && e@ == "check-selected-jobs reads its policy, needs and selection from the environment"@
    } else {
        ||| read.ensures(("CHRONO_JOB_POLICY",),None)
            && (out matches Err(e) && e@ == "CHRONO_JOB_POLICY must be set to JSON"@)
        ||| exists|p:String| #[trigger] read.ensures(("CHRONO_JOB_POLICY",),Some(p)) && (
            (read.ensures(("CHRONO_CI_NEEDS",),None)
                && (out matches Err(e) && e@ == "CHRONO_CI_NEEDS must be set to JSON"@))
            || exists|n:String,s:Option<String>| read.ensures(("CHRONO_CI_NEEDS",),Some(n))
                && read.ensures(("CHRONO_UNIT_SELECTION",),s)
                && #[trigger] evaluate.ensures((p,n,s),out))
    },
{
    if !args.is_empty() {
        return Err("check-selected-jobs reads its policy, needs and selection from the environment".to_string());
    }
    let policy = match read("CHRONO_JOB_POLICY") {
        Some(value) => value,
        None => return Err("CHRONO_JOB_POLICY must be set to JSON".to_string()),
    };
    let needs = match read("CHRONO_CI_NEEDS") {
        Some(value) => value,
        None => return Err("CHRONO_CI_NEEDS must be set to JSON".to_string()),
    };
    let selection = read("CHRONO_UNIT_SELECTION");
    evaluate(policy, needs, selection)
}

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

/// Only the observation of a named JSON field is supplied by the caller.
#[verifier::prophetic]
pub open spec fn field_result<'a,F: Fn(&'a String) -> Option<&'a str>>(
    read: F, row: (&'a String, &'a String), matched: bool,
) -> bool {
    exists|value: Option<&'a str>| #[trigger] read.ensures((row.0,), value)
        && matched == match value { Some(s) => s@ == row.1@, None => false }
}

pub open spec fn declared_outputs(
    declared: Map<String, String>, rows: Seq<(&String, &String)>,
) -> bool {
    &&& rows.len() == declared.dom().len()
    &&& rows.no_duplicates()
    &&& rows.unref().to_set() == declared.kv_pairs()
    &&& forall|k:String| #[trigger] declared.contains_key(k) ==> rows.contains((&k, &declared[k]))
    &&& increasing_seq(rows.map_values(|kv: (&String, &String)| *kv.0))
}

/// The successful prefix covers the declaration, or ends just before the first bad field.
#[verifier::prophetic]
pub open spec fn output_scan<'a,F: Fn(&'a String) -> Option<&'a str>>(
    declared: Map<String, String>, read: F, rows: Seq<(&'a String, &'a String)>, end: int, ok: bool,
) -> bool {
    &&& declared_outputs(declared, rows)
    &&& 0 <= end <= rows.len()
    &&& forall|i:int| 0 <= i < end ==> #[trigger] field_result(read, rows[i], true)
    &&& if ok { end == rows.len() } else { end < rows.len() && field_result(read, rows[end], false) }
}

/// A missing job fails even with no declarations. The map supplies both keys and expectations.
pub fn prerequisite_matches<'a,F: Fn(&'a String) -> Option<&'a str>>(
    present: bool, declared: &'a BTreeMap<String, String>, read: F,
) -> (ok: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(declared),
        forall|k: &'a String| read.requires((k,)),
    ensures if !present { !ok } else {
        exists|rows: Seq<(&'a String, &'a String)>, end: int|
            #[trigger] output_scan(declared@, read, rows, end, ok)
    },
{
    if !present { return false; }
    let mut fields = declared.iter();
    let ghost rows = fields.remaining();
    let ghost mut end: int = 0;
    loop
        invariant present,
            forall|k: &'a String| read.requires((k,)),
            declared_outputs(declared@, rows),
            0 <= end <= rows.len(),
            forall|i:int| 0 <= i < end ==> #[trigger] field_result(read, rows[i], true),
            fields.remaining() == rows.skip(end),
        decreases fields.remaining().len(),
    {
        let (key, expected) = match fields.next() {
            None => {
                assert(output_scan(declared@, read, rows, end, true));
                return true;
            },
            Some(row) => row,
        };
        assert((key, expected) == rows[end]);
        let actual = read(key);
        assert(read.ensures((key,), actual));
        if !text_is(actual, expected.as_str()) {
            assert(field_result(read, rows[end], false));
            assert(output_scan(declared@, read, rows, end, false));
            return false;
        }
        proof {
            assert(field_result(read, rows[end], true));
            end = end + 1;
            assert(fields.remaining() =~= rows.skip(end));
        }
    }
}

type Row = (Option<bool>, u8, bool);

pub(crate) struct Job<T> {
    pub(crate) result: u8,
    pub(crate) outputs: T,
}

pub(crate) open spec fn key_texts<V>(map: Map<String,V>) -> Set<Seq<char>> {
    map.dom().map(|key: String| key@)
}

/// Insert by text. Equal names from the two sources need exactly one result.
fn add_names<'a,V>(names: &mut BTreeSet<&'a String>, map: &'a BTreeMap<String,V>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        btree_map_inv(map), btree_set_inv(old(names)),
    ensures btree_set_inv(final(names)),
        final(names).deep_view() == old(names).deep_view().union(key_texts(map@)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    let ghost initial = names.deep_view();
    let mut keys = map.keys();
    let ghost all = keys.remaining();
    let ghost entries = all.unref();
    let ghost mut end = 0int;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            initial == old(names).deep_view(), btree_set_inv(names),
            entries == all.unref(), entries.len() == all.len(), entries.to_set() == map@.dom(),
            0 <= end <= all.len(), keys.remaining() == all.skip(end),
            names.deep_view() == initial.union(entries.take(end).to_set().map(|k: String| k@)),
        decreases keys.remaining().len(),
    {
        let key = match keys.next() {
            Some(key) => key,
            None => {
                assert(entries.take(end) =~= entries);
                return;
            },
        };
        names.insert(key);
        proof {
            assert(entries[end] == *key);
            entries.lemma_take_succ_push(end);
            entries.take(end).lemma_push_to_set_commute(*key);
            entries.take(end).to_set().lemma_set_map_insert_commute(*key, |k: String| k@);
            end = end + 1;
            assert(names.deep_view() =~= initial.union(entries.take(end).to_set().map(|k: String| k@)));
            assert(keys.remaining() =~= all.skip(end));
        }
    }
}

/// The only value observed outside the proof is the configured identity field.
#[verifier::prophetic]
pub(crate) open spec fn row_for<'a,T: 'a,Read: Fn(&'a T) -> Option<&'a str>>(
    jobs: Map<String,Job<T>>, hits: Map<String,bool>, read: Read, name: &String, row: Row,
) -> bool {
    &&& match row.0 {
        Some(hit) => exists|k:String| #[trigger] hits.contains_key(k) && k@ == name@ && hits[k] == hit,
        None => !key_texts(hits).contains(name@),
    }
    &&& if key_texts(jobs).contains(name@) {
        exists|k:String, identity:Option<&'a str>| #[trigger] jobs.contains_key(k) && k@ == name@
            && row.1 == jobs[k].result && #[trigger] read.ensures((&jobs[k].outputs,), identity)
            && row.2 == match identity { Some(id) => id@ == name@, None => false }
    } else { row.1 == 0 && !row.2 }
}

fn selected_row<'a,T: 'a,Read: Fn(&'a T) -> Option<&'a str>>(
    jobs: &'a BTreeMap<String,Job<T>>, hits: &BTreeMap<String,bool>, read: &Read, name: &String,
) -> (row: Row)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs), btree_map_inv(hits),
        forall|value: &'a T| read.requires((value,)),
    ensures row_for(jobs@, hits@, *read, name, row),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let hit = match hits.get(name) {
        Some(value) => Some(*value),
        None => None,
    };
    match jobs.get(name) {
        None => (hit, 0, false),
        Some(job) => {
            let identity = read(&job.outputs);
            let matched = text_is(identity, name.as_str());
            assert(read.ensures((&job.outputs,),identity));
            (hit, job.result, matched)
        },
    }
}

pub(crate) open spec fn union_order<T>(
    jobs: Map<String, Job<T>>, hits: Map<String, bool>, keys: Seq<&String>,
) -> bool {
    &&& keys.to_set().map(|k: &String| k.deep_view()) == key_texts(jobs).union(key_texts(hits))
    &&& increasing_seq(keys)
    &&& forall|i:int,j:int| 0 <= i < j < keys.len() ==> (#[trigger] keys[i])@ != (#[trigger] keys[j])@
}

#[verifier::prophetic]
pub(crate) open spec fn reported<'a,Format: Fn(&'a String, Row) -> String>(
    format: Format, name: &'a String, row: Row, before: Seq<char>, after: Seq<char>,
) -> bool {
    exists|line:String| #[trigger] format.ensures((name,row),line) && after == before + line@
}

#[verifier::prophetic]
pub(crate) open spec fn report_prefix<'a,T: 'a,Read,Format>(
    jobs: Map<String,Job<T>>, hits: Map<String,bool>, keys: Seq<&'a String>, end: int,
    read: Read, format: Format, initial: Seq<Row>, rows: Seq<Row>,
    before: Seq<char>, after: Seq<char>, history: Seq<Seq<char>>,
) -> bool
    where Read: Fn(&'a T) -> Option<&'a str>, Format: Fn(&'a String, Row) -> String,
{
    &&& union_order(jobs,hits,keys)
    &&& 0 <= end <= keys.len()
    &&& history.len() == end + 1 && history[0] == before && history[end] == after
    &&& rows.len() == initial.len() + end && rows.take(initial.len() as int) == initial
    &&& forall|i:int| 0 <= i < end ==> {
        let row = rows[initial.len() + i];
        &&& row_for(jobs,hits,read,#[trigger] keys[i],row)
        &&& reported(format,keys[i],row,history[i],history[i+1])
    }
}

/// Preserve the earlier rows and append precisely the sorted union. Diagnostics
/// and the final decision consume the same rows, even after the first failure.
pub(crate) fn finish_jobs<'a,T: 'a,Read,Format>(
    jobs: &'a BTreeMap<String, Job<T>>, hits: &'a BTreeMap<String,bool>,
    rows: &mut Vec<Row>, output: String, read: Read, format: Format,
) -> (out: (u8,String))
    where Read: Fn(&'a T) -> Option<&'a str>, Format: Fn(&'a String, Row) -> String,
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        btree_map_inv(jobs), btree_map_inv(hits),
        forall|value: &'a T| read.requires((value,)),
        forall|k: &'a String, r:Row| format.requires((k,r)),
    ensures
        out.0 == if all_jobs_pass(final(rows)@) { 0u8 } else { 1u8 },
        final(rows)@.take(old(rows)@.len() as int) == old(rows)@,
        exists|keys:Seq<&'a String>, history:Seq<Seq<char>>|
            #[trigger] union_order(jobs@, hits@, keys) && #[trigger] history[0] == output@
                && report_prefix(jobs@, hits@, keys, keys.len() as int, read, format,
                old(rows)@, final(rows)@, output@, out.1@, history),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    let mut names = BTreeSet::new();
    assert(names.deep_view() =~= Set::<Seq<char>>::empty());
    add_names(&mut names, jobs);
    assert(names.deep_view() =~= key_texts(jobs@));
    add_names(&mut names, hits);
    assert(names.deep_view() == key_texts(jobs@).union(key_texts(hits@)));
    let mut iter = names.iter();
    let ghost all = iter.remaining();
    let ghost keys = all.unref();
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
        assert(keys.to_set() == names@);
        assert(keys.to_set().map(|k: &String| k.deep_view()) =~= key_texts(jobs@).union(key_texts(hits@)));
        assert forall|i:int,j:int| 0 <= i < j < keys.len()
            implies (#[trigger] keys[i])@ != (#[trigger] keys[j])@ by {
            assert(*all[i] == keys[i] && *all[j] == keys[j]);
            assert(names@.contains(keys[i]) && names@.contains(keys[j]));
        }
        assert(increasing_seq(all));
        assert(vstd::laws_cmp::obeys_cmp::<&&String>());
        assert forall|i:int,j:int| 0 <= i < j < keys.len() implies
            #[trigger] <&String as OrdSpec>::cmp_spec(&keys[i],&keys[j]) is Less by {
            assert(<&&String as OrdSpec>::cmp_spec(&all[i],&all[j]) is Less);
            assert(<&String as OrdSpec>::cmp_spec(&keys[i],&keys[j]) is Less);
        }
        assert(increasing_seq(keys));
        assert(union_order(jobs@,hits@,keys));
    }
    let ghost start = rows@.len();
    let ghost mut history = seq![output@];
    let ghost mut end = 0int;
    assert(rows@.take(start as int) =~= old(rows)@);
    let mut text = output;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs), btree_map_inv(hits),
            forall|value: &'a T| read.requires((value,)),
            forall|k: &'a String, r:Row| format.requires((k,r)),
            keys == all.unref(), keys.len() == all.len(), iter.remaining() == all.skip(end),
            start == old(rows)@.len(),
            report_prefix(jobs@, hits@, keys, end, read, format, old(rows)@, rows@, output@, text@, history),
        decreases iter.remaining().len(),
    {
        let name = match iter.next() {
            Some(key) => *key,
            None => {
                assert(end == keys.len());
                assert(report_prefix(jobs@, hits@, keys, keys.len() as int, read, format,
                    old(rows)@, rows@, output@, text@, history));
                return (selected_jobs_exit(rows.as_slice()), text);
            },
        };
        assert(name == keys[end]);
        let row = selected_row(jobs, hits, &read, name);
        let line = format(name, row);
        text.push_str(line.as_str());
        rows.push(row);
        proof {
            assert(format.ensures((name,row),line));
            assert(reported(format,name,row,history[end],text@));
            assert(rows@.take(start as int) =~= old(rows)@);
            history = history.push(text@);
            end = end + 1;
            assert(iter.remaining() =~= all.skip(end));
        }
    }
}

pub open spec fn all_jobs_pass(rows: Seq<Row>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> match (#[trigger] rows[i]).0 {
        None => rows[i].1 == 0,
        Some(false) => rows[i].1 == 2,
        Some(true) => rows[i].1 == 1 && rows[i].2,
    }
}

/// All rows, including earlier mandatory jobs, contribute to the result.
pub fn selected_jobs_pass(rows: &[(Option<bool>, u8, bool)]) -> (ok: bool)
    ensures ok == all_jobs_pass(rows@),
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
    ensures code == if all_jobs_pass(rows@) { 0u8 } else { 1u8 },
{
    if selected_jobs_pass(rows) { 0 } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::{check, evaluate};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        Job, Row, admitted_dependency, admitted_job, after_detection, finish_jobs, job_label,
        observed_result, prerequisite_matches, selected_job_passes,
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

    // verus-boundary 710cc3c3233d61a3a6a4bfa0f4938b63cf14960f0d05ed4e1d53c1fd8d298197 Extract the provider result for observed_result and retain the original outputs.
    fn observe(name: &str, job: &Value, required: bool) -> Result<Job<Value>, String> {
        let result = observed_result(job["result"].as_str(), required)
            .ok_or_else(|| format!("NEEDS job {name} has no valid result"))?;
        Ok(Job {
            result,
            outputs: job["outputs"].clone(),
        })
    }

    // verus-boundary 46b3052af0e6956ac1644e8cfda1c5669252bba2278e1162a1807f12697d0431 Supply Unicode environment observations and pass the selected strings to the JSON evaluator.
    pub fn check(args: &[String]) -> Result<(u8, String), String> {
        super::check_inputs(
            args,
            |name| std::env::var(name).ok(),
            |policy, needs, selection| evaluate(&policy, &needs, selection.as_deref()),
        )
    }

    // verus-boundary 13257387dd899f97aab7cbe34e67f5886fe4a0ce37b2f2a56e3c92b04e66697b Decode policy and NEEDS, prepare mandatory jobs and prerequisites, supply JSON fields and format diagnostics for the verified union.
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
                let render = |name: &String, (hit, result, outputs_match): Row| {
                    let accepted = selected_job_passes(hit, result, outputs_match);
                    let (label, selection) = job_label(accepted, hit);
                    let status = needs
                        .get(name)
                        .and_then(|value| value["result"].as_str())
                        .unwrap_or("missing");
                    format!(
                        "{label} unit={name} hit={selection} result={status} outputs_match={outputs_match}\n"
                    )
                };
                let mut record = |name: &String,
                                  hit: Option<bool>,
                                  job: Option<&Job<Value>>,
                                  outputs_match: bool| {
                    let row = (hit, job.map_or(0, |job| job.result), outputs_match);
                    output.push_str(&render(name, row));
                    rows.push(row);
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
                        let matched =
                            prerequisite_matches(job.is_some(), &prerequisite.outputs, |key| {
                                job.as_ref()?.outputs.get(key).and_then(Value::as_str)
                            });
                        record(
                            name,
                            hits.get(&prerequisite.unit).copied(),
                            job.as_ref(),
                            matched,
                        );
                        Ok::<_, String>((jobs, record))
                    },
                )?;
                Ok(finish_jobs(
                    &jobs,
                    &hits,
                    &mut rows,
                    output,
                    |outputs| outputs.get(&policy.identity_output).and_then(Value::as_str),
                    render,
                ))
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
