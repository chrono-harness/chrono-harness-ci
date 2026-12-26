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

pub open spec fn declared_entries<V>(
    declared: Map<String, V>, rows: Seq<(&String, &V)>,
) -> bool {
    &&& rows.len() == declared.dom().len()
    &&& rows.no_duplicates()
    &&& rows.unref().to_set() == declared.kv_pairs()
    &&& forall|k:String| #[trigger] declared.contains_key(k) ==> rows.contains((&k, &declared[k]))
    &&& increasing_seq(rows.map_values(|kv: (&String, &V)| *kv.0))
}

/// The successful prefix covers the declaration, or ends just before the first bad field.
#[verifier::prophetic]
pub open spec fn output_scan<'a,F: Fn(&'a String) -> Option<&'a str>>(
    declared: Map<String, String>, read: F, rows: Seq<(&'a String, &'a String)>, end: int, ok: bool,
) -> bool {
    &&& declared_entries(declared, rows)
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
            declared_entries(declared@, rows),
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

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Prerequisite {
    pub(crate) unit: String,
    pub(crate) outputs: BTreeMap<String,String>,
}

pub(crate) open spec fn required_entries(required: Set<String>, keys: Seq<&String>) -> bool {
    &&& keys.unref().to_set() == required
    &&& keys.len() == required.len() && keys.no_duplicates()
    &&& increasing_seq(keys)
}

pub(crate) open spec fn allowed_required(
    name: &String, detector: &str, excluded: Set<Seq<char>>, dependencies: Set<Seq<char>>,
) -> bool {
    name@ != ""@ && name@ != detector@ && !excluded.contains(name@) && !dependencies.contains(name@)
}

/// Reject the first invalid mandatory name before interpreting the provider's jobs.
pub(crate) fn invalid_required<'a>(
    required: &'a BTreeSet<String>, detector: &str, excluded: &BTreeSet<String>,
    dependencies: &BTreeMap<String,Prerequisite>,
) -> (bad: Option<&'a String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(required), btree_set_inv(excluded),
        btree_map_inv(dependencies),
    ensures exists|keys:Seq<&'a String>,end:int|
        #[trigger] required_validation(required@,keys,end,detector,excluded.deep_view(),key_texts(dependencies@),bad),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut iter = required.iter();
    let ghost keys = iter.remaining();
    let ghost mut end = 0int;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_set_inv(excluded), btree_map_inv(dependencies), required_entries(required@,keys),
            0 <= end <= keys.len(), iter.remaining() == keys.skip(end),
            forall|i:int| 0 <= i < end ==>
                #[trigger] allowed_required(keys[i],detector,excluded.deep_view(),key_texts(dependencies@)),
        decreases iter.remaining().len(),
    {
        let name = match iter.next() {
            Some(name) => name,
            None => {
                assert(required_validation(required@,keys,end,detector,excluded.deep_view(),key_texts(dependencies@),None));
                return None;
            },
        };
        assert(keys[end] == name);
        let nested = dependencies.contains_key(name);
        assert(nested == key_texts(dependencies@).contains(name@));
        if !admitted_job(name.as_str(),detector,excluded.contains(name),nested) {
            assert(required_validation(required@,keys,end,detector,excluded.deep_view(),key_texts(dependencies@),Some(name)));
            return Some(name);
        }
        proof {
            assert(allowed_required(name,detector,excluded.deep_view(),key_texts(dependencies@)));
            end = end + 1;
            assert(iter.remaining() =~= keys.skip(end));
        }
    }
}

pub(crate) open spec fn required_validation(
    required: Set<String>, keys: Seq<&String>, end: int, detector: &str, excluded: Set<Seq<char>>,
    dependencies: Set<Seq<char>>, bad: Option<&String>,
) -> bool {
    &&& required_entries(required,keys)
    &&& 0 <= end <= keys.len()
    &&& forall|i:int| 0 <= i < end ==> #[trigger] allowed_required(keys[i],detector,excluded,dependencies)
    &&& match bad {
        Some(name) => end < keys.len() && name == keys[end] && !allowed_required(name,detector,excluded,dependencies),
        None => end == keys.len(),
    }
}

pub(crate) open spec fn mandatory_result<T>(
    name: &String, before: Map<String,Job<T>>, after: Map<String,Job<T>>, row: Row,
) -> bool {
    &&& row.0 == Some(true) && row.2
    &&& if key_texts(before).contains(name@) {
        exists|k:String| #[trigger] before.contains_key(k) && k@ == name@
            && after == before.remove(k) && row.1 == before[k].result
    } else {
        after == before && row.1 == 0
    }
}

fn take_required<T>(name: &String, jobs: &mut BTreeMap<String,Job<T>>) -> (row: Row)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(jobs)),
    ensures btree_map_inv(final(jobs)), mandatory_result(name,old(jobs)@,final(jobs)@,row),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let result = match jobs.remove(name) {
        None => 0,
        Some(job) => job.result,
    };
    (Some(true), result, true)
}

#[verifier::prophetic]
pub(crate) open spec fn required_prefix<'a,T,Format: Fn(&'a String,Row) -> String>(
    required: Set<String>, keys: Seq<&'a String>, end: int, hits: Map<String,bool>, format: Format,
    initial: Map<String,Job<T>>, current: Map<String,Job<T>>, rows: Seq<Row>, output: Seq<char>,
    trace: Seq<(Map<String,Job<T>>,Seq<char>)>,
) -> bool {
    &&& required_entries(required,keys)
    &&& 0 <= end <= keys.len() && rows.len() == end
    &&& trace.len() == end + 1 && trace[0] == (initial,Seq::empty()) && trace[end] == (current,output)
    &&& forall|i:int| 0 <= i < end ==> {
        let name = #[trigger] keys[i];
        &&& !key_texts(hits).contains(name@)
        &&& mandatory_result(name,trace[i].0,trace[i+1].0,rows[i])
        &&& reported(format,name,rows[i],trace[i].1,trace[i+1].1)
    }
}

/// A selectable job cannot also be mandatory. Check conflicts before taking each job.
pub(crate) fn required_rows<'a,T,Format: Fn(&'a String,Row) -> String>(
    required: &'a BTreeSet<String>, jobs: &mut BTreeMap<String,Job<T>>,
    hits: &BTreeMap<String,bool>, format: &Format,
) -> (out: (Vec<Row>,String,Option<&'a String>))
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(jobs)), btree_map_inv(hits),
        btree_set_inv(required), forall|name:&'a String,r:Row| format.requires((name,r)),
    ensures btree_map_inv(final(jobs)),
        exists|keys:Seq<&'a String>,trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
            #[trigger] required_entries(required@,keys) && #[trigger] trace[0] == (old(jobs)@,Seq::empty())
            && required_prefix(required@,keys,out.0@.len() as int,hits@,*format,
                old(jobs)@,final(jobs)@,out.0@,out.1@,trace)
            && match out.2 {
                None => out.0@.len() == keys.len(),
                Some(bad) => out.0@.len() < keys.len() && bad == keys[out.0@.len() as int]
                    && key_texts(hits@).contains(bad@),
            },
{
    let mut rows = Vec::new();
    let mut output = String::new();
    let mut iter = required.iter();
    let ghost keys = iter.remaining();
    let ghost mut trace = seq![(jobs@,output@)];
    let ghost mut end = 0int;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs), btree_map_inv(hits),
            forall|name:&'a String,r:Row| format.requires((name,r)),
            required_prefix(required@,keys,end,hits@,*format,old(jobs)@,jobs@,rows@,output@,trace),
            iter.remaining() == keys.skip(end),
        decreases iter.remaining().len(),
    {
        let name = match iter.next() {
            Some(name) => name,
            None => {
                assert(end == keys.len());
                return (rows, output, None);
            },
        };
        assert(keys[end] == name);
        if selection(hits,name).is_some() {
            assert(key_texts(hits@).contains(name@));
            return (rows, output, Some(name));
        }
        let row = take_required(name,jobs);
        let line = format(name,row);
        output.push_str(line.as_str());
        rows.push(row);
        proof {
            assert(mandatory_result(name,trace[end].0,jobs@,row));
            assert(format.ensures((name,row),line));
            assert(reported(*format,name,row,trace[end].1,output@));
            trace = trace.push((jobs@,output@));
            end = end + 1;
            assert(iter.remaining() =~= keys.skip(end));
        }
    }
}

pub(crate) open spec fn selection_for(hits: Map<String,bool>, unit: &String, hit: Option<bool>) -> bool {
    match hit {
        Some(value) => exists|k:String| #[trigger] hits.contains_key(k) && k@ == unit@ && hits[k] == value,
        None => !key_texts(hits).contains(unit@),
    }
}

fn selection(hits: &BTreeMap<String,bool>, unit: &String) -> (hit: Option<bool>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(hits),
    ensures selection_for(hits@,unit,hit),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    match hits.get(unit) { Some(value) => Some(*value), None => None }
}

#[verifier::prophetic]
pub(crate) open spec fn checked_outputs<'a,T: Fn(&'a String) -> Option<&'a str>>(
    fields: Map<String,String>, read: T, ok: bool,
) -> bool {
    exists|entries:Seq<(&'a String,&'a String)>,end:int|
        #[trigger] output_scan(fields,read,entries,end,ok)
}

#[verifier::prophetic]
pub(crate) open spec fn prerequisite_result<'a,T: Fn(&'a String) -> Option<&'a str>>(
    name: &String, rule: &'a Prerequisite, before: Map<String,Job<T>>, after: Map<String,Job<T>>,
    hits: Map<String,bool>, row: Row,
) -> bool {
    &&& selection_for(hits,&rule.unit,row.0)
    &&& if key_texts(before).contains(name@) {
        exists|k:String| #[trigger] before.contains_key(k) && k@ == name@
            && after == before.remove(k) && row.1 == before[k].result
            && checked_outputs(rule.outputs@,before[k].outputs,row.2)
    } else {
        after == before && row.1 == 0 && !row.2
    }
}

#[verifier::prophetic]
pub(crate) open spec fn readable<'a,T: Fn(&'a String) -> Option<&'a str>>(
    jobs: Map<String,Job<T>>,
) -> bool {
    forall|k:String| #[trigger] jobs.contains_key(k) ==> forall|field:&'a String|
        jobs[k].outputs.requires((field,))
}

/// Take the job by its own name but look up the selection by its constrained unit.
pub(crate) fn take_prerequisite<'a,T: Fn(&'a String) -> Option<&'a str>>(
    name: &String, rule: &'a Prerequisite, jobs: &mut BTreeMap<String,Job<T>>,
    hits: &BTreeMap<String,bool>,
) -> (row: Row)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(jobs)), btree_map_inv(hits),
        btree_map_inv(&rule.outputs), readable(old(jobs)@),
    ensures btree_map_inv(final(jobs)), readable(final(jobs)@),
        prerequisite_result(name,rule,old(jobs)@,final(jobs)@,hits@,row),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let hit = selection(hits, &rule.unit);
    match jobs.remove(name) {
        None => (hit, 0, false),
        Some(job) => {
            let matched = prerequisite_matches(true, &rule.outputs, job.outputs);
            assert(checked_outputs(rule.outputs@,job.outputs,matched));
            (hit, job.result, matched)
        },
    }
}

/// Each transition consumes exactly the named job if present and reports its own rule.
#[verifier::prophetic]
pub(crate) open spec fn prerequisite_prefix<'a,T,Format>(
    rules: Map<String,Prerequisite>, entries: Seq<(&'a String,&'a Prerequisite)>, end: int,
    hits: Map<String,bool>, format: Format,
    initial: (Map<String,Job<T>>,Seq<Row>,Seq<char>),
    result: (Map<String,Job<T>>,Seq<Row>,Seq<char>), trace: Seq<(Map<String,Job<T>>,Seq<char>)>,
) -> bool
    where T: Fn(&'a String) -> Option<&'a str>, Format: Fn(&'a String,Row) -> String,
{
    &&& declared_entries(rules,entries)
    &&& 0 <= end <= entries.len()
    &&& trace.len() == end + 1 && trace[0] == (initial.0, initial.2) && trace[end] == (result.0,result.2)
    &&& result.1.len() == initial.1.len() + end
    &&& result.1.take(initial.1.len() as int) == initial.1
    &&& forall|i:int| 0 <= i < end ==> {
        let (name,rule) = #[trigger] entries[i];
        let row = result.1[initial.1.len() + i];
        &&& prerequisite_result(name,rule,trace[i].0,trace[i+1].0,hits,row)
        &&& reported(format,name,row,trace[i].1,trace[i+1].1)
    }
}

pub(crate) fn record_prerequisites<'a,T,Format>(
    rules: &'a BTreeMap<String,Prerequisite>, jobs: &mut BTreeMap<String,Job<T>>,
    hits: &BTreeMap<String,bool>, rows: &mut Vec<Row>, output: &mut String, format: &Format,
)
    where T: Fn(&'a String) -> Option<&'a str>, Format: Fn(&'a String,Row) -> String,
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(jobs)), btree_map_inv(hits),
        readable(old(jobs)@), btree_map_inv(rules),
        forall|k:String| #[trigger] rules@.contains_key(k) ==> btree_map_inv(&rules@[k].outputs),
        forall|name:&'a String, r:Row| format.requires((name,r)),
    ensures btree_map_inv(final(jobs)), readable(final(jobs)@),
        exists|entries:Seq<(&'a String,&'a Prerequisite)>, trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
            #[trigger] declared_entries(rules@,entries) && #[trigger] trace[0] == (old(jobs)@,old(output)@)
            && prerequisite_prefix(rules@,entries,entries.len() as int,hits@,*format,
                (old(jobs)@,old(rows)@,old(output)@),(final(jobs)@,final(rows)@,final(output)@),trace),
{
    let mut iter = rules.iter();
    let ghost entries = iter.remaining();
    let ghost initial = (jobs@,rows@,output@);
    let ghost mut trace = seq![(jobs@,output@)];
    let ghost mut end = 0int;
    assert(rows@.take(rows@.len() as int) =~= rows@);
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs), btree_map_inv(hits), readable(jobs@),
            forall|k:String| #[trigger] rules@.contains_key(k) ==> btree_map_inv(&rules@[k].outputs),
            forall|name:&'a String, r:Row| format.requires((name,r)),
            initial == (old(jobs)@,old(rows)@,old(output)@),
            prerequisite_prefix(rules@,entries,end,hits@,*format,initial,(jobs@,rows@,output@),trace),
            iter.remaining() == entries.skip(end),
        decreases iter.remaining().len(),
    {
        let (name,rule) = match iter.next() {
            Some(pair) => pair,
            None => {
                assert(end == entries.len());
                return;
            },
        };
        assert(entries[end] == (name,rule));
        assert(entries.unref()[end] == (*name,*rule));
        assert(rules@.kv_pairs().contains((*name,*rule)));
        assert(rules@.contains_key(*name) && rules@[*name] == *rule);
        let row = take_prerequisite(name,rule,jobs,hits);
        let line = format(name,row);
        output.push_str(line.as_str());
        rows.push(row);
        proof {
            assert(prerequisite_result(name,rule,trace[end].0,jobs@,hits@,row));
            assert(format.ensures((name,row),line));
            assert(reported(*format,name,row,trace[end].1,output@));
            assert(rows@.take(initial.1.len() as int) =~= initial.1);
            trace = trace.push((jobs@,output@));
            end = end + 1;
            assert(iter.remaining() =~= entries.skip(end));
        }
    }
}

/// The only value observed outside the proof is the configured identity field.
#[verifier::prophetic]
pub(crate) open spec fn row_for<'a,T: 'a,Read: Fn(&'a T) -> Option<&'a str>>(
    jobs: Map<String,Job<T>>, hits: Map<String,bool>, read: Read, name: &String, row: Row,
) -> bool {
    &&& selection_for(hits,name,row.0)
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
    let hit = selection(hits, name);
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
        Job, Prerequisite, Row, admitted_dependency, after_detection, finish_jobs,
        invalid_required, job_label, observed_result, record_prerequisites, required_rows,
        selected_job_passes,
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

    // verus-boundary edc7cdf0fbd88541782fdbaa2f7d78a35177f7b9130b594fb532508b2ae10fa6 Read the provider status and expose the original JSON fields as optional strings.
    fn observe<'a>(
        name: &str,
        job: &'a Value,
        required: bool,
    ) -> Result<Job<impl Fn(&String) -> Option<&'a str> + 'a>, String> {
        let result = observed_result(job["result"].as_str(), required)
            .ok_or_else(|| format!("NEEDS job {name} has no valid result"))?;
        let fields = &job["outputs"];
        Ok(Job {
            result,
            outputs: move |key: &String| fields.get(key).and_then(Value::as_str),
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

    // verus-boundary 484e7a7ffaaee4d4d1acc72adb3456d38b1c0eb0862857f2dd86f449fa3d998e Decode policy and NEEDS, prepare the detector and dependency declarations, supply identity fields and format diagnostics.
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
        if let Some(name) = invalid_required(
            &policy.required,
            &policy.detector,
            &policy.excluded,
            &policy.prerequisites,
        ) {
            return Err(format!("invalid unconditional job {name}"));
        }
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
                let (mut rows, mut output, conflict) =
                    required_rows(&policy.required, &mut jobs, &hits, &render);
                if let Some(name) = conflict {
                    return Err(format!(
                        "unconditional job {name} is also a selectable unit"
                    ));
                }
                record_prerequisites(
                    &policy.prerequisites,
                    &mut jobs,
                    &hits,
                    &mut rows,
                    &mut output,
                    &render,
                );
                Ok(finish_jobs(
                    &jobs,
                    &hits,
                    &mut rows,
                    output,
                    |read| read(&policy.identity_output),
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
