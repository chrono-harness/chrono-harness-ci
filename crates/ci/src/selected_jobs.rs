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

pub open spec fn status_code(status:Option<&str>, required:bool) -> Option<u8> {
    match status {
        Some(s) if s@ == "success"@ => Some(1u8),
        Some(s) if s@ == "skipped"@ => Some(2u8),
        Some(s) if s@ == "failure"@ || s@ == "cancelled"@ => Some(3u8),
        _ => if required { Some(0u8) } else { None },
    }
}

pub fn observed_result(status:Option<&str>, required:bool) -> (result:Option<u8>)
    ensures result == status_code(status,required),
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
pub open spec fn field_result<'a,'data: 'a,F: Fn(&'a String) -> Option<&'data str>>(
    read: F, row: (&'a String, &'a String), matched: bool,
) -> bool {
    exists|value: Option<&'data str>| #[trigger] read.ensures((row.0,), value)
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
pub open spec fn output_scan<'a,'data: 'a,F: Fn(&'a String) -> Option<&'data str>>(
    declared: Map<String, String>, read: F, rows: Seq<(&'a String, &'a String)>, end: int, ok: bool,
) -> bool {
    &&& declared_entries(declared, rows)
    &&& 0 <= end <= rows.len()
    &&& forall|i:int| 0 <= i < end ==> #[trigger] field_result(read, rows[i], true)
    &&& if ok { end == rows.len() } else { end < rows.len() && field_result(read, rows[end], false) }
}

/// A missing job fails even with no declarations. The map supplies both keys and expectations.
pub fn prerequisite_matches<'a,'data: 'a,F: Fn(&'a String) -> Option<&'data str>>(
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

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Policy {
    pub(crate) detector: String,
    pub(crate) identity_output: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(crate) prerequisites: BTreeMap<String,Prerequisite>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(crate) excluded: BTreeSet<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(crate) required: BTreeSet<String>,
}

pub(crate) enum Invalid<'a> {
    Detector,
    Required(&'a String),
    Dependency(&'a String, &'a String),
}

pub(crate) open spec fn policy_tables(p: &Policy) -> bool {
    btree_set_inv(&p.excluded) && btree_set_inv(&p.required) && btree_map_inv(&p.prerequisites)
}

pub(crate) open spec fn valid_detector(p: &Policy) -> bool {
    &&& p.detector@ != ""@ && p.identity_output@ != ""@
    &&& !p.excluded.deep_view().contains(p.detector@)
    &&& !key_texts(p.prerequisites@).contains(p.detector@)
}

pub(crate) open spec fn valid_dependency(p: &Policy, name: &String, unit: &String) -> bool {
    &&& name@ != ""@ && !p.excluded.deep_view().contains(name@)
    &&& !p.required.deep_view().contains(unit@)
    &&& unit@ != ""@ && unit@ != p.detector@ && !p.excluded.deep_view().contains(unit@)
    &&& !key_texts(p.prerequisites@).contains(unit@)
}

pub(crate) open spec fn checked_dependencies(
    p: &Policy, entries: Seq<(&String,&Prerequisite)>, end: int, issue: Option<Invalid>,
) -> bool {
    &&& declared_entries(p.prerequisites@,entries)
    &&& 0 <= end <= entries.len()
    &&& forall|i:int| 0 <= i < end ==> #[trigger] valid_dependency(p,entries[i].0,&entries[i].1.unit)
    &&& match issue {
        None => end == entries.len(),
        Some(Invalid::Dependency(name, unit)) => end < entries.len()
            && name == entries[end].0 && *unit == entries[end].1.unit && !valid_dependency(p,name,unit),
        _ => false,
    }
}

pub(crate) open spec fn policy_result(p:&Policy, issue:Option<Invalid>) -> bool {
    if !valid_detector(p) { issue == Some(Invalid::Detector) } else {
        exists|keys:Seq<&String>,end:int,bad:Option<&String>,id:&str| id@ == p.detector@ &&
            #[trigger] required_validation(p.required@,keys,end,id,
                p.excluded.deep_view(),key_texts(p.prerequisites@),bad)
            && match bad {
                Some(name) => issue == Some(Invalid::Required(name)),
                None => exists|entries:Seq<(&String,&Prerequisite)>,k:int|
                    #[trigger] checked_dependencies(p,entries,k,issue),
            }
    }
}

/// Keep the first error in declaration order, before reading any job observations.
pub(crate) fn validate_policy(p: &Policy) -> (issue: Option<Invalid<'_>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy_tables(p),
    ensures policy_result(p,issue),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let detector = p.detector.as_str();
    let nested = p.prerequisites.contains_key(&p.detector);
    assert(nested == key_texts(p.prerequisites@).contains(p.detector@));
    if detector == "" || p.identity_output.as_str() == "" || p.excluded.contains(&p.detector) || nested {
        return Some(Invalid::Detector);
    }
    let bad = invalid_required(&p.required,detector,&p.excluded,&p.prerequisites);
    let ghost (keys,count) = choose|keys:Seq<&String>,count:int|
        #[trigger] required_validation(p.required@,keys,count,detector,p.excluded.deep_view(),
            key_texts(p.prerequisites@),bad);
    if let Some(name) = bad { return Some(Invalid::Required(name)); }
    let mut iter = p.prerequisites.iter();
    let ghost entries = iter.remaining();
    let ghost mut end = 0int;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            policy_tables(p), valid_detector(p), detector@ == p.detector@,
            required_validation(p.required@,keys,count,detector,p.excluded.deep_view(),key_texts(p.prerequisites@),None),
            declared_entries(p.prerequisites@,entries), 0 <= end <= entries.len(),
            forall|i:int| 0 <= i < end ==> #[trigger] valid_dependency(p,entries[i].0,&entries[i].1.unit),
            iter.remaining() == entries.skip(end),
        decreases iter.remaining().len(),
    {
        let (name,rule) = match iter.next() {
            None => {
                assert(checked_dependencies(p,entries,end,None));
                return None;
            },
            Some(entry) => entry,
        };
        assert((name,rule) == entries[end]);
        let unit = &rule.unit;
        let nested = p.prerequisites.contains_key(unit);
        assert(nested == key_texts(p.prerequisites@).contains(unit@));
        if !admitted_dependency(name.as_str(),p.excluded.contains(name),unit.as_str(),detector,
            p.required.contains(unit),p.excluded.contains(unit),nested) {
            let error = Some(Invalid::Dependency(name,unit));
            assert(checked_dependencies(p,entries,end,error));
            return error;
        }
        proof {
            assert(valid_dependency(p,name,unit));
            end = end + 1;
            assert(iter.remaining() =~= entries.skip(end));
        }
    }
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
    ensures btree_map_inv(final(jobs)), final(jobs)@.submap_of(old(jobs)@),
        mandatory_stage(required@,hits@,*format,old(jobs)@,final(jobs)@,out.0@,out.1@,out.2),
{
    let mut rows = Vec::new();
    let mut output = String::new();
    let mut iter = required.iter();
    let ghost keys = iter.remaining();
    let ghost mut trace = seq![(jobs@,output@)];
    let ghost mut end = 0int;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs), btree_map_inv(hits),
            jobs@.submap_of(old(jobs)@),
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
pub(crate) open spec fn checked_outputs<'a,'data: 'a,T: Fn(&'a String) -> Option<&'data str>>(
    fields: Map<String,String>, read: T, ok: bool,
) -> bool {
    exists|entries:Seq<(&'a String,&'a String)>,end:int|
        #[trigger] output_scan(fields,read,entries,end,ok)
}

#[verifier::prophetic]
pub(crate) open spec fn prerequisite_result<'a,'data: 'a,T: Fn(&'a String) -> Option<&'data str>>(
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
pub(crate) open spec fn readable<'a,'data: 'a,T: Fn(&'a String) -> Option<&'data str>>(
    jobs: Map<String,Job<T>>,
) -> bool {
    forall|k:String| #[trigger] jobs.contains_key(k) ==> forall|field:&'a String|
        jobs[k].outputs.requires((field,))
}

/// Take the job by its own name but look up the selection by its constrained unit.
pub(crate) fn take_prerequisite<'a,'data: 'a,T: Fn(&'a String) -> Option<&'data str>>(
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
pub(crate) open spec fn prerequisite_prefix<'a,'data: 'a,T,Format>(
    rules: Map<String,Prerequisite>, entries: Seq<(&'a String,&'a Prerequisite)>, end: int,
    hits: Map<String,bool>, format: Format,
    initial: (Map<String,Job<T>>,Seq<Row>,Seq<char>),
    result: (Map<String,Job<T>>,Seq<Row>,Seq<char>), trace: Seq<(Map<String,Job<T>>,Seq<char>)>,
) -> bool
    where T: Fn(&'a String) -> Option<&'data str>, Format: Fn(&'a String,Row) -> String,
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

pub(crate) fn record_prerequisites<'a,'data: 'a,T,Format>(
    rules: &'a BTreeMap<String,Prerequisite>, jobs: &mut BTreeMap<String,Job<T>>,
    hits: &BTreeMap<String,bool>, rows: &mut Vec<Row>, output: &mut String, format: &Format,
)
    where T: Fn(&'a String) -> Option<&'data str>, Format: Fn(&'a String,Row) -> String,
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(jobs)), btree_map_inv(hits),
        readable(old(jobs)@), btree_map_inv(rules),
        forall|k:String| #[trigger] rules@.contains_key(k) ==> btree_map_inv(&rules@[k].outputs),
        forall|name:&'a String, r:Row| format.requires((name,r)),
    ensures btree_map_inv(final(jobs)), readable(final(jobs)@),
        dependency_stage(rules@,hits@,*format,
            (old(jobs)@,old(rows)@,old(output)@),(final(jobs)@,final(rows)@,final(output)@)),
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
        forall|k:String| #[trigger] jobs@.contains_key(k) ==> read.requires((&jobs@[k].outputs,)),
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
        forall|k:String| #[trigger] jobs@.contains_key(k) ==> read.requires((&jobs@[k].outputs,)),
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
            forall|k:String| #[trigger] jobs@.contains_key(k) ==> read.requires((&jobs@[k].outputs,)),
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

pub(crate) enum ObservationError<'a> {
    InvalidResult(&'a String),
    MissingDetector,
}

#[verifier::prophetic]
pub(crate) open spec fn observation_step<'a,V:'a,T,Read:Fn(&'a V) -> (Option<&'a str>,T)>(
    p: &Policy, read: Read, entry: (&String,&'a V),
    before: Map<String,Job<T>>, after: Map<String,Job<T>>,
) -> bool {
    if p.excluded.deep_view().contains(entry.0@) {
        after == before
    } else {
        exists|status:Option<&'a str>,fields:T,code:u8,k:String|
            #[trigger] read.ensures((entry.1,),(status,fields)) && k@ == entry.0@
            && status_code(status,p.required.deep_view().contains(entry.0@)) == Some(code)
            && after == #[trigger] before.insert(k,Job { result:code, outputs:fields })
    }
}

#[verifier::prophetic]
pub(crate) open spec fn observed_prefix<'a,V:'a,T,Read:Fn(&'a V) -> (Option<&'a str>,T)>(
    p: &Policy, needs: Map<String,V>, read: Read, entries: Seq<(&'a String,&'a V)>,
    end: int, trace: Seq<Map<String,Job<T>>>,
) -> bool {
    &&& declared_entries(needs,entries)
    &&& 0 <= end <= entries.len()
    &&& trace.len() == end + 1 && trace[0] == Map::empty()
    &&& forall|i:int| 0 <= i < end ==>
        #[trigger] observation_step(p,read,entries[i],trace[i],trace[i+1])
}

#[verifier::prophetic]
pub(crate) open spec fn observed_jobs<'a,V:'a,T,Read:Fn(&'a V) -> (Option<&'a str>,T)>(
    p: &Policy, needs: Map<String,V>, read: Read, entries: Seq<(&'a String,&'a V)>,
    end: int, trace: Seq<Map<String,Job<T>>>,
    outcome: Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'a>>,
) -> bool {
    &&& observed_prefix(p,needs,read,entries,end,trace)
    &&& match outcome {
        Err(ObservationError::InvalidResult(name)) => {
            &&& end < entries.len() && entries[end].0 == name
            &&& !p.excluded.deep_view().contains(name@)
            &&& exists|status:Option<&'a str>,fields:T|
                #[trigger] read.ensures((entries[end].1,),(status,fields))
                && status_code(status,p.required.deep_view().contains(name@)) == None
        },
        Err(ObservationError::MissingDetector) => end == entries.len()
            && !key_texts(trace[end]).contains(p.detector@),
        Ok((code,jobs)) => end == entries.len() && btree_map_inv(&jobs)
            && !key_texts(jobs@).contains(p.detector@)
            && exists|k:String| #[trigger] trace[end].contains_key(k) && k@ == p.detector@
                && trace[end][k].result == code && jobs@ == trace[end].remove(k),
    }
}

/// The reader supplies only raw fields. Ignore excluded jobs before checking their status.
pub(crate) fn prepare_jobs<'a,V,T,Read>(
    p: &Policy, needs: &'a BTreeMap<String,V>, read: Read,
) -> (out: Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'a>>)
    where Read: Fn(&'a V) -> (Option<&'a str>,T),
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy_tables(p), btree_map_inv(needs),
        forall|k:String| #[trigger] needs@.contains_key(k) && !p.excluded.deep_view().contains(k@)
            ==> read.requires((&needs@[k],)),
    ensures exists|entries:Seq<(&'a String,&'a V)>,end:int,trace:Seq<Map<String,Job<T>>>|
        #[trigger] observed_jobs(p,needs@,read,entries,end,trace,out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut jobs: BTreeMap<String,Job<T>> = BTreeMap::new();
    let mut iter = needs.iter();
    let ghost entries = iter.remaining();
    let ghost mut trace = seq![jobs@];
    let ghost mut end = 0int;
    loop
        invariant vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            policy_tables(p), btree_map_inv(&jobs),
            forall|k:String| #[trigger] needs@.contains_key(k) && !p.excluded.deep_view().contains(k@)
                ==> read.requires((&needs@[k],)),
            observed_prefix(p,needs@,read,entries,end,trace), jobs@ == trace[end],
            iter.remaining() == entries.skip(end),
        decreases iter.remaining().len(),
    {
        let (name,value) = match iter.next() {
            None => {
                assert(end == entries.len());
                let out = match jobs.remove(&p.detector) {
                    None => Err(ObservationError::MissingDetector),
                    Some(detector) => Ok((detector.result,jobs)),
                };
                assert(observed_jobs(p,needs@,read,entries,end,trace,out));
                return out;
            },
            Some(entry) => entry,
        };
        assert((name,value) == entries[end]);
        if !p.excluded.contains(name) {
            assert(entries.unref()[end] == (*name,*value));
            assert(needs@.kv_pairs().contains((*name,*value)));
            assert(needs@.contains_key(*name) && needs@[*name] == *value);
            let (status,outputs) = read(value);
            assert(read.ensures((value,),(status,outputs)));
            let result = match observed_result(status,p.required.contains(name)) {
                None => {
                    let out = Err(ObservationError::InvalidResult(name));
                    assert(observed_jobs(p,needs@,read,entries,end,trace,out));
                    return out;
                },
                Some(code) => code,
            };
            let key = name.clone();
            let job = Job { result, outputs };
            let _prior = jobs.insert(key,job);
            proof {
                if _prior.is_some() {
                    let ghost stored = choose|k:String| trace[end].contains_key(k)
                        && key.cmp_spec(&k) is Equal && jobs@ == trace[end].insert(k,job);
                    assert(stored@ == name@);
                    assert(observation_step(p,read,entries[end],trace[end],jobs@));
                } else {
                    assert(jobs@ == trace[end].insert(key,job));
                    assert(observation_step(p,read,entries[end],trace[end],jobs@));
                }
            }
        }
        proof {
            assert(observation_step(p,read,entries[end],trace[end],jobs@));
            trace = trace.push(jobs@);
            end = end + 1;
            assert(iter.remaining() =~= entries.skip(end));
        }
    }
}

#[verifier::prophetic]
pub(crate) open spec fn mandatory_stage<'a,T,Format:Fn(&'a String,Row) -> String>(
    required: Set<String>, hits: Map<String,bool>, format: Format, before: Map<String,Job<T>>,
    after: Map<String,Job<T>>, rows: Seq<Row>, text: Seq<char>, conflict: Option<&'a String>,
) -> bool {
    exists|keys:Seq<&'a String>,trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
        #[trigger] required_entries(required,keys) && #[trigger] trace[0] == (before,Seq::empty())
        && required_prefix(required,keys,rows.len() as int,hits,format,before,after,rows,text,trace)
        && match conflict {
            None => rows.len() == keys.len(),
            Some(bad) => rows.len() < keys.len() && bad == keys[rows.len() as int]
                && key_texts(hits).contains(bad@),
        }
}

#[verifier::prophetic]
pub(crate) open spec fn dependency_stage<'a,'data: 'a,T,Format>(
    rules: Map<String,Prerequisite>, hits: Map<String,bool>, format: Format,
    before: Stage<T>, after: Stage<T>,
) -> bool
    where T: Fn(&'a String) -> Option<&'data str>, Format: Fn(&'a String,Row) -> String,
{
    exists|entries:Seq<(&'a String,&'a Prerequisite)>,trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
        #[trigger] declared_entries(rules,entries) && #[trigger] trace[0] == (before.0,before.2)
        && prerequisite_prefix(rules,entries,entries.len() as int,hits,format,before,after,trace)
}

/// Jobs not yet consumed, all verdict rows so far, and their diagnostic text.
#[cfg(verus_keep_ghost)]
pub(crate) type Stage<T> = (Map<String,Job<T>>,Seq<Row>,Seq<char>);

#[verifier::prophetic]
pub(crate) open spec fn identified<'a,'data: 'a,T: Fn(&'a String) -> Option<&'data str>>(
    jobs: Map<String,Job<T>>, hits: Map<String,bool>, field: &'a String, name: &String, row: Row,
) -> bool {
    &&& selection_for(hits,name,row.0)
    &&& if key_texts(jobs).contains(name@) {
        exists|k:String,id:Option<&'data str>| #[trigger] jobs.contains_key(k) && k@ == name@
            && row.1 == jobs[k].result && #[trigger] jobs[k].outputs.ensures((field,),id)
            && row.2 == match id { Some(value) => value@ == name@, None => false }
    } else { row.1 == 0 && !row.2 }
}

#[verifier::prophetic]
pub(crate) open spec fn ordinary_stage<'a,'data: 'a,T,Format>(
    p: &'a Policy, hits: Map<String,bool>, format: Format, prefix: Stage<T>,
    rows: Seq<Row>, text: Seq<char>, keys: Seq<&'a String>, history: Seq<Seq<char>>,
) -> bool
    where T: Fn(&'a String) -> Option<&'data str>, Format: Fn(&'a String,Row) -> String,
{
    &&& union_order(prefix.0,hits,keys)
    &&& history.len() == keys.len() + 1 && history[0] == prefix.2 && history[keys.len() as int] == text
    &&& rows.len() == prefix.1.len() + keys.len() && rows.take(prefix.1.len() as int) == prefix.1
    &&& forall|i:int| 0 <= i < keys.len() ==> {
        let row = rows[prefix.1.len() + i];
        &&& identified(prefix.0,hits,&p.identity_output,#[trigger] keys[i],row)
        &&& reported(format,keys[i],row,history[i],history[i+1])
    }
}

#[verifier::prophetic]
pub(crate) open spec fn verdict<'a,'data: 'a,T:'a,Format>(
    p: &'a Policy, hits: Map<String,bool>, format: Format,
    initial: Map<String,Job<T>>, remaining: Map<String,Job<T>>,
    first: Stage<T>, prefix: Stage<T>, rows: Seq<Row>,
    out: Result<(u8,String),&'a String>,
) -> bool
    where T: Fn(&'a String) -> Option<&'data str>,
        Format: Fn(&'a String,Row) -> String,
{
    match out {
        Err(name) => first == prefix && rows == first.1 && first.0 == remaining
            && mandatory_stage(p.required@,hits,format,initial,remaining,rows,first.2,Some(name)),
        Ok((code,text)) => {
            &&& mandatory_stage(p.required@,hits,format,initial,first.0,first.1,first.2,None)
            &&& dependency_stage(p.prerequisites@,hits,format,first,prefix)
            &&& remaining == prefix.0
            &&& exists|keys:Seq<&'a String>,history:Seq<Seq<char>>|
                #[trigger] ordinary_stage(p,hits,format,prefix,rows,text@,keys,history)
            &&& code == if all_jobs_pass(rows) { 0u8 } else { 1u8 }
            &&& (!all_jobs_pass(first.1) || !all_jobs_pass(prefix.1)) ==> code == 1
        },
    }
}

/// A conflict stops at the first selectable mandatory job. Otherwise all stages
/// contribute to one report and one exit code. Output values borrow the original
/// JSON ('data), independently of the local selection and working tables ('a).
pub(crate) fn evaluate_rows<'a,'data: 'a,T:'a,Format>(
    p: &'a Policy, jobs: &'a mut BTreeMap<String,Job<T>>, hits: &'a BTreeMap<String,bool>,
    format: Format,
) -> (out: Result<(u8,String),&'a String>)
    where T: Fn(&'a String) -> Option<&'data str>,
        Format: Fn(&'a String,Row) -> String,
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        policy_tables(p), btree_map_inv(old(jobs)), btree_map_inv(hits), readable(old(jobs)@),
        forall|k:String| #[trigger] p.prerequisites@.contains_key(k) ==> btree_map_inv(&p.prerequisites@[k].outputs),
        forall|name:&'a String,r:Row| format.requires((name,r)),
    ensures exists|first:Stage<T>,prefix:Stage<T>,rows:Seq<Row>|
        #[trigger] verdict(p,hits@,format,old(jobs)@,final(jobs)@,first,prefix,rows,out),
{
    let (mut rows,mut text,conflict) = required_rows(&p.required,jobs,hits,&format);
    let ghost first = (jobs@,rows@,text@);
    if let Some(name) = conflict {
        assert(verdict(p,hits@,format,old(jobs)@,jobs@,first,first,rows@,Err(name)));
        return Err(name);
    }
    assert forall|k:String| #[trigger] jobs@.contains_key(k) implies
        forall|field:&'a String| jobs@[k].outputs.requires((field,)) by {
        assert(old(jobs)@.contains_key(k) && old(jobs)@[k] == jobs@[k]);
    }
    record_prerequisites(&p.prerequisites,jobs,hits,&mut rows,&mut text,&format);
    let ghost prefix = (jobs@,rows@,text@);
    let read = |fields:&'a T| -> (id:Option<&'a str>)
        requires fields.requires((&p.identity_output,)),
        ensures fields.ensures((&p.identity_output,),id),
    { fields(&p.identity_output) };
    let result = finish_jobs(jobs,hits,&mut rows,text,read,format);
    proof {
        let ghost (keys,history) = choose|keys:Seq<&'a String>,history:Seq<Seq<char>>|
            #[trigger] union_order(jobs@,hits@,keys) && #[trigger] history[0] == prefix.2
            && report_prefix(jobs@, hits@, keys, keys.len() as int, read, format,
                prefix.1, rows@, prefix.2, result.1@, history);
        assert forall|i:int| 0 <= i < keys.len() implies
            identified(prefix.0,hits@,&p.identity_output,#[trigger] keys[i],rows@[prefix.1.len()+i]) by {
            let name = keys[i];
            let row = rows@[prefix.1.len()+i];
            assert(row_for(jobs@,hits@,read,name,row));
            if key_texts(jobs@).contains(name@) {
                let ghost (k,id) = choose|k:String,id:Option<&'a str>|
                    #[trigger] jobs@.contains_key(k) && k@ == name@ && row.1 == jobs@[k].result
                    && #[trigger] read.ensures((&jobs@[k].outputs,),id)
                    && row.2 == match id { Some(value) => value@ == name@, None => false };
                assert(jobs@[k].outputs.ensures((&p.identity_output,),id));
            }
        }
        assert(ordinary_stage(p,hits@,format,prefix,rows@,result.1@,keys,history));
        if result.0 == 0 {
            assert(prefix.1 == rows@.take(prefix.1.len() as int));
            assert(all_jobs_pass(prefix.1));
            assert(first.1 == prefix.1.take(first.1.len() as int));
            assert(all_jobs_pass(first.1));
        }
        assert((!all_jobs_pass(first.1) || !all_jobs_pass(prefix.1)) ==> result.0 == 1);
        assert(verdict(p,hits@,format,old(jobs)@,jobs@,first,prefix,rows@,Ok(result))) by {
            reveal(verdict);
            assert(ordinary_stage(p,hits@,format,prefix,rows@,result.1@,keys,history));
        }
    }
    Ok(result)
}

/// A field reader is needed only for jobs that reach the row evaluator.
/// Follow each retained key back to its actual insertion, without requiring
/// access to excluded values or the detector's own output fields.
#[verifier::prophetic]
pub(crate) open spec fn usable_fields<'data,V:'data,T,Read>(
    p: &Policy, needs: Map<String,V>, read: Read,
) -> bool
    where T: Fn(&String) -> Option<&'data str>, Read: Fn(&'data V) -> (Option<&'data str>,T),
{
    forall|name:String,status:Option<&'data str>,fields:T|
        #[trigger] needs.contains_key(name) && !p.excluded.deep_view().contains(name@)
        && name@ != p.detector@ && #[trigger] read.ensures((&needs[name],),(status,fields))
        ==> forall|key:&String| fields.requires((key,))
}

proof fn retained_field<'data,V:'data,T,Read>(
    p: &Policy, needs: Map<String,V>, read: Read, entries: Seq<(&'data String,&'data V)>,
    trace: Seq<Map<String,Job<T>>>, end: int, k: String,
)
    where T: Fn(&String) -> Option<&'data str>, Read: Fn(&'data V) -> (Option<&'data str>,T),
    requires usable_fields(p,needs,read), declared_entries(needs,entries),
        0 <= end <= entries.len(), end < trace.len(), trace[0] == Map::<String,Job<T>>::empty(),
        forall|i:int| 0 <= i < end ==> #[trigger] observation_step(p,read,entries[i],trace[i],trace[i+1]),
        trace[end].contains_key(k), k@ != p.detector@,
    ensures forall|key:&String| trace[end][k].outputs.requires((key,)),
    decreases end,
{
    assert(end > 0);
    let i = end - 1;
    let (name,value) = entries[i];
    assert(observation_step(p,read,entries[i],trace[i],trace[i+1]));
    if trace[i].contains_key(k) && trace[i][k] == trace[end][k] {
        retained_field(p,needs,read,entries,trace,i,k);
    } else {
        assert(!p.excluded.deep_view().contains(name@));
        let (status,fields,code,stored) = choose|status:Option<&'data str>,fields:T,code:u8,stored:String|
            #[trigger] read.ensures((value,),(status,fields)) && stored@ == name@
            && status_code(status,p.required.deep_view().contains(name@)) == Some(code)
            && trace[end] == #[trigger] trace[i].insert(stored,Job { result:code, outputs:fields });
        assert(k == stored);
        assert(entries.unref()[i] == (*name,*value));
        assert(needs.kv_pairs().contains((*name,*value)));
        assert(needs.contains_key(*name) && needs[*name] == *value);
        assert(forall|key:&String| fields.requires((key,)));
    }
}

proof fn prepared_readers<'data,V:'data,T,Read>(
    p: &Policy, needs: Map<String,V>, read: Read, entries: Seq<(&'data String,&'data V)>,
    end: int, trace: Seq<Map<String,Job<T>>>, code: u8, jobs: BTreeMap<String,Job<T>>,
)
    where T: Fn(&String) -> Option<&'data str>, Read: Fn(&'data V) -> (Option<&'data str>,T),
    requires usable_fields(p,needs,read), observed_jobs(p,needs,read,entries,end,trace,Ok((code,jobs))),
    ensures readable(jobs@),
{
    let detector = choose|k:String| #[trigger] trace[end].contains_key(k) && k@ == p.detector@
        && trace[end][k].result == code && jobs@ == trace[end].remove(k);
    assert forall|k:String| #[trigger] jobs@.contains_key(k) implies
        forall|key:&String| jobs@[k].outputs.requires((key,)) by {
        assert(k != detector);
        retained_field(p,needs,read,entries,trace,end,k);
    }
}

/// On success the exact selection document must decode to a nonempty map.
/// Other detector results stop before parsing, even for malformed input.
#[verifier::prophetic]
pub(crate) open spec fn plan_for<Parse: FnOnce(&str) -> Result<BTreeMap<String,bool>,String>>(
    input: Option<&str>, parse: Parse, answer: Result<BTreeMap<String,bool>,String>,
) -> bool {
    match input {
        None => answer matches Err(e) && e@ == "CHRONO_UNIT_SELECTION must be set to JSON"@,
        Some(raw) => match answer {
            Ok(hits) => parse.ensures((raw,),Ok(hits)) && btree_map_inv(&hits) && hits@.dom().len() > 0,
            Err(e) => parse.ensures((raw,),Err(e))
                || (e@ == "empty unit selection"@ && exists|empty:BTreeMap<String,bool>|
                    #[trigger] parse.ensures((raw,),Ok(empty)) && empty@.dom().len() == 0),
        },
    }
}

pub(crate) fn detection_plan<Parse: FnOnce(&str) -> Result<BTreeMap<String,bool>,String>>(
    detector: u8, input: Option<&str>, parse: Parse,
) -> (out:Option<Result<BTreeMap<String,bool>,String>>)
    requires forall|raw:&str| detector == 1 && input == Some(raw) ==> parse.requires((raw,)),
        forall|raw:&str,hits:BTreeMap<String,bool>| detector == 1 && input == Some(raw)
            && #[trigger] parse.ensures((raw,),Ok(hits)) ==> btree_map_inv(&hits),
    ensures if detector == 1 { out matches Some(answer) && plan_for(input,parse,answer) }
        else { out == None::<Result<BTreeMap<String,bool>,String>> },
{
    after_detection(detector,
        || -> (result:Option<Result<BTreeMap<String,bool>,String>>)
            requires detector == 1,
            ensures result matches Some(answer) && plan_for(input,parse,answer),
        {
            let raw = match input {
                Some(raw) => raw,
                None => return Some(Err("CHRONO_UNIT_SELECTION must be set to JSON".to_string())),
            };
            let decoded = parse(raw);
            assert(parse.ensures((raw,),decoded));
            match decoded {
                Err(error) => Some(Err(error)),
                Ok(hits) => {
                    if hits.is_empty() { Some(Err("empty unit selection".to_string())) }
                    else { Some(Ok(hits)) }
                },
            }
        },
        || -> (result:Option<Result<BTreeMap<String,bool>,String>>)
            ensures result.is_none(),
        { None })
}

pub(crate) enum JobError<'a> {
    Observation(ObservationError<'a>),
    Selection(String),
    Conflict(String),
}

#[verifier::prophetic]
pub(crate) open spec fn delivered<'data,T,Parse,Format,Red>(
    p: &Policy, input: Option<&str>, parse: Parse, format: Format, red: Red,
    observed: Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'data>>,
    out: Result<(u8,String),JobError<'data>>,
) -> bool
    where T: Fn(&String) -> Option<&'data str>, Parse: FnOnce(&str) -> Result<BTreeMap<String,bool>,String>,
        Format: Fn(&String,Row) -> String, Red: FnOnce(&String) -> String,
{
    match observed {
        Err(error) => out == Err::<(u8,String),_>(JobError::Observation(error)),
        Ok((code,jobs)) => if code != 1 {
            out matches Ok((status,message)) && status == 1 && red.ensures((&p.detector,),message)
        } else {
            match out {
                Err(JobError::Selection(error)) => plan_for(input,parse,Err(error)),
                _ => exists|hits:BTreeMap<String,bool>,remaining:Map<String,Job<T>>,first:Stage<T>,
                            prefix:Stage<T>,rows:Seq<Row>,answer:Result<(u8,String),&String>|
                    #[trigger] plan_for(input,parse,Ok(hits))
                    && #[trigger] verdict(p,hits@,format,jobs@,remaining,first,prefix,rows,answer)
                    && match answer {
                        Ok(report) => out == Ok::<_,JobError>(report),
                        Err(bad) => out matches Err(JobError::Conflict(message))
                            && message@ == "unconditional job "@ + bad@ + " is also a selectable unit"@,
                    },
            }
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn evaluation_inputs<'data,V:'data,T,Read,Parse,Format,Red>(
    p: &Policy, needs: &'data BTreeMap<String,V>, input: Option<&str>,
    read: Read, parse: Parse, format: Format, red: Red,
) -> bool
    where T: Fn(&String) -> Option<&'data str>, Read: Fn(&'data V) -> (Option<&'data str>,T),
        Parse: FnOnce(&str) -> Result<BTreeMap<String,bool>,String>,
        Format: Fn(&String,Row) -> String, Red: FnOnce(&String) -> String,
{
    &&& vstd::laws_cmp::obeys_cmp::<String>() && vstd::laws_cmp::obeys_cmp::<&String>()
    &&& policy_tables(p) && btree_map_inv(needs)
    &&& forall|k:String| #[trigger] needs@.contains_key(k) && !p.excluded.deep_view().contains(k@)
        ==> read.requires((&needs@[k],))
    &&& usable_fields(p,needs@,read)
    &&& forall|k:String| #[trigger] p.prerequisites@.contains_key(k) ==> btree_map_inv(&p.prerequisites@[k].outputs)
    &&& forall|raw:&str| input == Some(raw) ==> parse.requires((raw,))
    &&& forall|raw:&str,hits:BTreeMap<String,bool>| input == Some(raw) &&
        #[trigger] parse.ensures((raw,),Ok(hits)) ==> btree_map_inv(&hits)
    &&& forall|name:&String,r:Row| format.requires((name,r))
    &&& red.requires((&p.detector,))
}

/// Use the observations that were actually accepted. Invalid job data precedes
/// detector status, and only successful detection admits a selection document.
pub(crate) fn evaluate_jobs<'data,V,T,Read,Parse,Format,Red>(
    p: &Policy, needs: &'data BTreeMap<String,V>, input: Option<&str>,
    read: Read, parse: Parse, format: Format, red: Red,
) -> (out:Result<(u8,String),JobError<'data>>)
    where T: Fn(&String) -> Option<&'data str>, Read: Fn(&'data V) -> (Option<&'data str>,T),
        Parse: FnOnce(&str) -> Result<BTreeMap<String,bool>,String>,
        Format: Fn(&String,Row) -> String, Red: FnOnce(&String) -> String,
    requires evaluation_inputs(p,needs,input,read,parse,format,red),
    ensures exists|entries:Seq<(&'data String,&'data V)>,end:int,trace:Seq<Map<String,Job<T>>>,
            observed:Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'data>>|
        #[trigger] observed_jobs(p,needs@,read,entries,end,trace,observed)
        && delivered(p,input,parse,format,red,observed,out),
{
    let prepared = prepare_jobs(p,needs,read);
    let ghost (entries,end,trace) = choose|entries:Seq<(&'data String,&'data V)>,end:int,trace:Seq<Map<String,Job<T>>>|
        #[trigger] observed_jobs(p,needs@,read,entries,end,trace,prepared);
    let (detector,mut jobs) = match prepared {
        Err(error) => return Err(JobError::Observation(error)),
        Ok(pair) => pair,
    };
    let hits = match detection_plan(detector,input,parse) {
        None => return Ok((1,red(&p.detector))),
        Some(Err(error)) => return Err(JobError::Selection(error)),
        Some(Ok(hits)) => hits,
    };
    proof { prepared_readers(p,needs@,read,entries,end,trace,detector,jobs); }
    let answer = evaluate_rows(p,&mut jobs,&hits,format);
    let out = match answer {
        Ok(report) => Ok(report),
        Err(name) => {
            let mut message = "unconditional job ".to_string();
            message.push_str(name.as_str());
            message.push_str(" is also a selectable unit");
            Err(JobError::Conflict(message))
        },
    };
    assert(delivered(p,input,parse,format,red,prepared,out));
    out
}

/// Preserve declaration order and the actual names reported by validation.
pub(crate) open spec fn policy_diagnostic(issue: Invalid) -> Seq<char> {
    match issue {
        Invalid::Detector => "invalid detector or identity output in job policy"@,
        Invalid::Required(name) => "invalid unconditional job "@ + name@,
        Invalid::Dependency(name,unit) => "invalid prerequisite "@ + name@ + " for "@ + unit@,
    }
}

fn policy_message(issue: Invalid) -> (message:String)
    ensures message@ == policy_diagnostic(issue),
{
    match issue {
        Invalid::Detector => "invalid detector or identity output in job policy".to_string(),
        Invalid::Required(name) => {
            let mut text = "invalid unconditional job ".to_string();
            text.push_str(name.as_str());
            text
        },
        Invalid::Dependency(name,unit) => {
            let mut text = "invalid prerequisite ".to_string();
            text.push_str(name.as_str());
            text.push_str(" for ");
            text.push_str(unit.as_str());
            text
        },
    }
}

/// The jobs document is needed only for a valid policy. The consumer receives
/// both decoded values and the original, still optional selection document.
pub(crate) fn evaluate_documents<V,Rules,Needs,Run>(
    policy: &str, jobs: &str, selection: Option<&str>,
    rules: Rules, decode: Needs, run: Run,
) -> (out: Result<(u8,String),String>)
    where Rules: FnOnce(&str) -> Result<Policy,String>,
        Needs: FnOnce(&str) -> Result<BTreeMap<String,V>,String>,
        Run: FnOnce(&Policy,&BTreeMap<String,V>,Option<&str>) -> Result<(u8,String),String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), rules.requires((policy,)),
        forall|p:Policy| #[trigger] rules.ensures((policy,),Ok(p)) ==> policy_tables(&p),
        forall|p:Policy| #[trigger] rules.ensures((policy,),Ok(p)) && policy_result(&p,None)
            ==> decode.requires((jobs,)),
        forall|p:Policy,observations:BTreeMap<String,V>|
            #[trigger] rules.ensures((policy,),Ok(p)) && policy_result(&p,None)
            && #[trigger] decode.ensures((jobs,),Ok(observations))
            ==> run.requires((&p,&observations,selection)),
    ensures
        (out matches Err(e) && rules.ensures((policy,),Err(e)))
        || exists|p:Policy,issue:Option<Invalid>|
            #[trigger] rules.ensures((policy,),Ok(p)) && #[trigger] policy_result(&p,issue)
            && match issue {
                Some(fault) => out matches Err(e) && e@ == policy_diagnostic(fault),
                None => (out matches Err(e) && decode.ensures((jobs,),Err(e)))
                    || exists|observations:BTreeMap<String,V>|
                        #[trigger] decode.ensures((jobs,),Ok(observations))
                        && run.ensures((&p,&observations,selection),out),
            },
{
    let p = match rules(policy) {
        Err(error) => return Err(error),
        Ok(p) => p,
    };
    if let Some(fault) = validate_policy(&p) {
        return Err(policy_message(fault));
    }
    let observations = match decode(jobs) {
        Err(error) => return Err(error),
        Ok(value) => value,
    };
    run(&p,&observations,selection)
}

pub(crate) open spec fn line_text(name:&String, row:Row, status:Option<&str>) -> Seq<char> {
    (if all_jobs_pass(seq![row]) { "CI_REQUIRED"@ } else { "CI_REQUIRED_RED"@ })
    + " unit="@ + name@ + " hit="@ +
    (match row.0 { Some(true) => "true"@, Some(false) => "false"@, None => "missing"@ })
    + " result="@ + (match status { Some(s) => s@, None => "missing"@ })
    + " outputs_match="@ + (if row.2 { "true\n"@ } else { "false\n"@ })
}

/// Accepted and rejected rows use the same spelling and the same pass
/// criterion as the aggregate. An unrecognized string is still a string.
pub(crate) fn job_line(name:&String, row:Row, status:Option<&str>) -> (line:String)
    ensures line@ == line_text(name,row,status),
{
    let pass = selected_job_passes(row.0,row.1,row.2);
    assert(seq![row][0] == row);
    assert(pass == all_jobs_pass(seq![row]));
    let (label,hit) = job_label(pass,row.0);
    let mut text = label.to_string();
    text.push_str(" unit=");
    text.push_str(name.as_str());
    text.push_str(" hit=");
    text.push_str(hit);
    text.push_str(" result=");
    text.push_str(match status { Some(value) => value, None => "missing" });
    text.push_str(" outputs_match=");
    text.push_str(if row.2 { "true\n" } else { "false\n" });
    text
}

/// A missing job and a job with a non-string status both have no display
/// value. A present job supplies its own result, even for an unknown state.
pub(crate) fn projected_line<'data,V,Status>(
    jobs:&'data BTreeMap<String,V>, name:&String, row:Row, status:Status,
) -> (line:String)
    where Status:FnOnce(&'data V) -> Option<&'data str>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs),
        forall|k:String| #[trigger] jobs@.contains_key(k) && k@ == name@ ==> status.requires((&jobs@[k],)),
    ensures if key_texts(jobs@).contains(name@) {
        exists|k:String,value:Option<&'data str>| #[trigger] jobs@.contains_key(k) && k@ == name@
            && #[trigger] status.ensures((&jobs@[k],),value) && line@ == line_text(name,row,value)
    } else { line@ == line_text(name,row,None) },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let result = match jobs.get(name) {
        None => None,
        Some(job) => status(job),
    };
    job_line(name,row,result)
}

pub(crate) open spec fn mapped_report(
    p:&Policy, result:Result<(u8,String),JobError>, out:Result<(u8,String),String>,
) -> bool {
    match result {
        Ok(report) => out == Ok::<_,String>(report),
        Err(JobError::Observation(ObservationError::InvalidResult(name))) =>
            out matches Err(e) && e@ == "NEEDS job "@ + name@ + " has no valid result"@,
        Err(JobError::Observation(ObservationError::MissingDetector)) =>
            out matches Err(e) && e@ == "missing detector "@ + p.detector@,
        Err(JobError::Selection(error)) => out == Err::<(u8,String),_>(error),
        Err(JobError::Conflict(error)) => out == Err::<(u8,String),_>(error),
    }
}

pub(crate) fn job_report(p:&Policy, result:Result<(u8,String),JobError>) -> (out:Result<(u8,String),String>)
    ensures mapped_report(p,result,out),
{
    match result {
        Ok(report) => Ok(report),
        Err(JobError::Observation(ObservationError::InvalidResult(name))) => {
            let mut text = "NEEDS job ".to_string();
            text.push_str(name.as_str());
            text.push_str(" has no valid result");
            Err(text)
        },
        Err(JobError::Observation(ObservationError::MissingDetector)) => {
            let mut text = "missing detector ".to_string();
            text.push_str(p.detector.as_str());
            Err(text)
        },
        Err(JobError::Selection(error)) | Err(JobError::Conflict(error)) => Err(error),
    }
}

/// Map the result of these observations, with the same policy and selection.
/// No native decision may reinterpret an observation error as a missing job.
pub(crate) fn evaluate_decoded<'data,V,T,Read,Parse,Format,Red>(
    p: &Policy, needs: &'data BTreeMap<String,V>, input: Option<&str>,
    read: Read, parse: Parse, format: Format, red: Red,
) -> (out:Result<(u8,String),String>)
    where T: Fn(&String) -> Option<&'data str>, Read: Fn(&'data V) -> (Option<&'data str>,T),
        Parse: FnOnce(&str) -> Result<BTreeMap<String,bool>,String>,
        Format: Fn(&String,Row) -> String, Red: FnOnce(&String) -> String,
    requires evaluation_inputs(p,needs,input,read,parse,format,red),
    ensures exists|entries:Seq<(&'data String,&'data V)>,end:int,trace:Seq<Map<String,Job<T>>>,
            observed:Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'data>>,
            result:Result<(u8,String),JobError<'data>>|
        #[trigger] observed_jobs(p,needs@,read,entries,end,trace,observed)
        && delivered(p,input,parse,format,red,observed,result)
        && #[trigger] mapped_report(p,result,out),
{
    let result = evaluate_jobs(p,needs,input,read,parse,format,red);
    job_report(p,result)
}

}

#[cfg(not(verus_keep_ghost))]
pub use native::{check, evaluate};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{evaluate_decoded, evaluate_documents, projected_line};
    use crate::codec;
    use serde_json::Value;
    use std::collections::BTreeMap;

    // verus-boundary bf431dd7a90720c8e73ec7887c9a29692f3690e57a371a78d3787abc2a48e14e Read the JSON result and expose borrowed output fields as optional strings.
    fn observe<'a>(job: &'a Value) -> (Option<&'a str>, impl Fn(&String) -> Option<&'a str> + 'a) {
        let fields = &job["outputs"];
        (job["result"].as_str(), move |key: &String| {
            fields.get(key).and_then(Value::as_str)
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

    // verus-boundary 3e31c695a31bc2342c7f0d775c6fa9951ec9d13fd021cbe8083c5bf76d963579 Supply JSON decoders, borrowed field projections and the JSON rendering of the detector result.
    pub fn evaluate(
        policy: &str,
        needs: &str,
        selection: Option<&str>,
    ) -> Result<(u8, String), String> {
        evaluate_documents(
            policy,
            needs,
            selection,
            |raw| codec::decode(raw.as_bytes()),
            |raw| codec::decode::<BTreeMap<String, Value>>(raw.as_bytes()),
            |p, jobs, input| {
                evaluate_decoded(
                    p,
                    jobs,
                    input,
                    observe,
                    |raw| codec::decode(raw.as_bytes()),
                    |name, row| projected_line(jobs, name, row, |job| job["result"].as_str()),
                    |name| format!("CI_REQUIRED_RED {} result={}\n", name, jobs[name]["result"]),
                )
            },
        )
    }
}
