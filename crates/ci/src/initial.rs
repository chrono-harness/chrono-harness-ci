//! The optional initial inventory embedded in an offline workflow projection.
use super::cache_action;
#[cfg(not(verus_keep_ghost))]
use crate::files::relative_path;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv, increasing_seq};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{cmp::OrdSpec, iter::IteratorSpec};
use vstd::string::StringExecFns;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn judge_input(id:bool,unique:bool,selector:&str,inventory:bool,distinct:bool)
    -> (result:Result<(),&'static str>)
    ensures (result is Ok) == (id && unique && selector@ == "every-initial"@ && inventory && distinct),
        result is Err ==> result->Err_0@ == if !id || !unique { "duplicate/empty judge ID"@ }
        else if selector@ != "every-initial"@ || !inventory { "unsupported judge transport selection/mode"@ }
        else { "duplicate predecessor"@ },
{
    if !id || !unique { return Err("duplicate/empty judge ID"); }
    if selector != "every-initial" || !inventory { return Err("unsupported judge transport selection/mode"); }
    if !distinct { return Err("duplicate predecessor"); }
    Ok(())
}

pub fn inventory_header(schema: &str, host_path: bool, timeout: u64, limit: usize) -> (valid: bool)
    ensures valid == (schema@ == "chrono-initial-check/v2"@ && host_path && timeout > 0 && 1 <= limit <= 67108864),
{
    str::eq(schema,"chrono-initial-check/v2") && host_path && timeout > 0
        && limit > 0 && limit <= 67108864
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct Profile {
    pub schema: String,
    pub host_config: String,
    pub judges: Vec<Binding>,
    pub timeout_seconds: u64,
    pub stdout_limit_bytes: usize,
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct Binding {
    pub id: String,
    pub executable: String,
    pub argv: Vec<String>,
    pub selector: String,
    pub after: Vec<String>,
    pub modes: Vec<String>,
}

pub(crate) type Pending<'a> = BTreeMap<&'a String, (&'a Vec<String>,usize)>;
#[cfg(verus_keep_ghost)]
pub(crate) type Graph<'a> = Map<&'a String, (&'a Vec<String>,usize)>;

pub(crate) open spec fn contains(graph: Graph, name: &String) -> bool {
    graph.dom().map(|id: &String| id@).contains(name@)
}

spec fn unique(names: Seq<String>) -> bool {
    forall|i:int| 0 <= i < names.len() ==>
        !names.take(i).map_values(|s:String| s@).to_set().contains(#[trigger] names[i]@)
}

fn distinct(names: &[String]) -> (ok: bool)
    requires vstd::laws_cmp::obeys_cmp::<&String>(),
    ensures ok == unique(names@),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    let mut seen = BTreeSet::new();
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(), btree_set_inv(&seen),
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            seen.deep_view() == names@.take(i as int).map_values(|s:String| s@).to_set(),
            forall|j:int| 0 <= j < i ==>
                !names@.take(j).map_values(|s:String| s@).to_set().contains(#[trigger] names@[j]@),
        decreases names.len()-i,
    {
        let id = &names[i];
        if !seen.insert(id) { assert(!unique(names@)); return false; }
        proof {
            let a = names@.take(i as int).map_values(|s:String| s@);
            let b = names@.take(i+1).map_values(|s:String| s@);
            assert(b =~= a.push(id@));
            a.lemma_push_to_set_commute(id@);
        }
        i += 1;
    }
    true
}

pub(crate) open spec fn all_edges(graph: Graph, after: Seq<String>, present: bool) -> bool {
    forall|j:int| 0 <= j < after.len() ==> #[trigger] contains(graph, &after[j]) == present
}

/// Before elimination every predecessor must exist. During elimination none may remain.
pub(crate) fn first_mismatch<'a>(pending: &Pending, after: &'a [String], present: bool) -> (bad: Option<&'a String>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(pending),
    ensures match bad {
        None => all_edges(pending@,after@,present),
        Some(id) => exists|i:int| 0 <= i < after.len() && id == &after@[i]
            && #[trigger] contains(pending@,&after@[i]) != present
            && forall|j:int| 0 <= j < i ==> #[trigger] contains(pending@,&after@[j]) == present,
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    let mut i = 0;
    while i < after.len()
        invariant i <= after.len(), btree_map_inv(pending),
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            forall|j:int| 0 <= j < i ==> #[trigger] contains(pending@,&after@[j]) == present,
        decreases after.len()-i,
    {
        let id = &after[i];
        let found = pending.contains_key(&id);
        assert(found == contains(pending@,id));
        if found != present { return Some(id); }
        i += 1;
    }
    None
}

#[cfg(verus_keep_ghost)]
pub(crate) type Entry<'a,'b> = (&'b &'a String, &'b (&'a Vec<String>,usize));

pub(crate) open spec fn ordered(graph: Graph, rows: Seq<Entry>) -> bool {
    &&& rows.len() == graph.dom().len()
    &&& rows.unref().to_set() == graph.kv_pairs()
    &&& rows.no_duplicates()
    &&& increasing_seq(rows.map_values(|row: Entry| *row.0))
}

pub(crate) open spec fn scan(graph: Graph, rows: Seq<Entry>, i:int, id:Option<&String>) -> bool {
    ordered(graph,rows) && 0 <= i <= rows.len()
        && (forall|j:int| 0 <= j < i ==> !#[trigger] all_edges(graph, rows[j].1.0@, false))
        && if i == rows.len() { id is None }
           else { id == Some(*rows[i].0) && all_edges(graph, rows[i].1.0@, false) }
}

pub(crate) open spec fn chosen(graph: Graph, id: Option<&String>) -> bool {
    exists|rows:Seq<Entry>, i:int| #[trigger] scan(graph,rows,i,id)
}

fn next_ready<'a>(pending: &Pending<'a>) -> (id: Option<&'a String>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(pending),
    ensures chosen(pending@,id), id is Some ==> pending@.contains_key(id.unwrap()),
{
    let mut iter = pending.iter();
    let ghost rows = iter.remaining();
    let ghost mut i = 0int;
    loop
        invariant btree_map_inv(pending), vstd::laws_cmp::obeys_cmp::<&String>(),
            ordered(pending@,rows), 0 <= i <= rows.len(), iter.remaining() == rows.skip(i),
            forall|j:int| 0 <= j < i ==> !#[trigger] all_edges(pending@, rows[j].1.0@, false),
        decreases iter.remaining().len(),
    {
        let (id,after) = match iter.next() {
            None => { assert(scan(pending@,rows,i,None)); return None; },
            Some(row) => row,
        };
        assert(rows[i] == (id,after));
        if first_mismatch(pending,after.0,false).is_none() {
            assert(rows.unref()[i] == (*id,*after));
            assert(pending@.kv_pairs().contains((*id,*after)));
            assert(scan(pending@,rows,i,Some(*id)));
            return Some(*id);
        }
        proof {
            assert(!all_edges(pending@, rows[i].1.0@, false));
            i = i + 1;
            assert(iter.remaining() =~= rows.skip(i));
        }
    }
}

/// Both consumers remove the same first ready entry. Keep the original position
/// with its edges so full governance can return the original binding.
pub(crate) fn take_ready<'a>(pending:&mut Pending<'a>) -> (out:Option<(&'a String,usize)>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(old(pending)),
    ensures btree_map_inv(final(pending)), match out {
        None => chosen(old(pending)@,None) && *final(pending) == *old(pending),
        Some((id,pos)) => chosen(old(pending)@,Some(id)) && old(pending)@.contains_key(id)
            && pos == old(pending)@[id].1 && final(pending)@ == old(pending)@.remove(id)
            && final(pending)@.dom().len() + 1 == old(pending)@.dom().len(),
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    let id = next_ready(pending)?;
    let ghost before = pending@;
    let removed = pending.remove(&id);
    proof {
        assert(removed is Some);
        let stored = choose|k:&String| before.contains_key(k) && id.cmp_spec(&k) is Equal && pending@ == before.remove(k);
        assert(stored == id);
        assert(pending@ == before.remove(id));
    }
    Some((id,removed.unwrap().1))
}

spec fn step(graph: Graph, rest: Graph) -> bool {
    exists|id:&String| graph.contains_key(id) && chosen(graph,Some(id)) && rest == graph.remove(id)
}

spec fn reduction(graph: Graph, trace: Seq<Graph>, remaining: Graph) -> bool {
    &&& trace.len() > 0 && trace[0] == graph && trace.last() == remaining
    &&& forall|i:int| 0 <= i < trace.len()-1 ==> #[trigger] step(trace[i],trace[i+1])
}

spec fn reduced(graph: Graph, result: Result<(),String>) -> bool {
    exists|trace:Seq<Graph>| #[trigger] reduction(graph,trace,trace.last())
        && if trace.last().dom().len() == 0 { result is Ok }
           else { chosen(trace.last(),None)
                && (result matches Err(e) && e@ == "judge dependency cycle"@) }
}

fn eliminate(initial: Pending) -> (out: Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(&initial),
    ensures reduced(initial@,out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut pending = initial;
    let ghost start = initial@;
    let ghost mut trace = seq![start];
    while pending.len() > 0
        invariant btree_map_inv(&pending), vstd::laws_cmp::obeys_cmp::<&String>(),
            start == initial@, reduction(start,trace,pending@),
        decreases pending@.dom().len(),
    {
        let ghost before = pending@;
        match take_ready(&mut pending) {
            Some(_) => (),
            None => {
                assert(reduction(start,trace,trace.last()));
                let result = Err("judge dependency cycle".to_string());
                assert(trace.last().dom().len() > 0);
                assert(chosen(trace.last(),None));
                assert(reduced(start,result));
                return result;
            },
        };
        proof {
            assert(step(before,pending@));
            trace = trace.push(pending@);
        }
    }
    assert(reduction(start,trace,trace.last()));
    Ok(())
}

spec fn row_error(graph: Graph, row: Binding) -> Option<Seq<char>> {
    if row.id@ == ""@ || contains(graph,&row.id) { Some("duplicate/empty judge ID"@) }
    else if row.selector@ != "every-initial"@ || row.modes.len() != 1 || row.modes[0]@ != "inventory"@ {
        Some("unsupported judge transport selection/mode"@)
    } else if !unique(row.after@) { Some("duplicate predecessor"@) } else { None }
}

#[verifier::prophetic]
spec fn accepted<'a,F: Fn(&'a String)->Option<String>>(
    check:F, graph:Graph, row:&'a Binding, pos:usize, next:Graph,
) -> bool {
    &&& check.ensures((&row.executable,),None)
    &&& row_error(graph,*row) is None
    &&& next == graph.insert(&row.id,(&row.after,pos))
}

#[verifier::prophetic]
spec fn registration<'a,F: Fn(&'a String)->Option<String>>(
    check:F, judges:&'a Vec<Binding>, trace:Seq<Graph>, end:int,
) -> bool {
    &&& 0 <= end <= judges.len()
    &&& trace.len() == end+1 && trace[0] == Map::empty()
    &&& forall|i:int| 0 <= i < end ==>
        #[trigger] accepted(check,trace[i],&judges[i],i as usize,trace[i+1])
}

#[verifier::prophetic]
spec fn built<'a,F: Fn(&'a String)->Option<String>>(
    check:F, judges:&'a Vec<Binding>, result:Result<Pending<'a>,String>,
) -> bool {
    exists|trace:Seq<Graph>,end:int| #[trigger] registration(check,judges,trace,end) && match result {
        Ok(graph) => end == judges.len() && graph@ == trace[end] && btree_map_inv(&graph),
        Err(e) => end < judges.len() && {
            let row = &judges[end];
            check.ensures((&row.executable,),Some(e)) || (check.ensures((&row.executable,),None)
                && row_error(trace[end],*row) == Some(e@))
        },
    }
}

fn register<'a,F: Fn(&'a String)->Option<String>>(judges:&'a Vec<Binding>, check:&F)
    -> (result:Result<Pending<'a>,String>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(),
        forall|i:int| 0 <= i < judges.len() ==> check.requires((&judges[i].executable,)),
    ensures built(*check,judges,result),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    let mut pending = BTreeMap::new();
    let ghost mut trace = seq![pending@];
    let mut i = 0;
    while i < judges.len()
        invariant registration(*check,judges,trace,i as int), trace[i as int] == pending@,
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
            btree_map_inv(&pending),
            forall|j:int| 0 <= j < judges.len() ==> check.requires((&judges[j].executable,)),
        decreases judges.len()-i,
    {
        let row = &judges[i];
        let path = (*check)(&row.executable);
        assert((*check).ensures((&row.executable,),path));
        if let Some(e) = path { return Err(e); }
        assert((*check).ensures((&row.executable,),None));
        let fresh = pending.insert(&row.id,(&row.after,i)).is_none();
        assert(fresh == !contains(trace[i as int],&row.id));
        let inventory = row.modes.len() == 1 && row.modes[0].as_str() == "inventory";
        if let Err(e) = judge_input(row.id.as_str() != "", fresh, row.selector.as_str(),
            inventory, distinct(&row.after)) {
            assert(row_error(trace[i as int],*row) == Some(e@));
            return Err(e.to_string());
        }
        proof {
            assert(row_error(trace[i as int],*row) is None);
            assert(pending@ == trace[i as int].insert(&row.id,(&row.after,i)));
            assert(accepted(*check,trace[i as int],row,i,pending@));
            trace = trace.push(pending@);
        }
        i += 1;
    }
    Ok(pending)
}

spec fn complete(rows: Seq<Binding>, graph: Graph, end:int) -> bool {
    forall|j:int| 0 <= j < end ==> #[trigger] all_edges(graph,rows[j].after@,true)
}

spec fn missing(rows: Seq<Binding>, graph: Graph, i:int, k:int, e:String) -> bool {
    &&& 0 <= i < rows.len() && complete(rows,graph,i)
    &&& 0 <= k < rows[i].after.len()
    &&& forall|j:int| 0 <= j < k ==> #[trigger] contains(graph,&rows[i].after[j])
    &&& !contains(graph,&rows[i].after[k])
    &&& e@ == "missing predecessor "@ + rows[i].after[k]@
}

spec fn dependency_result(rows: Seq<Binding>, graph: Graph, result: Result<(),String>) -> bool {
    if rows.len() == 0 { result matches Err(e) && e@ == "no configured judges"@ }
    else {
        ||| exists|i:int,k:int,e:String| #[trigger] missing(rows,graph,i,k,e) && result == Err::<(),String>(e)
        ||| complete(rows,graph,rows.len() as int) && reduced(graph,result)
    }
}

fn dependencies(judges: &[Binding], pending: Pending) -> (result: Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(&pending),
    ensures dependency_result(judges@,pending@,result),
{
    if judges.len() == 0 { return Err("no configured judges".to_string()); }
    let mut i = 0;
    while i < judges.len()
        invariant 0 < judges.len(), i <= judges.len(), complete(judges@,pending@,i as int),
            vstd::laws_cmp::obeys_cmp::<&String>(), btree_map_inv(&pending),
        decreases judges.len()-i,
    {
        let after = &judges[i].after;
        if let Some(id) = first_mismatch(&pending,after,true) {
            let error = String::from_str("missing predecessor ").concat(id.as_str());
            proof {
                let k = choose|k:int| 0 <= k < after.len() && id == &after@[k]
                    && !#[trigger] contains(pending@,&after@[k])
                    && forall|j:int| 0 <= j < k ==> #[trigger] contains(pending@,&after@[j]);
                assert(missing(judges@,pending@,i as int,k,error));
                assert(dependency_result(judges@,pending@,Err(error)));
            }
            return Err(error);
        }
        i += 1;
    }
    eliminate(pending)
}

spec fn header(p:&Profile) -> bool {
    &&& p.schema@ == "chrono-initial-check/v2"@
    &&& cache_action::path_part(vstd::utf8::encode_utf8(p.host_config@),0,".chrono-harness/".spec_bytes())
    &&& p.timeout_seconds > 0 && 1 <= p.stdout_limit_bytes <= 67108864
}

#[verifier::prophetic]
spec fn validation<'a,F:Fn(&'a String)->Option<String>>(
    p:&'a Profile, check:F, result:Result<(),String>,
) -> bool {
    ||| result matches Err(e) && check.ensures((&p.host_config,),Some(e))
    ||| check.ensures((&p.host_config,),None) && if !header(p) {
        result matches Err(e) && e@ == "invalid initial profile/config/limits"@
    } else {
        ||| result matches Err(e) && built(check,&p.judges,Err(e))
        ||| exists|graph:Pending| #[trigger] built(check,&p.judges,Ok(graph))
            && dependency_result(p.judges@,graph@,result)
    }
}

impl Profile {
    fn validate_with<'a,F:Fn(&'a String)->Option<String>>(&'a self, check:F)
        -> (result:Result<(),String>)
        requires vstd::laws_cmp::obeys_cmp::<&String>(),
            check.requires((&self.host_config,)),
            forall|i:int| 0 <= i < self.judges.len() ==> check.requires((&self.judges[i].executable,)),
        ensures validation(self,check,result),
    {
        if let Some(e) = check(&self.host_config) { return Err(e); }
        let host = cache_action::has_part(self.host_config.as_str().as_bytes(),0,".chrono-harness/".as_bytes());
        if !inventory_header(self.schema.as_str(),host,self.timeout_seconds,self.stdout_limit_bytes) {
            return Err("invalid initial profile/config/limits".to_string());
        }
        let pending = match register(&self.judges,&check) {
            Ok(graph) => graph,
            Err(e) => return Err(e),
        };
        dependencies(&self.judges,pending)
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl Profile {
    // verus-boundary 59cee75583a2b68eb0322d766b2d98d9c984249a62915341d53de5d70e63919e Supplies relative_path and its native path diagnostic to validate_with.
    pub fn validate(&self) -> Result<(), String> {
        self.validate_with(|path| relative_path(path).err())
    }
}
