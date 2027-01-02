//! libtest 清单判断的同源 Verus 定义。
#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
#[path = "inventory.rs"]
pub mod inventory_output;

use std::collections::{BTreeMap, BTreeSet};
use vstd::view::DeepView;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_wf, btree_set_inv, btree_set_wf};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

pub open spec fn binary_hash_suffix(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==> (
        (48 <= #[trigger] bytes[i] && bytes[i] <= 57)
            || (97 <= bytes[i] && bytes[i] <= 102)
    )
}

/// Cargo 二进制后缀必须是非空的小写十六进制串。
pub fn valid_binary_hash_suffix(bytes: &[u8]) -> (valid: bool)
    ensures valid == binary_hash_suffix(bytes@),
{
    if bytes.is_empty() { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant 0 <= i <= bytes.len(), bytes.len() > 0,
            forall|j: int| 0 <= j < i ==> (
                (48 <= #[trigger] bytes@[j] && bytes@[j] <= 57)
                    || (97 <= bytes@[j] && bytes@[j] <= 102)
            ),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        if !((48 <= byte && byte <= 57) || (97 <= byte && byte <= 102)) {
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn same_names(first: Seq<String>, second: Seq<String>) -> bool {
    first.len() == second.len()
        && forall|i: int| 0 <= i < first.len() ==> first[i]@ == second[i]@
}

pub fn same_name_sequence(first: &[String], second: &[String]) -> (same: bool)
    ensures same == same_names(first@, second@),
{
    if first.len() != second.len() { return false; }
    let mut i = 0;
    while i < first.len()
        invariant first.len() == second.len(), i <= first.len(),
            forall|j: int| 0 <= j < i ==> first@[j]@ == second@[j]@,
        decreases first.len() - i,
    {
        if !str::eq(first[i].as_str(), second[i].as_str()) { return false; }
        i += 1;
    }
    true
}

pub open spec fn suite_counts_valid(
    tests: nat, benches: nat, names: nat, distinct_names: nat,
) -> bool {
    benches == 0 && tests == names && distinct_names == names
}

pub fn valid_suite_counts(
    tests: usize, benches: usize, names: usize, distinct_names: usize,
) -> (valid: bool)
    ensures valid == suite_counts_valid(tests as nat, benches as nat, names as nat, distinct_names as nat),
{
    benches == 0 && tests == names && distinct_names == names
}

pub open spec fn complete_listing(names_empty: bool, suites: nat, binaries: nat) -> bool {
    names_empty && suites == binaries
}

pub fn valid_complete_listing(names_empty: bool, suites: usize, binaries: usize) -> (valid: bool)
    ensures valid == complete_listing(names_empty, suites as nat, binaries as nat),
{
    names_empty && suites == binaries
}

}

verus! {

pub fn inventory_members_empty<K>(members: &BTreeSet<K>) -> (empty: bool)
    ensures empty == members@.is_empty(),
{
    members.is_empty()
}

pub open spec fn nonempty_inventory<K, V>(
    complete: Set<V>, groups: Map<K, BTreeSet<V>>,
) -> bool {
    !complete.is_empty() && !groups.dom().is_empty()
        && forall|key: K| #[trigger] groups.contains_key(key) ==> !groups[key]@.is_empty()
}

pub fn inventory_groups_nonempty<K: Ord, V>(
    complete: &BTreeSet<V>, groups: &BTreeMap<K, BTreeSet<V>>,
) -> (valid: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), btree_map_wf(groups),
    ensures valid == nonempty_inventory(complete@, groups@),
{
    if complete.is_empty() || groups.is_empty() { return false; }
    let mut remaining = groups.iter();
    let ghost rows = remaining.remaining();
    let ghost entries = rows.unref();
    let ghost mut position = 0int;
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<K>(),
            !complete@.is_empty(), !groups@.dom().is_empty(),
            entries.to_set() == groups@.kv_pairs(),
            entries == rows.unref(),
            rows.len() == entries.len(),
            remaining.remaining() == rows.skip(position),
            0 <= position <= entries.len(),
            forall|i: int| 0 <= i < position
                ==> !entries[i].1@.is_empty(),
        decreases entries.len() - position + 1,
    {
        let (key, group) = match remaining.next() {
            Some(pair) => {
                proof {
                    rows.lemma_seq_skip_skip(position);
                    position = position + 1;
                    assert(remaining.remaining() =~= rows.skip(position));
                }
                pair
            },
            None => {
                assert forall|key: K| #[trigger] groups@.contains_key(key)
                    implies !groups@[key]@.is_empty() by {
                    assert(groups@.kv_pairs().contains((key, groups@[key])));
                    assert(entries.to_set().contains((key, groups@[key])));
                    let at = choose|i: int| 0 <= i < entries.len()
                        && entries[i] == (key, groups@[key]);
                }
                return true;
            },
        };
        if group.is_empty() {
            assert(entries[position - 1] == (*key, *group));
            assert(entries.to_set().contains(entries[position - 1]));
            assert(groups@.contains_pair(*key, *group));
            return false;
        }
    }
}

pub proof fn string_comparison_uses_text()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
    ensures vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
{
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
}

proof fn mapped_count<A, B>(items: Set<A>, project: spec_fn(A) -> B)
    requires forall|a: A, b: A| items.contains(a) && items.contains(b) &&
        #[trigger] project(a) == #[trigger] project(b) ==> a == b,
    ensures items.map(project).len() == items.len(),
    decreases items.len(),
{
    if items.is_empty() {
        assert(items.map(project) =~= Set::<B>::empty());
    } else {
        let item = items.choose();
        let rest = items.remove(item);
        mapped_count(rest, project);
        assert(rest.insert(item) =~= items);
        rest.lemma_set_map_insert_commute(item, project);
        assert(!rest.map(project).contains(project(item)));
    }
}

pub(crate) proof fn member_count<K: Ord + DeepView>(items: &BTreeSet<K>)
    requires vstd::laws_cmp::obeys_cmp_deep_eq::<K>(), btree_set_inv(items),
    ensures items.deep_view().len() == items@.len(),
{
    mapped_count(items@, |item: K| item.deep_view());
}

pub fn disjoint_inventory_members<K: Ord + DeepView>(
    first: &BTreeSet<K>, second: &BTreeSet<K>,
) -> (disjoint: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(first), btree_set_wf(second),
    ensures disjoint == first.deep_view().disjoint(second.deep_view()),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_contains_ensures_if_obeys_cmp_deep_eq;
    let mut remaining = second.iter();
    let ghost rows = remaining.remaining();
    let ghost entries = rows.unref();
    let ghost mut position = 0int;
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
            btree_set_inv(first),
            entries.to_set() == second@,
            entries == rows.unref(),
            rows.len() == entries.len(),
            remaining.remaining() == rows.skip(position),
            0 <= position <= entries.len(),
            forall|i: int| 0 <= i < position
                ==> !first.deep_view().contains(entries[i].deep_view()),
        decreases entries.len() - position + 1,
    {
        let item = match remaining.next() {
            Some(item) => {
                proof {
                    rows.lemma_seq_skip_skip(position);
                    position = position + 1;
                    assert(remaining.remaining() =~= rows.skip(position));
                }
                item
            },
            None => {
                assert forall|name: K::V| #[trigger] second.deep_view().contains(name)
                    implies !first.deep_view().contains(name) by {
                    let item = choose|item: K| second@.contains(item) && item.deep_view() == name;
                    let at = choose|i: int| 0 <= i < entries.len()
                        && entries[i] == item;
                }
                return true;
            },
        };
        if first.contains(item) {
            assert(entries[position - 1] == *item);
            assert(entries.to_set().contains(*item));
            assert(second.deep_view().contains(item.deep_view()));
            return false;
        }
    }
}

/// 冲突时保持原累积集合；成功时恰好并入当前组，不丢失或制造名称。
pub fn merge_disjoint_inventory_group(
    union: &mut BTreeSet<String>, group: &BTreeSet<String>,
) -> (merged: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_set_inv(old(union)), btree_set_inv(group),
    ensures
        btree_set_inv(final(union)),
        merged == old(union).deep_view().disjoint(group.deep_view()),
        final(union)@ == if merged { old(union)@.union(group@) } else { old(union)@ },
{
    proof { string_comparison_uses_text(); }
    if !disjoint_inventory_members(union, group) { return false; }
    let ghost initial = union@;
    let mut remaining = group.iter();
    let ghost rows = remaining.remaining();
    let ghost entries = rows.unref();
    let ghost mut position = 0int;
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(),
            btree_set_inv(union), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            initial == old(union)@,
            initial.map(|name: String| name@).disjoint(group.deep_view()),
            btree_set_inv(group),
            entries.to_set() == group@, entries.no_duplicates(),
            entries == rows.unref(),
            rows.len() == entries.len(),
            remaining.remaining() == rows.skip(position),
            0 <= position <= entries.len(),
            union@ == initial.union(entries.take(position).to_set()),
        decreases entries.len() - position + 1,
    {
        let ghost previous_position = position;
        let item = match remaining.next() {
            Some(item) => {
                proof {
                    rows.lemma_seq_skip_skip(position);
                    position = position + 1;
                    assert(remaining.remaining() =~= rows.skip(position));
                }
                item
            },
            None => {
                assert(entries.take(position) =~= entries);
                assert(union@ =~= initial.union(group@));
                return true;
            },
        };
        proof {
            assert(entries[previous_position] == *item);
            assert(group@.contains(*item)) by { assert(entries.to_set().contains(*item)); }
            assert forall|stored: String| #[trigger] union@.contains(stored)
                implies !(item.cmp_spec(&stored) is Equal) by {
                if item.cmp_spec(&stored) is Equal {
                    assert(stored@ == item@);
                    if initial.contains(stored) {
                        assert(initial.map(|name: String| name@).contains(item@));
                        assert(group.deep_view().contains(item@));
                    } else {
                        let index = choose|i: int| 0 <= i < previous_position && entries[i] == stored;
                        assert(group@.contains(stored));
                        assert(entries[previous_position] != entries[index]);
                    }
                }
            }
        }
        union.insert(item.clone());
        proof {
            entries.lemma_take_succ_push(previous_position);
            entries.take(previous_position).lemma_push_to_set_commute(*item);
            assert(entries.take(position).to_set()
                =~= entries.take(previous_position).to_set().insert(*item));
            assert(union@ =~= initial.union(entries.take(position).to_set()));
        }
    }
}

pub fn same_inventory_members<K: Ord + DeepView>(
    first: &BTreeSet<K>, second: &BTreeSet<K>,
) -> (same: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(first), btree_set_inv(second),
    ensures same == (first.deep_view() == second.deep_view()),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_contains_ensures_if_obeys_cmp_deep_eq;
    proof { member_count(first); member_count(second); }
    if first.len() != second.len() { return false; }
    let mut remaining = first.iter();
    let ghost rows = remaining.remaining();
    let ghost entries = rows.unref();
    let ghost mut position = 0int;
    let _second_items = second.iter();
    assert(_second_items.remaining().unref().to_set() == second@);
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
            btree_set_inv(second),
            first.deep_view().len() == second.deep_view().len(),
            entries.to_set() == first@,
            entries == rows.unref(),
            rows.len() == entries.len(),
            remaining.remaining() == rows.skip(position),
            0 <= position <= entries.len(),
            forall|i: int| 0 <= i < position
                ==> second.deep_view().contains(entries[i].deep_view()),
        decreases entries.len() - position + 1,
    {
        let item = match remaining.next() {
            Some(item) => {
                proof {
                    rows.lemma_seq_skip_skip(position);
                    position = position + 1;
                    assert(remaining.remaining() =~= rows.skip(position));
                }
                item
            },
            None => {
                assert forall|name: K::V| #[trigger] first.deep_view().contains(name)
                    implies second.deep_view().contains(name) by {
                    let item = choose|item: K| first@.contains(item) && item.deep_view() == name;
                    let at = choose|i: int| 0 <= i < entries.len()
                        && entries[i] == item;
                }
                proof { vstd::set_lib::lemma_subset_equality(first.deep_view(), second.deep_view()); }
                return true;
            },
        };
        if !second.contains(item) {
            assert(entries[position - 1] == *item);
            assert(entries.to_set().contains(*item));
            assert(first.deep_view().contains(item.deep_view()));
            return false;
        }
    }
}

}

verus! {

pub enum InventoryPartitionDecision<'a> {
    Ignored,
    Empty,
    Overlap(&'a String),
    Difference(BTreeSet<String>),
    Complete,
}

pub open spec fn inventory_prefix_members(
    entries: Seq<(String, BTreeSet<String>)>, end: int,
) -> Set<String> {
    entries.take(end).to_set().map(|pair: (String, BTreeSet<String>)| pair.1@).flatten()
}

pub open spec fn inventory_all_members(groups: Map<String, BTreeSet<String>>) -> Set<String> {
    groups.dom().map(|id: String| groups[id]@).flatten()
}

pub open spec fn member_texts(names: Set<String>) -> Set<Seq<char>> {
    names.map(|name: String| name.deep_view())
}

pub broadcast proof fn prefix_contains_name(
    entries: Seq<(String, BTreeSet<String>)>, end: int, name: String,
)
    requires 0 <= end <= entries.len(),
    ensures #[trigger] inventory_prefix_members(entries, end).contains(name)
        <==> exists|i: int| 0 <= i < end && #[trigger] entries[i].1@.contains(name),
{
    let pairs = entries.take(end).to_set();
    let project = |pair: (String, BTreeSet<String>)| pair.1@;
    let sets = pairs.map(project);
    sets.lemma_flatten_contains(name);
    if exists|i: int| 0 <= i < end && #[trigger] entries[i].1@.contains(name) {
        let i = choose|i: int| 0 <= i < end && entries[i].1@.contains(name);
        assert(entries.take(end)[i] == entries[i]);
        assert(pairs.contains(entries[i]));
        pairs.lemma_map_contains(project, entries[i].1@);
        assert(sets.contains(entries[i].1@));
    } else if sets.flatten().contains(name) {
        let group = choose|g: Set<String>| sets.contains(g) && g.contains(name);
        pairs.lemma_map_contains(project, group);
        let pair = choose|row: (String, BTreeSet<String>)| pairs.contains(row) && project(row) == group;
        let i = entries.take(end).lemma_contains_to_index(pair);
        assert(entries[i] == pair);
    }
}

pub broadcast proof fn all_contains_name(groups: Map<String, BTreeSet<String>>, name: String)
    ensures #[trigger] inventory_all_members(groups).contains(name)
        <==> exists|id: String| groups.contains_key(id) && #[trigger] groups[id]@.contains(name),
{
    let project = |id: String| groups[id]@;
    let sets = groups.dom().map(project);
    sets.lemma_flatten_contains(name);
    if exists|id: String| groups.contains_key(id) && #[trigger] groups[id]@.contains(name) {
        let id = choose|id: String| groups.contains_key(id) && groups[id]@.contains(name);
        groups.dom().lemma_map_contains(project, groups[id]@);
        assert(sets.contains(groups[id]@));
    } else if sets.flatten().contains(name) {
        let group = choose|g: Set<String>| sets.contains(g) && g.contains(name);
        groups.dom().lemma_map_contains(project, group);
        let id = choose|key: String| groups.contains_key(key) && project(key) == group;
        assert(groups[id]@.contains(name));
    }
}

pub broadcast group group_inventory_names { prefix_contains_name, all_contains_name }

pub open spec fn inventory_overlapping_group(
    groups: Map<String, BTreeSet<String>>, id: String,
) -> bool {
    groups.contains_key(id) && exists|prior: String|
        groups.contains_key(prior) && prior != id
            && !groups[prior].deep_view().disjoint(#[trigger] groups[id].deep_view())
}

pub open spec fn inventory_groups_disjoint(groups: Map<String, BTreeSet<String>>) -> bool {
    forall|first: String, second: String|
        groups.contains_key(first) && groups.contains_key(second) && first != second
            ==> #[trigger] groups[first].deep_view().disjoint(groups[second].deep_view())
}

pub open spec fn inventory_prefix_disjoint(
    entries: Seq<(String, BTreeSet<String>)>, end: int,
) -> bool {
    forall|i: int| 0 <= i < end ==>
        member_texts(inventory_prefix_members(entries, i)).disjoint(#[trigger] entries[i].1.deep_view())
}

pub open spec fn inventory_ordered_groups(
    entries: Seq<(String, BTreeSet<String>)>, groups: Map<String, BTreeSet<String>>,
) -> bool {
    entries.to_set() == groups.kv_pairs()
        && entries.no_duplicates()
        && vstd::std_specs::btree::increasing_seq(
            entries.map(|i: int, pair: (String, BTreeSet<String>)| pair.0))
}

pub open spec fn result_partition_decision(
    complete: Set<String>, groups: Map<String, BTreeSet<String>>,
    decision: InventoryPartitionDecision,
) -> bool {
    match decision {
        InventoryPartitionDecision::Ignored => false,
        InventoryPartitionDecision::Empty => false,
        InventoryPartitionDecision::Overlap(id) =>
            inventory_overlapping_group(groups, *id)
                && exists|entries: Seq<(String, BTreeSet<String>)>, i: int|
                    inventory_ordered_groups(entries, groups)
                        && 0 <= i < entries.len() && entries[i].0 == *id
                        && inventory_prefix_disjoint(entries, i)
                        && !member_texts(inventory_prefix_members(entries, i)).disjoint(entries[i].1.deep_view()),
        InventoryPartitionDecision::Difference(union) =>
            btree_set_inv(&union) && union.deep_view() != member_texts(complete) && union@ == inventory_all_members(groups)
                && inventory_groups_disjoint(groups)
                && exists|entries: Seq<(String, BTreeSet<String>)>|
                    inventory_ordered_groups(entries, groups)
                        && inventory_prefix_disjoint(entries, entries.len() as int)
                        && union@ == inventory_prefix_members(entries, entries.len() as int),
        InventoryPartitionDecision::Complete =>
            member_texts(complete) == member_texts(inventory_all_members(groups))
                && inventory_groups_disjoint(groups)
                && exists|entries: Seq<(String, BTreeSet<String>)>|
                    inventory_ordered_groups(entries, groups)
                        && inventory_prefix_disjoint(entries, entries.len() as int)
                        && member_texts(complete) == member_texts(inventory_prefix_members(entries, entries.len() as int)),
    }
}

pub open spec fn inventory_partition_decision(
    complete: Set<String>, ignored: Set<String>, groups: Map<String, BTreeSet<String>>,
    decision: InventoryPartitionDecision,
) -> bool {
    match decision {
        InventoryPartitionDecision::Ignored => !ignored.is_empty(),
        InventoryPartitionDecision::Empty => ignored.is_empty() && !nonempty_inventory(complete, groups),
        _ => ignored.is_empty() && nonempty_inventory(complete, groups)
            && result_partition_decision(complete, groups, decision),
    }
}

proof fn inventory_all_members_from_entries(
    entries: Seq<(String, BTreeSet<String>)>, groups: Map<String, BTreeSet<String>>,
)
    requires entries.to_set() == groups.kv_pairs(),
    ensures inventory_prefix_members(entries, entries.len() as int) == inventory_all_members(groups),
{
    broadcast use group_inventory_names;
    assert forall|name: String|
        inventory_prefix_members(entries, entries.len() as int).contains(name)
            <==> inventory_all_members(groups).contains(name) by {
        if inventory_prefix_members(entries, entries.len() as int).contains(name) {
            let at = choose|i: int| 0 <= i < entries.len() && entries[i].1@.contains(name);
            assert(entries.to_set().contains(entries[at]));
            assert(groups.contains_pair(entries[at].0, entries[at].1));
            assert(inventory_all_members(groups).contains(name));
        } else if inventory_all_members(groups).contains(name) {
            let id = choose|id: String| groups.contains_key(id) && groups[id]@.contains(name);
            assert(entries.to_set().contains((id, groups[id])));
            let at = choose|i: int| 0 <= i < entries.len() && entries[i] == (id, groups[id]);
            assert(entries[at].1@.contains(name));
            assert(inventory_prefix_members(entries, entries.len() as int).contains(name));
        }
    }
    assert(inventory_prefix_members(entries, entries.len() as int) =~= inventory_all_members(groups));
}

proof fn inventory_conflict_has_prior_group(
    entries: Seq<(String, BTreeSet<String>)>, groups: Map<String, BTreeSet<String>>, end: int,
)
    requires
        inventory_ordered_groups(entries, groups), 0 <= end < entries.len(),
        !member_texts(inventory_prefix_members(entries, end)).disjoint(entries[end].1.deep_view()),
    ensures inventory_overlapping_group(groups, entries[end].0),
{
    broadcast use group_inventory_names;
    let text = choose|text: Seq<char>| member_texts(inventory_prefix_members(entries, end)).contains(text)
        && entries[end].1.deep_view().contains(text);
    let name = choose|name: String| inventory_prefix_members(entries, end).contains(name) && name@ == text;
    let prior = choose|i: int| 0 <= i < end && entries[i].1@.contains(name);
    assert(entries.to_set().contains(entries[prior]));
    assert(entries.to_set().contains(entries[end]));
    assert(groups.contains_pair(entries[prior].0, entries[prior].1));
    assert(groups.contains_pair(entries[end].0, entries[end].1));
    if entries[prior].0 == entries[end].0 {
        assert(entries[prior].1 == entries[end].1);
        assert(entries[prior] == entries[end]);
        assert(false);
    }
    assert(entries[prior].1.deep_view().contains(text));
    assert(!groups[entries[prior].0].deep_view().disjoint(groups[entries[end].0].deep_view()));
}

proof fn inventory_disjoint_groups_from_entries(
    entries: Seq<(String, BTreeSet<String>)>, groups: Map<String, BTreeSet<String>>,
)
    requires inventory_ordered_groups(entries, groups),
        inventory_prefix_disjoint(entries, entries.len() as int),
    ensures inventory_groups_disjoint(groups),
{
    broadcast use group_inventory_names;
    assert forall|first: String, second: String|
        groups.contains_key(first) && groups.contains_key(second) && first != second
            implies #[trigger] groups[first].deep_view().disjoint(groups[second].deep_view()) by {
        assert(entries.to_set().contains((first, groups[first])));
        assert(entries.to_set().contains((second, groups[second])));
        let a = choose|i: int| 0 <= i < entries.len() && entries[i] == (first, groups[first]);
        let b = choose|i: int| 0 <= i < entries.len() && entries[i] == (second, groups[second]);
        assert(a != b);
        if !groups[first].deep_view().disjoint(groups[second].deep_view()) {
            let text = choose|text: Seq<char>| groups[first].deep_view().contains(text)
                && groups[second].deep_view().contains(text);
            if a < b {
                let name = choose|name: String| groups[first]@.contains(name) && name@ == text;
                assert(entries[a].1@.contains(name));
                assert(inventory_prefix_members(entries, b).contains(name));
                assert(member_texts(inventory_prefix_members(entries, b)).disjoint(entries[b].1.deep_view()));
                assert(member_texts(inventory_prefix_members(entries, b)).contains(text));
            } else {
                let name = choose|name: String| groups[second]@.contains(name) && name@ == text;
                assert(entries[b].1@.contains(name));
                assert(inventory_prefix_members(entries, a).contains(name));
                assert(member_texts(inventory_prefix_members(entries, a)).contains(text));
                assert(member_texts(inventory_prefix_members(entries, a)).disjoint(entries[a].1.deep_view()));
            }
            assert(false);
        }
    }
}

proof fn inventory_prefix_members_step(
    entries: Seq<(String, BTreeSet<String>)>, end: int,
)
    requires 0 <= end < entries.len(),
    ensures inventory_prefix_members(entries, end + 1)
        == inventory_prefix_members(entries, end).union(entries[end].1@),
{
    broadcast use group_inventory_names;
    assert forall|name: String|
        inventory_prefix_members(entries, end + 1).contains(name)
            <==> inventory_prefix_members(entries, end).union(entries[end].1@).contains(name) by {
        if inventory_prefix_members(entries, end + 1).contains(name) {
            let at = choose|i: int| 0 <= i < end + 1 && entries[i].1@.contains(name);
            if at < end {
                assert(inventory_prefix_members(entries, end).contains(name));
            }
        } else if inventory_prefix_members(entries, end).contains(name) {
            let at = choose|i: int| 0 <= i < end && entries[i].1@.contains(name);
            assert(inventory_prefix_members(entries, end + 1).contains(name));
        } else if entries[end].1@.contains(name) {
            assert(inventory_prefix_members(entries, end + 1).contains(name));
        }
    }
    assert(inventory_prefix_members(entries, end + 1)
        =~= inventory_prefix_members(entries, end).union(entries[end].1@));
}

pub fn decide_inventory_partition<'a>(
    complete: &BTreeSet<String>, ignored: &BTreeSet<String>,
    groups: &'a BTreeMap<String, BTreeSet<String>>,
) -> (decision: InventoryPartitionDecision<'a>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_set_inv(complete), btree_map_wf(groups),
        forall|key: String| groups@.contains_key(key) ==> btree_set_inv(&groups@[key]),
    ensures inventory_partition_decision(complete@, ignored@, groups@, decision),
        (decision is Complete) == inventory_partition_valid(complete@, ignored@, groups@),
{
    if !inventory_members_empty(ignored) { return InventoryPartitionDecision::Ignored; }
    if !inventory_groups_nonempty(complete, groups) { return InventoryPartitionDecision::Empty; }
    decide_result_partition(complete, groups)
}

pub fn decide_result_partition<'a>(
    complete: &BTreeSet<String>, groups: &'a BTreeMap<String, BTreeSet<String>>,
) -> (decision: InventoryPartitionDecision<'a>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_set_inv(complete), btree_map_wf(groups),
        forall|key: String| groups@.contains_key(key) ==> btree_set_inv(&groups@[key]),
    ensures result_partition_decision(complete@, groups@, decision),
        (decision is Complete) == (inventory_groups_disjoint(groups@)
            && member_texts(inventory_all_members(groups@)) == complete.deep_view()),
{
    broadcast use group_inventory_names;
    proof { string_comparison_uses_text(); }
    let mut union = BTreeSet::new();
    let mut remaining = groups.iter();
    let ghost rows = remaining.remaining();
    let ghost entries = rows.unref();
    let ghost mut position = 0int;
    assert(entries.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < entries.len() implies entries[i] != entries[j] by {
            if entries[i] == entries[j] { assert(rows[i] == rows[j]); }
        }
    }
    assert(entries.map(|i: int, pair: (String, BTreeSet<String>)| pair.0)
        =~= rows.map_values(|kv: (&String, &BTreeSet<String>)| *kv.0));
    assert(inventory_prefix_members(entries, 0) =~= Set::<String>::empty());
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(),
            btree_set_inv(&union), btree_set_inv(complete),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            forall|key: String| groups@.contains_key(key) ==> btree_set_inv(&groups@[key]),
            inventory_ordered_groups(entries, groups@),
            entries == rows.unref(),
            rows.len() == entries.len(),
            remaining.remaining() == rows.skip(position),
            0 <= position <= entries.len(),
            union@ == inventory_prefix_members(entries, position),
            inventory_prefix_disjoint(entries, position),
        decreases entries.len() - position + 1,
    {
        let ghost previous_position = position;
        let (id, group) = match remaining.next() {
            Some(pair) => {
                proof {
                    rows.lemma_seq_skip_skip(position);
                    position = position + 1;
                    assert(remaining.remaining() =~= rows.skip(position));
                }
                pair
            },
            None => {
                proof {
                    inventory_all_members_from_entries(entries, groups@);
                    inventory_disjoint_groups_from_entries(entries, groups@);
                }
                if !same_inventory_members(&union, complete) {
                    return InventoryPartitionDecision::Difference(union);
                }
                return InventoryPartitionDecision::Complete;
            },
        };
        assert(entries[previous_position] == (*id, *group));
        assert(entries.to_set().contains((*id, *group)));
        if !merge_disjoint_inventory_group(&mut union, group) {
            assert(entries[previous_position].0 == *id);
            assert(!member_texts(inventory_prefix_members(entries, previous_position)).disjoint(
                entries[previous_position].1.deep_view()));
            proof { inventory_conflict_has_prior_group(entries, groups@, previous_position); }
            proof {
                if inventory_groups_disjoint(groups@) {
                    let prior = choose|prior: String| groups@.contains_key(prior) && prior != *id
                        && !groups@[prior].deep_view().disjoint(groups@[*id].deep_view());
                    assert(false);
                }
            }
            return InventoryPartitionDecision::Overlap(id);
        }
        proof {
            inventory_prefix_members_step(entries, previous_position);
            assert forall|i: int| 0 <= i < position implies
                member_texts(inventory_prefix_members(entries, i)).disjoint(#[trigger] entries[i].1.deep_view()) by {
                if i < previous_position {
                    assert(inventory_prefix_disjoint(entries, previous_position));
                }
            }
        }
    }
}

}

verus! {

pub open spec fn inventory_partition_valid(
    complete: Set<String>, ignored: Set<String>, groups: Map<String, BTreeSet<String>>,
) -> bool {
    ignored.is_empty() && nonempty_inventory(complete, groups)
        && inventory_groups_disjoint(groups) && member_texts(inventory_all_members(groups)) == member_texts(complete)
}

#[verifier::prophetic]
pub open spec fn inventory_partition_response<Format, Render>(
    decision: InventoryPartitionDecision, format_difference: Format, render: &Render,
    response: Result<(), String>,
) -> bool
    where Format: FnOnce(BTreeSet<String>) -> String, Render: Fn([&str; 2]) -> String,
{
    match (decision, response) {
        (InventoryPartitionDecision::Ignored, Err(message)) =>
            message@ == "ignored tests cannot establish complete coverage"@,
        (InventoryPartitionDecision::Empty, Err(message)) => message@ == "empty inventory/group"@,
        (InventoryPartitionDecision::Overlap(id), Err(message)) =>
            exists|detail: &str| detail@ == id@
                && render.ensures((["overlapping inventory group: ", detail],), message),
        (InventoryPartitionDecision::Difference(union), Err(message)) =>
            exists|suffix: String| format_difference.ensures((union,), suffix)
                && exists|detail: &str| detail@ == suffix@
                    && render.ensures((["inventory omission/addition: ", detail],), message),
        (InventoryPartitionDecision::Complete, Ok(())) => true,
        _ => false,
    }
}

pub fn inventory_partition_result<Format, Render>(
    decision: InventoryPartitionDecision, format_difference: Format, render: &Render,
) -> (response: Result<(), String>)
    where Format: FnOnce(BTreeSet<String>) -> String, Render: Fn([&str; 2]) -> String,
    requires forall|items: BTreeSet<String>| format_difference.requires((items,)),
        forall|parts: [&str; 2]| render.requires((parts,)),
    ensures inventory_partition_response(decision, format_difference, render, response),
{
    match decision {
        InventoryPartitionDecision::Ignored =>
            Err("ignored tests cannot establish complete coverage".to_owned()),
        InventoryPartitionDecision::Empty => Err("empty inventory/group".to_owned()),
        InventoryPartitionDecision::Overlap(id) => {
            Err(render(["overlapping inventory group: ", id.as_str()]))
        },
        InventoryPartitionDecision::Difference(union) => {
            let suffix = format_difference(union);
            Err(render(["inventory omission/addition: ", suffix.as_str()]))
        },
        InventoryPartitionDecision::Complete => Ok(()),
    }
}

pub fn check_inventory_partition<Format, Render>(
    complete: &BTreeSet<String>, ignored: &BTreeSet<String>,
    groups: &BTreeMap<String, BTreeSet<String>>, format_difference: Format, render: &Render,
) -> (response: Result<(), String>)
    where Format: FnOnce(BTreeSet<String>) -> String, Render: Fn([&str; 2]) -> String,
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_set_inv(complete), btree_map_wf(groups),
        forall|key: String| groups@.contains_key(key) ==> btree_set_inv(&groups@[key]),
        forall|items: BTreeSet<String>| format_difference.requires((items,)),
        forall|parts: [&str; 2]| render.requires((parts,)),
    ensures
        response.is_ok() == inventory_partition_valid(complete@, ignored@, groups@),
        exists|decision: InventoryPartitionDecision|
            inventory_partition_decision(complete@, ignored@, groups@, decision)
                && inventory_partition_response(decision, format_difference, render, response),
{
    let decision = decide_inventory_partition(complete, ignored, groups);
    inventory_partition_result(decision, format_difference, render)
}

}
