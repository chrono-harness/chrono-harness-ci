//! CI 配置的字面单行判断及原生缓存登记准入，供现役投影使用。
#[cfg(verus_keep_ghost)]
#[path = "actions_lock.rs"]
pub mod actions_lock;
#[cfg(verus_keep_ghost)]
#[path = "allocation.rs"]
pub mod allocation;
#[cfg(verus_keep_ghost)]
#[path = "branch_creation.rs"]
pub mod branch_creation;
#[cfg(verus_keep_ghost)]
#[path = "budget.rs"]
pub mod budget;
#[cfg(verus_keep_ghost)]
#[path = "cache_action.rs"]
pub mod cache_action;
#[cfg(verus_keep_ghost)]
#[path = "cache.rs"]
pub mod cache_projection;
#[cfg(verus_keep_ghost)]
#[path = "check_inputs.rs"]
pub mod check_inputs;
#[cfg(verus_keep_ghost)]
#[path = "codec.rs"]
pub mod codec;
#[cfg(verus_keep_ghost)]
#[path = "downloads.rs"]
pub mod download_projection;
#[cfg(verus_keep_ghost)]
#[path = "files.rs"]
pub mod files;
#[cfg(verus_keep_ghost)]
#[path = "gating.rs"]
pub mod gating;
#[cfg(verus_keep_ghost)]
#[path = "incremental_receipts.rs"]
pub mod incremental_receipts;
#[cfg(verus_keep_ghost)]
#[path = "input_siblings.rs"]
pub mod input_siblings;
#[cfg(verus_keep_ghost)]
#[path = "landed_report.rs"]
pub mod landed_report;
#[cfg(verus_keep_ghost)]
#[path = "migrate.rs"]
pub mod migrate;
#[cfg(verus_keep_ghost)]
#[path = "native_inputs.rs"]
pub mod native_inputs;
#[cfg(verus_keep_ghost)]
#[path = "path_units.rs"]
pub mod path_units;
#[cfg(verus_keep_ghost)]
#[path = "release.rs"]
pub mod release_projection;
#[cfg(verus_keep_ghost)]
#[path = "scoped.rs"]
pub mod scoped;
#[cfg(verus_keep_ghost)]
#[path = "selected_checkout.rs"]
pub mod selected_checkout;
#[cfg(verus_keep_ghost)]
#[path = "selected_jobs.rs"]
pub mod selected_jobs;
#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
pub mod single_projection;
#[cfg(verus_keep_ghost)]
#[path = "startup.rs"]
pub mod startup;
#[cfg(verus_keep_ghost)]
#[path = "units.rs"]
pub mod units;
#[cfg(verus_keep_ghost)]
#[path = "worktree_manifest.rs"]
pub mod worktree_manifest;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
use crate::incremental_receipts;

#[cfg(verus_keep_ghost)]
#[path = "runtime_session.rs"]
pub mod session_completion;
#[cfg(not(verus_keep_ghost))]
pub use crate::runtime_session::complete_line;
#[cfg(verus_keep_ghost)]
pub use session_completion::complete_line;
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod cli_completion;
#[cfg(verus_keep_ghost)]
#[path = "event_git.rs"]
pub mod event_inputs;
#[cfg(verus_keep_ghost)]
#[path = "full.rs"]
pub mod full_profile;
#[cfg(verus_keep_ghost)]
#[path = "initial.rs"]
pub mod initial_profile;
#[cfg(verus_keep_ghost)]
#[path = "preparation.rs"]
pub mod profile_selection;
#[cfg(verus_keep_ghost)]
#[path = "storage.rs"]
pub mod retained_descriptors;
#[cfg(not(verus_keep_ghost))]
pub use crate::event_git::pull_request_base;
#[cfg(verus_keep_ghost)]
pub use event_inputs::pull_request_base;
verus! {

/// Visit each input in declaration order and propagate the first failed observation.
#[verifier::prophetic]
pub open spec fn visited<S,E,F:Fn(S,usize) -> Result<S,E>>(f:F,start:S,states:Seq<S>) -> bool {
    states.len() > 0 && states[0] == start &&
        forall|i:usize| i+1 < states.len() ==> #[trigger] f.ensures((states[i as int],i),Ok(states[i+1]))
}

pub fn visit<S,E,F:Fn(S,usize) -> Result<S,E>>(start:S,count:usize,f:F) -> (out:Result<S,E>)
    requires forall|s:S,i:usize| i < count ==> #[trigger] f.requires((s,i)),
    ensures exists|states:Seq<S>| #[trigger] visited(f,start,states) && match out {
        Ok(last) => states.len() == count+1 && last == states.last(),
        Err(e) => states.len() <= count && f.ensures((states.last(),(states.len()-1) as usize),Err(e)),
    },
{
    let mut i = 0;
    let mut state = start;
    let ghost mut states = seq![start];
    while i < count
        invariant i <= count, states.len() == i+1, states.last() == state, visited(f,start,states),
            forall|s:S,j:usize| j < count ==> #[trigger] f.requires((s,j)),
        decreases count-i,
    {
        let step = f(state,i);
        assert(f.ensures((state,i),step));
        match step {
            Err(e) => { assert(visited(f,start,states)); return Err(e); }
            Ok(next) => {
                proof {
                    let after = states.push(next);
                    assert forall|j:usize| j+1 < after.len() implies #[trigger]
                        f.ensures((after[j as int],j),Ok(after[j+1])) by {
                        if j < i { assert(f.ensures((states[j as int],j),Ok(states[j+1]))); }
                    }
                    states = after;
                }
                state = next;
            }
        }
        i += 1;
    }
    assert(visited(f,start,states));
    Ok(state)
}

pub fn require_all<'a>(facts:&[bool],error:&'a str) -> (out:Result<(),&'a str>)
    ensures out.is_ok() == (forall|i:int| 0 <= i < facts.len() ==> #[trigger] facts[i]),
        out.is_err() ==> out == Err::<(),&str>(error),
{
    let mut i = 0;
    while i < facts.len()
        invariant i <= facts.len(), forall|j:int| 0 <= j < i ==> #[trigger] facts[j],
        decreases facts.len()-i,
    {
        if !facts[i] { assert(!facts[i as int]); return Err(error); }
        i += 1;
    }
    Ok(())
}

pub fn branch<T,F:FnOnce()->T,G:FnOnce()->T>(condition:bool,yes:F,no:G) -> (out:T)
    requires condition ==> yes.requires(()), !condition ==> no.requires(()),
    ensures if condition { yes.ensures((),out) } else { no.ensures((),out) },
{
    if condition { yes() } else { no() }
}

pub fn optional<T,O,E,F:FnOnce(T)->Result<O,E>>(input:Option<T>,f:F) -> (out:Result<Option<O>,E>)
    requires forall|t:T| input == Some(t) ==> #[trigger] f.requires((t,)),
    ensures match input {
        None => out == Ok::<Option<O>,E>(None),
        Some(t) => exists|r:Result<O,E>| #[trigger] f.ensures((t,),r)
            && out == match r { Ok(o) => Ok(Some(o)), Err(e) => Err(e) },
    },
{
    let Some(t) = input else { return Ok(None); };
    let result = f(t);
    assert(f.ensures((t,),result));
    match result { Ok(o) => Ok(Some(o)), Err(e) => Err(e) }
}

pub open spec fn identifier_byte(b:u8, slash:bool) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 45 || b == 46 || b == 95 || (slash && b == 47)
}

pub fn identifier(bytes:&[u8], slash:bool) -> (ok:bool)
    ensures ok == (bytes.len() > 0 && forall|i:int| 0 <= i < bytes.len() ==> identifier_byte(#[trigger] bytes@[i],slash)),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j:int| 0 <= j < i ==> identifier_byte(#[trigger] bytes@[j],slash),
        decreases bytes.len()-i,
    {
        let b = bytes[i];
        if !(48 <= b && b <= 57 || 65 <= b && b <= 90 || 97 <= b && b <= 122
            || b == 45 || b == 46 || b == 95 || (slash && b == 47)) { return false; }
        i += 1;
    }
    i > 0
}

pub enum NativeJobState { Succeeded, ReadDetail { id: u64 }, Rejected }

pub open spec fn hex_digit(b: u8) -> bool {
    48 <= b <= 57 || 97 <= b <= 102
}

/// None marks a non-hex byte; otherwise report whether the sequence is nonzero.
pub fn hex_content(bytes: &[u8]) -> (result: Option<bool>)
    ensures
        (result is Some) == (forall|i: int| 0 <= i < bytes.len() ==> hex_digit(#[trigger] bytes@[i])),
        result is Some ==> result.unwrap() == (exists|i: int| 0 <= i < bytes.len() && bytes@[i] != 48),
{
    let mut nonzero = false;
    let mut i = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> hex_digit(#[trigger] bytes@[j]),
            nonzero == (exists|j: int| 0 <= j < i && bytes@[j] != 48),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(48 <= b && b <= 57 || 97 <= b && b <= 102) { return None; }
        if b != 48 { nonzero = true; }
        i += 1;
    }
    Some(nonzero)
}

/// Artifact metadata accepts fixed-width lowercase hex, including all zeros.
pub(crate) fn hex_at_width(s: &str, width: usize) -> (valid: bool)
    ensures valid == (s.spec_bytes().len() == width && forall|i: int| 0 <= i < width
        ==> hex_digit(#[trigger] s.spec_bytes()[i])),
{
    let bytes = s.as_bytes();
    bytes.len() == width && hex_content(bytes).is_some()
}

pub open spec fn object_id(bytes: Seq<u8>) -> bool {
    (bytes.len() == 40 || bytes.len() == 64)
        && (forall|i: int| 0 <= i < bytes.len() ==> hex_digit(#[trigger] bytes[i]))
        && (exists|i: int| 0 <= i < bytes.len() && bytes[i] != 48)
}

pub fn full_oid(value: &str) -> (valid: bool)
    ensures valid == object_id(value.spec_bytes()),
{
    let bytes = value.as_bytes();
    (bytes.len() == 40 || bytes.len() == 64) && matches!(hex_content(bytes), Some(true))
}

pub fn published_branch_ids(before: &str, after: &str) -> (valid: bool)
    ensures valid == (before@ == "0000000000000000000000000000000000000000"@ && object_id(after.spec_bytes()))
{
    str::eq(before, "0000000000000000000000000000000000000000") && full_oid(after)
}

pub fn needs_pull_publication(event: &str, automatic: bool) -> (required: bool)
    ensures required == (automatic && event@ == "pull_request"@),
{
    automatic && str::eq(event, "pull_request")
}

pub fn fixed_publication_candidate(same_repo: bool, base: &str, target: &str, fork: &str, head: &str, first: &str) -> (eligible: bool)
    ensures eligible == (same_repo && base@ == target@ && base@ == fork@ && head@ != first@),
{
    same_repo && str::eq(base, target) && str::eq(base, fork) && !str::eq(head, first)
}

pub open spec fn optional_text_is(value: Option<&str>, expected: &str) -> bool {
    match value { Some(value) => value@ == expected@, None => false }
}

pub fn text_is(value: Option<&str>, expected: &str) -> (same: bool)
    ensures same == optional_text_is(value, expected),
{
    match value { Some(value) => str::eq(value, expected), None => false }
}

pub(crate) fn completed_successfully<'a, F: FnOnce() -> Option<&'a str>>(
    status: Option<&str>, conclusion: F,
) -> (ok: bool)
    requires optional_text_is(status, "completed") ==> conclusion.requires(()),
    ensures if optional_text_is(status, "completed") {
        exists|result: Option<&'a str>| #[trigger] conclusion.ensures((), result)
            && ok == optional_text_is(result, "success")
    } else { !ok },
{
    if !text_is(status, "completed") { return false; }
    let result = conclusion();
    assert(conclusion.ensures((), result));
    text_is(result, "success")
}

/// The native PR source must be present, nonempty and equal to the context branch.
pub fn pull_source_matches(source: Option<&str>, branch: Option<&str>) -> (matches: bool)
    ensures matches == match source {
        Some(name) => name@.len() > 0 && optional_text_is(branch, name),
        None => false,
    },
{
    match source {
        Some(name) => !name.is_empty() && text_is(branch, name),
        None => false,
    }
}


/// GitHub compares fixed commits. The reported common ancestor must be the requested base.
pub fn worktree_ancestor(ancestor: &str, base: Option<&str>, merge_base: Option<&str>, status: Option<&str>) -> (valid: bool)
    ensures valid == (optional_text_is(base, ancestor) && optional_text_is(merge_base, ancestor)
        && (optional_text_is(status,"ahead") || optional_text_is(status,"identical"))),
{
    text_is(base, ancestor) && text_is(merge_base, ancestor) && (text_is(status,"ahead") || text_is(status,"identical"))
}

pub open spec fn nonterminal(status: Option<&str>) -> bool {
    optional_text_is(status,"queued") || optional_text_is(status,"in_progress")
        || optional_text_is(status,"waiting") || optional_text_is(status,"pending")
        || optional_text_is(status,"requested")
}

/// 终态不重新请求；只有明确的非终态、原 null 和正 job ID 才选择一次精确读取。
pub fn native_job_state(
    status: Option<&str>, conclusion: Option<&str>, conclusion_null: Option<bool>, id: Option<u64>,
) -> (out: NativeJobState)
    ensures
        (out is Succeeded) <==> (optional_text_is(status,"completed") && optional_text_is(conclusion,"success")),
        (out is ReadDetail) <==> (nonterminal(status) && conclusion_null == Some(true)
            && id is Some && id.unwrap() > 0),
        out is ReadDetail ==> out->ReadDetail_id == id.unwrap(),
        (out is Rejected) <==> !((optional_text_is(status,"completed") && optional_text_is(conclusion,"success"))
            || (nonterminal(status) && conclusion_null == Some(true) && id is Some && id.unwrap() > 0)),
{
    proof {
        reveal_strlit("completed");
        reveal_strlit("queued");
        reveal_strlit("in_progress");
        reveal_strlit("waiting");
        reveal_strlit("pending");
        reveal_strlit("requested");
        assert("completed"@.len() != "queued"@.len());
        assert("completed"@.len() != "in_progress"@.len());
        assert("completed"@.len() != "waiting"@.len());
        assert("completed"@.len() != "pending"@.len());
        assert("completed"@[0] != "requested"@[0]);
        assert(optional_text_is(status,"completed") ==> !nonterminal(status));
    }
    if text_is(status,"completed") {
        if text_is(conclusion,"success") { NativeJobState::Succeeded }
        else { NativeJobState::Rejected }
    } else if (text_is(status,"queued") || text_is(status,"in_progress") || text_is(status,"waiting")
        || text_is(status,"pending") || text_is(status,"requested")) && conclusion_null == Some(true)
    {
        match id {
            Some(id) if id > 0 => NativeJobState::ReadDetail { id },
            _ => NativeJobState::Rejected,
        }
    } else { NativeJobState::Rejected }
}

pub open spec fn same_observed_field(first: Option<&[u8]>, second: Option<&[u8]>) -> bool {
    match (first,second) {
        (None,None) => true,
        (Some(first),Some(second)) => first@ == second@,
        _ => false,
    }
}

pub fn observed_field_equal(first: Option<&[u8]>, second: Option<&[u8]>) -> (same: bool)
    ensures same == same_observed_field(first,second),
{
    match (first,second) {
        (None,None) => true,
        (Some(first), Some(second)) => incremental_receipts::equal_bytes(first, second),
        _ => false,
    }
}

/// id、run_id、run_attempt、head_sha、name 五个原字段必须完整保持。
pub fn native_job_binding(fields: &[(Option<&[u8]>, Option<&[u8]>)]) -> (same: bool)
    ensures same == (fields.len() == 5
        && forall|i: int| 0 <= i < fields.len() ==> same_observed_field(fields@[i].0,fields@[i].1)),
{
    if fields.len() != 5 { return false; }
    let mut i = 0;
    while i < fields.len()
        invariant fields.len() == 5, i <= fields.len(),
            forall|j: int| 0 <= j < i ==> same_observed_field(fields@[j].0,fields@[j].1),
        decreases fields.len() - i,
    {
        if !observed_field_equal(fields[i].0,fields[i].1) { return false; }
        i += 1;
    }
    true
}

pub fn delivery_mode(schema: &str, push_branches: usize) -> (valid: bool)
    ensures valid == (schema@ == "chrono-github-release/v2"@ && push_branches == 0),
{
    str::eq(schema,"chrono-github-release/v2") && push_branches == 0
}

pub fn delivery_nonempty(value: &str) -> (valid: bool)
    ensures valid == (value@.len() > 0),
{ !value.is_empty() }

/// 保留原 .find 的第一个匹配及全文比较，不根据 job 的位置猜发布者。
pub fn publisher_index(jobs: &[&str], publisher: &str) -> (index: Option<usize>)
    ensures match index {
        Some(i) => i < jobs.len() && jobs@[i as int]@ == publisher@
            && forall|j: int| 0 <= j < i ==> jobs@[j]@ != publisher@,
        None => forall|j: int| 0 <= j < jobs.len() ==> jobs@[j]@ != publisher@,
    },
{
    let mut i = 0;
    while i < jobs.len()
        invariant i <= jobs.len(), forall|j: int| 0 <= j < i ==> jobs@[j]@ != publisher@,
        decreases jobs.len() - i,
    {
        if str::eq(jobs[i],publisher) { return Some(i); }
        i += 1;
    }
    None
}

pub fn publisher_dependencies(needs: usize, always: bool) -> (valid: bool)
    ensures valid == (needs > 0 && !always),
{ needs > 0 && !always }

pub fn delivery_publisher(publisher: Option<&str>, job: &str) -> (selected: bool)
    ensures selected == optional_text_is(publisher, job),
{ text_is(publisher,job) }

pub fn delivery_source(enabled: bool) -> (source: &'static str)
    ensures source@ == if enabled {
        "${{ github.event.workflow_run.head_sha || inputs.source || github.sha }}"@
    } else { "${{ inputs.source || github.sha }}"@ },
{
    if enabled { "${{ github.event.workflow_run.head_sha || inputs.source || github.sha }}" }
    else { "${{ inputs.source || github.sha }}" }
}

pub fn cache_save_event_guard(push_only: bool) -> (guard: &'static str)
    ensures guard@ == if push_only { "github.event_name == 'push' && "@ } else { ""@ },
{
    if push_only { "github.event_name == 'push' && " } else { "" }
}

pub fn valid_download_config(schema: &str, entries: usize) -> (valid: bool)
    ensures valid == (schema@ == "chrono-github-downloads/v1"@ && entries > 0),
{
    str::eq(schema, "chrono-github-downloads/v1") && entries > 0
}

pub fn valid_download_environment(key: &str) -> (valid: bool)
    ensures valid == (key@ == "CARGO_HOME"@ || key@ == "RUSTUP_HOME"@),
{
    str::eq(key, "CARGO_HOME") || str::eq(key, "RUSTUP_HOME")
}

pub open spec fn download_entry(
    paths: nat, compatibility: nat, sources: nat, consumers: nat,
    unique: bool, routed: bool, fallback_compatible: bool, purpose: bool,
) -> bool {
    paths > 0 && compatibility > 0 && sources > 0 && consumers > 0
        && unique && routed && fallback_compatible && purpose
}

pub fn valid_download_entry(
    paths: usize, compatibility: usize, sources: usize, consumers: usize,
    unique: bool, routed: bool, fallback_compatible: bool, purpose: bool,
) -> (valid: bool)
    ensures valid == download_entry(paths as nat, compatibility as nat, sources as nat,
        consumers as nat, unique, routed, fallback_compatible, purpose),
{
    paths > 0 && compatibility > 0 && sources > 0 && consumers > 0
        && unique && routed && fallback_compatible && purpose
}

pub fn single_download_binding(count: usize) -> (valid: bool)
    ensures valid == (count == 1),
{ count == 1 }

pub open spec fn download_artifact(
    path: Option<&str>, expected_path: &str, owner: Option<&str>, expected_owner: &str,
    is_tracked: Option<bool>, kind: Option<&str>,
) -> bool {
    match (path, owner, is_tracked, kind) {
        (Some(path), Some(owner), Some(false), Some(kind)) =>
            path@ == expected_path@ && owner@ == expected_owner@ && kind@ != "execution-evidence"@,
        _ => false,
    }
}

pub fn valid_download_artifact(
    path: Option<&str>, expected_path: &str, owner: Option<&str>, expected_owner: &str,
    is_tracked: Option<bool>, kind: Option<&str>,
) -> (valid: bool)
    ensures valid == download_artifact(path, expected_path, owner, expected_owner, is_tracked, kind),
{
    match (path, owner, is_tracked, kind) {
        (Some(path), Some(owner), Some(false), Some(kind)) =>
            str::eq(path, expected_path) && str::eq(owner, expected_owner)
                && !str::eq(kind, "execution-evidence"),
        _ => false,
    }
}

pub open spec fn download_path_byte(b: u8) -> bool {
    (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57)
        || b == 45 || b == 95 || b == 46 || b == 47
}

pub open spec fn literal_download_path(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==> download_path_byte(#[trigger] bytes[i])
}

pub fn valid_download_path(bytes: &[u8]) -> (valid: bool)
    ensures valid == literal_download_path(bytes@),
{
    if bytes.len() == 0 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant bytes.len() > 0, 0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> download_path_byte(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !((b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57)
            || b == 45 || b == 95 || b == 46 || b == 47) { return false; }
        i += 1;
    }
    true
}

pub open spec fn cache_registry(schema: Option<&str>, primary_checkout: bool) -> bool {
    match schema {
        Some(schema) => schema@ == "chrono-cache/v2"@ && primary_checkout,
        None => false,
    }
}

pub fn valid_cache_registry(schema: Option<&str>, primary_checkout: bool) -> (valid: bool)
    ensures valid <==> cache_registry(schema, primary_checkout),
{
    match schema {
        Some(schema) => str::eq(schema, "chrono-cache/v2") && primary_checkout,
        None => false,
    }
}

pub open spec fn cache_name_byte(byte: u8) -> bool {
    48 <= byte <= 57 || 65 <= byte <= 90 || 97 <= byte <= 122
        || byte == 45 || byte == 95 || byte == 46 || byte == 58
}

pub open spec fn cache_name(bytes: Seq<u8>) -> bool {
    0 < bytes.len() <= 128
        && forall|i: int| 0 <= i < bytes.len() ==> cache_name_byte(#[trigger] bytes[i])
}

pub fn valid_cache_name(bytes: &[u8]) -> (valid: bool)
    ensures valid == cache_name(bytes@),
{
    if bytes.len() == 0 || bytes.len() > 128 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant 0 < bytes.len() <= 128, i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> cache_name_byte(#[trigger] bytes[j]),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        if !((48 <= byte && byte <= 57) || (65 <= byte && byte <= 90)
            || (97 <= byte && byte <= 122) || byte == 45 || byte == 95
            || byte == 46 || byte == 58) { return false; }
        i += 1;
    }
    true
}

pub open spec fn cache_contains(values: Seq<&str>, target: &str) -> bool {
    exists|i: int| 0 <= i < values.len() && values[i]@ == target@
}

pub fn cache_has_text(values: &[&str], target: &str) -> (found: bool)
    ensures found == cache_contains(values@, target),
{
    let mut i = 0;
    while i < values.len()
        invariant i <= values.len(),
            forall|j: int| 0 <= j < i ==> values@[j]@ != target@,
        decreases values.len() - i,
    {
        if str::eq(values[i], target) { return true; }
        i += 1;
    }
    false
}

pub open spec fn cache_unique(values: Seq<&str>) -> bool {
    forall|i: int, j: int| 0 <= i < j < values.len() ==> values[i]@ != values[j]@
}

pub fn cache_has_unique_text(values: &[&str]) -> (unique: bool)
    ensures unique == cache_unique(values@),
{
    let mut i = 0;
    while i < values.len()
        invariant i <= values.len(),
            forall|a: int, b: int| 0 <= a < i && a < b < values.len()
                ==> values@[a]@ != values@[b]@,
        decreases values.len() - i,
    {
        let mut j = i + 1;
        while j < values.len()
            invariant i < values.len(), i < j <= values.len(),
                forall|b: int| i < b < j ==> values@[i as int]@ != values@[b]@,
            decreases values.len() - j,
        {
            if str::eq(values[i], values[j]) { return false; }
            j += 1;
        }
        i += 1;
    }
    true
}

pub open spec fn cache_subset(selected: Seq<&str>, allowed: Seq<&str>) -> bool {
    forall|i: int| 0 <= i < selected.len() ==> cache_contains(allowed, selected[i])
}

pub fn cache_is_subset(selected: &[&str], allowed: &[&str]) -> (valid: bool)
    ensures valid == cache_subset(selected@, allowed@),
{
    let mut i = 0;
    while i < selected.len()
        invariant i <= selected.len(),
            forall|j: int| 0 <= j < i ==> cache_contains(allowed@, selected@[j]),
        decreases selected.len() - i,
    {
        if !cache_has_text(allowed, selected[i]) { return false; }
        i += 1;
    }
    true
}

pub fn valid_cache_names(values: &[&str]) -> (valid: bool)
    ensures valid == (forall|i: int| 0 <= i < values.len()
        ==> cache_name(values@[i].spec_bytes())),
{
    let mut i = 0;
    while i < values.len()
        invariant i <= values.len(),
            forall|j: int| 0 <= j < i ==> cache_name(values@[j].spec_bytes()),
        decreases values.len() - i,
    {
        if !valid_cache_name(values[i].as_bytes()) { return false; }
        i += 1;
    }
    true
}

pub open spec fn cache_preparation(values: Seq<&str>) -> bool {
    values.len() > 0 && values[0]@.len() > 0
        && forall|i: int| 0 <= i < values.len() ==> literal(#[trigger] values[i].spec_bytes())
}

pub fn valid_cache_preparation(values: &[&str]) -> (valid: bool)
    ensures valid == cache_preparation(values@),
{
    if values.len() == 0 || values[0].is_empty() { return false; }
    let mut i = 0;
    while i < values.len()
        invariant values.len() > 0, values@[0]@.len() > 0, i <= values.len(),
            forall|j: int| 0 <= j < i ==> literal(#[trigger] values@[j].spec_bytes()),
        decreases values.len() - i,
    {
        if !valid_literal(values[i].as_bytes()) { return false; }
        i += 1;
    }
    true
}

pub open spec fn cache_consumer(
    known_job: bool, name: &str, need: &str, output_use: &str, preparation: Seq<&str>,
    caches: Seq<&str>, saves: Seq<&str>, after_bootstrap: Seq<&str>,
) -> bool {
    known_job && cache_name(name.spec_bytes()) && need@.len() > 0 && output_use@.len() > 0
        && cache_preparation(preparation) && caches.len() > 0
        && (forall|i: int| 0 <= i < caches.len() ==> cache_name(caches[i].spec_bytes()))
        && cache_unique(caches) && cache_unique(saves) && cache_subset(saves, caches)
        && cache_unique(after_bootstrap) && cache_subset(after_bootstrap, saves)
}

/// need 和 output_use 由适配器保留原 trim 结果；其它字段逐字比较。
pub fn valid_cache_consumer(
    known_job: bool, name: &str, need: &str, output_use: &str, preparation: &[&str],
    caches: &[&str], saves: &[&str], after_bootstrap: &[&str],
) -> (valid: bool)
    ensures valid == cache_consumer(known_job, name, need, output_use, preparation@,
        caches@, saves@, after_bootstrap@),
{
    known_job && valid_cache_name(name.as_bytes()) && !need.is_empty() && !output_use.is_empty()
        && valid_cache_preparation(preparation) && caches.len() > 0 && valid_cache_names(caches)
        && cache_has_unique_text(caches) && cache_has_unique_text(saves)
        && cache_is_subset(saves, caches) && cache_has_unique_text(after_bootstrap)
        && cache_is_subset(after_bootstrap, saves)
}

#[verifier::inline]
pub open spec fn literal_byte(byte: u8) -> bool {
    byte != 0 && byte != 10 && byte != 13
}

#[verifier::inline]
pub open spec fn template_at(bytes: Seq<u8>, i: int) -> bool {
    0 <= i && i + 2 < bytes.len()
        && bytes[i] == 36
        && bytes[i + 1] == 123
        && bytes[i + 2] == 123
}

#[verifier::inline]
pub open spec fn literal(bytes: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < bytes.len() ==> (
        literal_byte(#[trigger] bytes[i]) && !template_at(bytes, i)
    )
}

pub fn valid_literal(bytes: &[u8]) -> (valid: bool)
    ensures valid == literal(bytes@),
{
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> (
                literal_byte(#[trigger] bytes[j]) && !template_at(bytes@, j)
            ),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        if byte == 0 || byte == 10 || byte == 13 {
            return false;
        }
        if byte == 36 && bytes.len() >= 3 && i <= bytes.len() - 3
            && bytes[i + 1] == 123 && bytes[i + 2] == 123
        {
            return false;
        }
        i += 1;
    }
    true
}

}
