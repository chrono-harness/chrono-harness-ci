//! Verify a disposable GitHub checkout and determine whether a job should run.
#[cfg(verus_keep_ghost)]
use super::path_units::{has_include, includes, selects_path};
#[cfg(verus_keep_ghost)]
use super::{full_oid, hex_content, hex_digit, object_id, pull_request_base, visit, visited};
#[cfg(not(verus_keep_ghost))]
use crate::path_units::{has_include, selects_path};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::{full_oid, hex_content, pull_request_base, visit};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use vstd::string::StringExecFns;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

pub(crate) enum Scope<T> {
    Registered(T),
    ShellPatterns(Vec<String>),
}

pub(crate) enum Checkout<'a, S, M> {
    Selected,
    Optional(Scope<S>),
    Required {
        expected: Option<&'a str>,
        manifest: M,
    },
}

/// Blank lines and comments do not contribute scope patterns after trimming.
pub(crate) fn scope_rule(line: &str) -> (keep: bool)
    ensures keep == (line@.len() > 0 && line@[0] != '#'),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = line.chars();
    matches!(chars.next(), Some(first) if first != '#')
}

/// Only rules with an include reach the compiler. The shell uses the original rule order.
pub(crate) fn compile_checkout_scope<T, Compile>(lines: Vec<String>, compile: Compile)
    -> (out: Result<Scope<T>, String>)
    where Compile: FnOnce(&[String]) -> Result<T, String>,
    requires
        forall|rules: &[String]| rules@ == lines@ && includes(lines@)
            ==> #[trigger] compile.requires((rules,)),
    ensures
        if !includes(lines@) {
            out matches Err(error) && error@ == "path scope has no include"@
        } else {
            exists|rules: &[String], compiled: Result<T, String>|
                rules@ == lines@ && #[trigger] compile.ensures((rules,), compiled)
                && match compiled {
                    Ok(scope) => out == Ok(Scope::Registered(scope)),
                    Err(_) => out == Ok(Scope::ShellPatterns(lines)),
                }
        },
{
    let rules = lines.as_slice();
    if !has_include(rules) {
        return Err(String::from_str("path scope has no include"));
    }
    let compiled = compile(rules);
    assert(compile.ensures((rules,), compiled));
    Ok(match compiled {
        Ok(scope) => Scope::Registered(scope),
        Err(_) => Scope::ShellPatterns(lines),
    })
}

pub open spec fn valid_scope_frame(success: bool, bytes: Seq<u8>, entries: usize) -> bool {
    success && bytes.len() == 2 * entries && forall|i:int| 0 <= i < bytes.len()
        ==> 48 <= #[trigger] bytes[i] <= 49
}

pub fn scope_bytes(success:bool,bytes:&[u8],entries:usize) -> (valid:bool)
    ensures valid == valid_scope_frame(success, bytes@, entries),
{
    if !success || bytes.len()/2 != entries || bytes.len()%2 != 0 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(),forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 49,
        decreases bytes.len()-i,
    {
        if bytes[i] != 48 && bytes[i] != 49 { return false; }
        i += 1;
    }
    true
}

pub(crate) open spec fn scope_path_hit(bytes: Seq<u8>, path: int) -> bool {
    bytes[2 * path] == 49 && bytes[2 * path + 1] == 48
}

/// Check the complete Bash frame before matching an include and exclude from one path.
pub(crate) fn bash_scope_hit(success: bool, bytes: &[u8], entries: usize)
    -> (out: Result<bool, String>)
    ensures if valid_scope_frame(success, bytes@, entries) {
        out == Ok(exists|path: int| 0 <= path < entries
            && #[trigger] scope_path_hit(bytes@, path))
    } else {
        out matches Err(error) && error@ == "could not match the supplied Bash path patterns"@
    },
{
    if !scope_bytes(success, bytes, entries) {
        return Err(String::from_str("could not match the supplied Bash path patterns"));
    }
    let len = bytes.len();
    let mut observations = Vec::with_capacity(len / 2);
    let mut i = 0;
    while i < entries
        invariant
            i <= entries, len == bytes@.len(), len as int == 2 * (entries as int),
            observations@.len() == i,
            forall|path: int| 0 <= path < i ==>
                #[trigger] observations@[path] == (bytes@[2 * path] == 49, bytes@[2 * path + 1] == 49),
        decreases entries - i,
    {
        assert(2 * (i as int) + 1 < len as int);
        let slot = 2 * i;
        observations.push((bytes[slot] == b'1', bytes[slot + 1] == b'1'));
        i += 1;
    }
    let pairs = observations.as_slice();
    let hit = selects_path(pairs);
    proof {
        let from_frame = exists|path: int| 0 <= path < entries
            && #[trigger] scope_path_hit(bytes@, path);
        assert(hit == from_frame) by {
            if hit {
                let path = choose|path: int| 0 <= path < pairs.len()
                    && #[trigger] pairs@[path].0 && !pairs@[path].1;
                assert(observations@[path] == pairs@[path]);
                assert(48 <= bytes@[2 * path + 1] <= 49);
                assert(scope_path_hit(bytes@, path));
            }
            if from_frame {
                let path = choose|path: int| 0 <= path < entries
                    && #[trigger] scope_path_hit(bytes@, path);
                assert(observations@[path] == pairs@[path]);
                assert(pairs@[path].0 && !pairs@[path].1);
                assert(hit);
            }
        }
    }
    Ok(hit)
}

pub fn replay(mode:&str,value:&str,head:&str) -> (historical:Option<bool>)
    ensures historical == if mode@ == "--controller"@ && object_id(value.spec_bytes()) {
        Some(head@ != value@)
    } else if mode@ == "--exact"@ && value@ == "true"@ { Some(true) }
      else if mode@ == "--exact"@ && value@ == "false"@ { Some(false) } else { None },
{
    if mode == "--controller" && full_oid(value) { Some(head != value) }
    else if mode == "--exact" && value == "true" { Some(true) }
    else if mode == "--exact" && value == "false" { Some(false) } else { None }
}

pub(crate) open spec fn worktree_frames_from(bytes: Seq<u8>, cursor: int, segment_nonempty: bool) -> int
    decreases bytes.len() as int - cursor,
{
    if cursor < 0 || cursor >= bytes.len() {
        if segment_nonempty { 1int } else { 0int }
    } else if cursor + 1 < bytes.len() && bytes[cursor] == 0 && bytes[cursor + 1] == 0 {
        (if segment_nonempty { 1int } else { 0int }) + worktree_frames_from(bytes, cursor + 2, false)
    } else {
        worktree_frames_from(bytes, cursor + 1, true)
    }
}

/// Count the nonempty segments between nonoverlapping double-NUL separators.
pub(crate) fn worktree_frame_count(bytes: &[u8]) -> (frames: usize)
    ensures frames as int == worktree_frames_from(bytes@, 0, false),
{
    let mut cursor = 0;
    let mut count = 0;
    let mut segment_nonempty = false;
    while cursor < bytes.len()
        invariant
            cursor <= bytes.len(),
            count as int + (if segment_nonempty { 1int } else { 0int }) <= cursor as int,
            count as int + worktree_frames_from(bytes@, cursor as int, segment_nonempty)
                == worktree_frames_from(bytes@, 0, false),
        decreases bytes.len() - cursor,
    {
        let ghost remaining = worktree_frames_from(bytes@, cursor as int, segment_nonempty);
        let next = cursor + 1;
        if next < bytes.len() && bytes[cursor] == 0 && bytes[next] == 0 {
            assert(remaining == (if segment_nonempty { 1int } else { 0int })
                + worktree_frames_from(bytes@, next as int + 1, false));
            if segment_nonempty {
                count += 1;
            }
            segment_nonempty = false;
            cursor = next + 1;
        } else {
            assert(remaining == worktree_frames_from(bytes@, next as int, true));
            segment_nonempty = true;
            cursor = next;
        }
    }
    assert(worktree_frames_from(bytes@, cursor as int, segment_nonempty)
        == (if segment_nonempty { 1int } else { 0int }));
    if segment_nonempty { count + 1 } else { count }
}

pub fn disposable(count:usize) -> (ok:bool)
    ensures ok == (count == 1),
{
    count == 1
}

pub open spec fn expected_base_matches(expected: Option<&str>, base: Option<&str>) -> bool {
    match expected {
        None => true,
        Some(want) => match base { Some(found) => found@ == want@, None => want@ == ""@ },
    }
}

pub fn base_matches(expected:Option<&str>,base:Option<&str>) -> (ok:bool)
    ensures ok == expected_base_matches(expected, base),
{
    match expected { None => true,Some(e) => match base { Some(b) => b == e,None => e == "" } }
}

/// Publish exactly the paths read from the admitted base and candidate.
pub(crate) fn prepare_required_manifest<'a, M: Copy, Diff, Write>(
    expected: Option<&str>, base: Option<&'a str>, candidate: &'a str, manifest: M,
    diff: Diff, write: Write,
) -> (out: Result<bool, String>)
    where Diff: FnOnce(&'a str, &'a str) -> Result<Vec<String>, String>,
        Write: FnOnce(M, &[String]) -> Result<(), String>,
    requires
        forall|base_id: &'a str| expected_base_matches(expected, base) && base == Some(base_id)
            ==> #[trigger] diff.requires((base_id, candidate)),
        forall|base_id: &'a str, changed: Vec<String>, paths: &[String]|
            expected_base_matches(expected, base) && base == Some(base_id)
                && #[trigger] diff.ensures((base_id, candidate), Ok(changed)) && paths@ == changed@
            ==> #[trigger] write.requires((manifest, paths)),
    ensures if !expected_base_matches(expected, base) {
        out matches Err(error) && error@ == "candidate base differs from detection"@
    } else {
        match base {
            None => out == Ok(true),
            Some(base_id) => exists|read: Result<Vec<String>, String>|
                #[trigger] diff.ensures((base_id, candidate), read)
                && match read {
                    Err(error) => out == Err(error),
                    Ok(changed) => exists|paths: &[String], written: Result<(), String>|
                        paths@ == changed@ && #[trigger] write.ensures((manifest, paths), written)
                        && out == match written {
                            Err(error) => Err(error),
                            Ok(()) => Ok(changed@.len() != 0),
                        },
                },
        }
    },
{
    if !base_matches(expected, base) {
        return Err(String::from_str("candidate base differs from detection"));
    }
    let Some(base_id) = base else { return Ok(true); };
    let read = diff(base_id, candidate);
    assert(diff.ensures((base_id, candidate), read));
    let changed = read?;
    let paths = changed.as_slice();
    let written = write(manifest, paths);
    assert(write.ensures((manifest, paths), written));
    written?;
    Ok(!paths.is_empty())
}

/// The before field may be all zeros on branch creation.
pub open spec fn valid_push_before(value: &str) -> bool {
    value.spec_bytes().len() == 40
        && forall|i: int| 0 <= i < value.spec_bytes().len() ==> hex_digit(#[trigger] value.spec_bytes()[i])
}

pub fn github_push_before(value: &str) -> (ok: bool)
    ensures ok == valid_push_before(value),
{
    value.len() == 40 && hex_content(value.as_bytes()).is_some()
}

pub fn github_checkout_matches(candidate: &str, head: &str) -> (ok: bool)
    ensures ok == (candidate.spec_bytes().len() == 40 && object_id(candidate.spec_bytes()) && candidate@ == head@),
{
    candidate.len() == 40 && full_oid(candidate) && str::eq(candidate, head)
}

pub(crate) enum CheckoutPlan {
    PullRequest(String),
    Push,
    Unbased,
}

/// Admit the observed HEAD before routing the event. A PR reads exactly the candidate's parents.
pub(crate) fn checkout_plan<'a, ReadParents>(
    head: Result<&str, String>, event: &str, candidate: &'a str, revision: &str,
    read_parents: ReadParents,
) -> (out: Result<CheckoutPlan, String>)
    where ReadParents: FnOnce(&'a str) -> Result<Vec<String>, String>,
    requires
        (head matches Ok(actual) && candidate.spec_bytes().len() == 40
            && object_id(candidate.spec_bytes()) && candidate@ == actual@
            && event@ == "pull_request"@) ==> read_parents.requires((candidate,)),
    ensures match head {
        Err(error) => out == Err(error),
        Ok(actual) => if candidate.spec_bytes().len() != 40
            || !object_id(candidate.spec_bytes()) || candidate@ != actual@ {
            out matches Err(error) && error@ == "checkout differs from the GitHub event commit"@
        } else if event@ == "pull_request"@ {
            exists|parents: Result<Vec<String>, String>|
                #[trigger] read_parents.ensures((candidate,), parents)
                && match parents {
                    Err(error) => out == Err(error),
                    Ok(parents) => if parents@.len() == 2
                        && object_id(vstd::utf8::encode_utf8(parents@[0]@))
                        && object_id(revision.spec_bytes()) && parents@[1]@ == revision@ {
                        out matches Ok(CheckoutPlan::PullRequest(base)) && base@ == parents@[0]@
                    } else {
                        out matches Err(error)
                            && error@ == "candidate must have the triggering head as its second parent"@
                    },
                }
        } else if event@ == "push"@ {
            out == Ok(CheckoutPlan::Push)
        } else {
            out == Ok(CheckoutPlan::Unbased)
        },
    },
{
    let actual = head?;
    if !github_checkout_matches(candidate, actual) {
        return Err(String::from_str("checkout differs from the GitHub event commit"));
    }
    if str::eq(event, "pull_request") {
        let observed = read_parents(candidate);
        assert(read_parents.ensures((candidate,), observed));
        let parents = observed?;
        match pull_request_base(parents.as_slice(), revision) {
            Some(base) => Ok(CheckoutPlan::PullRequest(base.to_owned())),
            None => Err(String::from_str("candidate must have the triggering head as its second parent")),
        }
    } else if str::eq(event, "push") {
        Ok(CheckoutPlan::Push)
    } else {
        Ok(CheckoutPlan::Unbased)
    }
}

/// A normal push agrees with the detected base; a branch creation uses the detected base.
pub open spec fn detected_push_agrees(before: &str, expected: &str) -> bool {
    expected.spec_bytes().len() == 40 && object_id(expected.spec_bytes())
        && (before@ == expected@ || before@ == "0000000000000000000000000000000000000000"@)
}

pub fn agrees_with_detected_push(before: &str, expected: &str) -> (ok: bool)
    ensures ok == detected_push_agrees(before, expected),
{
    expected.len() == 40 && full_oid(expected)
        && (str::eq(before, expected) || str::eq(before, "0000000000000000000000000000000000000000"))
}

/// After admission, use the detector's exact base for the probe and any fetch.
pub(crate) fn detected_push_base<'a, Fetch>(before: &str, expected: &'a str, fetch: Fetch)
    -> (out: Result<&'a str, String>)
    where Fetch: FnOnce(&'a str) -> Result<(), String>,
    requires valid_push_before(before) && detected_push_agrees(before, expected)
        ==> fetch.requires((expected,)),
    ensures
        if !valid_push_before(before) {
            out matches Err(error) && error@ == "invalid push before commit"@
        } else if !detected_push_agrees(before, expected) {
            out matches Err(error) && error@ == "push base differs from detection"@
        } else {
            exists|fetched: Result<(), String>| #[trigger] fetch.ensures((expected,), fetched)
                && out == match fetched { Ok(()) => Ok(expected), Err(error) => Err(error) }
        },
{
    if !github_push_before(before) {
        return Err(String::from_str("invalid push before commit"));
    }
    if !agrees_with_detected_push(before, expected) {
        return Err(String::from_str("push base differs from detection"));
    }
    let fetched = fetch(expected);
    assert(fetch.ensures((expected,), fetched));
    fetched?;
    Ok(expected)
}

#[verifier::prophetic]
pub(crate) open spec fn required_push_choice<'a, Resolve>(
    before: &str, candidate: &'a str, resolve_created: Resolve, chosen: Result<String, String>,
) -> bool
    where Resolve: FnOnce(&'a str) -> Result<String, String>,
{
    if before@ == "0000000000000000000000000000000000000000"@ {
        resolve_created.ensures((candidate,), chosen)
    } else {
        chosen matches Ok(base) && base@ == before@
    }
}

/// Resolve a new branch from the candidate, then make the selected base available.
pub(crate) fn required_push_base<'a, Resolve, Fetch>(
    before: &str, candidate: &'a str, resolve_created: Resolve, fetch: Fetch,
) -> (out: Result<String, String>)
    where Resolve: FnOnce(&'a str) -> Result<String, String>,
        Fetch: FnOnce(&str) -> Result<(), String>,
    requires
        valid_push_before(before) && before@ == "0000000000000000000000000000000000000000"@
            ==> resolve_created.requires((candidate,)),
        forall|chosen: Result<String, String>, id: &str| valid_push_before(before)
            && #[trigger] required_push_choice(before, candidate, resolve_created, chosen)
            && (chosen matches Ok(base) && id@ == base@)
            ==> #[trigger] fetch.requires((id,)),
    ensures if !valid_push_before(before) {
        out matches Err(error) && error@ == "invalid push before commit"@
    } else {
        exists|chosen: Result<String, String>|
            #[trigger] required_push_choice(before, candidate, resolve_created, chosen)
            && match chosen {
                Err(error) => out == Err(error),
                Ok(base) => exists|id: &str, fetched: Result<(), String>|
                    id@ == base@ && #[trigger] fetch.ensures((id,), fetched)
                    && out == match fetched {
                        Ok(()) => Ok(base),
                        Err(error) => Err(error),
                    },
            }
    },
{
    if !github_push_before(before) {
        return Err(String::from_str("invalid push before commit"));
    }
    let chosen = if str::eq(before, "0000000000000000000000000000000000000000") {
        let resolved = resolve_created(candidate);
        assert(resolve_created.ensures((candidate,), resolved));
        resolved
    } else {
        Ok(before.to_owned())
    };
    assert(required_push_choice(before, candidate, resolve_created, chosen));
    let base = chosen?;
    let id = base.as_str();
    let fetched = fetch(id);
    assert(fetch.ensures((id,), fetched));
    fetched?;
    Ok(base)
}

/// A missing pin can delegate to the source command only on an eligible replay.
pub fn source_tool_pinned(present: bool, historical: bool) -> (route: Option<bool>)
    ensures
        (route == Some(true)) == present,
        (route == Some(false)) == (!present && historical),
        route.is_none() == (!present && !historical),
{
    if present { Some(true) } else if historical { Some(false) } else { None }
}

pub(crate) enum SourceProfileError<E> {
    NotTrackedRegular,
    Read(E),
}

/// Require agreement between the complete Git mode frame and the observed file.
pub(crate) fn source_profile_presence<E>(
    mode: &str, metadata: Result<bool, (bool, E)>,
) -> (out: Result<bool, SourceProfileError<E>>)
    ensures out == match metadata {
        Ok(regular) => if regular && (mode@ == "100644\0"@ || mode@ == "100755\0"@) {
            Ok(true)
        } else {
            Err(SourceProfileError::NotTrackedRegular)
        },
        Err((missing, error)) => if missing && mode@ == ""@ {
            Ok(false)
        } else {
            Err(SourceProfileError::Read(error))
        },
    },
{
    match metadata {
        Ok(regular) => {
            if regular && (str::eq(mode, "100644\0") || str::eq(mode, "100755\0")) {
                Ok(true)
            } else {
                Err(SourceProfileError::NotTrackedRegular)
            }
        },
        Err((missing, error)) => {
            if missing && str::eq(mode, "") { Ok(false) } else { Err(SourceProfileError::Read(error)) }
        },
    }
}

/// A publication probe with no comparable base must take the conservative route.
pub fn optional_hit(observation: Option<bool>) -> (hit: bool)
    ensures hit == (observation != Some(false)),
{
    !matches!(observation, Some(false))
}

/// Only a comparable Optional push asks for its original before commit.
pub(crate) fn nonrequired_push_base<'a, Fetch>(
    before: &'a str, optional_scope: bool, fetch: Fetch,
) -> (out: Result<Option<&'a str>, String>)
    where Fetch: FnOnce(&'a str) -> Result<(), String>,
    requires valid_push_before(before) && optional_scope
        && before@ != "0000000000000000000000000000000000000000"@
        ==> fetch.requires((before,)),
    ensures if !valid_push_before(before) {
        out matches Err(error) && error@ == "invalid push before commit"@
    } else if !optional_scope || before@ == "0000000000000000000000000000000000000000"@ {
        out == Ok(None)
    } else {
        exists|fetched: Result<(), String>| #[trigger] fetch.ensures((before,), fetched)
            && out == Ok(if fetched is Ok { Some(before) } else { None })
    },
{
    if !github_push_before(before) {
        return Err(String::from_str("invalid push before commit"));
    }
    if !optional_scope || str::eq(before, "0000000000000000000000000000000000000000") {
        return Ok(None);
    }
    let fetched = fetch(before);
    assert(fetch.ensures((before,), fetched));
    Ok(if fetched.is_ok() { Some(before) } else { None })
}

/// Compare the admitted endpoints and give only Optional the original path output.
pub(crate) fn compare_nonrequired_checkout<'a, S, Read, Select>(
    base: Option<&'a str>, candidate: &'a str, scope: Option<S>, read: Read, select: Select,
) -> (out: Result<bool, String>)
    where Read: FnOnce(&'a str, &'a str) -> Result<String, String>,
        Select: FnOnce(S, String) -> Result<bool, String>,
    requires
        forall|from: &'a str| base == Some(from) ==> #[trigger] read.requires((from, candidate)),
        forall|from: &'a str, scope_value: S, changes: String|
            base == Some(from) && scope == Some(scope_value)
                && #[trigger] read.ensures((from, candidate), Ok(changes))
            ==> #[trigger] select.requires((scope_value, changes)),
    ensures match base {
        None => out == Ok(true),
        Some(from) => exists|observed: Result<String, String>|
            #[trigger] read.ensures((from, candidate), observed) && match observed {
                Err(error) => out == Err(error),
                Ok(changes) => match scope {
                    Some(scope_value) => select.ensures((scope_value, changes), out),
                    None => out == Ok(changes@ != ""@),
                },
            },
    },
{
    let Some(from) = base else { return Ok(optional_hit(None)); };
    let observed = read(from, candidate);
    assert(read.ensures((from, candidate), observed));
    let changes = observed?;
    match scope {
        Some(scope_value) => {
            let hit = select(scope_value, changes);
            assert(select.ensures((scope_value, changes), hit));
            hit
        }
        None => Ok(!str::eq(changes.as_str(), "")),
    }
}

/// A successful probe needs no fetch. On failure fetch exactly the supplied base.
pub(crate) fn fetch_after_failed_probe<'a, Fetch>(
    base: &'a str, probe: Result<String, String>, fetch: Fetch,
) -> (out: Result<(), String>)
    where Fetch: FnOnce(&'a str) -> Result<(), String>,
    requires probe is Err ==> fetch.requires((base,)),
    ensures match probe {
        Ok(_) => out == Ok(()),
        Err(_) => fetch.ensures((base,), out),
    },
{
    match probe {
        Ok(_) => Ok(()),
        Err(_) => fetch(base),
    }
}

/// Clear only the Required manifest. An absent file lets the original mode proceed.
pub(crate) fn clear_checkout_manifest<'a, S, M: Copy, E, Remove>(
    mode: Checkout<'a, S, M>, remove: Remove,
) -> (out: Result<Checkout<'a, S, M>, (M, E)>)
    where Remove: FnOnce(M) -> Result<(), (bool, E)>,
    requires match mode {
        Checkout::Required { manifest, .. } => remove.requires((manifest,)),
        _ => true,
    },
    ensures match mode {
        Checkout::Required { manifest, .. } => exists|removed: Result<(), (bool, E)>|
            #[trigger] remove.ensures((manifest,), removed)
            && out == match removed {
                Ok(()) | Err((true, _)) => Ok(mode),
                Err((false, error)) => Err((manifest, error)),
            },
        _ => out == Ok(mode),
    },
{
    let Checkout::Required { manifest, .. } = mode else { return Ok(mode); };
    let removed = remove(manifest);
    assert(remove.ensures((manifest,), removed));
    match removed {
        Ok(()) | Err((true, _)) => Ok(mode),
        Err((false, error)) => Err((manifest, error)),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn released_prefix<'a, F: Fn(&'a str) -> Result<(), String>>(
    items: Seq<&'a str>, remove: F, end: int,
) -> bool {
    0 <= end <= items.len()
        && forall|i: usize| (i as int) < end ==>
            #[trigger] remove.ensures((items[i as int],), Ok(()))
}

/// Release the listed names in order, returning the original first deletion error.
pub(crate) fn release_items<'a, F: Fn(&'a str) -> Result<(), String> + Copy>(
    items: &[&'a str], remove: F,
) -> (out: Result<(), String>)
    requires forall|i: usize| i < items.len() ==> #[trigger] remove.requires((items@[i as int],)),
    ensures match out {
        Ok(()) => released_prefix(items@, remove, items.len() as int),
        Err(error) => exists|i: usize| i < items.len()
            && #[trigger] released_prefix(items@, remove, i as int)
            && remove.ensures((items@[i as int],), Err(error)),
    },
{
    let step = |(): (), i: usize| -> (result: Result<(), String>)
        requires i < items.len(),
        ensures remove.ensures((items@[i as int],), result),
    {
        let item = items[i];
        let result = remove(item);
        assert(remove.ensures((item,), result));
        result
    };
    let out = visit((), items.len(), step);
    proof {
        let states = choose|states: Seq<()>| #[trigger] visited(step, (), states)
            && match out {
                Ok(()) => states.len() == items.len() + 1,
                Err(error) => states.len() <= items.len()
                    && step.ensures((states.last(), (states.len() - 1) as usize), Err(error)),
            };
        let end = states.len() as int - 1;
        assert forall|i: usize| (i as int) < end implies
            #[trigger] remove.ensures((items@[i as int],), Ok(())) by {
            assert(step.ensures((states[i as int], i), Ok(states[i as int + 1])));
        }
        assert(released_prefix(items@, remove, end));
        assert(match out {
            Ok(()) => end == items.len(),
            Err(error) => {
                let failed = end as usize;
                failed < items.len() && remove.ensures((items@[failed as int],), Err(error))
            },
        });
    }
    out
}

/// Prepare the mode returned by clearing before releasing any shared Git state.
pub(crate) fn isolate_after_clear<I, T, Prepare, Worktrees, Remotes, Refs>(
    cleared: Result<I, String>, prepare: Prepare, worktrees: Worktrees,
    remove_remotes: Remotes, remove_refs: Refs,
) -> (out: Result<T, String>)
    where Prepare: FnOnce(I) -> Result<T, String>,
        Worktrees: FnOnce() -> Result<usize, String>,
        Remotes: FnOnce() -> Result<(), String>,
        Refs: FnOnce() -> Result<(), String>,
    requires
        forall|input: I| cleared == Ok(input) ==> #[trigger] prepare.requires((input,)),
        forall|input: I, prepared: Result<T, String>|
            cleared == Ok(input) && prepared is Ok && #[trigger] prepare.ensures((input,), prepared)
            ==> worktrees.requires(()),
        forall|input: I, prepared: Result<T, String>, count: Result<usize, String>|
            cleared == Ok(input) && prepared is Ok && #[trigger] prepare.ensures((input,), prepared)
            && (count matches Ok(n) && n == 1) && #[trigger] worktrees.ensures((), count)
            ==> remove_remotes.requires(()),
        forall|input: I, prepared: Result<T, String>, count: Result<usize, String>, remotes: Result<(), String>|
            cleared == Ok(input) && prepared is Ok && #[trigger] prepare.ensures((input,), prepared)
            && (count matches Ok(n) && n == 1) && #[trigger] worktrees.ensures((), count)
            && remotes is Ok && #[trigger] remove_remotes.ensures((), remotes)
            ==> remove_refs.requires(()),
    ensures match cleared {
        Err(error) => out == Err(error),
        Ok(input) => exists|prepared: Result<T, String>| #[trigger] prepare.ensures((input,), prepared)
            && match prepared {
                Err(error) => out == Err(error),
                Ok(value) => exists|count: Result<usize, String>| #[trigger] worktrees.ensures((), count)
                    && match count {
                        Err(error) => out == Err(error),
                        Ok(n) if n != 1 => out matches Err(error) &&
                            error@ == "remote removal requires a disposable checkout without linked worktrees"@,
                        Ok(_) => exists|remotes: Result<(), String>| #[trigger] remove_remotes.ensures((), remotes)
                            && match remotes {
                                Err(error) => out == Err(error),
                                Ok(()) => exists|refs: Result<(), String>| #[trigger] remove_refs.ensures((), refs)
                                    && out == match refs { Err(error) => Err(error), Ok(()) => Ok(value) },
                            },
                    },
            },
    },
{
    let input = cleared?;
    let prepared = prepare(input);
    assert(prepare.ensures((input,), prepared));
    let value = prepared?;
    let count = worktrees();
    assert(worktrees.ensures((), count));
    if !disposable(count?) {
        return Err(String::from_str("remote removal requires a disposable checkout without linked worktrees"));
    }
    let remotes = remove_remotes();
    assert(remove_remotes.ensures((), remotes));
    remotes?;
    let refs = remove_refs();
    assert(remove_refs.ensures((), refs));
    refs?;
    Ok(value)
}

/// Admit each isolate command only at its own arity and borrow its original argument slots.
pub(crate) fn route_isolation<'a, T, Selected, Optional, Required>(
    args: &'a [String], selected: Selected, optional: Optional, required: Required,
) -> (out: Result<T, String>)
    where
        Selected: FnOnce(&'a String, &'a String, &'a String) -> Result<T, String>,
        Optional: FnOnce(&'a String, &'a String, &'a String, &'a String) -> Result<T, String>,
        Required: FnOnce(&'a String, &'a String, &'a String, Option<&'a String>, &'a String)
            -> Result<T, String>,
    requires
        args.len() == 4 && args[0]@ == "isolate-selected-job"@ ==>
            selected.requires((&args[1], &args[2], &args[3])),
        args.len() == 5 && args[0]@ == "isolate-optional-job"@ ==>
            optional.requires((&args[1], &args[2], &args[3], &args[4])),
        args.len() == 5 && args[0]@ == "isolate-required-job"@ ==>
            required.requires((&args[1], &args[2], &args[3], None, &args[4])),
        args.len() == 6 && args[0]@ == "isolate-detected-job"@ ==>
            required.requires((&args[1], &args[2], &args[3], Some(&args[4]), &args[5])),
    ensures
        if args.len() == 4 && args[0]@ == "isolate-selected-job"@ {
            selected.ensures((&args[1], &args[2], &args[3]), out)
        } else if args.len() == 5 && args[0]@ == "isolate-optional-job"@ {
            optional.ensures((&args[1], &args[2], &args[3], &args[4]), out)
        } else if args.len() == 5 && args[0]@ == "isolate-required-job"@ {
            required.ensures((&args[1], &args[2], &args[3], None, &args[4]), out)
        } else if args.len() == 6 && args[0]@ == "isolate-detected-job"@ {
            required.ensures((&args[1], &args[2], &args[3], Some(&args[4]), &args[5]), out)
        } else {
            out matches Err(error) && error@ == "expected isolate-required-job EVENT CANDIDATE EVENT_REVISION CHANGED_PATHS, isolate-detected-job EVENT CANDIDATE EVENT_REVISION EXPECTED_BASE CHANGED_PATHS, isolate-selected-job EVENT CANDIDATE EVENT_REVISION or isolate-optional-job EVENT CANDIDATE EVENT_REVISION PATTERNS"@
        },
{
    if args.len() == 4 && args[0].as_str() == "isolate-selected-job" {
        selected(&args[1], &args[2], &args[3])
    } else if args.len() == 5 && args[0].as_str() == "isolate-optional-job" {
        optional(&args[1], &args[2], &args[3], &args[4])
    } else if args.len() == 5 && args[0].as_str() == "isolate-required-job" {
        required(&args[1], &args[2], &args[3], None, &args[4])
    } else if args.len() == 6 && args[0].as_str() == "isolate-detected-job" {
        required(&args[1], &args[2], &args[3], Some(&args[4]), &args[5])
    } else {
        Err(String::from_str("expected isolate-required-job EVENT CANDIDATE EVENT_REVISION CHANGED_PATHS, isolate-detected-job EVENT CANDIDATE EVENT_REVISION EXPECTED_BASE CHANGED_PATHS, isolate-selected-job EVENT CANDIDATE EVENT_REVISION or isolate-optional-job EVENT CANDIDATE EVENT_REVISION PATTERNS"))
    }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{dispatch, fetch_base, source_tool};
#[cfg(not(verus_keep_ghost))]
mod native {
    use std::fs;
    use std::io::{ErrorKind, Seek, Write};
    use std::path::Path;
    use std::process::Command;

    use super::{CheckoutPlan, Scope, detected_push_base, source_tool_pinned};
    use crate::event_git::git_text as git;
    use crate::path_units::PathScope;

    impl Scope<PathScope> {
        // verus-boundary da3f15754af762b43576c2844e88ccf0c04d329c962f5a3f2003ed1b3b808314 Supplies the ordered, trimmed scope lines and registered compiler to compile_checkout_scope.
        fn new(text: &str) -> Result<Self, String> {
            let lines: Vec<String> = text
                .lines()
                .map(str::trim)
                .filter(|line| super::scope_rule(line))
                .map(str::to_owned)
                .collect();
            super::compile_checkout_scope(lines, PathScope::from_lines)
        }

        // verus-boundary 3d77663a13350f962973f22583975e9a62d98b7e521074ba664d883e53cba237 Delegates registered scopes and supplies Bash status, original stdout and the NUL path count to bash_scope_hit.
        fn selects(&self, list: &str) -> Result<bool, String> {
            let patterns = match self {
                Self::Registered(scope) => return scope.selects(list.as_bytes()),
                Self::ShellPatterns(patterns) => patterns,
            };
            // Legacy scopes can use the runner Bash dialect, including bracket classes and extglob.
            // Pass patterns only as arguments and filenames only as NUL-delimited input.
            let mut paths = tempfile::tempfile().map_err(|e| e.to_string())?;
            paths
                .write_all(list.as_bytes())
                .and_then(|_| paths.rewind())
                .map_err(|e| e.to_string())?;
            let output = Command::new("bash")
                .args([
                    "--noprofile",
                    "--norc",
                    "-c",
                    r#"
while IFS= read -r -d '' path; do
    include=0 exclude=0
    for rule do
        if [[ $rule == '!'* ]]; then
            [[ $path == ${rule:1} ]] && exclude=1
        else
            [[ $path == $rule ]] && include=1
        fi
    done
    printf '%s%s' "$include" "$exclude" || exit 2
done
"#,
                    "scope",
                ])
                .args(patterns)
                .env_remove("BASH_ENV")
                .stdin(paths)
                .output()
                .map_err(|e| e.to_string())?;
            let count = list.as_bytes().iter().filter(|c| **c == 0).count();
            super::bash_scope_hit(output.status.success(), &output.stdout, count)
        }
    }

    type Checkout<'a> = super::Checkout<'a, PathScope, &'a Path>;

    // verus-boundary 81415adfec0b6ce70488120b272d21b2dbc93270a1c94495767aed7173cd5c2b Supplies the commit probe and exact shallow fetch of the same base to fetch_after_failed_probe.
    pub(crate) fn fetch_base(root: &Path, base: &str) -> Result<(), String> {
        let probe = git(root, &["cat-file", "-e", &format!("{base}^{{commit}}")]);
        super::fetch_after_failed_probe(base, probe, |base| {
            git(
                root,
                &["fetch", "--quiet", "--no-tags", "--depth=1", "origin", base],
            )
            .map(|_| ())
        })
    }

    // verus-boundary a3eacdf987b7faabc99d11671063c3c6ef53c8dd951d2f13c64762be5fb0c73c Supplies the original Required removal and NotFound observation, passes the successful Git worktree frames to the strict counter, and performs ordered release.
    fn isolate(
        root: &Path,
        event: &str,
        candidate: &str,
        revision: &str,
        mode: Checkout,
    ) -> Result<String, String> {
        let cleared = super::clear_checkout_manifest(mode, |manifest| {
            fs::remove_file(manifest).map_err(|error| (error.kind() == ErrorKind::NotFound, error))
        })
        .map_err(|(manifest, error)| format!("clear {}: {error}", manifest.display()));
        let (hit, base) = super::isolate_after_clear(
            cleared,
            |mode| prepare_checkout(root, event, candidate, revision, mode),
            || {
                // Remote configuration belongs to the common repository, including linked worktrees.
                let worktrees = git(root, &["worktree", "list", "--porcelain", "-z"])?;
                Ok(super::worktree_frame_count(worktrees.as_bytes()))
            },
            || {
                let listing = git(root, &["remote"])?;
                let names: Vec<_> = listing.lines().collect();
                super::release_items(&names, |remote| {
                    git(root, &["remote", "remove", "--", remote]).map(|_| ())
                })
            },
            || {
                let listing = git(
                    root,
                    &["for-each-ref", "--format=%(refname)", "refs/remotes"],
                )?;
                let names: Vec<_> = listing.lines().collect();
                super::release_items(&names, |reference| {
                    git(root, &["update-ref", "--no-deref", "-d", reference]).map(|_| ())
                })
            },
        )?;
        Ok(format!("hit={hit}\nbase={base}\n"))
    }

    // verus-boundary b8fd8a643277cc3074887e7fe2eca3afb5f3f731d76b1bab6f2f35d049caa8d0 Supplies observed HEAD and parents, Git base and diff reads, and the original checkout scope and Required manifest to the checkout contracts.
    fn prepare_checkout(
        root: &Path,
        event: &str,
        candidate: &str,
        revision: &str,
        mode: Checkout,
    ) -> Result<(bool, String), String> {
        let head;
        let observed = match git(root, &["rev-parse", "--verify", "HEAD"]) {
            Ok(raw) => {
                head = raw;
                Ok(head.trim_end())
            }
            Err(error) => Err(error),
        };
        let plan = super::checkout_plan(observed, event, candidate, revision, |candidate| {
            Ok(git(root, &["show", "-s", "--format=%P", candidate])?
                .split_ascii_whitespace()
                .map(String::from)
                .collect())
        })?;
        let scope = match &mode {
            Checkout::Optional(scope) => Some(scope),
            _ => None,
        };
        let base = match plan {
            CheckoutPlan::PullRequest(base) => Some(base),
            CheckoutPlan::Push => match &mode {
                Checkout::Required {
                    expected: Some(expected),
                    ..
                } => Some(
                    detected_push_base(revision, expected, |base| fetch_base(root, base))?
                        .to_owned(),
                ),
                Checkout::Required { expected: None, .. } => Some(super::required_push_base(
                    revision,
                    candidate,
                    |head| crate::branch_creation::new_branch_base(root, head),
                    |base| fetch_base(root, base),
                )?),
                _ => super::nonrequired_push_base(revision, scope.is_some(), |base| {
                    fetch_base(root, base)
                })?
                .map(str::to_owned),
            },
            CheckoutPlan::Unbased => None,
        };
        if let Checkout::Required { expected, manifest } = &mode {
            let hit = super::prepare_required_manifest(
                *expected,
                base.as_deref(),
                candidate,
                *manifest,
                |base, candidate| {
                    crate::worktree_manifest::changed_paths(root, base, Some(candidate))
                },
                crate::worktree_manifest::write_manifest,
            )?;
            return Ok((hit, base.unwrap_or_default()));
        }
        let hit = super::compare_nonrequired_checkout(
            base.as_deref(),
            candidate,
            scope,
            |base, candidate| {
                git(
                    root,
                    &[
                        "diff",
                        "--no-ext-diff",
                        "--no-textconv",
                        "--no-renames",
                        "--name-only",
                        "-z",
                        base,
                        candidate,
                        "--",
                    ],
                )
            },
            |scope, changes| scope.selects(&changes),
        )?;
        Ok((hit, base.unwrap_or_default()))
    }

    // verus-boundary 344e8a1eb8454bc0327a1290e886ac210b9cc5544f0c93cef68a2595065476ff Supplies Git mode bytes and observed filesystem metadata to source_profile_presence after replay admission.
    pub(crate) fn source_tool(args: &[String]) -> Result<String, String> {
        let [_, profile, mode, value] = args else {
            return Err(
                "usage: source-tool-route PROFILE --controller SHA | --exact true|false".into(),
            );
        };
        let root = Path::new(".");
        let path = crate::files::no_symlink_parents(root, profile)?;
        let head = git(root, &["rev-parse", "--verify", "HEAD^{commit}"])?;
        let head = head.trim_end();
        if !crate::verified_literals::full_oid(head) {
            return Err("expected a full checkout commit".into());
        }
        let historical = super::replay(mode, value, head)
            .ok_or("expected --controller SHA or --exact true|false")?;
        let mode = git(
            root,
            &[
                "--literal-pathspecs",
                "ls-tree",
                "-z",
                "--full-tree",
                "--format=%(objectmode)",
                head,
                "--",
                profile,
            ],
        )?;
        let metadata = fs::metadata(&path)
            .map(|info| info.is_file())
            .map_err(|error| (error.kind() == ErrorKind::NotFound, error));
        let present =
            super::source_profile_presence(&mode, metadata).map_err(|error| match error {
                super::SourceProfileError::Read(error) => {
                    format!("read source profile {profile}: {error}")
                }
                super::SourceProfileError::NotTrackedRegular => {
                    format!("expected a tracked regular source profile: {profile}")
                }
            })?;
        match source_tool_pinned(present, historical) {
            Some(true) => Ok("route=pinned\n".into()),
            Some(false) => Ok("route=historical\n".into()),
            None => Err(format!("source requires missing tool profile: {profile}")),
        }
    }

    // verus-boundary e30cf83a1f4c4904ac10946bda16401178fe84bc6731ae9d769d4a93e29b8dd8 Supplies native checkout operations to route_isolation and converts only the admitted scope and manifest arguments.
    pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
        let root = Path::new(".");
        super::route_isolation(
            args,
            |event, candidate, revision| {
                isolate(root, event, candidate, revision, Checkout::Selected)
            },
            |event, candidate, revision, rules| {
                isolate(
                    root,
                    event,
                    candidate,
                    revision,
                    Checkout::Optional(Scope::new(rules)?),
                )
            },
            |event, candidate, revision, expected, manifest| {
                isolate(
                    root,
                    event,
                    candidate,
                    revision,
                    Checkout::Required {
                        expected: expected.map(String::as_str),
                        manifest: Path::new(manifest),
                    },
                )
            },
        )
    }
}
