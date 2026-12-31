//! Determine the comparison base identified by a GitHub branch creation event.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{full_oid, incremental_receipts::equal_bytes, object_id};
#[cfg(not(verus_keep_ghost))]
use crate::{incremental_receipts::equal_bytes, verified_literals::full_oid};
use vstd::string::StringExecFns;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn github_oid(value:&str) -> (ok:bool)
    ensures ok == (value.spec_bytes().len() == 40 && object_id(value.spec_bytes())),
{
    value.as_bytes().len() == 40 && full_oid(value)
}

pub fn push_tip(empty:bool, contains_head:bool, present:bool, matching:bool, distinct:bool) -> (ok:bool)
    ensures ok == ((empty || contains_head) && (!present || matching && (!empty || !distinct))),
{
    if !empty && !contains_head { return false; }
    !present || matching && (!empty || !distinct)
}

/// Abbreviations in push links only corroborate full object IDs from the event.
pub fn abbreviation(short: &str, full: &str) -> (ok: bool)
    ensures ok == (short.spec_bytes().len() == 12 && full.spec_bytes().len() == 40
        && object_id(full.spec_bytes())
        && short.spec_bytes() == full.spec_bytes().subrange(0, 12)),
{
    if short.as_bytes().len() != 12 || !github_oid(full) { return false; }
    let mut i = 0usize;
    while i < 12
        invariant
            0 <= i <= 12, short.spec_bytes().len() == 12, full.spec_bytes().len() == 40,
            forall|j: int| 0 <= j < i ==> short.spec_bytes()[j] == full.spec_bytes()[j],
        decreases 12 - i,
    {
        if short.as_bytes()[i] != full.as_bytes()[i] {
            assert(short.spec_bytes()[i as int] != full.spec_bytes().subrange(0, 12)[i as int]);
            return false;
        }
        i += 1;
    }
    assert(short.spec_bytes() =~= full.spec_bytes().subrange(0, 12));
    true
}

pub fn bound_inventory(forced_off: bool, matching: bool, distinct: bool, tip_last: bool,
    introduced: bool, count: usize, advertised: Option<u64>) -> (ok: bool)
    ensures ok == (forced_off && matching && distinct && tip_last && introduced
        && (advertised is Some ==> advertised.unwrap() as int == count)),
{
    forced_off && matching && distinct && tip_last && introduced
        && match advertised { Some(n) => n == count as u64, None => true }
}

/// For the native URL shapes the event must bind a non-forced creation to
/// the exact tip. Only a matching branch link with no commits means no diff.
pub fn created_range(bound: bool, branch: bool, single: bool, span: bool, count: usize)
    -> (out: Result<Comparison, &'static str>)
    ensures
        (out == Ok::<Comparison,&str>(Comparison::Head)) == (bound && branch && count == 0),
        (out == Ok::<Comparison,&str>(Comparison::Parent)) == (bound && single && count == 1),
        (out == Ok::<Comparison,&str>(Comparison::Remote)) == (bound && span && count >= 2),
        (out is Err) == (!bound || !(branch && count == 0 || single && count == 1 || span && count >= 2)),
{
    if bound {
        if branch && count == 0 { return Ok(Comparison::Head); }
        if single && count == 1 { return Ok(Comparison::Parent); }
        if span && count >= 2 { return Ok(Comparison::Remote); }
    }
    Err("comparison does not match the branch creation inventory")
}

pub enum Comparison { Head, Parent, Remote }

/// The first empty line ends the headers. Match the field before validating its value.
pub(crate) open spec fn header_stop(s: Seq<u8>, i: int) -> bool {
    0 <= i <= s.len() && (i == s.len() ||
        (i == 0 || s[i-1] == 10) &&
        (s[i] == 10 || i+7 <= s.len() && s.subrange(i,i+7) == "parent ".spec_bytes()))
}

pub(crate) open spec fn parent_field(s: Seq<u8>, i: int, value: Option<&[u8]>) -> bool {
    &&& header_stop(s,i)
    &&& forall|j:int| 0 <= j < i ==> !#[trigger] header_stop(s,j)
    &&& if i == s.len() || s[i] == 10 { value is None } else {
        value matches Some(raw) && {
            let end = i+7+raw.len();
            &&& end <= s.len()
            &&& end == s.len() || s[end] == 10
            &&& raw@ == s.subrange(i+7,end)
            &&& forall|j:int| 0 <= j < raw.len() ==> #[trigger] raw@[j] != 10
        }
    }
}

/// Borrow just the first parent value. The message need not be UTF-8.
pub(crate) fn parent_header(bytes: &[u8]) -> (value: Option<&[u8]>)
    ensures exists|i:int| #[trigger] parent_field(bytes@,i,value),
{
    proof { reveal_strlit("parent "); }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j:int| 0 <= j < i ==> !#[trigger] header_stop(bytes@,j),
        decreases bytes.len()-i,
    {
        if i == 0 || bytes[i-1] == b'\n' {
            if bytes[i] == b'\n' {
                assert(parent_field(bytes@,i as int,None));
                return None;
            }
            if bytes.len()-i >= 7 {
                let (key, tail) = bytes.split_at(i).1.split_at(7);
                assert(key@ =~= bytes@.subrange(i as int,i+7));
                if equal_bytes(key, "parent ".as_bytes()) {
                    let mut n = 0usize;
                    while n < tail.len() && tail[n] != b'\n'
                        invariant n <= tail.len(), forall|k:int| 0 <= k < n ==> #[trigger] tail@[k] != 10,
                        decreases tail.len()-n,
                    { n += 1; }
                    let raw = tail.split_at(n).0;
                    assert(raw@ =~= bytes@.subrange(i+7,i+7+n));
                    assert(parent_field(bytes@,i as int,Some(raw)));
                    return Some(raw);
                }
            }
        }
        assert(!header_stop(bytes@,i as int));
        i += 1;
    }
    assert(parent_field(bytes@,i as int,None));
    None
}

/// Only a span needs the first introduced object fetched before reading its parent.
pub(crate) fn creation_start<'a,F,R>(
    decision: &Comparison, head: &'a str, first: &'a str, fetch: F, read: R,
) -> (out: Result<String,String>)
    where F: FnOnce(&'a str) -> Result<(),String>, R: FnOnce(&'a str) -> Result<String,String>,
    requires
        *decision is Parent ==> read.requires((head,)),
        *decision is Remote ==> fetch.requires((first,)),
        *decision is Remote && fetch.ensures((first,),Ok(())) ==> read.requires((first,)),
    ensures match *decision {
        Comparison::Head => out matches Ok(id) && id@ == head@,
        Comparison::Parent => read.ensures((head,),out),
        Comparison::Remote => (out matches Err(e) && fetch.ensures((first,),Err(e)))
            || (fetch.ensures((first,),Ok(())) && read.ensures((first,),out)),
    },
{
    match decision {
        Comparison::Head => Ok(head.to_owned()),
        Comparison::Parent => read(head),
        Comparison::Remote => {
            let result = fetch(first);
            assert(fetch.ensures((first,),result));
            result?;
            read(first)
        }
    }
}

/// The reported merge base must be the first introduced commit's parent.
pub fn parent_comparison(parent: &str, base: String) -> (result: Result<String, &'static str>)
    ensures
        (result is Ok) == (parent@ == base@),
        result is Ok ==> result.unwrap()@ == parent@,
{
    if parent == base.as_str() {
        Ok(base)
    } else {
        Err("comparison does not start at the first parent")
    }
}

pub fn comparison(single:bool, same:bool, count:usize) -> (result:Result<Comparison,&'static str>)
    ensures
        (result == Ok::<Comparison,&str>(Comparison::Head)) == ((single || same) && count == 0),
        (result == Ok::<Comparison,&str>(Comparison::Parent)) == (single && count == 1),
        (result == Ok::<Comparison,&str>(Comparison::Remote)) == (!single && !same),
        (result is Err) == (single && count > 1 || !single && same && count != 0),
{
    if single {
        match count {
            0 => Ok(Comparison::Head),
            1 => Ok(Comparison::Parent),
            _ => Err("single commit comparison disagrees with push inventory"),
        }
    } else if same {
        if count == 0 { Ok(Comparison::Head) } else { Err("empty comparison has introduced commits") }
    } else { Ok(Comparison::Remote) }
}

pub fn complete_range(observed:usize, expected:usize, base:&str, head:&str) -> (ok:bool)
    ensures ok == (observed == expected && (expected == 0 ==> base@ == head@)),
{
    observed == expected && (expected != 0 || base == head)
}

pub(crate) enum PushCountField {
    Missing,
    Null,
    NonUnsigned,
    Unsigned(u64),
}

/// Only an absent field omits the count. Preserve the field name in the error.
pub(crate) fn optional_push_count(key: &str, field: PushCountField)
    -> (count: Result<Option<u64>, String>)
    ensures match field {
        PushCountField::Missing => count == Ok::<_, String>(None),
        PushCountField::Unsigned(n) => count == Ok::<_, String>(Some(n)),
        PushCountField::Null | PushCountField::NonUnsigned => count matches Err(error)
            && error@ == "invalid "@ + key@ + " in push payload"@,
    },
{
    match field {
        PushCountField::Missing => Ok(None),
        PushCountField::Unsigned(n) => Ok(Some(n)),
        PushCountField::Null | PushCountField::NonUnsigned => {
            Err(String::from_str("invalid ").concat(key).concat(" in push payload"))
        }
    }
}

/// GitHub caps the push commit list at 2048. A full list at the cap may be truncated.
pub fn complete_push_count(count: usize, size: Option<u64>, distinct: Option<u64>) -> (valid: bool)
    ensures valid == (count < 2048 && (size is Some ==> size.unwrap() as int == count)
        && (distinct is Some ==> distinct.unwrap() as int <= count)),
{
    count < 2048 && match size { Some(n) => n == count as u64, None => true }
        && match distinct { Some(n) => n <= count as u64, None => true }
}

/// Even an empty inventory needs one response for its merge base.
pub(crate) fn comparison_pages(count: usize) -> (pages: usize)
    ensures pages == if count == 0 { 1 } else { (count as int - 1) / 100 + 1 },
{
    if count == 0 { 1 } else { (count - 1) / 100 + 1 }
}

pub(crate) open spec fn comparison_total_result(total: Option<u64>, count: usize)
    -> Result<(), &'static str>
{
    if total matches Some(n) && n as int == count { Ok(()) }
    else { Err("comparison count differs from push payload") }
}

/// Unlike the event counts, every comparison response must supply its total.
pub(crate) fn comparison_total(total: Option<u64>, count: usize) -> (out: Result<(), &'static str>)
    ensures out == comparison_total_result(total, count),
{
    match total {
        Some(n) if n == count as u64 => Ok(()),
        _ => Err("comparison count differs from push payload"),
    }
}

pub(crate) open spec fn comparison_base_result<'a>(selected: Option<&'a str>, prior: Option<&str>)
    -> Result<&'a str, &'static str>
{
    match selected {
        Some(id) if id.spec_bytes().len() == 40 && object_id(id.spec_bytes()) => {
            if prior is None || prior.unwrap()@ == id@ { Ok(id) }
            else { Err("comparison pages disagree on the merge base") }
        },
        _ => Err("comparison has no merge base"),
    }
}

/// Keep the same full merge-base ID on every page.
pub(crate) fn comparison_base<'a>(selected: Option<&'a str>, prior: Option<&str>)
    -> (out: Result<&'a str, &'static str>)
    ensures out == comparison_base_result(selected, prior),
{
    match selected {
        Some(id) if github_oid(id) => {
            if match prior { None => true, Some(base) => base == id } { Ok(id) }
            else { Err("comparison pages disagree on the merge base") }
        },
        _ => Err("comparison has no merge base"),
    }
}

/// Validate the total and merge base before visiting the same page's commits.
pub(crate) fn accept_comparison_page<'a, Page, S, Total, Base, Rows>(
    page: &'a Page, count: usize, prior: Option<&str>, seen: S,
    read_total: Total, read_base: Base, visit_rows: Rows,
) -> (out: Result<(S, &'a str), String>)
    where Total: FnOnce(&'a Page) -> Option<u64>,
        Base: FnOnce(&'a Page) -> Option<&'a str>,
        Rows: FnOnce(&'a Page, S) -> Result<S, String>,
    requires
        read_total.requires((page,)),
        forall|total: Option<u64>| #[trigger] read_total.ensures((page,), total)
            && comparison_total_result(total, count) is Ok ==> read_base.requires((page,)),
        forall|total: Option<u64>, selected: Option<&'a str>|
            #[trigger] read_total.ensures((page,), total) && comparison_total_result(total, count) is Ok
            && #[trigger] read_base.ensures((page,), selected) && comparison_base_result(selected, prior) is Ok
            ==> visit_rows.requires((page, seen)),
    ensures
        exists|total: Option<u64>| #[trigger] read_total.ensures((page,), total)
            && match comparison_total_result(total, count) {
                Err(error) => out matches Err(message) && message@ == error@,
                Ok(()) => exists|selected: Option<&'a str>| #[trigger] read_base.ensures((page,), selected)
                    && match comparison_base_result(selected, prior) {
                        Err(error) => out matches Err(message) && message@ == error@,
                        Ok(base) => exists|rows: Result<S, String>| #[trigger] visit_rows.ensures((page, seen), rows)
                            && out == match rows {
                                Ok(next) => Ok((next, base)),
                                Err(error) => Err(error),
                            },
                    },
            },
{
    let total = read_total(page);
    assert(read_total.ensures((page,), total));
    if let Err(error) = comparison_total(total, count) {
        return Err(String::from_str(error));
    }
    let selected = read_base(page);
    assert(read_base.ensures((page,), selected));
    let base = match comparison_base(selected, prior) {
        Ok(base) => base,
        Err(error) => return Err(String::from_str(error)),
    };
    let rows = visit_rows(page, seen);
    assert(visit_rows.ensures((page, seen), rows));
    Ok((rows?, base))
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::new_branch_base;
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Comparison, PushCountField, github_oid, optional_push_count};
    use crate::{
        codec,
        verified_literals::{identifier, require_all, visit},
    };
    use serde_json::Value;
    use std::{collections::HashSet, env, fs, path::Path, process::Command};

    // verus-boundary 67cb6ddb51ddbd889c90a34f4eacd1248f4d386a42fb1a8c56a837210463249a Runs the fixed comparison request and supplies one decoded page and its original rows to accept_comparison_page.
    fn compare(
        repository: &str,
        before: &str,
        head: &str,
        commits: &HashSet<&str>,
    ) -> Result<String, String> {
        let endpoint = format!("repos/{repository}/compare/{before}...{head}");
        let (observed, base) = visit(
            (HashSet::new(), None::<String>),
            super::comparison_pages(commits.len()),
            |(observed, base), i| {
                let page = i + 1;
                let response = Command::new("gh").args(["api", "--method", "GET", &endpoint, "-F",
                "per_page=100", "-F", &format!("page={page}"), "--jq",
                "{base: .merge_base_commit.sha, total: .total_commits, commits: [.commits[].sha]}"])
                .output().map_err(|e| format!("read GitHub comparison: {e}"))?;
                if !response.status.success() {
                    return Err(format!("cannot read pinned comparison {before}...{head}"));
                }
                let data: Value = codec::json(&response.stdout)?;
                let (observed, selected) = super::accept_comparison_page(
                    &data,
                    commits.len(),
                    base.as_deref(),
                    observed,
                    |page| page["total"].as_u64(),
                    |page| page["base"].as_str(),
                    |page, observed| {
                        let rows = page["commits"]
                            .as_array()
                            .ok_or("missing comparison commits")?;
                        visit(observed, rows.len(), |mut seen, j| {
                            let id = rows[j].as_str().ok_or("invalid comparison commit")?;
                            require_all(
                                &[commits.contains(id), seen.insert(id.to_owned())],
                                "comparison commits differ from push payload",
                            )?;
                            Ok::<_, String>(seen)
                        })
                    },
                )?;
                Ok((observed, Some(selected.to_owned())))
            },
        )?;
        let base = base.ok_or("missing comparison base")?;
        if !super::complete_range(observed.len(), commits.len(), &base, head) {
            return Err("incomplete new branch comparison".into());
        }
        Ok(base)
    }

    // verus-boundary 6e7f614c55978959e60a8735f99a024cdee89fbb25af246e5fe7a5bb1310e159 Reads commit bytes from Git and decodes the selected parent_header with github_oid.
    fn first_parent(root: &Path, head: &str) -> Result<String, String> {
        // A shallow checkout still has the commit object with its original parents.
        let object = Command::new("git")
            .current_dir(root)
            .args(["cat-file", "commit", head])
            .output()
            .map_err(|e| e.to_string())?;
        if !object.status.success() {
            return Err("cannot read the introduced commit".into());
        }
        let parent = super::parent_header(&object.stdout)
            .and_then(|bytes| std::str::from_utf8(bytes).ok())
            .filter(|s| github_oid(s))
            .ok_or("introduced commit has no comparison parent")?;
        Ok(parent.to_owned())
    }

    // verus-boundary cf6d90c71c77f5434d3d2160114b41902bea4562f2fe2af40a0c0bf195b3da49 Projects serde's key presence, JSON null and unsigned conversion to optional_push_count.
    fn count_field(event: &Value, key: &str) -> Result<Option<u64>, String> {
        let field = match event.get(key) {
            None => PushCountField::Missing,
            Some(Value::Null) => PushCountField::Null,
            Some(value) => match value.as_u64() {
                Some(n) => PushCountField::Unsigned(n),
                None => PushCountField::NonUnsigned,
            },
        };
        optional_push_count(key, field)
    }

    // verus-boundary c936ba2de5c2679a5753f3a27dad4c08047741d28fd8f0b12066bdca5c7a1cf4 Projects event IDs into creation_start and supplies Git and comparison responses.
    pub(crate) fn new_branch_base(root: &Path, head: &str) -> Result<String, String> {
        const ZERO: &str = "0000000000000000000000000000000000000000";
        let read_env =
            |key| env::var(key).map_err(|_| format!("missing {key} for new branch comparison"));
        let event =
            codec::json(&fs::read(read_env("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?)?;
        let reference = read_env("GITHUB_REF")?;
        require_all(
            &[
                reference.starts_with("refs/heads/"),
                github_oid(head),
                event["ref"] == reference,
                event["before"] == ZERO,
                event["after"] == head,
                event["created"] == true,
                event["deleted"] == false,
            ],
            "push payload does not identify the triggering branch creation",
        )?;
        let entries = event["commits"].as_array().ok_or("missing push commits")?;
        let distinct_size = count_field(&event, "distinct_size")?;
        if !super::complete_push_count(entries.len(), count_field(&event, "size")?, distinct_size) {
            return Err("incomplete push commit inventory".into());
        }
        let commits = visit(HashSet::new(), entries.len(), |mut commits, i| {
            let entry = &entries[i];
            let sha = entry["id"]
                .as_str()
                .filter(|s| github_oid(s))
                .ok_or("invalid push commit")?;
            require_all(&[commits.insert(sha)], "duplicate push commit")?;
            Ok::<_, String>(commits)
        })?;
        let tip = &event["head_commit"];
        let server = read_env("GITHUB_SERVER_URL")?;
        let repository = read_env("GITHUB_REPOSITORY")?;
        let valid_part = |s: &str| identifier(s.as_bytes(), false);
        if server.is_empty()
            || !repository
                .split_once('/')
                .is_some_and(|(owner, repo)| valid_part(owner) && valid_part(repo))
        {
            return Err("invalid GitHub repository identity".into());
        }
        let prefix = format!("{server}/{repository}/");
        let target = event["compare"]
            .as_str()
            .and_then(|s| s.strip_prefix(&prefix))
            .ok_or("missing immutable comparison for this repository")?;
        // A branch link is evidence about the event, never a revision to resolve.
        let branch = reference
            .strip_prefix("refs/heads/")
            .filter(|b| !b.is_empty() && !b.contains(".."));
        let by_ref = target
            .strip_prefix("compare/")
            .is_some_and(|name| Some(name) == branch);
        let short = target.strip_prefix("commit/").filter(|id| *id != head);
        let range = target
            .strip_prefix("compare/")
            .and_then(|s| s.split_once("^..."));
        if by_ref || short.is_some() || range.is_some() {
            let first = entries
                .first()
                .and_then(|row| row["id"].as_str())
                .unwrap_or_default();
            let bound = super::bound_inventory(
                event["forced"] == false,
                tip["id"] == head,
                tip["distinct"] == true,
                entries.last().is_none_or(|e| e["id"] == head),
                entries.iter().all(|e| e["distinct"] == true),
                entries.len(),
                distinct_size,
            );
            let decision = super::created_range(
                bound,
                by_ref,
                short.is_some_and(|id| super::abbreviation(id, head)),
                range.is_some_and(|(from, to)| {
                    super::abbreviation(from, first) && super::abbreviation(to, head)
                }),
                commits.len(),
            )?;
            let start = super::creation_start(
                &decision,
                head,
                first,
                |id| crate::selected_checkout::fetch_base(root, id),
                |id| first_parent(root, id),
            )?;
            return if matches!(decision, Comparison::Remote) {
                let base = compare(&repository, &start, head, &commits)?;
                Ok(super::parent_comparison(&start, base)?)
            } else {
                Ok(start)
            };
        }
        if !super::push_tip(
            commits.is_empty(),
            commits.contains(head),
            !tip.is_null(),
            tip["id"] == head,
            tip["distinct"] == true,
        ) {
            return Err("push inventory disagrees with the triggering tip".into());
        }
        let single = target == format!("commit/{head}");
        let before = if single {
            head
        } else {
            target
                .strip_prefix("compare/")
                .and_then(|s| s.strip_suffix(&format!("...{head}")))
                .filter(|s| github_oid(s))
                .ok_or("invalid immutable push comparison")?
        };
        match super::comparison(single, before == head, commits.len())? {
            Comparison::Head => Ok(head.to_owned()),
            Comparison::Parent => first_parent(root, head),
            Comparison::Remote => compare(&repository, before, head, &commits),
        }
    }
}
