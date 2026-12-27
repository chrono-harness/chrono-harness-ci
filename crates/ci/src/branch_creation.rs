//! Determine the comparison base identified by a GitHub branch creation event.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{full_oid, object_id};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::full_oid;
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

/// GitHub caps the push commit list at 2048. A full list at the cap may be truncated.
pub fn complete_push_count(count: usize, size: Option<u64>, distinct: Option<u64>) -> (valid: bool)
    ensures valid == (count < 2048 && (size is Some ==> size.unwrap() as int == count)
        && (distinct is Some ==> distinct.unwrap() as int <= count)),
{
    count < 2048 && match size { Some(n) => n == count as u64, None => true }
        && match distinct { Some(n) => n <= count as u64, None => true }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::new_branch_base;
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Comparison, github_oid};
    use crate::{
        codec,
        verified_literals::{identifier, require_all, visit},
    };
    use serde_json::Value;
    use std::{collections::HashSet, env, fs, path::Path, process::Command};

    // verus-boundary 429159ab20fd9dfdae6b9d7d71fa0e04478c01f8379bcee303eb077d8e197d6b Feeds paginated GitHub commit identities to ordered visit and complete_range, retaining a single merge base.
    fn compare(
        repository: &str,
        before: &str,
        head: &str,
        commits: &HashSet<&str>,
    ) -> Result<String, String> {
        let endpoint = format!("repos/{repository}/compare/{before}...{head}");
        let (observed, base) = visit(
            (HashSet::new(), None::<String>),
            commits.len().max(1).div_ceil(100),
            |(observed, base), i| {
                let page = i + 1;
                let response = Command::new("gh").args(["api", "--method", "GET", &endpoint, "-F",
                "per_page=100", "-F", &format!("page={page}"), "--jq",
                "{base: .merge_base_commit.sha, total: .total_commits, commits: [.commits[].sha]}"])
                .output().map_err(|e| format!("read GitHub comparison: {e}"))?;
                if !response.status.success() {
                    return Err(format!("cannot read pinned comparison {before}...{head}"));
                }
                let data = codec::json(&response.stdout)?;
                require_all(
                    &[data["total"].as_u64() == Some(commits.len() as u64)],
                    "comparison count differs from push payload",
                )?;
                let selected = data["base"]
                    .as_str()
                    .filter(|s| github_oid(s))
                    .ok_or("comparison has no merge base")?;
                require_all(
                    &[base.as_deref().is_none_or(|prior| prior == selected)],
                    "comparison pages disagree on the merge base",
                )?;
                let rows = data["commits"]
                    .as_array()
                    .ok_or("missing comparison commits")?;
                let observed = visit(observed, rows.len(), |mut seen, j| {
                    let id = rows[j].as_str().ok_or("invalid comparison commit")?;
                    require_all(
                        &[commits.contains(id), seen.insert(id.to_owned())],
                        "comparison commits differ from push payload",
                    )?;
                    Ok::<_, String>(seen)
                })?;
                Ok((observed, Some(selected.to_owned())))
            },
        )?;
        let base = base.ok_or("missing comparison base")?;
        if !super::complete_range(observed.len(), commits.len(), &base, head) {
            return Err("incomplete new branch comparison".into());
        }
        Ok(base)
    }

    // verus-boundary 76fe141ce23a84e7f66b20c983d26cc973acaac34f8ec83a3b613595513f9024 Parses the first parent header of Git cat-file output using github_oid.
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
        let parent = object
            .stdout
            .split(|&b| b == b'\n')
            .take_while(|line| !line.is_empty())
            .find_map(|line| line.strip_prefix(b"parent "))
            .and_then(|bytes| std::str::from_utf8(bytes).ok())
            .filter(|s| github_oid(s))
            .ok_or("introduced commit has no comparison parent")?;
        Ok(parent.to_owned())
    }

    // verus-boundary 0be025a6534664ed04efa63f40097c08177c33f8ef5cc6fdbd5717768b698dce Decodes optional numeric fields in the push event JSON.
    fn count_field(event: &Value, key: &str) -> Result<Option<u64>, String> {
        event
            .get(key)
            .map(|v| {
                v.as_u64()
                    .ok_or_else(|| format!("invalid {key} in push payload"))
            })
            .transpose()
    }

    // verus-boundary d9281a71f16a8452834a10add27025dd92043b1367c49b354230cdffc709ecfa Reads the event and feeds its inventory, link and full Git identities to the verified comparison decisions.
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
            return match decision {
                Comparison::Head => Ok(head.to_owned()),
                Comparison::Parent => first_parent(root, head),
                Comparison::Remote => {
                    crate::selected_checkout::fetch_base(root, first)?;
                    let parent = first_parent(root, first)?;
                    let base = compare(&repository, &parent, head, &commits)?;
                    Ok(super::parent_comparison(&parent, base)?)
                }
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
