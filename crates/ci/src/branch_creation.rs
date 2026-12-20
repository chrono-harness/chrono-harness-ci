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

pub enum Comparison { Head, Parent, Remote }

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

    // verus-boundary 463e1d2cc48fbf131f779536e49f8b892e907fc19092ab3c8055df5d8c22f7ab Reads push payload and environment for complete_push_count, push_tip and comparison before requesting native history.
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
                event["ref"] == reference,
                event["before"] == ZERO,
                event["after"] == head,
                event["created"] == true,
                event["deleted"] == false,
            ],
            "push payload does not identify the triggering branch creation",
        )?;
        let entries = event["commits"].as_array().ok_or("missing push commits")?;
        if !super::complete_push_count(
            entries.len(),
            count_field(&event, "size")?,
            count_field(&event, "distinct_size")?,
        ) {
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
        if !super::push_tip(
            commits.is_empty(),
            commits.contains(head),
            !tip.is_null(),
            tip["id"] == head,
            tip["distinct"] == true,
        ) {
            return Err("push inventory disagrees with the triggering tip".into());
        }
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
