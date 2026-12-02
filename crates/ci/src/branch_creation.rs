//! Determine the comparison base identified by a GitHub branch creation event.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
    use crate::{codec, verified_literals::full_oid};
    use serde_json::Value;
    use std::{collections::HashSet, env, fs, path::Path, process::Command};

    fn github_oid(value: &str) -> bool {
        value.len() == 40 && full_oid(value)
    }

    fn compare(
        repository: &str,
        before: &str,
        head: &str,
        commits: &HashSet<&str>,
    ) -> Result<String, String> {
        let endpoint = format!("repos/{repository}/compare/{before}...{head}");
        let mut observed = HashSet::new();
        let mut base = None;
        for page in 1..=commits.len().max(1).div_ceil(100) {
            let response = Command::new("gh").args(["api", "--method", "GET", &endpoint, "-F",
                "per_page=100", "-F", &format!("page={page}"), "--jq",
                "{base: .merge_base_commit.sha, total: .total_commits, commits: [.commits[].sha]}"])
                .output().map_err(|e| format!("read GitHub comparison: {e}"))?;
            if !response.status.success() {
                return Err(format!("cannot read pinned comparison {before}...{head}"));
            }
            let data = codec::json(&response.stdout)?;
            if data["total"].as_u64() != Some(commits.len() as u64) {
                return Err("comparison count differs from push payload".into());
            }
            let selected = data["base"]
                .as_str()
                .filter(|s| github_oid(s))
                .ok_or("comparison has no merge base")?;
            if base.as_deref().is_some_and(|prior| prior != selected) {
                return Err("comparison pages disagree on the merge base".into());
            }
            base = Some(selected.to_owned());
            for value in data["commits"]
                .as_array()
                .ok_or("missing comparison commits")?
            {
                let id = value.as_str().ok_or("invalid comparison commit")?;
                if !commits.contains(id) || !observed.insert(id.to_owned()) {
                    return Err("comparison commits differ from push payload".into());
                }
            }
        }
        let base = base.ok_or("missing comparison base")?;
        if observed.len() != commits.len() || (commits.is_empty() && base != head) {
            return Err("incomplete new branch comparison".into());
        }
        Ok(base)
    }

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

    fn count_field(event: &Value, key: &str) -> Result<Option<u64>, String> {
        event
            .get(key)
            .map(|v| {
                v.as_u64()
                    .ok_or_else(|| format!("invalid {key} in push payload"))
            })
            .transpose()
    }

    pub(crate) fn new_branch_base(root: &Path, head: &str) -> Result<String, String> {
        const ZERO: &str = "0000000000000000000000000000000000000000";
        let read_env =
            |key| env::var(key).map_err(|_| format!("missing {key} for new branch comparison"));
        let event =
            codec::json(&fs::read(read_env("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?)?;
        let reference = read_env("GITHUB_REF")?;
        if !reference.starts_with("refs/heads/")
            || event["ref"] != reference
            || event["before"] != ZERO
            || event["after"] != head
            || event["created"] != true
            || event["deleted"] != false
        {
            return Err("push payload does not identify the triggering branch creation".into());
        }
        let entries = event["commits"].as_array().ok_or("missing push commits")?;
        if !super::complete_push_count(
            entries.len(),
            count_field(&event, "size")?,
            count_field(&event, "distinct_size")?,
        ) {
            return Err("incomplete push commit inventory".into());
        }
        let mut commits = HashSet::new();
        for entry in entries {
            let sha = entry["id"]
                .as_str()
                .filter(|s| github_oid(s))
                .ok_or("invalid push commit")?;
            if !commits.insert(sha) {
                return Err("duplicate push commit".into());
            }
        }
        let tip = &event["head_commit"];
        if (!commits.is_empty() && !commits.contains(head))
            || (!tip.is_null()
                && (tip["id"] != head || (commits.is_empty() && tip["distinct"] == true)))
        {
            return Err("push inventory disagrees with the triggering tip".into());
        }
        let server = read_env("GITHUB_SERVER_URL")?;
        let repository = read_env("GITHUB_REPOSITORY")?;
        let valid_part = |s: &str| {
            !s.is_empty()
                && s.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
        };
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
        if target == format!("commit/{head}") {
            return match commits.len() {
                0 => Ok(head.to_owned()),
                1 => first_parent(root, head),
                _ => Err("single commit comparison disagrees with push inventory".into()),
            };
        }
        let before = target
            .strip_prefix("compare/")
            .and_then(|s| s.strip_suffix(&format!("...{head}")))
            .filter(|s| github_oid(s))
            .ok_or("invalid immutable push comparison")?;
        if before == head {
            return if commits.is_empty() {
                Ok(head.to_owned())
            } else {
                Err("empty comparison has introduced commits".into())
            };
        }
        compare(&repository, before, head, &commits)
    }
}
