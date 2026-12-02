//! Finalize an already selected GitHub job's disposable checkout.
#[cfg(verus_keep_ghost)]
use super::{full_oid, hex_content, hex_digit, object_id};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::{full_oid, hex_content};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
use vstd::contrib::exec_spec::ExecSpecEq;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// The before field may be all zeros on branch creation.
pub fn github_push_before(value: &str) -> (ok: bool)
    ensures ok == (value.spec_bytes().len() == 40
        && forall|i: int| 0 <= i < value.spec_bytes().len() ==> hex_digit(#[trigger] value.spec_bytes()[i])),
{
    value.len() == 40 && hex_content(value.as_bytes()).is_some()
}

pub fn github_checkout_matches(candidate: &str, head: &str) -> (ok: bool)
    ensures ok == (candidate.spec_bytes().len() == 40 && object_id(candidate.spec_bytes()) && candidate@ == head@),
{
    candidate.len() == 40 && full_oid(candidate) && <&str>::exec_eq(candidate, head)
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::dispatch;
#[cfg(not(verus_keep_ghost))]
mod native {
    use std::path::Path;
    use std::process::Command;

    use super::{github_checkout_matches, github_push_before};
    use crate::event_git::pull_request_base;

    fn git(root: &Path, args: &[&str]) -> Result<String, String> {
        let output = Command::new("git")
            .current_dir(root)
            .args(args)
            .output()
            .map_err(|error| error.to_string())?;
        if !output.status.success() {
            return Err(format!(
                "git {}: {}",
                args[0],
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        String::from_utf8(output.stdout).map_err(|error| error.to_string())
    }

    fn isolate(
        root: &Path,
        event: &str,
        candidate: &str,
        revision: &str,
    ) -> Result<String, String> {
        let head = git(root, &["rev-parse", "--verify", "HEAD"])?;
        if !github_checkout_matches(candidate, head.trim_end()) {
            return Err("checkout differs from the GitHub event commit".into());
        }
        let (hit, base) = match event {
            "pull_request" => {
                let parents = git(root, &["show", "-s", "--format=%P", candidate])?
                    .split_ascii_whitespace()
                    .map(String::from)
                    .collect::<Vec<_>>();
                let base = pull_request_base(&parents, revision)
                    .ok_or("candidate must have the triggering head as its second parent")?;
                // Both endpoints of renames count. UTF-8 path decoding is required by the manifest consumer.
                let changes = git(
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
                )?;
                (!changes.is_empty(), base.to_owned())
            }
            "push" if !github_push_before(revision) => {
                return Err("invalid push before commit".into());
            }
            _ => (true, String::new()),
        };

        // Remote configuration belongs to the common repository, including all linked worktrees.
        let worktrees = git(root, &["worktree", "list", "--porcelain", "-z"])?;
        if worktrees
            .split("\0\0")
            .filter(|entry| !entry.is_empty())
            .count()
            != 1
        {
            return Err(
                "remote removal requires a disposable checkout without linked worktrees".into(),
            );
        }
        for remote in git(root, &["remote"])?.lines() {
            git(root, &["remote", "remove", "--", remote])?;
        }
        for reference in git(
            root,
            &["for-each-ref", "--format=%(refname)", "refs/remotes"],
        )?
        .lines()
        {
            git(root, &["update-ref", "--no-deref", "-d", reference])?;
        }
        Ok(format!("hit={hit}\nbase={base}\n"))
    }

    pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
        let [_, event, candidate, revision] = args else {
            return Err("usage: isolate-selected-job EVENT CANDIDATE EVENT_REVISION".into());
        };
        isolate(Path::new("."), event, candidate, revision)
    }
}
