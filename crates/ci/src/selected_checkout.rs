//! Verify a disposable GitHub checkout and determine whether a job should run.
#[cfg(verus_keep_ghost)]
use super::{full_oid, hex_content, hex_digit, object_id};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::{full_oid, hex_content};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn scope_bytes(success:bool,bytes:&[u8],entries:usize) -> (valid:bool)
    ensures valid == (success && bytes.len() == 2 * entries && forall|i:int| 0 <= i < bytes.len()
        ==> 48 <= #[trigger] bytes@[i] <= 49),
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

pub fn disposable(count:usize) -> (ok:bool)
    ensures ok == (count == 1),
{
    count == 1
}

pub fn base_matches(expected:Option<&str>,base:Option<&str>) -> (ok:bool)
    ensures ok == match expected {
        None => true,
        Some(e) => match base { Some(b) => b@ == e@,None => e@ == ""@ },
    },
{
    match expected { None => true,Some(e) => match base { Some(b) => b == e,None => e == "" } }
}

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
    candidate.len() == 40 && full_oid(candidate) && str::eq(candidate, head)
}

/// A normal push agrees with the detected base; a branch creation uses the detected base.
pub fn agrees_with_detected_push(before: &str, expected: &str) -> (ok: bool)
    ensures ok == (expected.spec_bytes().len() == 40 && object_id(expected.spec_bytes())
        && (before@ == expected@ || before@ == "0000000000000000000000000000000000000000"@)),
{
    expected.len() == 40 && full_oid(expected)
        && (str::eq(before, expected) || str::eq(before, "0000000000000000000000000000000000000000"))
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

/// A publication probe with no comparable base must take the conservative route.
pub fn optional_hit(observation: Option<bool>) -> (hit: bool)
    ensures hit == (observation != Some(false)),
{
    !matches!(observation, Some(false))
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

    use super::{
        agrees_with_detected_push, github_checkout_matches, github_push_before, optional_hit,
        source_tool_pinned,
    };
    use crate::event_git::{git_text as git, pull_request_base};
    use crate::path_units::{PathScope, selects_path};

    enum Scope {
        Registered(PathScope),
        ShellPatterns(Vec<String>),
    }

    impl Scope {
        // verus-boundary 481240f26444a21fdecf8db2f56b1f1600ddb4fdd8b63eda98d5de96b0ff14d2 Decodes scope lines and retains the Bash fallback after has_include accepts the scope.
        fn new(text: &str) -> Result<Self, String> {
            let lines: Vec<String> = text
                .lines()
                .map(str::trim)
                .filter(|line| !line.is_empty() && !line.starts_with('#'))
                .map(str::to_owned)
                .collect();
            if !crate::path_units::has_include(&lines) {
                return Err("path scope has no include".into());
            }
            Ok(match PathScope::from_lines(&lines) {
                Ok(scope) => Self::Registered(scope),
                Err(_) => Self::ShellPatterns(lines),
            })
        }

        // verus-boundary f07c97c9e1d49465ceb3624d423ae0ec075cfc8a64b821e42c9cdad63fd09076 Validates the Bash response using scope_bytes and supplies matching pairs to selects_path.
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
            if !super::scope_bytes(output.status.success(), &output.stdout, count) {
                return Err("could not match the supplied Bash path patterns".into());
            }
            let observations: Vec<_> = output
                .stdout
                .chunks_exact(2)
                .map(|m| (m[0] == b'1', m[1] == b'1'))
                .collect();
            Ok(selects_path(&observations))
        }
    }

    enum Checkout<'a> {
        Selected,
        Optional(Scope),
        Required {
            expected: Option<&'a str>,
            manifest: &'a Path,
        },
    }

    // verus-boundary 39678a2e78ea9e3e228d242584dd3f62b295fa71d1d0659cab4377a02ca262f6 Fetches a missing comparison commit through the registered Git executable.
    pub(crate) fn fetch_base(root: &Path, base: &str) -> Result<(), String> {
        if git(root, &["cat-file", "-e", &format!("{base}^{{commit}}")]).is_err() {
            git(
                root,
                &["fetch", "--quiet", "--no-tags", "--depth=1", "origin", base],
            )?;
        }
        Ok(())
    }

    // verus-boundary d6a851cd53dd21f9ff362344ba773e289e79b6f33dbed6fa4d592329aaebb169 Supplies Git checkout and event facts for pull_request_base, base_matches, optional_hit and disposable before isolating the native checkout.
    fn isolate(
        root: &Path,
        event: &str,
        candidate: &str,
        revision: &str,
        mode: Checkout,
    ) -> Result<String, String> {
        if let Checkout::Required { manifest, .. } = &mode {
            match fs::remove_file(manifest) {
                Ok(()) => (),
                Err(e) if e.kind() == ErrorKind::NotFound => (),
                Err(e) => return Err(format!("clear {}: {e}", manifest.display())),
            }
        }
        let head = git(root, &["rev-parse", "--verify", "HEAD"])?;
        if !github_checkout_matches(candidate, head.trim_end()) {
            return Err("checkout differs from the GitHub event commit".into());
        }
        let base = match event {
            "pull_request" => {
                let parents = git(root, &["show", "-s", "--format=%P", candidate])?
                    .split_ascii_whitespace()
                    .map(String::from)
                    .collect::<Vec<_>>();
                let base = pull_request_base(&parents, revision)
                    .ok_or("candidate must have the triggering head as its second parent")?;
                Some(base.to_owned())
            }
            "push" => {
                if !github_push_before(revision) {
                    return Err("invalid push before commit".into());
                }
                match &mode {
                    Checkout::Required {
                        expected: Some(expected),
                        ..
                    } => {
                        if !agrees_with_detected_push(revision, expected) {
                            return Err("push base differs from detection".into());
                        }
                        fetch_base(root, expected)?;
                        Some((*expected).to_owned())
                    }
                    Checkout::Required { expected: None, .. } => {
                        let base = if revision.bytes().all(|b| b == b'0') {
                            crate::branch_creation::new_branch_base(root, candidate)?
                        } else {
                            revision.to_owned()
                        };
                        fetch_base(root, &base)?;
                        Some(base)
                    }
                    Checkout::Optional(_)
                        if revision.bytes().any(|b| b != b'0')
                            && fetch_base(root, revision).is_ok() =>
                    {
                        Some(revision.to_owned())
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let expected = match &mode {
            Checkout::Required { expected, .. } => *expected,
            _ => None,
        };
        if !super::base_matches(expected, base.as_deref()) {
            return Err("candidate base differs from detection".into());
        }
        let observation = match (base.as_deref(), mode) {
            (Some(base), Checkout::Required { manifest, .. }) => {
                let paths = crate::worktree_manifest::changed_paths(root, base, Some(candidate))?;
                crate::worktree_manifest::write_manifest(manifest, &paths)?;
                Some(!paths.is_empty())
            }
            (Some(base), mode) => {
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
                Some(match mode {
                    Checkout::Optional(scope) => scope.selects(&changes)?,
                    _ => !changes.is_empty(),
                })
            }
            (None, _) => None,
        };
        let hit = optional_hit(observation);
        let base = base.unwrap_or_default();

        // Remote configuration belongs to the common repository, including all linked worktrees.
        let worktrees = git(root, &["worktree", "list", "--porcelain", "-z"])?;
        if !super::disposable(
            worktrees
                .split("\0\0")
                .filter(|entry| !entry.is_empty())
                .count(),
        ) {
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

    // verus-boundary c2ed8f20c44f2ae2fb8bbe1af792c8f1a0a085e8aa527dc15d6ca8bf3d18c007 Reads tracked profile metadata for replay and source_tool_pinned.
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
        let present = match fs::metadata(&path) {
            Ok(info) if info.is_file() && matches!(mode.as_str(), "100644\0" | "100755\0") => true,
            Err(error) if error.kind() == ErrorKind::NotFound && mode.is_empty() => false,
            Err(error) => return Err(format!("read source profile {profile}: {error}")),
            Ok(_) => {
                return Err(format!(
                    "expected a tracked regular source profile: {profile}"
                ));
            }
        };
        match source_tool_pinned(present, historical) {
            Some(true) => Ok("route=pinned\n".into()),
            Some(false) => Ok("route=historical\n".into()),
            None => Err(format!("source requires missing tool profile: {profile}")),
        }
    }

    // verus-boundary b509e4317a945b632d044ed802527a54c4a9ff7c75d3b69e58991f1b0b61d60f Decodes the CLI signatures into the requested Git checkout and manifest operations.
    pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
        match args {
            [command, event, candidate, revision] if command == "isolate-selected-job" =>
                isolate(Path::new("."), event, candidate, revision, Checkout::Selected),
            [command, event, candidate, revision, rules] if command == "isolate-optional-job" => {
                isolate(Path::new("."), event, candidate, revision, Checkout::Optional(Scope::new(rules)?))
            }
            [command, event, candidate, revision, expected, manifest] if command == "isolate-detected-job" => {
                isolate(Path::new("."), event, candidate, revision, Checkout::Required { expected: Some(expected), manifest: Path::new(manifest) })
            }
            [command, event, candidate, revision, manifest] if command == "isolate-required-job" => {
                isolate(Path::new("."), event, candidate, revision, Checkout::Required { expected: None, manifest: Path::new(manifest) })
            }
            _ => Err("expected isolate-required-job EVENT CANDIDATE EVENT_REVISION CHANGED_PATHS, isolate-detected-job EVENT CANDIDATE EVENT_REVISION EXPECTED_BASE CHANGED_PATHS, isolate-selected-job EVENT CANDIDATE EVENT_REVISION or isolate-optional-job EVENT CANDIDATE EVENT_REVISION PATTERNS".into()),
        }
    }
}
