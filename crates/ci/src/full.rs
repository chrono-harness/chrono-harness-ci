//! Fixed full-governance context transport; the configured judges own admission.
#[cfg(not(verus_keep_ghost))]
use super::{
    OutputChange, action, full_oid, output_change, output_preflight, scalar, shell, write_file,
};
#[cfg(not(verus_keep_ghost))]
use crate::units::Scope;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::decode,
    files::{no_symlink_parents, relative_path, sha256},
    units::{self, path_overlap as overlap},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Deserializer, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};

#[cfg(not(verus_keep_ghost))]
const MARKER: &str = "# chrono-ci: owned github-full-ci/v1\n";
#[cfg(not(verus_keep_ghost))]
const ADOPTED: &str = ".chrono-harness/ci/full.json";

#[cfg(not(verus_keep_ghost))]
fn marker(path: &str) -> String {
    format!("{MARKER}# chrono-ci: full source {}\n", scalar(path))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub workflow_path: String,
    pub name: String,
    pub runs_on: String,
    pub checkout_action: String,
    pub upload_artifact_action: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub include_hidden_files: bool,
    pub timeout_minutes: u32,
    pub bootstrap: Vec<String>,
    pub runner: String,
    pub check_config: String,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "scope_present"
    )]
    pub scope: Option<Scope>,
    pub context_path: String,
    pub preparation_path: String,
    pub artifact_directory: String,
}

#[cfg(not(verus_keep_ghost))]
fn scope_present<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Scope>, D::Error> {
    Scope::deserialize(d).map(Some)
}

#[cfg(not(verus_keep_ghost))]
fn literal(value: &str) -> Result<(), String> {
    if !crate::verified_literals::valid_literal(value.as_bytes()) {
        return Err("full CI settings must be literal single-line values".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn validate(c: &Config) -> Result<(), String> {
    if !workflow_header(
        &c.schema,
        &c.name,
        &c.runs_on,
        c.timeout_minutes,
        c.bootstrap.first().map(String::as_str),
    ) {
        return Err("invalid full CI schema/name/runner/bootstrap/bounds".into());
    }
    for value in [&c.name, &c.runs_on, &c.artifact_directory]
        .into_iter()
        .chain(c.bootstrap.iter())
    {
        literal(value)?;
    }
    let files = [
        &c.workflow_path,
        &c.runner,
        &c.check_config,
        &c.context_path,
        &c.preparation_path,
    ];
    for (i, path) in files.iter().enumerate() {
        relative_path(path)?;
        literal(path)?;
        if files[..i].iter().any(|other| overlap(path, other)) {
            return Err("full CI paths must have distinct ownership".into());
        }
    }
    relative_path(c.artifact_directory.trim_end_matches('/'))?;
    let policy = Path::new(".chrono-harness");
    let state = policy.join("state");
    let artifact = Path::new(&c.artifact_directory);
    let check = Path::new(&c.check_config);
    if !Path::new(&c.workflow_path).starts_with(".github/workflows")
        || !c.workflow_path.ends_with(".yml")
        || !check.starts_with(policy)
        || check == policy
        || check.starts_with(&state)
        || !artifact.starts_with(&state)
        || !c.artifact_directory.ends_with('/')
        || c.artifact_directory.contains(['*', '?', '[', ']', '!'])
        || [&c.context_path, &c.preparation_path]
            .iter()
            .any(|p| !Path::new(p).starts_with(artifact) || Path::new(p) == artifact)
        || [&c.workflow_path, &c.runner, &c.check_config]
            .iter()
            .any(|p| Path::new(p).starts_with(artifact))
    {
        return Err("invalid full CI policy/artifact ownership".into());
    }
    match &c.scope {
        Some(Scope::Unit { unit }) => units::id(unit)?,
        Some(Scope::Collect { manifest }) => {
            units::artifact_path(manifest)?;
            literal(manifest)?;
            if artifact.starts_with(manifest) || files.iter().any(|p| overlap(manifest, p)) {
                return Err("full CI collection manifest overlaps owned input/output paths".into());
            }
        }
        None => {}
    }
    action(&c.checkout_action, "actions/checkout")?;
    action(&c.upload_artifact_action, "actions/upload-artifact")?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn source_path(c: &Config, path: &str) -> Result<(), String> {
    relative_path(path)?;
    literal(path)?;
    let source = Path::new(path);
    let policy = Path::new(".chrono-harness");
    if !source.starts_with(policy)
        || source == policy
        || source.starts_with(policy.join("state"))
        || [
            &c.workflow_path,
            &c.runner,
            &c.check_config,
            &c.context_path,
            &c.preparation_path,
        ]
        .iter()
        .any(|p| overlap(path, p))
    {
        return Err("full CI source must be a separate host policy input".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub fn argv(c: &Config) -> Vec<String> {
    let mut args = vec![c.runner.clone(), "check".into()];
    if let Some(scope) = &c.scope {
        args.extend(scope.short_argv());
    }
    args
}

#[cfg(not(verus_keep_ghost))]
pub fn render(c: &Config, config_path: &str) -> Result<String, String> {
    validate(c)?;
    source_path(c, config_path)?;
    let check = argv(c)
        .iter()
        .map(|arg| shell(arg))
        .collect::<Vec<_>>()
        .join(" ");
    let marker = marker(config_path);
    Ok(format!(
        r#"{marker}name: {name}
on:
  workflow_dispatch:
    inputs:
      context:
        description: Exact full context JSON; provision its referenced evidence through the registered bootstrap
        required: true
        type: string
permissions:
  contents: read
jobs:
  check:
    runs-on: {runner}
    timeout-minutes: {timeout}
    steps:
      - name: Check out supplied candidate
        uses: {checkout}
        with:
          ref: ${{{{ fromJSON(inputs.context).candidate }}}}
          fetch-depth: 0
          persist-credentials: true
      - name: Bootstrap registered tools and evidence
        shell: bash
        run: |
          {bootstrap}
      - name: Canonical full harness check
        shell: bash
        env:
          CHRONO_CHECK_SOURCE: ci
          CHRONO_WORKFLOW_REVISION: ${{{{ github.workflow_sha }}}}
        run: |
          {check}
      - name: Preserve original full check evidence
        if: ${{{{ always() }}}}
        uses: {upload}
        with:
          name: chrono-full-check-${{{{ github.run_id }}}}-${{{{ github.run_attempt }}}}
          path: {artifacts}
          if-no-files-found: error
{hidden_files}"#,
        name = scalar(&c.name),
        runner = scalar(&c.runs_on),
        timeout = c.timeout_minutes,
        checkout = c.checkout_action,
        upload = c.upload_artifact_action,
        hidden_files = super::artifact_hidden_files(c.include_hidden_files),
        bootstrap = c
            .bootstrap
            .iter()
            .map(|v| shell(v))
            .collect::<Vec<_>>()
            .join(" "),
        artifacts = scalar(&c.artifact_directory),
    ))
}

#[cfg(not(verus_keep_ghost))]
fn scope_preflight(root: &Path, c: &Config) -> Result<(), String> {
    if let Some(Scope::Collect { manifest }) = &c.scope {
        // Evidence provisioning and admission remain caller/bootstrap and full-core work.
        no_symlink_parents(root, manifest)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn generate(root: &Path, path: &str, c: &Config, verify: bool) -> Result<bool, String> {
    let output = render(c, path)?;
    scope_preflight(root, c)?;
    let same = output_preflight(root, &c.workflow_path, &output, &marker(path))?;
    match output_change(same, verify) {
        OutputChange::Keep => Ok(false),
        OutputChange::Drift => Err(format!(
            "generated full CI workflow drift: {}",
            c.workflow_path
        )),
        OutputChange::Write => {
            write_file(root, &c.workflow_path, output.as_bytes())?;
            Ok(true)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn init(root: &Path, incoming: Config) -> Result<bool, String> {
    let target = no_symlink_parents(root, ADOPTED)?;
    let existing = target.exists();
    let c = if existing {
        decode(&fs::read(target).map_err(|e| e.to_string())?)?
    } else {
        incoming
    };
    let rendered = render(&c, ADOPTED)?;
    scope_preflight(root, &c)?;
    let same = output_preflight(root, &c.workflow_path, &rendered, &marker(ADOPTED))?;
    if !existing {
        write_file(
            root,
            ADOPTED,
            &(serde_json::to_string_pretty(&c).map_err(|e| e.to_string())? + "\n").into_bytes(),
        )?;
    }
    if !same {
        write_file(root, &c.workflow_path, rendered.as_bytes())?;
    }
    Ok(!existing || !same)
}

#[cfg(not(verus_keep_ghost))]
fn matching_output(root: &Path, path: &str, bytes: &[u8]) -> Result<bool, String> {
    match fs::read(no_symlink_parents(root, path)?) {
        Ok(current) if current == bytes => Ok(true),
        Ok(_) => Ok(false),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.to_string()),
    }
}

/// The dispatch and automatic units consumers share exact full context parsing.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn context_input(bytes: &[u8]) -> Result<Value, String> {
    let ctx: Value = decode(bytes)?;
    if ctx["schema_version"] != 2
        || !matches!(ctx["run_kind"].as_str(), Some("integration" | "delivery"))
    {
        return Err("full CI requires explicit context v2 and integration/delivery role".into());
    }
    for key in ["base", "candidate"] {
        if !ctx[key].as_str().is_some_and(full_oid) {
            return Err(format!("full context {key} OID required"));
        }
    }
    Ok(ctx)
}
/// GitHub Actions publishes job times in UTC, with second precision.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn job_time<'a>(row: &'a Value, field: &str) -> Option<&'a str> {
    let time = row[field].as_str()?;
    let pattern = b"0000-00-00T00:00:00Z";
    if time.len() != pattern.len()
        || !time.bytes().zip(pattern).all(|(b, p)| {
            if *p == b'0' {
                b.is_ascii_digit()
            } else {
                b == *p
            }
        })
    {
        return None;
    }
    let year: u16 = time[..4].parse().ok()?;
    let month: u8 = time[5..7].parse().ok()?;
    let day: u8 = time[8..10].parse().ok()?;
    let last = match month {
        2 if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        _ => return None,
    };
    (day > 0 && day <= last && &time[11..13] < "24" && &time[14..16] < "60" && &time[17..19] < "60")
        .then_some(time)
}

/// Select the upload belonging to the latest successful detector. GitHub can
/// create a job row for a retry after the inherited execution already finished.
#[cfg(not(verus_keep_ghost))]
pub fn detector_upload_attempt(latest: &Value, jobs: &[&Value]) -> Result<u64, String> {
    let attempt = latest["run_attempt"]
        .as_u64()
        .ok_or("missing detector attempt")?;
    if attempt == 1 {
        return Ok(attempt);
    }
    let (Some(created), Some(started), Some(finished)) = (
        job_time(latest, "created_at"),
        job_time(latest, "started_at"),
        job_time(latest, "completed_at"),
    ) else {
        return Err("detector retry execution times missing or invalid".into());
    };
    if finished < started {
        return Err("detector completed before starting".into());
    }
    if created <= started {
        return Ok(attempt);
    }
    if created <= finished || latest["runner_id"].as_u64().is_none_or(|id| id == 0) {
        return Err("detector retry does not identify a carried execution".into());
    }
    let mut originals = jobs.iter().copied().filter(|row| {
        row["run_attempt"]
            .as_u64()
            .is_some_and(|n| n > 0 && n < attempt)
            && row["id"]
                .as_u64()
                .is_some_and(|id| id > 0 && Some(id) != latest["id"].as_u64())
            && job_time(row, "created_at").is_some_and(|t| t <= started)
            && [
                "run_id",
                "head_sha",
                "name",
                "runner_id",
                "status",
                "conclusion",
                "started_at",
                "completed_at",
                "steps",
            ]
            .iter()
            .all(|&k| row[k] == latest[k])
    });
    match (originals.next(), originals.next()) {
        (Some(original), None) => original["run_attempt"]
            .as_u64()
            .ok_or_else(|| "original detector attempt missing".into()),
        _ => Err("carried detector execution has no unique original job".into()),
    }
}
/// Bind the pushed commit to the merged PR before recovering its original receipt.
#[cfg(not(verus_keep_ghost))]
pub fn landed_worktree_head(
    parents: &[String],
    base: &str,
    after: &str,
    repo: &str,
    target: &str,
    pull_pages: impl FnOnce(&str) -> Result<Value, String>,
) -> Result<(String, Option<u64>), String> {
    let expected_head = match parents {
        [first, head] if first == base && full_oid(head) => Some(head.as_str()),
        [first] if first == base => None,
        [_] | [_, _] => return Err("landed worktree origin parent range mismatch".into()),
        _ => return Err("landed worktree origin requires an identified merge".into()),
    };
    let pages = pull_pages(&format!("repos/{repo}/commits/{after}/pulls?per_page=100"))?;
    let pr = landed_pull(&pages, repo, target, after, expected_head)?;
    let head = pr["head"]["sha"].as_str().ok_or("missing landed PR head")?;
    Ok((head.to_owned(), pr["number"].as_u64()))
}

/// Read the unique merged pull attached by GitHub to this exact landed commit.
#[cfg(not(verus_keep_ghost))]
pub fn landed_pull<'a>(
    pages: &'a Value,
    repo: &str,
    target: &str,
    after: &str,
    expected_head: Option<&str>,
) -> Result<&'a Value, String> {
    let mut selected = None;
    for page in pages
        .as_array()
        .ok_or("delivery pull request inventory missing")?
    {
        for pr in page
            .as_array()
            .ok_or("invalid delivery pull request page")?
        {
            if pr["merge_commit_sha"] != after
                || pr["base"]["repo"]["full_name"] != repo
                || pr["base"]["ref"] != target
                || !pr["merged_at"].is_string()
                || expected_head.is_some_and(|head| pr["head"]["sha"] != head)
            {
                continue;
            }
            if !pr["head"]["sha"].as_str().is_some_and(full_oid)
                || !pr["number"].as_u64().is_some_and(|n| n > 0)
            {
                return Err("invalid landed pull request identity".into());
            }
            if selected.replace(pr).is_some() {
                return Err("delivery merge needs one matching merged pull request".into());
            }
        }
    }
    selected.ok_or_else(|| "delivery merge needs one matching merged pull request".into())
}

/// Actions sometimes associates the completed run with a later PR on its reused branch.
#[cfg(not(verus_keep_ghost))]
pub fn reassociated_pull_run(run: &Value, prs: &[Value], target: &str, head: &str) -> bool {
    let [pr] = prs else { return false };
    let Some(sha) = pr["head"]["sha"].as_str() else {
        return false;
    };
    let same_repository = |source: &Value, associated: &Value| {
        source["id"]
            .as_u64()
            .is_some_and(|id| id > 0 && associated["id"].as_u64() == Some(id))
    };
    let same_repositories = same_repository(&run["repository"], &pr["base"]["repo"])
        && same_repository(&run["head_repository"], &pr["head"]["repo"]);
    let same_refs = pr["base"]["ref"] == target
        && crate::verified_literals::pull_source_matches(
            run["head_branch"].as_str(),
            pr["head"]["ref"].as_str(),
        );
    pr["number"].as_u64().is_some_and(|n| n > 0)
        && crate::verified_literals::reassociated_head(sha, head, same_repositories, same_refs)
}

/// Portable branch facts produced by a checked local worktree. A CI attempt owns
/// its endpoints, clock, retained files and integration evidence independently.
/// Confirm the GitHub-managed PR head when Actions omits the associated PR list.
#[cfg(not(verus_keep_ghost))]
pub fn verify_landed_pull_reference(
    pull: u64,
    head: &str,
    native: &serde_json::Value,
) -> Result<(), String> {
    if pull == 0
        || native["ref"] != format!("refs/pull/{pull}/head")
        || native["object"]["type"] != "commit"
        || native["object"]["sha"] != head
    {
        return Err("worktree origin receipt disagrees with its native PR head".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WorktreeOrigin {
    /// Present exclusively for an explicitly selected remote publication.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub publication: Option<GithubBranchPublication>,
    pub branch_ref: String,
    pub branch_started_at: String,
    pub fork_point: String,
    pub source_head: String,
    pub run_kind: String,
    pub source_context_sha256: String,
}

#[cfg(not(verus_keep_ghost))]
impl WorktreeOrigin {
    fn validate(&self) -> Result<(), String> {
        if !full_oid(&self.fork_point)
            || !full_oid(&self.source_head)
            || !matches!(self.run_kind.as_str(), "integration" | "delivery")
            || self.branch_ref.is_empty()
            || self.branch_started_at.is_empty()
            || self.branch_ref.chars().any(char::is_control)
            || self.branch_started_at.chars().any(char::is_control)
            || !crate::codec::is_digest(&self.source_context_sha256)
        {
            return Err("invalid portable worktree origin".into());
        }
        if let Some(publication) = &self.publication {
            if self.branch_ref != publication.source_ref
                || self.source_head != publication.first_remote_commit
                || self.branch_started_at != publication.published_at
                || self.run_kind != "integration"
                || crate::codec::digest(publication)? != self.source_context_sha256
            {
                return Err("origin fields disagree with the recorded GitHub publication".into());
            }
        }
        Ok(())
    }

    const PREFIX: &'static str = "<!-- chrono-ci-worktree-origin/v1 ";

    pub fn pull_request_line(&self) -> Result<String, String> {
        self.validate()?;
        if self.publication.is_some() {
            return Err("remote publication cannot produce a local worktree header".into());
        }
        let encoded = serde_json::to_string(self)
            .map_err(|error| error.to_string())?
            .replace('<', "\\u003c")
            .replace('>', "\\u003e");
        Ok(format!("{}{encoded} -->", Self::PREFIX))
    }

    pub fn from_pull_request(body: &str) -> Result<Self, String> {
        // The first unquoted line is the machine header. An example inside a
        // Markdown fence or quotation cannot become the source of a CI round.
        let mut lines = body.lines();
        let value = lines
            .next()
            .and_then(|line| line.strip_prefix(Self::PREFIX))
            .ok_or("pull request lacks a leading worktree origin")?;
        if lines
            .next()
            .is_some_and(|line| line.starts_with(Self::PREFIX))
        {
            return Err("pull request contains multiple worktree origin headers".into());
        }
        let raw = value
            .strip_suffix(" -->")
            .ok_or("truncated pull request origin")?;
        let origin: Self = decode(raw.as_bytes())?;
        if origin.publication.is_some() {
            return Err("a PR body cannot certify a GitHub branch publication".into());
        }
        origin.validate()?;
        Ok(origin)
    }

    pub fn from_context(raw: &[u8]) -> Result<Self, String> {
        let ctx = context_input(raw)?;
        let field = |name: &str| {
            ctx[name]
                .as_str()
                .map(str::to_owned)
                .ok_or_else(|| format!("local worktree context lacks {name}"))
        };
        let origin = Self {
            publication: None,
            branch_ref: field("branch_ref")?,
            branch_started_at: field("branch_started_at")?,
            fork_point: field("fork_point")?,
            source_head: field("candidate")?,
            run_kind: field("run_kind")?,
            source_context_sha256: sha256(raw),
        };
        origin.validate()?;
        Ok(origin)
    }
}

/// GitHub records publication on a remote branch independently of any local worktree.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GithubBranchPublication {
    pub repository: String,
    pub target_repository: String,
    pub source_ref: String,
    pub target_ref: String,
    pub publication_activity: u64,
    pub first_remote_commit: String,
    pub published_at: String,
    pub target_activity: u64,
    pub target_commit: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub head_publication: Option<HeadPublication>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HeadPublication {
    pub head: String,
    pub activity: u64,
    pub published_at: String,
}

/// Return the native source updates from creation through the fixed PR head. Pages and rows
/// follow GitHub's descending order. Updates strictly after this observation are irrelevant.
#[cfg(not(verus_keep_ghost))]
pub fn publication_updates(
    birth: &GithubBranchPublication,
    head: &str,
    observed: &str,
    pages: &Value,
    require_force: bool,
) -> Result<Vec<Value>, String> {
    let mut updates = Vec::new();
    let mut expected = head;
    let mut previous = None;
    let mut ids = std::collections::BTreeSet::new();
    let mut forced = false;
    for page in pages.as_array().ok_or("invalid branch activity pages")? {
        for row in page.as_array().ok_or("invalid branch activity page")? {
            let time = activity_time(row, &birth.source_ref)?;
            if previous.is_some_and(|newer| time > newer) {
                return Err("source activity is not in descending time order".into());
            }
            previous = Some(time);
            if time > observed {
                continue;
            }
            let id = row["id"].as_u64().unwrap();
            if !ids.insert(id) || row["after"].as_str() != Some(expected) {
                return Err("source activity chain is ambiguous or discontinuous".into());
            }
            updates.push(json!({"id":id,"ref":row["ref"],"timestamp":time,
                "activity_type":row["activity_type"],"before":row["before"],"after":row["after"]}));
            if id == birth.publication_activity {
                if (!require_force || forced)
                    && time == birth.published_at
                    && row["activity_type"] == "branch_creation"
                    && row["before"] == "0000000000000000000000000000000000000000"
                    && expected == birth.first_remote_commit
                {
                    return Ok(updates);
                }
                return Err("source activity does not end at its recorded creation".into());
            }
            if !matches!(
                row["activity_type"].as_str(),
                Some("force_push" | "push" | "pr_merge" | "merge_queue_merge")
            ) || time < birth.published_at.as_str()
            {
                return Err("invalid source update in published branch history".into());
            }
            forced |= row["activity_type"] == "force_push";
            expected = row["before"]
                .as_str()
                .filter(|oid| full_oid(oid))
                .ok_or("missing source update before commit")?;
        }
    }
    Err("source activity does not reach its recorded creation".into())
}

/// Resolve an ordinary PR from its native run and the repository activity API.
/// The command callback is the registered transport, including its output and time budgets.
#[cfg(not(verus_keep_ghost))]
pub fn github_pull_publication(
    repo: &str,
    pr: &Value,
    run: &Value,
    mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
) -> Result<WorktreeOrigin, String> {
    let source = &pr["head"];
    let target = &pr["base"];
    let branch = |side: &Value| {
        side["ref"]
            .as_str()
            .filter(|name| !name.is_empty() && !name.chars().any(char::is_control))
            .map(str::to_owned)
            .ok_or("missing published branch")
    };
    let source_ref = branch(source)?;
    let target_ref = branch(target)?;
    let source_repo = source["repo"]["full_name"]
        .as_str()
        .ok_or("missing publication repository")?;
    let valid_part = |s: &str| {
        !s.is_empty()
            && s != "."
            && s != ".."
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    };
    if !source_repo
        .split_once('/')
        .is_some_and(|(owner, r)| valid_part(owner) && valid_part(r))
        || target["repo"]["full_name"] != repo
        || run["repository"]["full_name"] != repo
        || run["head_repository"]["full_name"] != source_repo
        || run["head_branch"] != source_ref
        || !source["sha"].as_str().is_some_and(full_oid)
        || source["sha"] != run["head_sha"]
    {
        return Err("published PR repository, branch or head differs from the native run".into());
    }
    if pr["body"]
        .as_str()
        .and_then(|body| body.lines().next())
        .is_some_and(|line| line.starts_with(WorktreeOrigin::PREFIX))
    {
        return Err(
            "PR presents a local worktree header with the GitHub publication source".into(),
        );
    }
    let opened = job_time(pr, "created_at").ok_or("invalid PR creation time")?;
    let observed = job_time(run, "run_started_at").ok_or("invalid native observation time")?;
    if opened > observed {
        return Err("PR creation follows the native observation".into());
    }

    let mut args = activity(source_repo, &source_ref, None);
    args.extend([
        "-f".into(),
        "activity_type=branch_creation".into(),
        "-f".into(),
        "per_page=2".into(),
    ]);
    let source_page = crate::codec::json(&request(&args)?)?;
    let [birth] = source_page
        .as_array()
        .ok_or("missing source branch activity")?
        .as_slice()
    else {
        return Err("missing or ambiguous GitHub branch creation".into());
    };
    let published_at = activity_time(birth, &source_ref)?;
    if birth["activity_type"] != "branch_creation"
        || published_at > opened
        || !crate::verified_literals::published_branch_ids(
            birth["before"].as_str().unwrap_or_default(),
            birth["after"].as_str().unwrap_or_default(),
        )
    {
        return Err("invalid GitHub branch creation or publication after PR creation".into());
    }

    let prior = branch_tip_before(repo, &target_ref, published_at, published_at, &mut request)?
        .ok_or("no target branch update before publication")?;
    let target_commit = prior["after"]
        .as_str()
        .filter(|s| full_oid(s))
        .ok_or("target branch was absent or invalid at publication")?;
    let first = birth["after"].as_str().unwrap();
    let compare = format!("repos/{repo}/compare/{target_commit}...{first}?per_page=1");
    let comparison = crate::codec::json(&request(&[
        "api".into(),
        compare,
        "--jq".into(),
        "{base:.base_commit.sha,fork:.merge_base_commit.sha}".into(),
    ])?)?;
    if comparison["base"] != target_commit {
        return Err("publication comparison base mismatch".into());
    }
    let fork_point = comparison["fork"]
        .as_str()
        .filter(|s| full_oid(s))
        .ok_or("missing common ancestor at branch publication")?
        .to_owned();
    let publication = GithubBranchPublication {
        repository: source_repo.into(),
        target_repository: repo.into(),
        source_ref: source_ref.clone(),
        target_ref,
        publication_activity: birth["id"].as_u64().unwrap(),
        first_remote_commit: first.into(),
        published_at: published_at.into(),
        target_activity: prior["id"].as_u64().unwrap(),
        target_commit: target_commit.into(),
        head_publication: None,
    };
    Ok(WorktreeOrigin {
        source_context_sha256: crate::codec::digest(&publication)?,
        branch_ref: source_ref,
        branch_started_at: published_at.into(),
        source_head: first.into(),
        fork_point,
        run_kind: "integration".into(),
        publication: Some(publication),
    })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn activity(repository: &str, branch: &str, cursor: Option<&str>) -> Vec<String> {
    let mut path = format!("repos/{repository}/activity");
    if let Some(cursor) = cursor {
        path.push_str("?after=");
        path.push_str(cursor);
    }
    vec![
        "api".into(),
        "--method".into(),
        "GET".into(),
        path,
        "-f".into(),
        format!("ref=refs/heads/{branch}"),
        "-f".into(),
        "direction=desc".into(),
    ]
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn branch_tip_before(
    repo: &str,
    target_ref: &str,
    created_at: &str,
    published_at: &str,
    mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
) -> Result<Option<Value>, String> {
    // Read descending target events until the first older update is unambiguous.
    // A second event at the same second may be the first row of the next page.
    let mut cursor = None;
    let mut used = std::collections::BTreeSet::new();
    let mut previous = None;
    let mut nearest: Option<Value> = None;
    'pages: loop {
        let mut args = activity(repo, target_ref, cursor.as_deref());
        args.extend(["-f".into(), "per_page=100".into(), "--include".into()]);
        let bytes = request(&args)?;
        let response = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
        let (headers, data) = response
            .split_once("\r\n\r\n")
            .or_else(|| response.split_once("\n\n"))
            .ok_or("missing headers on GitHub activity page")?;
        let rows: Vec<Value> = crate::codec::decode(data.as_bytes())?;
        for row in rows {
            let at = activity_time(&row, target_ref)?;
            if previous.as_deref().is_some_and(|last: &str| at > last) {
                return Err("target activity is not in descending time order".into());
            }
            if (created_at <= at && at <= published_at)
                || nearest
                    .as_ref()
                    .is_some_and(|prior| prior["timestamp"] == at)
            {
                return Err("target branch update time is ambiguous".into());
            }
            if nearest.is_some() {
                break 'pages;
            }
            previous = Some(at.to_owned());
            if at < published_at {
                nearest = Some(row);
            }
        }
        let link = headers
            .lines()
            .filter_map(|line| line.split_once(':'))
            .filter(|(name, _)| name.eq_ignore_ascii_case("link"))
            .flat_map(|(_, value)| value.split(','))
            .find(|link| {
                link.split(';')
                    .skip(1)
                    .any(|param| param.trim() == "rel=\"next\"")
            });
        let Some(link) = link else { break };
        // Keep the authenticated endpoint and both ref filters fixed; only pass
        // through the opaque, URL-encoded cursor returned by GitHub.
        let next = link
            .trim()
            .strip_prefix('<')
            .and_then(|s| s.split_once('>'))
            .and_then(|(url, _)| url.split_once('?'))
            .and_then(|(_, query)| {
                query
                    .split('&')
                    .find_map(|field| field.strip_prefix("after="))
            })
            .filter(|s| {
                !s.is_empty()
                    && s.bytes().all(|b| {
                        b.is_ascii_alphanumeric()
                            || matches!(b, b'%' | b'+' | b'-' | b'.' | b'_' | b'~' | b'=')
                    })
            })
            .ok_or("missing or invalid GitHub activity cursor")?;
        if !used.insert(next.to_owned()) {
            return Err("repeated GitHub activity cursor".into());
        }
        cursor = Some(next.to_owned());
    }
    Ok(nearest)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn activity_time<'a>(row: &'a Value, branch: &str) -> Result<&'a str, String> {
    if row["ref"] != format!("refs/heads/{branch}") || !row["id"].as_u64().is_some_and(|id| id > 0)
    {
        return Err("GitHub branch activity identity mismatch".into());
    }
    job_time(row, "timestamp").ok_or_else(|| "invalid branch activity timestamp".into())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AdmissionRange {
    pub base: String,
    pub candidate: String,
    pub observed_at: String,
}

/// Only the landed detector can bind the prior detector's range to a successful PR run.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PullAdmission {
    pub range: AdmissionRange,
    pub pull_number: u64,
    pub head: String,
    pub target_ref: String,
    pub run: u64,
    pub attempt: u64,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct OriginObservation {
    pub origin: WorktreeOrigin,
    pub observed_at: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pull_admission: Option<PullAdmission>,
}

#[cfg(not(verus_keep_ghost))]
impl OriginObservation {
    /// The original detector binds the push to the publication digest. A landing
    /// must recover the same update chain even after the source branch is gone.
    pub fn bind_source_history(
        &mut self,
        source: Option<units::BranchSource>,
        base: &str,
        head: &str,
        descendant: bool,
        retained: Option<&[Value]>,
        mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Vec<Value>, String> {
        let Some(birth) = &self.origin.publication else {
            return if descendant {
                Ok(Vec::new())
            } else {
                Err("worktree origin is outside the native Git history".into())
            };
        };
        let admission = self.pull_admission.as_ref();
        let fixed = source == Some(units::BranchSource::GithubFixedHeadPublication)
            && crate::verified_literals::fixed_publication_candidate(
                birth.repository == birth.target_repository,
                admission.map_or(base, |pr| &pr.range.base),
                &birth.target_commit,
                &self.origin.fork_point,
                head,
                &birth.first_remote_commit,
            );
        if birth.head_publication.is_some() && !fixed {
            return Err("unexpected fixed head publication".into());
        }
        if descendant && !fixed {
            return Ok(Vec::new());
        }
        let (observed, pages) = match retained {
            Some(rows) => {
                let pr = admission.ok_or("missing original PR admission")?;
                if pr.head != head {
                    return Err("source history differs from the admitted head".into());
                }
                self.origin.validate()?;
                (&pr.range.observed_at, json!([rows]))
            }
            None => {
                let mut args = activity(&birth.repository, &birth.source_ref, None);
                args.extend([
                    "-f".into(),
                    "per_page=100".into(),
                    "--paginate".into(),
                    "--slurp".into(),
                ]);
                (&self.observed_at, crate::codec::json(&request(&args)?)?)
            }
        };
        let updates = publication_updates(birth, head, observed, &pages, !descendant)?;
        if fixed {
            let push = updates.first().ok_or("missing fixed head activity")?;
            if !matches!(push["activity_type"].as_str(), Some("push" | "force_push"))
                || updates.iter().skip(1).any(|row| row["after"] == head)
            {
                return Err("missing or ambiguous fixed head push".into());
            }
            let publication = HeadPublication {
                head: head.into(),
                activity: push["id"]
                    .as_u64()
                    .ok_or("missing fixed head activity ID")?,
                published_at: activity_time(push, &birth.source_ref)?.into(),
            };
            if retained.is_some() {
                if birth.head_publication.as_ref() != Some(&publication) {
                    return Err("retained head publication differs from the PR activity".into());
                }
            } else {
                let birth = self.origin.publication.as_mut().unwrap();
                birth.head_publication = Some(publication);
                self.origin.source_context_sha256 = crate::codec::digest(birth)?;
            }
        }
        Ok(updates)
    }

    pub fn context(
        &self,
        base: &str,
        candidate: &str,
        inputs: &units::NativeOriginInputs,
    ) -> Result<Value, String> {
        self.origin.validate()?;
        if !full_oid(base) || !full_oid(candidate) || self.observed_at.is_empty() {
            return Err(
                "automatic worktree context requires fixed endpoints and observation".into(),
            );
        }
        if self.origin.run_kind == "delivery" && inputs.integration_evidence.is_none() {
            return Err("delivery requires registered integration evidence".into());
        }
        if self.origin.publication.is_some() != inputs.source.is_some() {
            return Err("branch origin differs from the registered source".into());
        }
        let mut ctx = json!({
            "schema_version":2, "base":base, "candidate":candidate, "dev_tip":base,
            "branch_ref":self.origin.branch_ref, "fork_point":self.origin.fork_point,
            "branch_started_at":self.origin.branch_started_at, "observed_at":self.observed_at,
            "run_kind":self.origin.run_kind, "operation":"validate.delta",
            "retained_inputs":inputs.retained_inputs, "integration_evidence":inputs.integration_evidence
        });
        if let Some(publication) = &self.origin.publication {
            if publication.head_publication.is_some()
                && inputs.source != Some(units::BranchSource::GithubFixedHeadPublication)
            {
                return Err("head publication requires the fixed head source".into());
            }
            ctx["github_branch_publication"] = json!(publication);
        }
        Ok(ctx)
    }
}

/// Match the supplied full context to the fixed native event being prepared.
#[cfg(not(verus_keep_ghost))]
pub fn automatic_context(
    raw: &[u8],
    event: &str,
    payload: &Value,
    endpoints: &Value,
) -> Result<Value, String> {
    let ctx = context_input(raw)?;
    if ctx["base"] != endpoints["base"]
        || ctx["dev_tip"] != endpoints["base"]
        || ctx["candidate"] != endpoints["candidate"]
        || endpoints["initial"] == true
    {
        return Err("exact full context disagrees with automatic event endpoints".into());
    }
    if event == "pull_request"
        && !crate::verified_literals::pull_source_matches(
            payload["pull_request"]["head"]["ref"].as_str(),
            ctx["branch_ref"].as_str(),
        )
    {
        return Err("exact full context disagrees with pull request source branch".into());
    }
    Ok(ctx)
}

/// Read a cross-platform unit's judge pins from the same fixed candidate as its native run.
#[cfg(not(verus_keep_ghost))]
pub fn verify_unit_judges(
    config_path: &str,
    selector_path: &str,
    unit_context: &Value,
    collection: &Value,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let facts = &unit_context["git_facts"];
    let selection = &facts["selection"];
    let selector_bytes = read(selector_path)?;
    let selector: Value = decode(&selector_bytes)?;
    let platform = selection["platform"]
        .as_str()
        .ok_or("unit selection lacks platform")?;
    let platform_row = &selector["platforms"][platform];
    let binding = &facts["binding"];
    let expected_git = binding["sha256"]
        .as_str()
        .filter(|v| crate::codec::is_digest(v))
        .ok_or("unit Git executable digest missing")?;
    let selected = match selector["schema"].as_str() {
        Some("chrono-git-configs/v1") => platform_row == config_path,
        Some("chrono-git-configs/v2") => {
            binding["program"] == platform_row["program"]
                && platform_row["configurations"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|row| row["path"] == config_path && row["sha256"] == expected_git)
                    .count()
                    == 1
        }
        _ => false,
    };
    if !selected
        || selection["schema"] != "chrono-git-config-selection/v1"
        || selection["path"] != selector_path
        || selection["sha256"] != sha256(&selector_bytes)
        || selection["config_path"] != config_path
        || facts["config_path"] != config_path
        || binding["program"].as_str().is_none_or(str::is_empty)
    {
        return Err("native unit selection differs from its registered judge_config".into());
    }
    let config_bytes = read(config_path)?;
    if facts["config_sha256"] != sha256(&config_bytes) {
        return Err("native unit configuration digest differs from its fixed candidate".into());
    }
    let config: Value = decode(&config_bytes)?;
    let judges_path = config["registries"]["judges"]
        .as_str()
        .ok_or("unit judges registry")?;
    relative_path(judges_path)?;
    let registry: Value = decode(&read(judges_path)?)?;
    let pins = judge_pins(&registry["judges"])?;
    let observed = &unit_context["executables"];
    if observed["judges"] != pins || observed["judge_sha256"] != crate::codec::digest(&pins)? {
        return Err("native unit judge pins differ from its fixed platform registry".into());
    }
    judge_pins(collection)?;
    Ok(())
}

/// Verify transported inputs against each producing platform's fixed endpoint declarations.
#[cfg(not(verus_keep_ghost))]
pub fn verify_native_pair(
    pair: &Value,
    entry: &str,
    native_facts: &Value,
    base: &str,
    candidate: &str,
    mut blob: impl FnMut(&str, &str) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let platform = native_facts["selection"]["platform"]
        .as_str()
        .ok_or("native platform missing")?;
    let git = native_facts["binding"]["sha256"]
        .as_str()
        .filter(|sha| crate::codec::is_digest(sha))
        .ok_or("native Git identity missing")?;
    for (role, oid) in [("base", base), ("candidate", candidate)] {
        let snapshot = &pair[role];
        if snapshot["commit"] != oid || snapshot["config_path"] != entry {
            return Err(format!(
                "native {role} input pair differs from its fixed endpoint"
            ));
        }
        let config: Value = decode(&blob(oid, entry)?)?;
        let policy = if matches!(
            config["schema"].as_str(),
            Some("chrono-git-configs/v1" | "chrono-git-configs/v2")
        ) {
            let selected = snapshot["effective_config_path"]
                .as_str()
                .ok_or("native input policy path missing")?;
            relative_path(selected)?;
            let selection = json!({"schema":"chrono-registry-selection/v1","path":entry,"platform":platform,"config_path":selected});
            let platform_row = &config["platforms"][platform];
            let admitted = if config["schema"] == "chrono-git-configs/v1" {
                platform_row == selected
            } else {
                let rows = platform_row["configurations"]
                    .as_array()
                    .ok_or("native platform policies missing")?;
                let registered = rows
                    .iter()
                    .filter(|row| row["sha256"] == git)
                    .collect::<Vec<_>>();
                match registered.as_slice() {
                    [row] => row["path"] == selected,
                    [] if role == "base" => {
                        selected == native_facts["config_path"]
                            && rows.iter().any(|row| row["path"] == selected)
                    }
                    _ => false,
                }
            };
            if snapshot["selection"] != selection
                || !admitted
                || (role == "candidate" && native_facts["config_path"] != selected)
            {
                return Err(format!(
                    "native {role} input selector differs from its platform"
                ));
            }
            decode(&blob(oid, selected)?)?
        } else if config.get("schema_version").is_some()
            && snapshot.get("selection").is_none()
            && snapshot.get("effective_config_path").is_none()
        {
            config
        } else {
            return Err(format!("unregistered native {role} input policy"));
        };
        if snapshot["config_digest"] != crate::codec::digest(&policy)? {
            return Err(format!(
                "native {role} input digest differs from its registered policy"
            ));
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn judge_pins(raw: &Value) -> Result<Value, String> {
    let bindings = raw
        .as_array()
        .ok_or("full judge bindings must be an array")?;
    let ids: std::collections::BTreeSet<_> = bindings
        .iter()
        .map(|binding| binding["id"].as_str().ok_or("full judge ID"))
        .collect::<Result<_, _>>()?;
    if ids.len() != bindings.len()
        || ids
            != [
                "registration",
                "filemap",
                "routes",
                "projects",
                "cost",
                "mixed",
                "workflow",
            ]
            .into_iter()
            .collect()
    {
        return Err("full provider requires all seven judge bindings".into());
    }
    let mut pins = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let sha = binding["sha256"]
            .as_str()
            .filter(|v| crate::codec::is_digest(v))
            .ok_or("full judge digest")?;
        pins.push(json!({"id":binding["id"],"sha256":sha}));
    }
    Ok(Value::Array(pins))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn executable_pins(root: &Path, config: &str, runner: &str) -> Result<Value, String> {
    let cfg = crate::runtime_session::Session::selected_config(root, runner, config)?;
    let path = cfg["registries"]["judges"]
        .as_str()
        .ok_or("full judges registry")?;
    let registry: Value =
        decode(&fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?)?;
    let raw = registry.get("judges").ok_or("full judges")?;
    let program = crate::units::installed_runner_path(root, runner)?;
    let mut session = crate::runtime_session::Session::open(root, &program, "judge-evidence-v1")?;
    session.call::<()>(json!({"operation":"validate-schedule","bindings":raw}))?;
    let pins = judge_pins(raw)?;
    for binding in raw.as_array().unwrap() {
        session.call::<String>(json!({"operation":"bound-judge-path","binding":binding}))?;
    }
    session.close()?;
    Ok(
        json!({"runner_sha256":super::units::installed_runner_sha256(root, runner)?,"judge_sha256":crate::codec::digest(&pins)?,"judges":pins}),
    )
}
/// Preserve caller context bytes separately from transport observations. Does not judge its policy.
#[cfg(not(verus_keep_ghost))]
pub fn prepare(
    root: &Path,
    path: &str,
    c: &Config,
    context: &[u8],
    workflow_revision: &str,
) -> Result<Value, String> {
    validate(c)?;
    source_path(c, path)?;
    scope_preflight(root, c)?;
    let ctx = context_input(context)?;
    let base = ctx["base"].as_str().unwrap();
    let candidate = ctx["candidate"].as_str().unwrap();
    if !full_oid(workflow_revision) {
        return Err("workflow source revision must be full OID".into());
    }
    let source = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    if serde_json::to_value(c).map_err(|e| e.to_string())? != decode::<Value>(&source)? {
        return Err("full CI source differs from selected configuration".into());
    }
    let facts = crate::event_git::EventGit::open(root, &c.runner, &c.check_config, candidate, true)
        .map_err(|error| format!("E_FULL_CI_GIT: {error}"))?;
    if !facts.bound {
        return Err("full CI requires candidate full config v3 Git binding".into());
    }
    let result = (|| {
        facts.verify_config(candidate)?;
        if facts.head()? != format!("{candidate}\n") {
            return Err("full CI checkout is not supplied candidate".into());
        }
        if facts.blob(candidate, path)? != source {
            return Err("full CI source differs from fixed candidate".into());
        }
        // Acquisition never replaces or derives caller context fields.
        for oid in [base, workflow_revision] {
            if !facts.available(oid)? {
                facts.fetch(oid, false)?;
            }
            if !facts.available(oid)? {
                return Err("full CI fixed commit remains missing".into());
            }
        }
        if facts.blob(workflow_revision, &c.workflow_path)? != render(c, path)?.as_bytes() {
            return Err("full CI workflow revision differs from declared projection".into());
        }
        let report = json!({"schema":"chrono-full-ci-inputs/v1","status":"prepared",
            "workflow_source_revision":workflow_revision,"config_path":path,"config_sha256":sha256(&source),
            "base":base,"candidate":candidate,"context":{"path":c.context_path,"sha256":sha256(context)},
            "canonical_argv":argv(c),"governance":"not-evaluated","parity":"unestablished"});
        Ok(report)
    })();
    let mut report: Value = result.map_err(|message: String| {
        format!(
            "E_FULL_CI_GIT: {}",
            match facts.observation() {
                Ok(observation) => json!({"message":message,"git_facts":observation}),
                Err(error) => json!({"message":message,"observation_error":error}),
            }
        )
    })?;
    let mut retained = crate::preparation::Originals::open(root, &c.runner)?;
    let original = retained.retain(
        &format!("{}preparation/", c.artifact_directory),
        "native-context",
        context,
    )?;
    retained.close()?;
    report["context"]["current_path"] = json!(c.context_path);
    report["context"]["path"] = json!(original.path);
    report["originals"] = json!([original]);
    report["git_facts"] = facts.observation()?;
    facts.close()?;
    if fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())? != source {
        return Err("full CI source changed during preparation".into());
    }
    let report_bytes =
        (serde_json::to_string_pretty(&report).map_err(|e| e.to_string())? + "\n").into_bytes();
    let context_same = matching_output(root, &c.context_path, context)?;
    let report_same = matching_output(root, &c.preparation_path, &report_bytes)?;
    if !context_same {
        write_file(root, &c.context_path, context)?;
    }
    if !report_same {
        write_file(root, &c.preparation_path, &report_bytes)?;
    }
    Ok(report)
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub const SCHEMA: &'static str = "chrono-github-full-ci/v2";
pub fn workflow_header(schema: &str, name: &str, runner: &str, timeout: u32, command: Option<&str>)
    -> (valid: bool)
    ensures valid == (schema@ == "chrono-github-full-ci/v2"@ && name@ != ""@ && runner@ != ""@
        && timeout > 0 && match command { Some(first) => first@ != ""@, None => false }),
{
    str::eq(schema,SCHEMA)
        && !str::eq(name,"") && !str::eq(runner,"") && timeout > 0
        && match command { Some(first) => !str::eq(first,""), None => false }
}
}
