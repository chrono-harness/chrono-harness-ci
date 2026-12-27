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
// verus-boundary 837302b77ae90f1bef77cd2da829c0e23588defdd15ef78ded744147990dc7f8 Formats the YAML source marker with the escaped path.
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
// verus-boundary 8ecf66ce3d15dc851746b058f56b74f87ba6799dea61cc0fb12e8176e6cacc7a Delegates a present scope to serde deserialization.
fn scope_present<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Scope>, D::Error> {
    Scope::deserialize(d).map(Some)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b7ff4a273386dc564f2df3ec19784c4178a97e0c209cc7500c0086540fd89b9 Formats valid_literal rejection for a full check profile.
fn literal(value: &str) -> Result<(), String> {
    if !crate::verified_literals::valid_literal(value.as_bytes()) {
        return Err("full CI settings must be literal single-line values".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 58e7b89ce776822373500eae517f55abcbc19e44bbb73d3840bd2af560f6fafa Supplies workflow_header with native configuration and checks ownership of path components and output scopes.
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
// verus-boundary 5fbba1019170dd979da9b33c56dcd1dac9dd1c1dcf3eebc86723c71c9cf11426 Supplies native path containment and collisions to policy_path.
fn source_path(c: &Config, path: &str) -> Result<(), String> {
    relative_path(path)?;
    literal(path)?;
    let source = Path::new(path);
    let policy = Path::new(".chrono-harness");
    if !policy_path(
        source.starts_with(policy),
        source == policy,
        source.starts_with(policy.join("state")),
        [
            &c.workflow_path,
            &c.runner,
            &c.check_config,
            &c.context_path,
            &c.preparation_path,
        ]
        .iter()
        .any(|p| overlap(path, p)),
    ) {
        return Err("full CI source must be a separate host policy input".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b92d9ec0ded505824e549733002549897847683becd38757cfd5f94e253397e3 Marshals the declared scope as the native runner command.
pub fn argv(c: &Config) -> Vec<String> {
    let mut args = vec![c.runner.clone(), "check".into()];
    if let Some(scope) = &c.scope {
        args.extend(scope.short_argv());
    }
    args
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 619b11474f048b5e9760dae3a5fdd8bcb942b21b499f5a9b427b0afd301317e5 Formats the validated workflow, shell command and YAML scalars.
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
// verus-boundary 1413767ce3b3deed5d0ed6a49e3c3651189023834edecd325c4f060b10ab8ded Reads ancestor metadata for the collection manifest if present.
fn scope_preflight(root: &Path, c: &Config) -> Result<(), String> {
    if let Some(Scope::Collect { manifest }) = &c.scope {
        // Evidence provisioning and admission remain caller/bootstrap and full-core work.
        no_symlink_parents(root, manifest)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary be389160ed4464717dba2a9454fab947852ffed7df07670e6fa59eaea10abde1 Preflights output and performs only the write chosen by output_change.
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
// verus-boundary 1e23125a9662d0bff2b9092de8bff99e321b966095c4bc72b11a1925ed186efc Reads or initializes the host configuration and writes only preflighted changed files.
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
// verus-boundary 12812ad59877006caedc9965c743ddd8e75e45c8b66389646402f71557f877e0 Checks native file presence and uses equal_bytes for exact contents.
fn matching_output(root: &Path, path: &str, bytes: &[u8]) -> Result<bool, String> {
    match fs::read(no_symlink_parents(root, path)?) {
        Ok(current) => Ok(crate::incremental_receipts::equal_bytes(&current, bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.to_string()),
    }
}

/// The dispatch and automatic units consumers share exact full context parsing.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 61ea4fad03a6e8da41a25db5efc91ba1c0e9faf9f61fb4351d4cfce6198e691e Feeds supplied JSON bytes to the external context parser.
pub(crate) fn context_input(bytes: &[u8]) -> Result<Value, String> {
    parse_context(bytes, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 79c97734860bc4d4b9efe9d89a9d4590bccca41389932374aff4f77b3ccf7ed5 Decodes v2 JSON roles for context_kind and calls full_oid on both endpoints.
fn parse_context(bytes: &[u8], automatic_push: bool) -> Result<Value, String> {
    let ctx: Value = decode(bytes)?;
    let kind = ctx["run_kind"].as_str();
    if !context_kind(ctx["schema_version"] == 2, kind, automatic_push) {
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
// verus-boundary 067bd4b5497dc8c1df8957f600c3abcf532e1ae508ac1f3dc9287f3ef7cd7233 Decodes the GitHub UTC timestamp fields for date_valid.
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
    date_valid(
        year,
        month,
        day,
        &time[11..13] < "24" && &time[14..16] < "60" && &time[17..19] < "60",
    )
    .then_some(time)
}

/// Read the unique merged pull attached by GitHub to this exact landed commit.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e107f22054bc242d97d18045d2d7a2ad73393ff30c81b370da8c46c20d3d7ca4 Projects paginated GitHub pull JSON to merged_pull for unique commit and head selection.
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
            if merged_pull(
                pr["merge_commit_sha"] == after,
                pr["base"]["repo"]["full_name"] == repo,
                pr["base"]["ref"] == target,
                pr["merged_at"].is_string(),
                expected_head.is_none_or(|head| pr["head"]["sha"] == head),
                pr["head"]["sha"].as_str().is_some_and(full_oid),
                pr["number"].as_u64(),
                selected.is_some(),
            )? {
                selected = Some(pr);
            }
        }
    }
    selected.ok_or_else(|| "delivery merge needs one matching merged pull request".into())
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
    // verus-boundary 235209003a0f3f02f9a1597572fd1ca75ea53f4ac66c80886816747e71022cc8 Checks serialized origin identities with full_oid, context_kind and publication digest observations.
    fn validate(&self) -> Result<(), String> {
        if !full_oid(&self.fork_point)
            || !full_oid(&self.source_head)
            || !context_kind(true, Some(&self.run_kind), false)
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

    // verus-boundary 0ea3ae1016d026deaad04b72c58d96d54d3aa2ec8faa1b21fa33f95b129f2768 Encodes a validated local origin in the leading escaped PR header.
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

    // verus-boundary a9da2f84f6c6d122af67622b4038e3808c92bac8e97330170cccb29520a84d36 Decodes the single leading origin header and rejects publication data from a PR body.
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

    // verus-boundary ac36970bed1870beb0498fda21488d1a8efaf8fe89a1fb3051c3a02f214bee7c Reads context fields and computes the digest over the caller's unmodified bytes.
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
// verus-boundary ae53cc0e34441410cfad1f2e85eb68521fe978088c8a646c619a7f1fd48c3a50 Projects GitHub pages and OIDs into source_activity, retaining original rows until the verified creation event.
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
            let end = source_activity(
                ids.insert(id),
                row["after"].as_str() == Some(expected),
                id == birth.publication_activity,
                require_force,
                forced,
                time == birth.published_at,
                row["activity_type"] == "branch_creation",
                row["before"] == "0000000000000000000000000000000000000000",
                expected == birth.first_remote_commit,
                matches!(
                    row["activity_type"].as_str(),
                    Some("force_push" | "push" | "pr_merge" | "merge_queue_merge")
                ),
                time >= birth.published_at.as_str(),
            )?;
            updates.push(json!({"id":id,"ref":row["ref"],"timestamp":time,
                "activity_type":row["activity_type"],"before":row["before"],"after":row["after"]}));
            if end {
                return Ok(updates);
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
// verus-boundary 96430abe70fa983936421b8506bbafb00873332436695475e7de2f060d0e3ef8 Reads the PR, run, creation, target activity and comparison API responses for require_all and published_branch_ids.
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
    crate::verified_literals::require_all(
        &[
            source_repo
                .split_once('/')
                .is_some_and(|(owner, r)| valid_part(owner) && valid_part(r)),
            target["repo"]["full_name"] == repo,
            run["repository"]["full_name"] == repo,
            run["head_repository"]["full_name"] == source_repo,
            run["head_branch"] == source_ref,
            source["sha"].as_str().is_some_and(full_oid),
            source["sha"] == run["head_sha"],
        ],
        "published PR repository, branch or head differs from the native run",
    )?;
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
// verus-boundary 9506b068c271317ac75d00e5ef28fe1b16fbc230995cd2356e790b1642133fac Encodes the fixed GitHub activity query and optional opaque cursor.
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
// verus-boundary e8c9de37e79f563f83fe61d4cb5c25e30aa723110393db2c087ea6f6bd4173f6 Reads Link headers and JSON pages, preserving cursor uniqueness and applying target_activity to each timestamp.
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
            match target_activity(
                previous.as_deref().is_some_and(|last: &str| at > last),
                created_at <= at && at <= published_at,
                nearest
                    .as_ref()
                    .is_some_and(|prior| prior["timestamp"] == at),
                nearest.is_some(),
                at < published_at,
            ) {
                Tip::Unordered => {
                    return Err("target activity is not in descending time order".into());
                }
                Tip::Ambiguous => return Err("target branch update time is ambiguous".into()),
                Tip::Done => break 'pages,
                Tip::Nearest => {
                    previous = Some(at.to_owned());
                    nearest = Some(row);
                }
                Tip::Newer => previous = Some(at.to_owned()),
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
// verus-boundary 3fed5cd739eff9900ac6ba5a23a4d9b44d7abf3b64dc29d95df9fa771f4f2a87 Extracts GitHub ref, numeric id and timestamp for activity_id and job_time.
pub(crate) fn activity_time<'a>(row: &'a Value, branch: &str) -> Result<&'a str, String> {
    if !activity_id(
        row["ref"] == format!("refs/heads/{branch}"),
        row["id"].as_u64(),
    ) {
        return Err("GitHub branch activity identity mismatch".into());
    }
    job_time(row, "timestamp").ok_or_else(|| "invalid branch activity timestamp".into())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct OriginObservation {
    pub origin: WorktreeOrigin,
    pub observed_at: String,
}

#[cfg(not(verus_keep_ghost))]
impl OriginObservation {
    /// Verify the native PR head against the source branch's published history.
    // verus-boundary afc0f6439a8631dd8f218e9722578270625496758223e7d9b11112e52cc005a2 Fetches the history selected by history and serializes the unique fixed push into the origin digest.
    pub fn bind_source_history(
        &mut self,
        source: Option<units::BranchSource>,
        base: &str,
        head: &str,
        descendant: bool,
        mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Vec<Value>, String> {
        let birth = self
            .origin
            .publication
            .as_ref()
            .ok_or("missing PR publication")?;
        let fixed = source == Some(units::BranchSource::GithubFixedHeadPublication)
            && crate::verified_literals::fixed_publication_candidate(
                birth.repository == birth.target_repository,
                base,
                &birth.target_commit,
                &self.origin.fork_point,
                head,
                &birth.first_remote_commit,
            );
        if !history(fixed, birth.head_publication.is_some(), descendant)? {
            return Ok(Vec::new());
        }
        let mut args = activity(&birth.repository, &birth.source_ref, None);
        args.extend([
            "-f".into(),
            "per_page=100".into(),
            "--paginate".into(),
            "--slurp".into(),
        ]);
        let pages = crate::codec::json(&request(&args)?)?;
        let updates = publication_updates(birth, head, &self.observed_at, &pages, !descendant)?;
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
            let birth = self.origin.publication.as_mut().unwrap();
            birth.head_publication = Some(publication);
            self.origin.source_context_sha256 = crate::codec::digest(birth)?;
        }
        Ok(updates)
    }

    // verus-boundary 6e96776cfd8ce082ec5af678e2d65acac2b2afd9ff32cd02bb57017bc4083108 Maps native origin and integration evidence through observation into a serialized worktree context.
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
        observation(
            self.origin.run_kind == "delivery",
            inputs.integration_evidence.is_some(),
            self.origin.publication.is_some(),
            self.origin
                .publication
                .as_ref()
                .is_some_and(|p| p.head_publication.is_some()),
            inputs.source == Some(units::BranchSource::GithubFixedHeadPublication),
        )?;
        let mut ctx = json!({
            "schema_version":2, "base":base, "candidate":candidate, "dev_tip":base,
            "branch_ref":self.origin.branch_ref, "fork_point":self.origin.fork_point,
            "branch_started_at":self.origin.branch_started_at, "observed_at":self.observed_at,
            "run_kind":self.origin.run_kind, "operation":"validate.delta",
            "retained_inputs":inputs.retained_inputs, "integration_evidence":inputs.integration_evidence
        });
        if let Some(publication) = &self.origin.publication {
            ctx["github_branch_publication"] = json!(publication);
        }
        Ok(ctx)
    }
}

/// Match the supplied full context to the fixed native event being prepared.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 993423881e9ad94233cb6cdca1a1f5745e6c43c5758fac90a190ad6161bbcf2b Projects event and context JSON into push_range, context_range and pull_source_matches.
pub fn automatic_context(
    raw: &[u8],
    event: &str,
    payload: &Value,
    endpoints: &Value,
) -> Result<Value, String> {
    let ctx = parse_context(raw, event == "push")?;
    if !push_range(
        ctx["run_kind"] == "push",
        endpoints["event"] == "push",
        endpoints["source"] == "push-before-after",
        endpoints["initial"] == false,
        endpoints["event_head"] == ctx["candidate"],
        payload["before"] == ctx["base"],
        payload["after"] == ctx["candidate"],
    ) {
        return Err("automatic push context disagrees with the native range".into());
    }
    if !context_range(
        ctx["base"] == endpoints["base"],
        ctx["dev_tip"] == endpoints["base"],
        ctx["candidate"] == endpoints["candidate"],
        endpoints["initial"] == true,
    ) {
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

/// Read a cross-platform unit's judge observations against the same fixed candidate as its native run.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ea554e58ef71ef130f58db0f7659c13b2e2ead881877f1c004786614d37933ee Reads candidate blobs and projects platform selection, declarations and observations into unit_policy, scheduled_judges, judge_ids and same_order.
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
    binding["sha256"]
        .as_str()
        .filter(|v| crate::codec::is_digest(v))
        .ok_or("unit Git executable digest missing")?;
    let selected = unit_policy(selector["schema"].as_str(), platform_row == config_path);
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
    if registry["schema_version"] != 2 {
        return Err("unit judges registry must use schema_version 2".into());
    }
    let observed = &unit_context["executables"];
    let bindings = &registry["judges"];
    let pins = &observed["judges"];
    let scheduled = scheduled_judges(judge_table(bindings).as_ref(), Value::as_str)?;
    let git = config["facts_git"]["tool"]
        .as_str()
        .ok_or("missing Git tool")?;
    if config["schema_version"] != 5
        || !config["tools"].as_array().is_some_and(|tools| {
            tools
                .iter()
                .any(|row| row["id"] == git && row["program"] == binding["program"])
        })
        || !same_order(&judge_ids(judge_table(pins).as_ref(), true)?, &scheduled)
        || observed["judge_sha256"] != crate::codec::digest(pins)?
    {
        return Err("unit observations differ from the fixed platform configuration".into());
    }
    judge_ids(judge_table(collection).as_ref(), true)?;
    Ok(())
}

/// Verify transported inputs against each producing platform's fixed endpoint declarations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c1683db4a18405a0229a8866f1f54aa2bea57e7ccfd44a50a848895dabe96318 Reads base and candidate policy bytes for role_policy and compares each endpoint digest.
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
    native_facts["binding"]["sha256"]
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
            Some("chrono-git-configs/v1" | "chrono-git-configs/v2" | "chrono-git-configs/v3")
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
                role_policy(
                    role == "base",
                    selected == native_facts["config_path"],
                    rows.iter().filter(|row| row["path"] == selected).count(),
                )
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
        if (role == "candidate" && policy["schema_version"] != 5)
            || snapshot["config_digest"] != crate::codec::digest(&policy)?
        {
            return Err(format!(
                "native {role} input digest differs from its registered policy"
            ));
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5879b2177f62f4205aef59925e5fa8b402b9fb2cefd7f75448a34d55171b65e7 Borrows each Serde row and its optional fields in array order, retaining presence even for null.
fn judge_table(raw: &Value) -> Option<Vec<Judge<'_, Value>>> {
    raw.as_array().map(|rows| {
        rows.iter()
            .map(|row| Judge {
                row,
                id: row["id"].as_str(),
                version: row.get("version").is_some(),
                sha_present: row.get("sha256").is_some(),
                sha: row["sha256"].as_str(),
                after: row["after"].as_array().map(Vec::as_slice),
            })
            .collect()
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4181b31c3daa72cec9c7c28abd1ce81ffa074e944070dd520e980ff6d346982e Projects config and registry JSON, supplies runner and file operations to collect_pins and serializes the returned identities.
pub(crate) fn executable_pins(root: &Path, config: &str, runner: &str) -> Result<Value, String> {
    let cfg = crate::runtime_session::Session::selected_config(root, runner, config)?;
    let path = cfg["registries"]["judges"]
        .as_str()
        .ok_or("full judges registry")?;
    let registry: Value =
        decode(&fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?)?;
    let raw = registry_rows(
        cfg["schema_version"] == 5,
        registry["schema_version"] == 2,
        registry.get("judges"),
    )?;
    let program = crate::units::installed_runner_path(root, runner)?;
    let mut session = crate::runtime_session::Session::open(root, &program, "judge-evidence-v1")?;
    let bound = collect_pins(
        raw,
        |bindings| {
            session.call::<()>(json!({"operation":"validate-schedule","bindings":bindings}))?;
            Ok(session)
        },
        judge_table,
        Value::as_str,
        |mut session, binding| {
            let path = session
                .call::<String>(json!({"operation":"bound-judge-path","binding":binding}))?;
            let (sha, _) = crate::files::file_identity(&root.join(path))?;
            Ok((session, sha))
        },
        crate::runtime_session::Session::close,
    )?;
    let pins: Vec<_> = bound
        .into_iter()
        .map(|(id, sha)| json!({"id":id,"sha256":sha}))
        .collect();
    Ok(
        json!({"runner_sha256":super::units::installed_runner_sha256(root, runner)?,"judge_sha256":crate::codec::digest(&pins)?,"judges":pins}),
    )
}
/// Preserve caller context bytes separately from transport observations. Does not judge its policy.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c23475ed97a6ff08e3e6b045dc54207ee9a999f99b30d49602dcb87b211cc87e Reads fixed Git inputs in visit order, compares projected workflow bytes and retains the original context.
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
        return Err("full CI requires candidate full config v5 Git binding".into());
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
        crate::verified_literals::visit((), 2, |(), i| {
            let oid = [base, workflow_revision][i];
            if !facts.available(oid)? {
                facts.fetch(oid, false)?;
            }
            if !facts.available(oid)? {
                return Err("full CI fixed commit remains missing".into());
            }
            Ok::<_, String>(())
        })?;
        if !crate::incremental_receipts::equal_bytes(
            &facts.blob(workflow_revision, &c.workflow_path)?,
            render(c, path)?.as_bytes(),
        ) {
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

#[cfg(verus_keep_ghost)]
use super::{codec, hex_digit, initial_profile as initial};
#[cfg(not(verus_keep_ghost))]
use crate::{codec, initial};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{
    std_specs::btree::{btree_map_inv, btree_set_inv},
    string::StringSliceAdditionalSpecFns,
};

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Borrow the original row alongside the Serde projections. A present null
/// field is distinct from an absent field on a v2 declaration.
pub(crate) struct Judge<'a,T> {
    pub row: &'a T,
    pub id: Option<&'a str>,
    pub version: bool,
    pub sha_present: bool,
    pub sha: Option<&'a str>,
    pub after: Option<&'a [T]>,
}

pub(crate) type Pin<'a,T> = (&'a str,&'a T);

pub(crate) open spec fn members<T>(rows:Seq<Judge<T>>, n:int) -> Set<Seq<char>> {
    rows.take(n).map_values(|r:Judge<T>| r.id.unwrap()@).to_set()
}

pub(crate) open spec fn seven(names:Set<Seq<char>>) -> bool {
    names.len() == 7 && names.contains("registration"@) && names.contains("filemap"@)
        && names.contains("routes"@) && names.contains("projects"@) && names.contains("cost"@)
        && names.contains("mixed"@) && names.contains("workflow"@)
}

pub(crate) open spec fn valid_pin<T>(r:Judge<T>, observed:bool) -> bool {
    if observed {
        r.sha matches Some(s) && s.spec_bytes().len() == 64 &&
            forall|i:int| 0 <= i < 64 ==> hex_digit(#[trigger] s.spec_bytes()[i])
    } else { !r.version && !r.sha_present }
}

pub(crate) open spec fn pin_result<T>(table:Option<&Vec<Judge<T>>>, observed:bool, result:Result<Vec<Pin<T>>,String>) -> bool {
    match table {
        None => result matches Err(e) && e@ == "full judge bindings must be an array"@,
        Some(rows) => {
            if exists|i:int| 0 <= i < rows.len() && #[trigger] rows[i].id is None {
                result matches Err(e) && e@ == "full judge ID"@
            } else if rows.len() != 7 || !seven(members(rows@,rows.len() as int)) {
                result matches Err(e) && e@ == "full provider requires all seven judge bindings"@
            } else if exists|i:int| 0 <= i < rows.len() && !#[trigger] valid_pin(rows[i],observed) {
                result matches Err(e) && e@ == if observed { "full judge observation lacks digest"@ }
                    else { "v2 judge binding retains removed version or sha256"@ }
            } else {
                result matches Ok(pins) && pins.len() == rows.len() &&
                    forall|i:int| 0 <= i < rows.len() ==> #[trigger] pins[i] == (rows[i].id.unwrap(),rows[i].row)
            }
        },
    }
}

pub(crate) open spec fn distinct_ids<T>(rows:Seq<Judge<T>>,n:int) -> bool {
    forall|i:int,j:int| 0 <= i < j < n ==> rows[i].id.unwrap()@ != rows[j].id.unwrap()@
}

pub(crate) fn judge_ids<'a,T>(table:Option<&Vec<Judge<'a,T>>>, observed:bool)
    -> (result:Result<Vec<Pin<'a,T>>,String>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(),
    ensures pin_result(table,observed,result),
        result is Ok ==> table is Some && result->Ok_0.len() == 7 && table.unwrap().len() == 7
            && distinct_ids(table.unwrap()@,7),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&str>());
    }
    let Some(rows) = table else { return Err("full judge bindings must be an array".to_string()); };
    let mut names = BTreeSet::new();
    assert(names.deep_view() =~= Set::<Seq<char>>::empty());
    let mut i = 0;
    while i < rows.len()
        invariant table == Some(rows), i <= rows.len(), btree_set_inv(&names),
            names.deep_view().len() == names@.len() <= i,
            names@.len() == i ==> distinct_ids(rows@,i as int),
            vstd::laws_cmp::obeys_cmp::<&str>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&str>(),
            names.deep_view() == members(rows@,i as int),
            forall|j:int| 0 <= j < i ==> #[trigger] rows[j].id is Some,
        decreases rows.len()-i,
    {
        let Some(id) = rows[i].id else { return Err("full judge ID".to_string()); };
        let ghost old_names = names.deep_view();
        let _fresh = names.insert(id);
        assert(_fresh == !old_names.contains(id@));
        assert(names.deep_view() == old_names.insert(id@));
        proof {
            let a = rows@.take(i as int).map_values(|r:Judge<T>| r.id.unwrap()@);
            let b = rows@.take(i+1).map_values(|r:Judge<T>| r.id.unwrap()@);
            if names@.len() == i + 1 {
                assert(!a.to_set().contains(id@));
                assert forall|j:int| 0 <= j < i implies #[trigger] rows[j].id.unwrap()@ != id@ by {
                    assert(a[j] == rows[j].id.unwrap()@);
                    assert(a.to_set().contains(a[j]));
                }
                assert(distinct_ids(rows@,i+1));
            }
            assert(b =~= a.push(id@));
            a.lemma_push_to_set_commute(id@);
        }
        i += 1;
    }
    let complete = names.contains(&"registration") && names.contains(&"filemap")
        && names.contains(&"routes") && names.contains(&"projects") && names.contains(&"cost")
        && names.contains(&"mixed") && names.contains(&"workflow");
    if !all_pins(rows.len(),names.len(),complete) {
        return Err("full provider requires all seven judge bindings".to_string());
    }
    let mut pins = Vec::new();
    let mut j = 0;
    while j < rows.len()
        invariant table == Some(rows), j <= rows.len() == 7, distinct_ids(rows@,7),
            pins.len() == j, seven(members(rows@,rows.len() as int)),
            forall|k:int| 0 <= k < rows.len() ==> #[trigger] rows[k].id is Some,
            forall|k:int| 0 <= k < j ==> #[trigger] valid_pin(rows[k],observed),
            forall|k:int| 0 <= k < j ==> #[trigger] pins[k] == (rows[k].id.unwrap(),rows[k].row),
        decreases rows.len()-j,
    {
        let row = &rows[j];
        let valid = if observed {
            match row.sha { Some(s) => codec::is_digest(s), None => false }
        } else { !row.version && !row.sha_present };
        assert(valid == valid_pin(*row,observed));
        if !valid {
            return Err(if observed { "full judge observation lacks digest" }
                else { "v2 judge binding retains removed version or sha256" }.to_string());
        }
        pins.push((row.id.unwrap(),row.row));
        j += 1;
    }
    Ok(pins)
}

#[verifier::prophetic]
pub(crate) open spec fn read_prefix<'a,T,F:Fn(&'a T)->Option<&'a str>>(raw:&'a [T], read:F, text:Seq<&str>) -> bool {
    &&& text.len() <= raw.len()
    &&& forall|i:int| 0 <= i < text.len() ==> #[trigger] read.ensures((&raw[i],),Some(text[i]))
    &&& forall|i:int| 0 <= i < text.len() ==>
        !text.take(i).map_values(|s:&str| s@).to_set().contains(#[trigger] text[i]@)
}

#[verifier::prophetic]
pub(crate) open spec fn parsed<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    raw:&'a [T], read:F, text:Seq<&str>, out:Result<Vec<String>,String>
) -> bool {
    read_prefix(raw,read,text) && match out {
        Ok(ids) => text.len() == raw.len() && ids@.map_values(|s:String| s@) == text.map_values(|s:&str| s@),
        Err(e) => text.len() < raw.len() && {
            let row = &raw[text.len() as int];
            (read.ensures((row,),None) && e@ == "invalid judge predecessor"@)
            || (e@ == "duplicate judge predecessor"@ && exists|s:&str| #[trigger] read.ensures((row,),Some(s))
                && text.map_values(|x:&str| x@).to_set().contains(s@))
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn parent_result<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    after:Option<&'a [T]>, read:F, out:Result<Vec<String>,String>
) -> bool {
    match after {
        None => out matches Err(e) && e@ == "missing judge predecessors"@,
        Some(raw) => exists|text:Seq<&str>| #[trigger] parsed(raw,read,text,out),
    }
}

pub(crate) fn predecessors<'a,T,F:Fn(&'a T)->Option<&'a str>>(after:Option<&'a [T]>,read:&F)
    -> (out:Result<Vec<String>,String>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), forall|r:&'a T| (*read).requires((r,)),
    ensures parent_result(after,*read,out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&str>());
    }
    let Some(raw) = after else { return Err("missing judge predecessors".to_string()); };
    let mut ids = Vec::new();
    let mut seen = BTreeSet::new();
    let ghost mut text:Seq<&str> = Seq::empty();
    let mut i = 0;
    while i < raw.len()
        invariant after == Some(raw), i == text.len(), read_prefix(raw,*read,text), btree_set_inv(&seen),
            vstd::laws_cmp::obeys_cmp::<&str>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&str>(),
            forall|r:&'a T| (*read).requires((r,)),
            ids@.map_values(|s:String| s@) == text.map_values(|s:&str| s@),
            seen.deep_view() == text.map_values(|s:&str| s@).to_set(),
        decreases raw.len()-i,
    {
        let parent = (*read)(&raw[i]);
        assert((*read).ensures((&raw[i as int],),parent));
        let Some(id) = parent else {
            assert(read_prefix(raw,*read,text));
            assert((*read).ensures((&raw[text.len() as int],),None));
            let error = Err("invalid judge predecessor".to_string());
            assert(parsed(after.unwrap(),*read,text,error));
            assert(exists|t:Seq<&str>| #[trigger] parsed(after.unwrap(),*read,t,error));
            assert(parent_result(after,*read,error));
            return error;
        };
        assert((*read).ensures((&raw[i as int],),Some(id)));
        if !seen.insert(id) {
            assert(read_prefix(raw,*read,text));
            assert((*read).ensures((&raw[text.len() as int],),Some(id)));
            assert(text.map_values(|x:&str| x@).to_set().contains(id@));
            let error = Err("duplicate judge predecessor".to_string());
            assert(parsed(after.unwrap(),*read,text,error));
            assert(exists|t:Seq<&str>| #[trigger] parsed(after.unwrap(),*read,t,error));
            assert(parent_result(after,*read,error));
            return error;
        }
        ids.push(id.to_string());
        proof {
            let a = text.map_values(|s:&str| s@);
            let b = text.push(id).map_values(|s:&str| s@);
            assert(b =~= a.push(id@));
            assert(ids@.map_values(|s:String| s@) =~= b);
            a.lemma_push_to_set_commute(id@);
            assert forall|j:int| 0 <= j < text.len()+1 implies
                !text.push(id).take(j).map_values(|s:&str| s@).to_set().contains(#[trigger] text.push(id)[j]@) by {
                assert(text.push(id).take(j) =~= text.take(j));
                if j == text.len() { assert(text.take(j) =~= text); }
            }
            text = text.push(id);
        }
        i += 1;
    }
    assert(parsed(raw,*read,text,Ok(ids)));
    Ok(ids)
}

type Edges = Vec<(String,Vec<String>)>;

spec fn distinct_keys(edges:&Edges) -> bool {
    forall|i:int,j:int| 0 <= i < j < edges.len() ==> edges[i].0@ != edges[j].0@
}

spec fn indexed(edges:&Edges,graph:initial::Graph,n:int) -> bool {
    &&& 0 <= n <= edges.len() && graph.dom().len() == n
    &&& forall|i:int| 0 <= i < n ==> #[trigger] graph.contains_key(&edges[i].0)
        && graph[&edges[i].0] == (&edges[i].1,i as usize)
}

spec fn bound(edges:&Edges, graph:initial::Graph, n:int) -> bool {
    forall|id:&String| #[trigger] graph.contains_key(id) ==> {
        let i = graph[id].1;
        i < n && id@ == edges[i as int].0@ && graph[id].0 == &edges[i as int].1
    }
}

spec fn no_gaps(edges:&Edges, graph:initial::Graph, n:int) -> bool {
    forall|i:int| 0 <= i < n ==> #[trigger] initial::all_edges(graph,edges[i].1@,true)
}

spec fn picked(graph:initial::Graph, index:usize, rest:initial::Graph) -> bool {
    exists|id:&String| graph.contains_key(id) && initial::chosen(graph,Some(id))
        && graph[id].1 == index && rest == graph.remove(id)
}

spec fn ordered_steps<T>(graph:initial::Graph, pins:Seq<Pin<T>>, rows:Seq<Pin<T>>,
    indices:Seq<usize>, trace:Seq<initial::Graph>) -> bool {
    &&& trace.len() == rows.len()+1 && trace[0] == graph && indices.len() == rows.len()
    &&& forall|j:int| 0 <= j < rows.len() ==> #[trigger] picked(trace[j],indices[j],trace[j+1])
        && indices[j] < pins.len() && rows[j] == pins[indices[j] as int]
}

spec fn emitted<T>(graph:initial::Graph,pins:Seq<Pin<T>>,rows:Seq<Pin<T>>) -> bool {
    exists|indices:Seq<usize>,trace:Seq<initial::Graph>|
        #[trigger] ordered_steps(graph,pins,rows,indices,trace) && trace.last().dom().len() == 0
}

spec fn built_order<T>(edges:&Edges,pins:Seq<Pin<T>>,graph:initial::Graph,out:Result<Vec<Pin<T>>,String>) -> bool {
    indexed(edges,graph,edges.len() as int) && {
        let complete = no_gaps(edges,graph,edges.len() as int);
        match out {
            Err(e) => e@ == "missing judge predecessor or dependency cycle"@ &&
                (!complete || exists|rows:Seq<Pin<T>>, indices:Seq<usize>, trace:Seq<initial::Graph>|
                    #[trigger] ordered_steps(graph,pins,rows,indices,trace)
                    && trace.last().dom().len() > 0 && initial::chosen(trace.last(),None)),
            Ok(rows) => complete && emitted(graph,pins,rows@),
        }
    }
}

spec fn ordering<T>(edges:&Edges,pins:Seq<Pin<T>>,out:Result<Vec<Pin<T>>,String>) -> bool {
    exists|graph:initial::Graph| #[trigger] built_order(edges,pins,graph,out)
}

fn ordered_rows<'a,T>(edges:&Edges,pins:&[Pin<'a,T>]) -> (out:Result<Vec<Pin<'a,T>>,String>)
    requires distinct_keys(edges), edges.len() == pins.len(), vstd::laws_cmp::obeys_cmp::<&String>(),
    ensures ordering(edges,pins@,out), out is Ok ==> out->Ok_0.len() == pins.len(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&String>());
    }
    broadcast use vstd::set::Set::lemma_map_contains;
    let failure = "missing judge predecessor or dependency cycle";
    let mut pending = BTreeMap::new();
    let mut i = 0;
    while i < edges.len()
        invariant indexed(edges,pending@,i as int), distinct_keys(edges),
            bound(edges,pending@,i as int), btree_map_inv(&pending),
            vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
        decreases edges.len()-i,
    {
        let item = &edges[i];
        let ghost before = pending@;
        proof {
            if initial::contains(before,&item.0) {
                let key = choose|key:&String| before.contains_key(key) && key@ == item.0@;
                let k = before[key].1;
                assert(edges[k as int].0@ == item.0@);
                assert(false);
            }
        }
        let _prior = pending.insert(&item.0,(&item.1,i));
        proof {
            assert(_prior is None);
            assert(pending@ == before.insert(&item.0,(&item.1,i)));
            assert forall|j:int| 0 <= j < i+1 implies #[trigger] pending@.contains_key(&edges[j].0)
                && pending@[&edges[j].0] == (&edges[j].1,j as usize) by {
                if j < i {
                    assert(before.contains_key(&edges[j].0));
                    assert(edges[j].0@ != item.0@);
                }
            }
            assert(indexed(edges,pending@,i+1));
        }
        i += 1;
    }
    let ghost graph = pending@;
    let mut j = 0;
    while j < edges.len()
        invariant failure@ == "missing judge predecessor or dependency cycle"@, j <= edges.len(), no_gaps(edges,graph,j as int),
            graph == pending@, btree_map_inv(&pending), vstd::laws_cmp::obeys_cmp::<&String>(),
            indexed(edges,graph,edges.len() as int),
        decreases edges.len()-j,
    {
        let after = &edges[j].1;
        if initial::first_mismatch(&pending,after,true).is_some() {
            assert(!initial::all_edges(graph,after@,true));
            assert(!no_gaps(edges,graph,edges.len() as int));
            assert(indexed(edges,graph,edges.len() as int));
            let err = Err(failure.to_string());
            assert(built_order(edges,pins@,graph,err));
            return err;
        }
        j += 1;
    }
    let mut rows = Vec::new();
    let ghost mut trace = seq![graph];
    let ghost mut indices:Seq<usize> = Seq::empty();
    while pending.len() > 0
        invariant failure@ == "missing judge predecessor or dependency cycle"@,
            btree_map_inv(&pending), vstd::laws_cmp::obeys_cmp::<&String>(),
            bound(edges,pending@,edges.len() as int), edges.len() == pins.len(),
            indexed(edges,graph,edges.len() as int), no_gaps(edges,graph,edges.len() as int),
            rows.len()+pending@.dom().len() == pins.len(),
            trace.last() == pending@, ordered_steps(graph,pins@,rows@,indices,trace),
        decreases pending@.dom().len(),
    {
        let ghost before = pending@;
        let Some((_id,pos)) = initial::take_ready(&mut pending) else {
            assert(initial::chosen(trace.last(),None));
            assert(ordered_steps(graph,pins@,rows@,indices,trace));
            assert(indexed(edges,graph,edges.len() as int));
            let err = Err(failure.to_string());
            assert(built_order(edges,pins@,graph,err));
            return err;
        };
        assert(before.contains_key(_id));
        rows.push(pins[pos]);
        proof {
            assert(picked(before,pos,pending@));
            trace = trace.push(pending@);
            indices = indices.push(pos);
        }
    }
    assert(indexed(edges,graph,edges.len() as int));
    assert(ordered_steps(graph,pins@,rows@,indices,trace));
    assert(trace.last().dom().len() == 0);
    assert(no_gaps(edges,graph,edges.len() as int));
    assert(emitted(graph,pins@,rows@));
    assert(built_order(edges,pins@,graph,Ok(rows)));
    Ok(rows)
}

#[verifier::prophetic]
spec fn edge_prefix<'a,T,F:Fn(&'a T)->Option<&'a str>>(rows:&Vec<Judge<'a,T>>,read:F,edges:&Edges) -> bool {
    &&& edges.len() <= rows.len()
    &&& forall|i:int| 0 <= i < edges.len() ==>
        #[trigger] edges[i].0@ == rows[i].id.unwrap()@
        && parent_result(rows[i].after,read,Ok(edges[i].1))
}

#[verifier::prophetic]
spec fn from_table<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    rows:&Vec<Judge<'a,T>>,read:F,pins:Vec<Pin<'a,T>>,edges:&Edges,out:Result<Vec<Pin<'a,T>>,String>,
) -> bool {
    &&& pin_result(Some(rows),false,Ok(pins))
    &&& edge_prefix(rows,read,edges)
    &&& if edges.len() == rows.len() { ordering(edges,pins@,out) }
        else { out matches Err(e) && parent_result(rows[edges.len() as int].after,read,Err(e)) }
}

#[verifier::prophetic]
spec fn scheduled<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    table:Option<&Vec<Judge<'a,T>>>,read:F,out:Result<Vec<Pin<'a,T>>,String>,
) -> bool {
    ||| out is Err && pin_result(table,false,out)
    ||| table is Some && exists|pins:Vec<Pin<'a,T>>,edges:&Edges|
        #[trigger] from_table(table.unwrap(),read,pins,edges,out)
}

/// Check all field syntax before looking for unresolved dependencies.
fn scheduled_judges<'a,T,F:Fn(&'a T)->Option<&'a str>>(table:Option<&Vec<Judge<'a,T>>>,read:F)
    -> (out:Result<Vec<Pin<'a,T>>,String>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        forall|r:&'a T| read.requires((r,)),
    ensures scheduled(table,read,out), out is Ok ==> out->Ok_0.len() == 7,
{
    let pins = judge_ids(table,false)?;
    let rows = table.unwrap();
    let mut edges = Vec::new();
    let mut i = 0;
    while i < rows.len()
        invariant i == edges.len(), edge_prefix(rows,read,&edges), table == Some(rows),
            pin_result(table,false,Ok(pins)), rows.len() == pins.len() == 7, distinct_ids(rows@,7),
            vstd::laws_cmp::obeys_cmp::<&str>(), forall|r:&'a T| read.requires((r,)),
        decreases rows.len()-i,
    {
        let after = match predecessors(rows[i].after,&read) {
            Ok(after) => after,
            Err(e) => {
                assert(from_table(rows,read,pins,&edges,Err(e)));
                return Err(e);
            },
        };
        edges.push((pins[i].0.to_string(),after));
        i += 1;
    }
    assert forall|j:int,k:int| 0 <= j < k < edges.len() implies edges[j].0@ != edges[k].0@ by {
        assert(edges[j].0@ == rows[j].id.unwrap()@);
        assert(edges[k].0@ == rows[k].id.unwrap()@);
    }
    let ordered = ordered_rows(&edges,&pins);
    assert(from_table(rows,read,pins,&edges,ordered));
    ordered
}

pub(crate) fn same_order<T>(observed:&[Pin<T>],ordered:&[Pin<T>]) -> (ok:bool)
    ensures ok == (observed.len() == ordered.len() && forall|i:int| 0 <= i < ordered.len() ==>
        #[trigger] observed[i].0@ == ordered[i].0@),
{
    if observed.len() != ordered.len() { return false; }
    let mut i = 0;
    while i < ordered.len()
        invariant i <= ordered.len(), observed.len() == ordered.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] observed[j].0@ == ordered[j].0@,
        decreases ordered.len()-i,
    {
        if observed[i].0 != ordered[i].0 { return false; }
        i += 1;
    }
    true
}

#[verifier::prophetic]
pub(crate) open spec fn pinned<'a,T,S,F:Fn(S,&'a T)->Result<(S,String),String>>(
    session:S, row:Pin<'a,T>, bind:F, next:S, pin:(&'a str,String)
) -> bool {
    pin.0 == row.0 && bind.ensures((session,row.1),Ok((next,pin.1)))
}

#[verifier::prophetic]
pub(crate) open spec fn delivered<'a,T,S,F:Fn(S,&'a T)->Result<(S,String),String>>(
    start:S, rows:Seq<Pin<'a,T>>, bind:F, states:Seq<S>, pins:Seq<(&'a str,String)>
) -> bool {
    &&& pins.len() <= rows.len() && states.len() == pins.len()+1 && states[0] == start
    &&& forall|i:int| 0 <= i < pins.len() ==> pinned(states[i],rows[i],bind,states[i+1],#[trigger] pins[i])
}

#[verifier::prophetic]
pub(crate) open spec fn bound_pins<'a,T,S,F:Fn(S,&'a T)->Result<(S,String),String>,C:FnOnce(S)->Result<(),String>>(
    start:S, rows:Seq<Pin<'a,T>>, bind:F, close:C, out:Result<Vec<(&'a str,String)>,String>,
) -> bool {
    exists|states:Seq<S>, pins:Seq<(&'a str,String)>| #[trigger] delivered(start,rows,bind,states,pins)
        && if pins.len() < rows.len() {
            out matches Err(e) && bind.ensures((states.last(),rows[pins.len() as int].1),Err(e))
        } else {
            match out {
                Err(e) => close.ensures((states.last(),),Err(e)),
                Ok(actual) => (exists|u:()| #[trigger] close.ensures((states.last(),),Ok(u))) && actual@ == pins,
            }
        }
}

/// A failed request drops its session. Only the complete sequence explicitly closes it.
pub(crate) fn bind_pins<'a,T,S,F:Fn(S,&'a T)->Result<(S,String),String>,C:FnOnce(S)->Result<(),String>>(
    start:S, rows:&[Pin<'a,T>], bind:F, close:C,
) -> (out:Result<Vec<(&'a str,String)>,String>)
    requires forall|s:S,i:int| 0 <= i < rows.len() ==> #[trigger] bind.requires((s,rows[i].1)),
        forall|s:S| close.requires((s,)),
    ensures bound_pins(start,rows@,bind,close,out),
{
    let mut session = start;
    let mut pins = Vec::new();
    let ghost mut states = seq![start];
    let mut i = 0;
    while i < rows.len()
        invariant i == pins.len(), states.last() == session, delivered(start,rows@,bind,states,pins@),
            forall|s:S,j:int| 0 <= j < rows.len() ==> #[trigger] bind.requires((s,rows[j].1)),
        decreases rows.len()-i,
    {
        let (id,row) = rows[i];
        let reply = bind(session,row);
        assert(bind.ensures((session,row),reply));
        match reply {
            Err(e) => {
                assert(delivered(start,rows@,bind,states,pins@));
                assert(bind.ensures((states.last(),rows[i as int].1),Err(e)));
                assert(bound_pins(start,rows@,bind,close,Err(e)));
                return Err(e);
            },
            Ok((next,sha)) => {
                let ghost before = pins@;
                pins.push((id,sha));
                proof {
                    assert(bind.ensures((session,row),Ok((next,sha))));
                    let t = states.push(next);
                    assert forall|j:int| 0 <= j < pins.len() implies
                        pinned(t[j],rows@[j],bind,t[j+1],#[trigger] pins@[j]) by {
                        if j < i { assert(pinned(states[j],rows@[j],bind,states[j+1],before[j])); }
                    }
                    assert(t[0] == start);
                    assert(t.len() == pins.len()+1);
                    assert(pins.len() <= rows.len());
                    assert(delivered(start,rows@,bind,t,pins@));
                    states = t;
                }
                session = next;
            },
        }
        i += 1;
    }
    let closed = close(session);
    assert(close.ensures((states.last(),),closed));
    assert(delivered(start,rows@,bind,states,pins@));
    match closed {
        Err(e) => {
            assert(close.ensures((states.last(),),Err(e)));
            assert(bound_pins(start,rows@,bind,close,Err(e)));
            Err(e)
        },
        Ok(_unit) => {
            assert(close.ensures((states.last(),),Ok(_unit)));
            assert(bound_pins(start,rows@,bind,close,Ok(pins)));
            Ok(pins)
        },
    }
}

fn registry_rows<T>(v5:bool,v2:bool,raw:Option<T>) -> (result:Result<T,String>)
    ensures if !v5 || !v2 {
        result matches Err(e) && e@ == "migrate current config to v5 and judges registry to v2"@
    } else {
        match raw {
            None => result matches Err(e) && e@ == "full judges"@,
            Some(rows) => result == Ok::<T,String>(rows),
        }
    },
{
    if !v5 || !v2 { return Err("migrate current config to v5 and judges registry to v2".to_string()); }
    match raw { None => Err("full judges".to_string()), Some(rows) => Ok(rows) }
}

spec fn projection<'a,T>(table:Option<Vec<Judge<'a,T>>>) -> Option<&'a Vec<Judge<'a,T>>> {
    match table {None => None, Some(t) => Some(&t)}
}

fn collect_pins<'a,T,S,V:FnOnce(&'a T)->Result<S,String>,P:FnOnce(&'a T)->Option<Vec<Judge<'a,T>>>,
    R:Fn(&'a T)->Option<&'a str>,F:Fn(S,&'a T)->Result<(S,String),String>,C:FnOnce(S)->Result<(),String>>(
    raw:&'a T,validate:V,project:P,read:R,bind:F,close:C,
) -> (out:Result<Vec<(&'a str,String)>,String>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(),vstd::laws_cmp::obeys_cmp::<&String>(),
        validate.requires((raw,)), project.requires((raw,)), forall|r:&'a T| read.requires((r,)),
        forall|s:S,r:&'a T| bind.requires((s,r)), forall|s:S| close.requires((s,)),
    ensures
        (out matches Err(e) && validate.ensures((raw,),Err(e))) ||
        exists|s:S,table:Option<Vec<Judge<'a,T>>>,rows:Result<Vec<Pin<'a,T>>,String>|
            #[trigger] validate.ensures((raw,),Ok(s)) && #[trigger] project.ensures((raw,),table)
            && #[trigger] scheduled(projection(table),read,rows)
            && match rows {
                Err(e) => out == Err::<_,String>(e),
                Ok(ordered) => bound_pins(s,ordered@,bind,close,out),
            },
{
    let session = validate(raw)?;
    assert(validate.ensures((raw,),Ok(session)));
    let table = project(raw);
    assert(project.ensures((raw,),table));
    let scheduled_rows = scheduled_judges(table.as_ref(),read);
    assert(scheduled(projection(table),read,scheduled_rows));
    let rows = scheduled_rows?;
    bind_pins(session,&rows,bind,close)
}

pub enum Tip { Newer, Nearest, Done, Unordered, Ambiguous }
pub fn target_activity(out_of_order:bool,window:bool,tied:bool,found:bool,older:bool) -> (action:Tip)
    ensures action == if out_of_order { Tip::Unordered } else if window || tied { Tip::Ambiguous }
        else if found { Tip::Done } else if older { Tip::Nearest } else { Tip::Newer },
{
    if out_of_order { return Tip::Unordered; }
    if window || tied { return Tip::Ambiguous; }
    if found { return Tip::Done; }
    if older { Tip::Nearest } else { Tip::Newer }
}

pub fn history(fixed:bool,published:bool,descendant:bool) -> (lookup:Result<bool,&'static str>)
    ensures (lookup is Ok) == (fixed || !published),
        lookup is Ok ==> lookup.unwrap() == (fixed || !descendant),
        lookup is Err ==> lookup->Err_0@ == "unexpected fixed head publication"@,
{
    if published && !fixed { return Err("unexpected fixed head publication"); }
    Ok(fixed || !descendant)
}

pub fn source_activity(unique:bool,continuous:bool,creation:bool,force_required:bool,forced:bool,
    time:bool,created:bool,zero:bool,first:bool,update:bool,after_birth:bool) -> (end:Result<bool,&'static str>)
    ensures (end is Ok) == (unique && continuous && if creation {
        (!force_required || forced) && time && created && zero && first
    } else { update && after_birth }),
        end is Ok ==> end.unwrap() == creation,
        end is Err ==> end->Err_0@ == if !unique || !continuous {
            "source activity chain is ambiguous or discontinuous"@
        } else if creation { "source activity does not end at its recorded creation"@ }
        else { "invalid source update in published branch history"@ },
{
    if !unique || !continuous { return Err("source activity chain is ambiguous or discontinuous"); }
    if creation {
        if (!force_required || forced) && time && created && zero && first { return Ok(true); }
        return Err("source activity does not end at its recorded creation");
    }
    if !update || !after_birth { return Err("invalid source update in published branch history"); }
    Ok(false)
}

pub fn observation(delivery:bool,integration:bool,published:bool,fixed:bool,allowed:bool)
    -> (out:Result<(),&'static str>)
    ensures (out is Ok) == ((!delivery || integration) && published && (!fixed || allowed)),
        out is Err ==> out->Err_0@ == if delivery && !integration {
            "delivery requires registered integration evidence"@
        } else if !published { "automatic PR context requires a GitHub publication"@ }
        else { "head publication requires the fixed head source"@ },
{
    if delivery && !integration { return Err("delivery requires registered integration evidence"); }
    if !published { return Err("automatic PR context requires a GitHub publication"); }
    if fixed && !allowed { return Err("head publication requires the fixed head source"); }
    Ok(())
}

pub fn activity_id(branch:bool,id:Option<u64>) -> (ok:bool)
    ensures ok == (branch && id is Some && id.unwrap() != 0),
{
    branch && match id { Some(n) => n > 0,None => false }
}

pub fn context_kind(version:bool,kind:Option<&str>,automatic:bool) -> (ok:bool)
    ensures ok == (version && kind is Some && (kind.unwrap()@ == "integration"@ || kind.unwrap()@ == "delivery"@
        || automatic && kind.unwrap()@ == "push"@)),
{
    match kind { Some(k) => version && (k == "integration" || k == "delivery" || automatic && k == "push"),None => false }
}

pub fn role_policy(base:bool,same:bool,count:usize) -> (ok:bool)
    ensures ok == (base && same && count == 1),
{
    base && same && count == 1
}

pub fn unit_policy(schema:Option<&str>,direct:bool) -> (ok:bool)
    ensures ok == (schema is Some && schema.unwrap()@ == "chrono-git-configs/v1"@ && direct),
{
    match schema { Some(s) => s == "chrono-git-configs/v1" && direct, None => false }
}

pub fn all_pins(count:usize,unique:usize,ids:bool) -> (ok:bool)
    ensures ok == (count == 7 && unique == 7 && ids),
{
    count == unique && count == 7 && ids
}

pub fn context_range(base:bool,tip:bool,candidate:bool,initial:bool) -> (ok:bool)
    ensures ok == (base && tip && candidate && !initial),
{
    base && tip && candidate && !initial
}

pub fn push_range(push:bool,event:bool,source:bool,delta:bool,head:bool,before:bool,after:bool) -> (ok:bool)
    ensures ok == (!push || event && source && delta && head && before && after),
{
    !push || event && source && delta && head && before && after
}

pub fn date_valid(year:u16,month:u8,day:u8,clock:bool) -> (valid:bool)
    ensures valid == (clock && 1 <= month <= 12 && 1 <= day &&
        day <= if month == 2 {
            if year % 400 == 0 || year % 4 == 0 && year % 100 != 0 { 29int } else { 28int }
        } else if month == 4 || month == 6 || month == 9 || month == 11 { 30int } else { 31int }),
{
    let last:u8 = match month {
        2 if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) => 29,
        2 => 28,4 | 6 | 9 | 11 => 30,1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,_ => return false,
    };
    day > 0 && day <= last && clock
}

pub fn merged_pull(commit:bool,repo:bool,target:bool,merged:bool,head:bool,valid:bool,number:Option<u64>,seen:bool)
    -> (choice:Result<bool,&'static str>)
    ensures (choice == Ok::<bool,&str>(false)) == !(commit && repo && target && merged && head),
        (choice == Ok::<bool,&str>(true)) == (commit && repo && target && merged && head && valid &&
            number is Some && number.unwrap() > 0 && !seen),
        choice is Err ==> choice->Err_0@ == if !valid || number is None || number.unwrap() == 0 {
            "invalid landed pull request identity"@
        } else { "delivery merge needs one matching merged pull request"@ },
{
    if !(commit && repo && target && merged && head) { return Ok(false); }
    if !valid || number.is_none() || number == Some(0u64) { return Err("invalid landed pull request identity"); }
    if seen { return Err("delivery merge needs one matching merged pull request"); }
    Ok(true)
}

pub fn policy_path(host:bool,root:bool,state:bool,overlap:bool) -> (valid:bool)
    ensures valid == (host && !root && !state && !overlap),
{
    host && !(root || state || overlap)
}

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
