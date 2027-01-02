//! Fixed full-governance context transport; the configured judges own admission.
#[cfg(not(verus_keep_ghost))]
use super::{
    Generation, action, full_oid, generation_inputs, initialize_output, output_preflight,
    publish_generation, scalar, shell, write_file,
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
// verus-boundary 18aefebb2c2bb8526e24c416c2d3e79aece5b888e258b3c390faaf796fa6578e Supplies the native runner and declared scope to runner_argv.
pub fn argv(c: &Config) -> Vec<String> {
    Scope::runner_argv(&c.runner, &c.scope)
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
// verus-boundary d87ba07b42ed569a34f8592b3007ef4bbc4cd24fa464e30d80e8f0f2220ebd4f Supplies no_symlink_parents to check_scope_manifest for the active manifest.
fn scope_preflight(root: &Path, c: &Config) -> Result<(), String> {
    // Evidence provisioning and admission remain caller/bootstrap and full-core work.
    check_scope_manifest(&c.scope, |path| no_symlink_parents(root, path).map(drop))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60ca684ed822f78401b454188dd838c7c565aa8252f685c5696ed99c361151d3 Supplies the scoped source marker, output observation and filesystem writer to publish_generation.
pub(crate) fn generate(root: &Path, path: &str, c: &Config, verify: bool) -> Result<bool, String> {
    let (output, ()) = generation_inputs(render(c, path), |_| scope_preflight(root, c))?;
    let same = output_preflight(root, &c.workflow_path, &output, &marker(path))?;
    publish_generation(
        Generation::Full,
        verify,
        &c.workflow_path,
        output.as_bytes(),
        same,
        |path, bytes| write_file(root, path, bytes),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7cd110a83384aa7448605e601398df206c47e3cb29fb9bfee3928d99dc441a01 Loads the adopted configuration and passes the preflighted files to initialize_output.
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
    initialize_output(
        None,
        !existing,
        (&c.workflow_path, rendered.as_bytes(), same),
        || {
            write_file(
                root,
                ADOPTED,
                &(serde_json::to_string_pretty(&c).map_err(|e| e.to_string())? + "\n").into_bytes(),
            )
        },
        |path, bytes| write_file(root, path, bytes),
    )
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
// verus-boundary 3775a7331a0969c58385d1c5ef4e2abf33fcc0ae70b23ce9833774b858730e7a Feeds supplied JSON bytes to the external context parser.
pub(crate) fn context_input(bytes: &[u8]) -> Result<Value, String> {
    read_context(bytes, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d58d50a58a46237e3d5aed132f9fd70001fd47070ee7ae8aaf2b25da77a2e648 Decodes the original JSON, borrows its fields for parse_context and returns the unchanged document.
fn read_context(bytes: &[u8], event: Option<NativeRange<'_>>) -> Result<Value, String> {
    let ctx: Value = decode(bytes)?;
    parse_context(
        ContextFields {
            v2: ctx["schema_version"] == 2,
            kind: ctx["run_kind"].as_str(),
            base: ctx["base"].as_str(),
            candidate: ctx["candidate"].as_str(),
            tip: ctx["dev_tip"].as_str(),
            branch: ctx["branch_ref"].as_str(),
        },
        event,
    )?;
    Ok(ctx)
}

/// Read the unique merged pull attached by GitHub to this exact landed commit.
#[cfg(not(verus_keep_ghost))]
// verus-boundary dc1cadef3435d1ce155b81a45e33980338e8d0609f2db37376f3baea2ae0f923 Borrows the inventory and GitHub fields in provider order for unique_pull.
pub fn landed_pull<'a>(
    pages: &'a Value,
    repo: &str,
    target: &str,
    after: &str,
    expected_head: Option<&str>,
) -> Result<&'a Value, String> {
    Ok(unique_pull(
        &PullQuery {
            repo,
            target,
            after,
            head: expected_head,
        },
        pages.as_array(),
        Value::as_array,
        |pr| LandedFields {
            commit: pr["merge_commit_sha"].as_str(),
            repo: pr["base"]["repo"]["full_name"].as_str(),
            target: pr["base"]["ref"].as_str(),
            merged: pr["merged_at"].is_string(),
            head: pr["head"]["sha"].as_str(),
            number: pr["number"].as_u64(),
        },
    )?)
}

#[cfg(not(verus_keep_ghost))]
impl WorktreeOrigin {
    // verus-boundary 8893076d845a160c0db0622493917a1575ab4f0dbee62e1b6e73b7cf7c9fda0f Supplies the native publication digest to validate_with for local origins.
    fn validate(&self) -> Result<(), String> {
        self.validate_with(codec::digest)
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

/// Return the native source updates from creation through the fixed PR head. Pages and rows
/// follow GitHub's descending order. Updates strictly after this observation are irrelevant.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7df300945caab259875e48e17df0e7b014d5d6e77419762c5dbf36a54b4d47b1 Projects original GitHub activity fields, arrays and receipt JSON for source_pages.
pub fn publication_updates(
    birth: &GithubBranchPublication,
    head: &str,
    observed: &str,
    pages: &Value,
    require_force: bool,
) -> Result<Vec<Value>, String> {
    Ok(source_pages(
        birth,
        observed,
        require_force,
        head,
        pages.as_array(),
        |row| Activity {
            name: row["ref"].as_str(),
            id: row["id"].as_u64(),
            time: row["timestamp"].as_str(),
            kind: row["activity_type"].as_str(),
            before: row["before"].as_str(),
            after: row["after"].as_str(),
        },
        |row| {
            json!({"id":row["id"],"ref":row["ref"],"timestamp":row["timestamp"],
            "activity_type":row["activity_type"],"before":row["before"],"after":row["after"]})
        },
        Value::as_array,
    )?)
}

/// Resolve an ordinary PR from its native run and the repository activity API.
/// The command callback is the registered transport, including its output and time budgets.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a582def1b5470184724828dd83239daff07fb8d5c5f87cbf0d545d85c84053a1 Supplies GitHub JSON and transport, passing the admitted source, activity and comparison to publication_origin.
pub fn github_pull_publication(
    repo: &str,
    pr: &Value,
    run: &Value,
    mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
) -> Result<WorktreeOrigin, String> {
    let source = &pr["head"];
    let target = &pr["base"];
    let (source_repo, source_ref, target_ref, opened) = publication_input(
        repo,
        PullFields {
            source_ref: source["ref"].as_str(),
            target_ref: target["ref"].as_str(),
            repository: source["repo"]["full_name"].as_str(),
            target_repository: target["repo"]["full_name"].as_str(),
            run_repository: run["repository"]["full_name"].as_str(),
            head_repository: run["head_repository"]["full_name"].as_str(),
            head_branch: run["head_branch"].as_str(),
            head: source["sha"].as_str(),
            run_head: run["head_sha"].as_str(),
            opened: pr["created_at"].as_str(),
            observed: run["run_started_at"].as_str(),
        },
    )?;

    let mut args = activity(source_repo, source_ref, None);
    args.extend([
        "-f".into(),
        "activity_type=branch_creation".into(),
        "-f".into(),
        "per_page=2".into(),
    ]);
    let source_page = crate::codec::json(&request(&args)?)?;
    let birth = one_creation(source_page.as_array())?;
    let (publication_activity, published_at, first) = creation(
        source_ref,
        opened,
        birth["ref"].as_str(),
        birth["id"].as_u64(),
        birth["timestamp"].as_str(),
        birth["activity_type"].as_str(),
        birth["before"].as_str(),
        birth["after"].as_str(),
    )?;
    let prior = branch_tip_before(repo, target_ref, published_at, published_at, &mut request)?;
    let (prior, target_commit) =
        publication_target(prior.as_ref().map(|row| (row, row["after"].as_str())))?;
    let compare = format!("repos/{repo}/compare/{target_commit}...{first}?per_page=1");
    let comparison = crate::codec::json(&request(&[
        "api".into(),
        compare,
        "--jq".into(),
        "{base:.base_commit.sha,fork:.merge_base_commit.sha}".into(),
    ])?)?;
    let fork_point = publication_fork(
        target_commit,
        comparison["base"].as_str(),
        comparison["fork"].as_str(),
    )?;
    let publication = GithubBranchPublication {
        repository: source_repo.into(),
        target_repository: repo.into(),
        source_ref: source_ref.into(),
        target_ref: target_ref.into(),
        publication_activity,
        first_remote_commit: first.into(),
        published_at: published_at.into(),
        target_activity: prior["id"].as_u64().unwrap(),
        target_commit: target_commit.into(),
        head_publication: None,
    };
    publication_origin(publication, fork_point, crate::codec::digest)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 577814c4f2d5df8b308e1f0ea00f4c97b6bb5987523a822e77f220e3f6f6c372 Drives unbounded GitHub I/O, projecting UTF-8, JSON and Link fields for target_turn.
pub(crate) fn branch_tip_before(
    repo: &str,
    target_ref: &str,
    created_at: &str,
    published_at: &str,
    mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
) -> Result<Option<Value>, String> {
    let window = Interval {
        branch: target_ref,
        created: created_at,
        published: published_at,
    };
    let mut cursor = None;
    let mut used = BTreeSet::new();
    let mut state = Target {
        previous: None,
        nearest: None,
    };
    loop {
        // A tie may begin the next page. Resume with the entire state returned
        // by the last turn, including across empty pages.
        match target_turn(
            repo,
            &window,
            cursor.as_deref(),
            state,
            &mut used,
            &mut request,
            |bytes| {
                let response = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
                let (headers, data) = response
                    .split_once("\r\n\r\n")
                    .or_else(|| response.split_once("\n\n"))
                    .ok_or("missing headers on GitHub activity page")?;
                Ok((headers, crate::codec::decode(data.as_bytes())?))
            },
            |row: &Value| {
                (
                    row["ref"].as_str(),
                    row["id"].as_u64(),
                    row["timestamp"].as_str(),
                )
            },
            |headers| {
                // Project only the first after field of the first next Link.
                // The endpoint, branch and filters always come from the caller.
                headers
                    .lines()
                    .filter_map(|line| line.split_once(':'))
                    .filter(|(name, _)| name.eq_ignore_ascii_case("link"))
                    .flat_map(|(_, value)| value.split(','))
                    .find(|link| {
                        link.split(';')
                            .skip(1)
                            .any(|param| param.trim() == "rel=\"next\"")
                    })
                    .map(|link| {
                        let (url, _) = link.trim().strip_prefix('<')?.split_once('>')?;
                        let (_, query) = url.split_once('?')?;
                        query
                            .split('&')
                            .find_map(|field| field.strip_prefix("after="))
                    })
            },
        )? {
            TargetPage::Done(tip) => return Ok(tip),
            TargetPage::Next(next, pending) => {
                cursor = Some(next);
                state = pending;
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl OriginObservation {
    /// Verify the native PR head against the source branch's published history.
    // verus-boundary 128b540a017007366a23637ed059fef82b8f969acf1b32a0eb10253a27f7f98e Supplies source mode, paginated GitHub activity, JSON projections and digest to bind_history.
    pub fn bind_source_history(
        &mut self,
        source: Option<units::BranchSource>,
        base: &str,
        head: &str,
        descendant: bool,
        mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Vec<Value>, String> {
        bind_history(
            &mut self.origin,
            source == Some(units::BranchSource::GithubFixedHeadPublication),
            base,
            head,
            &self.observed_at,
            descendant,
            |birth, head, observed, require_force| {
                let mut args = activity(&birth.repository, &birth.source_ref, None);
                args.extend([
                    "-f".into(),
                    "per_page=100".into(),
                    "--paginate".into(),
                    "--slurp".into(),
                ]);
                let pages = crate::codec::json(&request(&args)?)?;
                publication_updates(birth, head, observed, &pages, require_force)
            },
            |row| PushFields {
                kind: row["activity_type"].as_str(),
                id: row["id"].as_u64(),
                name: row["ref"].as_str(),
                time: row["timestamp"].as_str(),
            },
            |row| row["after"].as_str(),
            crate::codec::digest,
        )
    }

    // verus-boundary 0185ba7300fb6aa5e93829fb84aa0f323367e06f9a9f9aeaaf0f4b4c397011f5 Projects registered inputs and serializes the publication admitted by checked_publication.
    pub fn context(
        &self,
        base: &str,
        candidate: &str,
        inputs: &units::NativeOriginInputs,
    ) -> Result<Value, String> {
        let publication = self.checked_publication(
            base,
            candidate,
            inputs.integration_evidence.is_some(),
            inputs.source == Some(units::BranchSource::GithubFixedHeadPublication),
            codec::digest,
        )?;
        Ok(json!({
            "schema_version":2, "base":base, "candidate":candidate, "dev_tip":base,
            "branch_ref":self.origin.branch_ref, "fork_point":self.origin.fork_point,
            "branch_started_at":self.origin.branch_started_at, "observed_at":self.observed_at,
            "run_kind":self.origin.run_kind, "operation":"validate.delta",
            "retained_inputs":inputs.retained_inputs, "integration_evidence":inputs.integration_evidence,
            "github_branch_publication":publication
        }))
    }
}

/// Match the supplied full context to the fixed native event being prepared.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b11c44ea239cba6f76a38ca93a202dcc54656ab598480711792e45da8848a34 Projects native event and payload fields for read_context and automatic_range.
pub fn automatic_context(
    raw: &[u8],
    event: &str,
    payload: &Value,
    endpoints: &Value,
) -> Result<Value, String> {
    read_context(
        raw,
        Some(NativeRange {
            event,
            detected: endpoints["event"].as_str(),
            source: endpoints["source"].as_str(),
            initial: endpoints["initial"].as_bool(),
            head: endpoints["event_head"].as_str(),
            before: payload["before"].as_str(),
            after: payload["after"].as_str(),
            base: endpoints["base"].as_str(),
            candidate: endpoints["candidate"].as_str(),
            branch: payload["pull_request"]["head"]["ref"].as_str(),
        }),
    )
}

/// Read a cross-platform unit's judge observations against the same fixed candidate as its native run.
#[cfg(not(verus_keep_ghost))]
// verus-boundary dfbc2623159138e082bc191681597cd4815122502ec70b3fbc5d6c7c0adeef7c Reads selector and registry blobs, projects Serde observations and delegates source, configuration, scheduling and pin checks.
pub fn verify_unit_judges(
    config_path: &str,
    selector_path: &str,
    unit_context: &Value,
    collection: &Value,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let facts = &unit_context["git_facts"];
    let selection = &facts["selection"];
    let binding = &facts["binding"];
    let selector_bytes = read(selector_path)?;
    let selector: Value = decode(&selector_bytes)?;
    let program = unit_source(
        UnitSource {
            platform: selection["platform"].as_str(),
            binding: binding["sha256"].as_str(),
            schema: selection["schema"].as_str(),
            path: selection["path"].as_str(),
            selection_sha: selection["sha256"].as_str(),
            selected: selection["config_path"].as_str(),
            config: facts["config_path"].as_str(),
            program: binding["program"].as_str(),
        },
        selector_path,
        config_path,
        selector["schema"].as_str(),
        |platform| selector["platforms"][platform].as_str(),
        &selector_bytes,
        sha256,
    )?;
    let config: Value = fixed_config(
        config_path,
        facts["config_sha256"].as_str(),
        &mut read,
        |v| sha256(v),
        |v| decode(v),
    )?;
    let registry: Value = registry_at(
        config["registries"]["judges"].as_str(),
        relative_path,
        |path| decode(&read(path)?),
    )?;
    let observed = &unit_context["executables"];
    let tools: Vec<_> = config["tools"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| (row["id"].as_str(), row["program"].as_str()))
        .collect();
    unit_observations(
        registry["schema_version"] == 2,
        judge_table(&registry["judges"]).as_ref(),
        Value::as_str,
        config["facts_git"]["tool"].as_str(),
        config["schema_version"] == 5,
        &tools,
        program,
        &observed["judges"],
        observed["judge_sha256"].as_str(),
        collection,
        judge_table,
        codec::digest,
    )
}

/// Verify transported inputs against each producing platform's fixed endpoint declarations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 14e2efc2286caef4a50c4b9b2ec770fe5f906eea7858bb1c38a2fab5f52eed69 Projects snapshots and platform rows, supplies Git reads, JSON decoding and hashing to check_pair, select_policy and policy_digest.
pub fn verify_native_pair(
    pair: &Value,
    entry: &str,
    native_facts: &Value,
    base: &str,
    candidate: &str,
    blob: impl FnMut(&str, &str) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let endpoint = |oid, role: &str| {
        let snapshot = &pair[role];
        Endpoint {
            oid,
            snapshot,
            commit: snapshot["commit"].as_str(),
            entry: snapshot["config_path"].as_str(),
        }
    };
    check_pair(
        native_facts["selection"]["platform"].as_str(),
        native_facts["binding"]["sha256"].as_str(),
        entry,
        endpoint(base, "base"),
        endpoint(candidate, "candidate"),
        blob,
        |mut blob, base, oid, entry, platform, snapshot| {
            let config: Value = decode(&blob(oid, entry)?)?;
            let row = &config["platforms"][platform];
            let rows: Option<Vec<_>> = row["configurations"]
                .as_array()
                .map(|items| items.iter().map(|item| item["path"].as_str()).collect());
            let s = &snapshot["selection"];
            let selected = select_policy(
                base,
                entry,
                platform,
                native_facts["config_path"].as_str(),
                config["schema"].as_str(),
                config.get("schema_version").is_some(),
                row.as_str(),
                rows.as_ref(),
                Selection {
                    fields: s.as_object().map(|fields| fields.len()),
                    schema: s["schema"].as_str(),
                    path: s["path"].as_str(),
                    platform: s["platform"].as_str(),
                    config: s["config_path"].as_str(),
                },
                snapshot.get("selection").is_some(),
                snapshot.get("effective_config_path").is_some(),
                snapshot["effective_config_path"].as_str(),
                relative_path,
            )?;
            policy_digest(
                base,
                oid,
                config,
                selected,
                snapshot["config_digest"].as_str(),
                |commit, path| decode(&blob(commit, path)?),
                |policy| policy["schema_version"] == 5,
                codec::digest,
            )?;
            Ok(blob)
        },
    )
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
// verus-boundary a77b51c39af8376850649632714a5ce0b088e140b6512eed785df658bc112381 Reads fixed Git inputs in visit order, compares projected workflow bytes and retains the original context.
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
            crate::event_git::ensure_available(
                oid,
                false,
                facts.available(oid),
                |id, shallow| facts.fetch(id, shallow),
                |id| facts.available(id),
            )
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
    let mut report: Value = result.map_err(|message| facts.error("E_FULL_CI_GIT", message))?;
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
use super::units::Scope;
#[cfg(verus_keep_ghost)]
use super::{
    codec, fixed_publication_candidate, full_oid, hex_digit, identifier, identifier_byte,
    initial_profile as initial, object_id, optional_text_is, published_branch_ids,
    pull_request_base, pull_source_matches, text_is, visit, visited, worktree_ancestor,
};
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec, initial,
    verified_literals::{
        fixed_publication_candidate, identifier, published_branch_ids, pull_request_base,
        pull_source_matches, text_is, visit, worktree_ancestor,
    },
};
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
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct WorktreeOrigin {
    /// Present exclusively for an explicitly selected remote publication.
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub publication: Option<GithubBranchPublication>,
    pub branch_ref: String,
    pub branch_started_at: String,
    pub fork_point: String,
    pub source_head: String,
    pub run_kind: String,
    pub source_context_sha256: String,
}

/// GitHub records publication on a remote branch independently of any local worktree.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize), serde(deny_unknown_fields))]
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
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub head_publication: Option<HeadPublication>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct HeadPublication {
    pub head: String,
    pub activity: u64,
    pub published_at: String,
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct OriginObservation {
    pub origin: WorktreeOrigin,
    pub observed_at: String,
}

/// Only the Serde projections are native. An absent or non-boolean initial
/// flag is distinct from both true and false for a push.
pub(crate) struct ContextFields<'a> {
    pub v2: bool,
    pub kind: Option<&'a str>,
    pub base: Option<&'a str>,
    pub candidate: Option<&'a str>,
    pub tip: Option<&'a str>,
    pub branch: Option<&'a str>,
}

pub(crate) struct NativeRange<'a> {
    pub event: &'a str,
    pub detected: Option<&'a str>,
    pub source: Option<&'a str>,
    pub initial: Option<bool>,
    pub head: Option<&'a str>,
    pub before: Option<&'a str>,
    pub after: Option<&'a str>,
    pub base: Option<&'a str>,
    pub candidate: Option<&'a str>,
    pub branch: Option<&'a str>,
}

pub(crate) open spec fn push_matches(r:NativeRange, base:&str, candidate:&str) -> bool {
    &&& optional_text_is(r.detected,"push")
    &&& optional_text_is(r.source,"push-before-after")
    &&& r.initial == Some(false)
    &&& optional_text_is(r.head,candidate)
    &&& optional_text_is(r.before,base)
    &&& optional_text_is(r.after,candidate)
}

pub(crate) open spec fn range_result(r:NativeRange, base:&str, candidate:&str,
    kind:Option<&str>, tip:Option<&str>, branch:Option<&str>, out:Result<(),&str>) -> bool {
    if optional_text_is(kind,"push") && !push_matches(r,base,candidate) {
        out matches Err(e) && e@ == "automatic push context disagrees with the native range"@
    } else if !optional_text_is(r.base,base) || !optional_text_is(tip,base)
        || !optional_text_is(r.candidate,candidate) || r.initial == Some(true) {
        out matches Err(e) && e@ == "exact full context disagrees with automatic event endpoints"@
    } else if r.event@ == "pull_request"@ && !(r.branch matches Some(name)
        && name@.len() > 0 && optional_text_is(branch,name)) {
        out matches Err(e) && e@ == "exact full context disagrees with pull request source branch"@
    } else { out is Ok }
}

fn automatic_range(r:NativeRange, base:&str, candidate:&str, kind:Option<&str>,
    tip:Option<&str>, branch:Option<&str>) -> (out:Result<(),&'static str>)
    ensures range_result(r,base,candidate,kind,tip,branch,out),
{
    if !push_range(text_is(kind,"push"),text_is(r.detected,"push"),
        text_is(r.source,"push-before-after"),matches!(r.initial,Some(false)),
        text_is(r.head,candidate),text_is(r.before,base),text_is(r.after,candidate)) {
        return Err("automatic push context disagrees with the native range");
    }
    // A valid base is text. Once it matches the detected base, checking
    // dev_tip against it is equivalent to comparing with the detected value.
    if !context_range(text_is(r.base,base),text_is(tip,base),
        text_is(r.candidate,candidate),matches!(r.initial,Some(true))) {
        return Err("exact full context disagrees with automatic event endpoints");
    }
    if r.event == "pull_request" && !pull_source_matches(r.branch,branch) {
        return Err("exact full context disagrees with pull request source branch");
    }
    Ok(())
}

pub(crate) open spec fn full_endpoint(oid:Option<&str>) -> bool {
    oid matches Some(value) && object_id(value.spec_bytes())
}

pub(crate) fn parse_context(doc:ContextFields, event:Option<NativeRange>)
    -> (out:Result<(),&'static str>)
    ensures if !doc.v2 || !(optional_text_is(doc.kind,"delivery")
        || optional_text_is(doc.kind,"integration")
        || ((event matches Some(r) && r.event@ == "push"@) && optional_text_is(doc.kind,"push"))) {
        out matches Err(e) && e@ == "full CI requires explicit context v2 and integration/delivery role"@
    } else if !full_endpoint(doc.base) {
        out matches Err(e) && e@ == "full context base OID required"@
    } else if !full_endpoint(doc.candidate) {
        out matches Err(e) && e@ == "full context candidate OID required"@
    } else {
        match event {
            None => out is Ok,
            Some(r) => range_result(r,doc.base.unwrap(),doc.candidate.unwrap(),doc.kind,doc.tip,doc.branch,out),
        }
    },
{
    let push = match &event { Some(r) => r.event == "push", None => false };
    if !context_kind(doc.v2,doc.kind,push) {
        return Err("full CI requires explicit context v2 and integration/delivery role");
    }
    let base = match doc.base {
        Some(s) if full_oid(s) => s,
        _ => return Err("full context base OID required"),
    };
    let candidate = match doc.candidate {
        Some(s) if full_oid(s) => s,
        _ => return Err("full context candidate OID required"),
    };
    match event {
        None => Ok(()),
        Some(r) => automatic_range(r,base,candidate,doc.kind,doc.tip,doc.branch),
    }
}

// Unicode Cc consists of U+0000..U+001F and U+007F..U+009F.
// In a valid Rust str only C2 80..9F can encode the non-ASCII part.
pub(crate) open spec fn clean_at(b:Seq<u8>, i:int) -> bool {
    b[i] >= 32 && b[i] != 127 &&
        !(b[i] == 194 && i + 1 < b.len() && 128 <= b[i+1] <= 159)
}

pub(crate) open spec fn portable(s:&str) -> bool {
    s.spec_bytes().len() > 0 && forall|i:int| 0 <= i < s.spec_bytes().len() ==>
        #[trigger] clean_at(s.spec_bytes(),i)
}

pub(crate) fn portable_text(s:&str) -> (ok:bool)
    ensures ok == portable(s),
{
    let bytes = s.as_bytes();
    if bytes.is_empty() { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant bytes@ == s.spec_bytes(), bytes.len() > 0, i <= bytes.len(), forall|j:int| 0 <= j < i ==> #[trigger] clean_at(bytes@,j),
        decreases bytes.len()-i,
    {
        let b = bytes[i];
        if b < 32 || b == 127 || (b == 194 && i+1 < bytes.len()
            && bytes[i+1] >= 128 && bytes[i+1] <= 159) {
            assert(!clean_at(bytes@,i as int));
            assert(!portable(s));
            return false;
        }
        assert(clean_at(bytes@,i as int));
        i += 1;
    }
    true
}

pub(crate) open spec fn oid_text(s:Seq<char>) -> bool {
    exists|v:&str| (#[trigger] v@) == s && object_id(v.spec_bytes())
}

pub(crate) open spec fn portable_value(s:Seq<char>) -> bool {
    exists|v:&str| (#[trigger] v@) == s && portable(v)
}

pub(crate) open spec fn digest_text(s:Seq<char>) -> bool {
    exists|v:&str| (#[trigger] v@) == s && identity_digest(Some(v))
}
impl WorktreeOrigin {
    pub(crate) open spec fn portable_fields(&self) -> bool {
        &&& oid_text(self.fork_point@)
        &&& oid_text(self.source_head@)
        &&& (self.run_kind@ == "integration"@ || self.run_kind@ == "delivery"@)
        &&& portable_value(self.branch_ref@)
        &&& portable_value(self.branch_started_at@)
        &&& digest_text(self.source_context_sha256@)
    }

    pub(crate) open spec fn agrees(&self, p:&GithubBranchPublication) -> bool {
        &&& self.branch_ref@ == p.source_ref@
        &&& self.source_head@ == p.first_remote_commit@
        &&& self.branch_started_at@ == p.published_at@
        &&& self.run_kind@ == "integration"@
    }

    #[verifier::prophetic]
    pub(crate) open spec fn validation<F:FnOnce(&GithubBranchPublication)->Result<String,String>>(
        &self, hash:F, out:Result<(),String>,
    ) -> bool {
        let mismatch = out matches Err(e) && e@ == "origin fields disagree with the recorded GitHub publication"@;
        if !self.portable_fields() {
            out matches Err(e) && e@ == "invalid portable worktree origin"@
        } else {
            match self.publication {
                None => out is Ok,
                Some(p) => if !self.agrees(&p) { mismatch } else {
                    (out matches Err(e) && hash.ensures((&p,),Err(e))) ||
                    exists|digest:String| #[trigger] hash.ensures((&p,),Ok(digest)) &&
                        if digest@ == self.source_context_sha256@ { out is Ok } else { mismatch }
                },
            }
        }
    }

    pub(crate) fn validate_with<F:FnOnce(&GithubBranchPublication)->Result<String,String>>(
        &self, hash:F,
    ) -> (out:Result<(),String>)
        requires self.publication is Some ==> hash.requires((&self.publication.unwrap(),)),
        ensures self.validation(hash,out),
    {
        if !full_oid(self.fork_point.as_str()) || !full_oid(self.source_head.as_str())
            || !context_kind(true,Some(self.run_kind.as_str()),false)
            || !portable_text(self.branch_ref.as_str()) || !portable_text(self.branch_started_at.as_str())
            || !codec::is_digest(self.source_context_sha256.as_str()) {
            return Err("invalid portable worktree origin".to_string());
        }
        if let Some(p) = &self.publication {
            if self.branch_ref.as_str() != p.source_ref.as_str()
                || self.source_head.as_str() != p.first_remote_commit.as_str()
                || self.branch_started_at.as_str() != p.published_at.as_str()
                || self.run_kind.as_str() != "integration" {
                return Err("origin fields disagree with the recorded GitHub publication".to_string());
            }
            let actual = hash(p)?;
            assert(hash.ensures((p,),Ok(actual)));
            if actual.as_str() != self.source_context_sha256.as_str() {
                return Err("origin fields disagree with the recorded GitHub publication".to_string());
            }
        }
        Ok(())
    }
}

impl OriginObservation {
    pub(crate) fn checked_publication<'a,F:FnOnce(&GithubBranchPublication)->Result<String,String>>(
        &'a self, base:&str, candidate:&str, integration:bool, allowed:bool, hash:F,
    ) -> (out:Result<&'a GithubBranchPublication,String>)
        requires self.origin.publication is Some ==> hash.requires((&self.origin.publication.unwrap(),)),
        ensures exists|valid:Result<(),String>| #[trigger] self.origin.validation(hash,valid) &&
            match valid {
                Err(e) => out == Err::<&GithubBranchPublication,String>(e),
                Ok(()) => if !object_id(base.spec_bytes()) || !object_id(candidate.spec_bytes())
                    || self.observed_at@.len() == 0 {
                    out matches Err(e) && e@ == "automatic worktree context requires fixed endpoints and observation"@
                } else if self.origin.run_kind@ == "delivery"@ && !integration {
                    out matches Err(e) && e@ == "delivery requires registered integration evidence"@
                } else {
                    match self.origin.publication {
                        None => out matches Err(e) && e@ == "automatic PR context requires a GitHub publication"@,
                        Some(p) => if p.head_publication is Some && !allowed {
                            out matches Err(e) && e@ == "head publication requires the fixed head source"@
                        } else { out == Ok::<_,String>(&p) },
                    }
                },
            },
    {
        let valid = self.origin.validate_with(hash);
        assert(self.origin.validation(hash,valid));
        valid?;
        if !full_oid(base) || !full_oid(candidate) || self.observed_at.is_empty() {
            return Err("automatic worktree context requires fixed endpoints and observation".to_string());
        }
        let publication = self.origin.publication.as_ref();
        let fixed = match publication { None => false, Some(p) => p.head_publication.is_some() };
        match observation(self.origin.run_kind.as_str() == "delivery",integration,
            publication.is_some(),fixed,allowed) {
            Err(e) => Err(e.to_string()),
            Ok(()) => Ok(publication.unwrap()),
        }
    }
}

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

/// Strings borrowed from the unit's own selection and Git observation.
pub(crate) struct UnitSource<'a> {
    pub platform: Option<&'a str>,
    pub binding: Option<&'a str>,
    pub schema: Option<&'a str>,
    pub path: Option<&'a str>,
    pub selection_sha: Option<&'a str>,
    pub selected: Option<&'a str>,
    pub config: Option<&'a str>,
    pub program: Option<&'a str>,
}

pub(crate) open spec fn identity_digest(s:Option<&str>) -> bool {
    s matches Some(d) && d.spec_bytes().len() == 64 &&
        forall|i:int| 0 <= i < 64 ==> hex_digit(#[trigger] d.spec_bytes()[i])
}

fn git_identity(s:Option<&str>) -> (ok:bool)
    ensures ok == identity_digest(s),
{
    match s { Some(d) => codec::is_digest(d), None => false }
}

/// Use the recorded platform as the key. The selector hash is over its
/// original bytes, before any configuration is read.
pub(crate) fn unit_source<'a,'s,F:FnOnce(&'a str)->Option<&'s str>,H:FnOnce(&[u8])->String>(
    facts:UnitSource<'a>, entry:&str, config:&str, schema:Option<&str>, lookup:F,
    selector:&[u8], hash:H,
) -> (out:Result<&'a str,String>)
    requires facts.platform is Some ==> lookup.requires((facts.platform.unwrap(),)),
        hash.requires((selector,)),
    ensures if facts.platform is None {
        out matches Err(e) && e@ == "unit selection lacks platform"@
    } else if !identity_digest(facts.binding) {
        out matches Err(e) && e@ == "unit Git executable digest missing"@
    } else {
        let mismatch = out matches Err(e) && e@ == "native unit selection differs from its registered judge_config"@;
        exists|registered:Option<&'s str>| #[trigger] lookup.ensures((facts.platform.unwrap(),),registered)
            && if optional_text_is(schema,"chrono-git-configs/v1")
                && optional_text_is(registered,config)
                && optional_text_is(facts.schema,"chrono-git-config-selection/v1")
                && optional_text_is(facts.path,entry) {
                exists|actual:String| #[trigger] hash.ensures((selector,),actual)
                    && if (facts.selection_sha matches Some(s) && s@ == actual@)
                        && optional_text_is(facts.selected,config) && optional_text_is(facts.config,config)
                        && facts.program is Some && facts.program.unwrap()@.len() != 0 {
                        out == Ok::<_,String>(facts.program.unwrap())
                    } else { mismatch }
            } else { mismatch }
    },
{
    let platform = match facts.platform {
        None => return Err("unit selection lacks platform".to_string()),
        Some(p) => p,
    };
    if !git_identity(facts.binding) { return Err("unit Git executable digest missing".to_string()); }
    let registered = lookup(platform);
    assert(lookup.ensures((platform,),registered));
    if !unit_policy(schema,text_is(registered,config))
        || !text_is(facts.schema,"chrono-git-config-selection/v1") || !text_is(facts.path,entry) {
        return Err("native unit selection differs from its registered judge_config".to_string());
    }
    let actual = hash(selector);
    assert(hash.ensures((selector,),actual));
    if text_is(facts.selection_sha,actual.as_str()) && text_is(facts.selected,config)
        && text_is(facts.config,config) {
        if let Some(program) = facts.program {
            if !program.is_empty() { return Ok(program); }
        }
    }
    Err("native unit selection differs from its registered judge_config".to_string())
}


pub(crate) fn fixed_config<T,R,H,D>(path:&str, expected:Option<&str>, read:R, hash:H, decode:D)
    -> (out:Result<T,String>)
    where R:FnOnce(&str)->Result<Vec<u8>,String>, H:FnOnce(&Vec<u8>)->String,
        D:FnOnce(&Vec<u8>)->Result<T,String>,
    requires read.requires((path,)), forall|bytes:&Vec<u8>| hash.requires((bytes,)) && decode.requires((bytes,)),
    ensures (out matches Err(e) && read.ensures((path,),Err(e))) ||
        exists|bytes:Vec<u8>,actual:String| #[trigger] read.ensures((path,),Ok(bytes))
            && #[trigger] hash.ensures((&bytes,),actual)
            && if (expected matches Some(x) && x@ == actual@) { decode.ensures((&bytes,),out) }
            else { out matches Err(e) && e@ == "native unit configuration digest differs from its fixed candidate"@ },
{
    let bytes = read(path)?;
    let actual = hash(&bytes);
    assert(read.ensures((path,),Ok(bytes)));
    assert(hash.ensures((&bytes,),actual));
    if !text_is(expected,actual.as_str()) {
        return Err("native unit configuration digest differs from its fixed candidate".to_string());
    }
    decode(&bytes)
}

type ToolRow<'a> = (Option<&'a str>,Option<&'a str>);

pub(crate) open spec fn tool_match(row:ToolRow, git:&str, program:&str) -> bool {
    optional_text_is(row.0,git) && optional_text_is(row.1,program)
}

pub(crate) fn has_tool(rows:&[ToolRow], git:&str, program:&str) -> (found:bool)
    ensures found == exists|i:int| 0 <= i < rows.len() && tool_match(#[trigger] rows[i],git,program),
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|j:int| 0 <= j < i ==> !tool_match(#[trigger] rows[j],git,program),
        decreases rows.len()-i,
    {
        if text_is(rows[i].0,git) && text_is(rows[i].1,program) {
            assert(tool_match(rows[i as int],git,program));
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn registry_at<'a,T,V:FnOnce(&'a str)->Result<(),String>,R:FnOnce(&'a str)->Result<T,String>>(
    path:Option<&'a str>, validate:V, read:R,
) -> (out:Result<T,String>)
    requires path is Some ==> validate.requires((path.unwrap(),)) && read.requires((path.unwrap(),)),
    ensures match path {
        None => out matches Err(e) && e@ == "unit judges registry"@,
        Some(p) => (out matches Err(e) && validate.ensures((p,),Err(e)))
            || ((exists|u:()| #[trigger] validate.ensures((p,),Ok(u))) && read.ensures((p,),out)),
    },
{
    let path = match path { None => return Err("unit judges registry".to_string()), Some(p) => p };
    let _valid = validate(path)?;
    assert(validate.ensures((path,),Ok(_valid)));
    read(path)
}

/// Unit observations are ordered. The collector can have a different
/// platform order, so only membership and individual digests apply there.
#[verifier::prophetic]
spec fn received<'a,T,F:FnOnce(&'a T)->Result<String,String>,P:Fn(&'a T)->Option<Vec<Judge<'a,T>>>>(
    ordered:Seq<Pin<'a,T>>, table:Option<&Vec<Judge<'a,T>>>, raw:&'a T, sha:Option<&str>,
    digest:F, collector:&'a T, project:P, out:Result<(),String>,
) -> bool {
    exists|checked:Result<Vec<Pin<'a,T>>,String>| #[trigger] pin_result(table,true,checked) &&
        match checked {
            Err(e) => out == Err::<(),String>(e),
            Ok(actual) => if actual.len() != ordered.len() || exists|i:int| 0 <= i < ordered.len()
                && #[trigger] actual[i].0@ != ordered[i].0@ {
                out matches Err(e) && e@ == "unit observations differ from the fixed platform configuration"@
            } else {
                (out matches Err(e) && digest.ensures((raw,),Err(e))) ||
                exists|sum:String| #[trigger] digest.ensures((raw,),Ok(sum)) &&
                    if (sha matches Some(x) && x@ == sum@) {
                        exists|rows:Result<Vec<Pin<'a,T>>,String>,other:Option<Vec<Judge<'a,T>>>|
                            #[trigger] project.ensures((collector,),other) && #[trigger] pin_result(projection(other),true,rows)
                            && match rows { Err(e) => out == Err::<(),String>(e), Ok(_) => out is Ok }
                    } else { out matches Err(e) && e@ == "unit observations differ from the fixed platform configuration"@ }
            },
        }
}

fn check_received<'a,T,F:FnOnce(&'a T)->Result<String,String>,P:Fn(&'a T)->Option<Vec<Judge<'a,T>>>>(
    ordered:&[Pin<'a,T>], table:Option<&Vec<Judge<'a,T>>>, raw:&'a T, sha:Option<&str>,
    digest:F, collector:&'a T, project:P,
) -> (out:Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), digest.requires((raw,)), project.requires((collector,)),
    ensures received(ordered@,table,raw,sha,digest,collector,project,out),
{
    let observed = judge_ids(table,true);
    assert(pin_result(table,true,observed));
    let actual = observed?;
    if !same_order(&actual,ordered) {
        return Err("unit observations differ from the fixed platform configuration".to_string());
    }
    let sum = digest(raw)?;
    assert(digest.ensures((raw,),Ok(sum)));
    if !text_is(sha,sum.as_str()) {
        return Err("unit observations differ from the fixed platform configuration".to_string());
    }
    let other = project(collector);
    assert(project.ensures((collector,),other));
    let rows = judge_ids(other.as_ref(),true);
    assert(pin_result(projection(other),true,rows));
    rows?;
    Ok(())
}

fn unit_observations<'a,T,R,P,F>(
    v2:bool, bindings:Option<&Vec<Judge<'a,T>>>, read:R, git:Option<&str>, v5:bool,
    tools:&[ToolRow], program:&str, raw:&'a T, sha:Option<&str>, collector:&'a T, project:P, digest:F,
) -> (out:Result<(),String>)
    where R:Fn(&'a T)->Option<&'a str>, P:Fn(&'a T)->Option<Vec<Judge<'a,T>>>,
        F:FnOnce(&'a T)->Result<String,String>,
    requires vstd::laws_cmp::obeys_cmp::<&str>(),vstd::laws_cmp::obeys_cmp::<&String>(),
        forall|r:&'a T| read.requires((r,)), project.requires((raw,)), project.requires((collector,)),
        digest.requires((raw,)),
    ensures if !v2 { out matches Err(e) && e@ == "unit judges registry must use schema_version 2"@ }
        else { exists|plan:Result<Vec<Pin<'a,T>>,String>| #[trigger] scheduled(bindings,read,plan) &&
            match plan {
                Err(e) => out == Err::<(),String>(e),
                Ok(ordered) => match git {
                    None => out matches Err(e) && e@ == "missing Git tool"@,
                    Some(id) => if !v5 || !(exists|i:int| 0 <= i < tools.len()
                            && tool_match(#[trigger] tools[i],id,program)) {
                        out matches Err(e) && e@ == "unit observations differ from the fixed platform configuration"@
                    } else {
                        exists|pins:Option<Vec<Judge<'a,T>>>|
                            #[trigger] project.ensures((raw,),pins)
                            && received(ordered@,projection(pins),raw,sha,digest,collector,project,out)
                    }
                },
            }
        },
{
    if !v2 { return Err("unit judges registry must use schema_version 2".to_string()); }
    let plan = scheduled_judges(bindings,read);
    assert(scheduled(bindings,read,plan));
    let ordered = plan?;
    let id = match git { Some(id) => id, None => return Err("missing Git tool".to_string()) };
    if !v5 || !has_tool(tools,id,program) {
        return Err("unit observations differ from the fixed platform configuration".to_string());
    }
    let pins = project(raw);
    assert(project.ensures((raw,),pins));
    check_received(&ordered,pins.as_ref(),raw,sha,digest,collector,project)
}

/// Each endpoint carries its own snapshot and the caller's immutable Git
/// revision. Keep the reader state from the base for the candidate.
pub(crate) struct Endpoint<'a,T> {
    pub oid:&'a str,
    pub snapshot:&'a T,
    pub commit:Option<&'a str>,
    pub entry:Option<&'a str>,
}

pub(crate) open spec fn fixed<T>(e:Endpoint<T>, path:&str) -> bool {
    optional_text_is(e.commit,e.oid) && optional_text_is(e.entry,path)
}

pub(crate) fn check_pair<'a,T,S,F>(
    platform:Option<&'a str>, binding:Option<&str>, entry:&'a str,
    base:Endpoint<'a,T>, candidate:Endpoint<'a,T>, state:S, check:F,
) -> (out:Result<(),String>)
    where F:Fn(S,bool,&'a str,&'a str,&'a str,&'a T)->Result<S,String>,
    requires platform is Some ==> check.requires((state,true,base.oid,entry,platform.unwrap(),base.snapshot)),
        forall|s:S| platform is Some ==> #[trigger] check.requires((s,false,candidate.oid,entry,platform.unwrap(),candidate.snapshot)),
    ensures if platform is None { out matches Err(e) && e@ == "native platform missing"@ }
        else if !identity_digest(binding) { out matches Err(e) && e@ == "native Git identity missing"@ }
        else if !fixed(base,entry) { out matches Err(e) && e@ == "native base input pair differs from its fixed endpoint"@ }
        else {
            let args = (state,true,base.oid,entry,platform.unwrap(),base.snapshot);
            (out matches Err(e) && check.ensures(args,Err(e))) ||
            exists|s:S| #[trigger] check.ensures(args,Ok(s)) && if !fixed(candidate,entry) {
                out matches Err(e) && e@ == "native candidate input pair differs from its fixed endpoint"@
            } else {
                let next = (s,false,candidate.oid,entry,platform.unwrap(),candidate.snapshot);
                match out {
                    Err(e) => check.ensures(next,Err(e)),
                    Ok(_) => exists|done:S| #[trigger] check.ensures(next,Ok(done)),
                }
            }
        },
{
    let platform = match platform {
        None => return Err("native platform missing".to_string()),
        Some(p) => p,
    };
    if !git_identity(binding) { return Err("native Git identity missing".to_string()); }
    if !text_is(base.commit,base.oid) || !text_is(base.entry,entry) {
        return Err("native base input pair differs from its fixed endpoint".to_string());
    }
    let next = check(state,true,base.oid,entry,platform,base.snapshot)?;
    assert(check.ensures((state,true,base.oid,entry,platform,base.snapshot),Ok(next)));
    if !text_is(candidate.commit,candidate.oid) || !text_is(candidate.entry,entry) {
        return Err("native candidate input pair differs from its fixed endpoint".to_string());
    }
    let _done = check(next,false,candidate.oid,entry,platform,candidate.snapshot)?;
    assert(check.ensures((next,false,candidate.oid,entry,platform,candidate.snapshot),Ok(_done)));
    Ok(())
}

/// A count of matching paths is local to one platform and one selector.
pub(crate) open spec fn path_count(rows:Seq<Option<&str>>, path:&str, n:int) -> int
    recommends 0 <= n <= rows.len()
    decreases n,
{
    if n <= 0 { 0 }
    else { path_count(rows,path,n-1) + if optional_text_is(rows[n-1],path) { 1int } else { 0int } }
}

pub(crate) fn occurrences(rows:&[Option<&str>], path:&str) -> (n:usize)
    ensures n == path_count(rows@,path,rows.len() as int),
{
    let mut i = 0;
    let mut n = 0usize;
    while i < rows.len()
        invariant n <= i <= rows.len(), n == path_count(rows@,path,i as int),
        decreases rows.len()-i,
    {
        if text_is(rows[i],path) { n += 1; }
        assert(n == path_count(rows@,path,i+1));
        i += 1;
    }
    n
}

pub(crate) struct Selection<'a> {
    pub fields:Option<usize>,
    pub schema:Option<&'a str>,
    pub path:Option<&'a str>,
    pub platform:Option<&'a str>,
    pub config:Option<&'a str>,
}

pub(crate) open spec fn exact_selection(s:Selection,entry:&str,platform:&str,path:&str) -> bool {
    s.fields == Some(4usize) && optional_text_is(s.schema,"chrono-registry-selection/v1")
        && optional_text_is(s.path,entry) && optional_text_is(s.platform,platform)
        && optional_text_is(s.config,path)
}

pub(crate) open spec fn multiple(schema:Option<&str>) -> bool {
    optional_text_is(schema,"chrono-git-configs/v2") || optional_text_is(schema,"chrono-git-configs/v3")
}

pub(crate) open spec fn admitted(base:bool,schema:Option<&str>,declared:Option<&str>,
    direct:Option<&str>,rows:Option<&Vec<Option<&str>>>,path:&str) -> bool {
    if optional_text_is(schema,"chrono-git-configs/v1") {
        optional_text_is(direct,path) && (base || optional_text_is(declared,path))
    } else {
        base && optional_text_is(declared,path) && rows is Some
            && path_count(rows.unwrap()@,path,rows.unwrap().len() as int) == 1
    }
}

/// Missing and present-null are distinct for the direct-policy fallback.
pub(crate) fn select_policy<'a,V:FnOnce(&'a str)->Result<(),String>>(
    base:bool, entry:&str, platform:&str, declared:Option<&str>,
    schema:Option<&str>, versioned:bool, direct:Option<&str>, rows:Option<&Vec<Option<&str>>>,
    s:Selection, has_selection:bool, has_effective:bool, path:Option<&'a str>, validate:V,
) -> (out:Result<Option<&'a str>,String>)
    requires path is Some ==> validate.requires((path.unwrap(),)),
    ensures if !optional_text_is(schema,"chrono-git-configs/v1") && !multiple(schema) {
        if versioned && !has_selection && !has_effective { out == Ok::<_,String>(None) }
        else { out matches Err(e) && e@ == if base { "unregistered native base input policy"@ }
                else { "unregistered native candidate input policy"@ } }
    } else if path is None { out matches Err(e) && e@ == "native input policy path missing"@ }
    else {
        let p = path.unwrap();
        (out matches Err(e) && validate.ensures((p,),Err(e))) ||
        (exists|u:()| #[trigger] validate.ensures((p,),Ok(u))) &&
            if multiple(schema) && rows is None { out matches Err(e) && e@ == "native platform policies missing"@ }
            else if exact_selection(s,entry,platform,p) && admitted(base,schema,declared,direct,rows,p) {
                out == Ok::<_,String>(Some(p))
            } else { out matches Err(e) && e@ == if base { "native base input selector differs from its platform"@ }
                    else { "native candidate input selector differs from its platform"@ } }
    },
{
    let v1 = text_is(schema,"chrono-git-configs/v1");
    if !v1 && !text_is(schema,"chrono-git-configs/v2") && !text_is(schema,"chrono-git-configs/v3") {
        if versioned && !has_selection && !has_effective { return Ok(None); }
        return Err(if base { "unregistered native base input policy" }
            else { "unregistered native candidate input policy" }.to_string());
    }
    let path = match path { Some(p) => p, None => return Err("native input policy path missing".to_string()) };
    let _valid = validate(path)?;
    assert(validate.ensures((path,),Ok(_valid)));
    let same = text_is(declared,path);
    let allowed = if v1 {
        text_is(direct,path) && (base || same)
    } else {
        let items = match rows { Some(t) => t, None => return Err("native platform policies missing".to_string()) };
        role_policy(base,same,occurrences(items,path))
    };
    if allowed && s.fields == Some(4usize) && text_is(s.schema,"chrono-registry-selection/v1")
        && text_is(s.path,entry) && text_is(s.platform,platform) && text_is(s.config,path) {
        Ok(Some(path))
    } else {
        Err(if base { "native base input selector differs from its platform" }
            else { "native candidate input selector differs from its platform" }.to_string())
    }
}

#[verifier::prophetic]
pub(crate) open spec fn policy_result<T,V:FnOnce(&T)->bool,H:FnOnce(&T)->Result<String,String>>(
    base:bool, policy:T, expected:Option<&str>, version:V, hash:H, out:Result<(),String>,
) -> bool {
    let mismatch = if base { "native base input digest differs from its registered policy"@ }
        else { "native candidate input digest differs from its registered policy"@ };
    (!base && version.ensures((&policy,),false) && (out matches Err(e) && e@ == mismatch)) ||
    (base || version.ensures((&policy,),true)) && (
        (out matches Err(e) && hash.ensures((&policy,),Err(e))) ||
        exists|actual:String| #[trigger] hash.ensures((&policy,),Ok(actual)) &&
            if expected matches Some(text) && text@ == actual@ { out is Ok }
            else { out matches Err(e) && e@ == mismatch })
}

pub(crate) fn policy_digest<T,R,V,H>(
    base:bool, oid:&str, config:T, selected:Option<&str>, expected:Option<&str>,
    read:R, version:V, hash:H,
) -> (out:Result<(),String>)
    where R:FnOnce(&str,&str)->Result<T,String>, V:FnOnce(&T)->bool, H:FnOnce(&T)->Result<String,String>,
    requires selected is Some ==> read.requires((oid,selected.unwrap())),
        forall|p:&T| version.requires((p,)) && hash.requires((p,)),
    ensures match selected {
        None => policy_result(base,config,expected,version,hash,out),
        Some(p) => (out matches Err(e) && read.ensures((oid,p),Err(e))) ||
            exists|policy:T| #[trigger] read.ensures((oid,p),Ok(policy))
                && policy_result(base,policy,expected,version,hash,out),
    },
{
    let policy = match selected {
        None => config,
        Some(path) => {
            let p = read(oid,path)?;
            assert(read.ensures((oid,path),Ok(p)));
            p
        },
    };
    if !base && !version(&policy) {
        return Err("native candidate input digest differs from its registered policy".to_string());
    }
    let actual = hash(&policy)?;
    assert(hash.ensures((&policy,),Ok(actual)));
    if !text_is(expected,actual.as_str()) {
        return Err(if base { "native base input digest differs from its registered policy" }
            else { "native candidate input digest differs from its registered policy" }.to_string());
    }
    Ok(())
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

pub(crate) open spec fn activity_args(args:Seq<String>, repo:&str, branch:&str, cursor:Option<&str>) -> bool {
    let path = "repos/"@ + repo@ + "/activity"@;
    &&& args.len() >= 8
    &&& args[0]@ == "api"@ && args[1]@ == "--method"@ && args[2]@ == "GET"@
    &&& args[3]@ == match cursor { None => path, Some(c) => path + "?after="@ + c@ }
    &&& args[4]@ == "-f"@ && args[5]@ == "ref=refs/heads/"@ + branch@
    &&& args[6]@ == "-f"@ && args[7]@ == "direction=desc"@
}

pub(crate) fn activity(repository:&str, branch:&str, cursor:Option<&str>) -> (args:Vec<String>)
    ensures args.len() == 8, activity_args(args@,repository,branch,cursor),
{
    let mut path = "repos/".to_string();
    path.push_str(repository);
    path.push_str("/activity");
    if let Some(c) = cursor {
        path.push_str("?after=");
        path.push_str(c);
    }
    let mut name = "ref=refs/heads/".to_string();
    name.push_str(branch);
    let mut args = Vec::new();
    args.push("api".to_string());
    args.push("--method".to_string());
    args.push("GET".to_string());
    args.push(path);
    args.push("-f".to_string());
    args.push(name);
    args.push("-f".to_string());
    args.push("direction=desc".to_string());
    args
}

pub(crate) open spec fn target_query(args:Seq<String>, repo:&str, branch:&str, cursor:Option<&str>) -> bool {
    activity_args(args,repo,branch,cursor) && args.len() == 11
        && args[8]@ == "-f"@ && args[9]@ == "per_page=100"@ && args[10]@ == "--include"@
}

pub(crate) open spec fn cursor_text(b:Seq<u8>) -> bool {
    b.len() > 0 && forall|i:int| 0 <= i < b.len() ==> {
        let c = #[trigger] b[i];
        identifier_byte(c,false) || c == 37 || c == 43 || c == 126 || c == 61
    }
}

pub(crate) fn valid_cursor(text:&str) -> (valid:bool)
    ensures valid == cursor_text(text.spec_bytes()),
{
    let b = text.as_bytes();
    let mut i = 0;
    while i < b.len()
        invariant b@ == text.spec_bytes(), i <= b.len(), forall|j:int| 0 <= j < i ==> {
            let c = #[trigger] b@[j];
            identifier_byte(c,false) || c == 37 || c == 43 || c == 126 || c == 61
        },
        decreases b.len()-i,
    {
        let c = b[i];
        if !(48 <= c && c <= 57 || 65 <= c && c <= 90 || 97 <= c && c <= 122 ||
            matches!(c,b'%'|b'+'|b'-'|b'.'|b'_'|b'~'|b'=')) {
            return false;
        }
        i += 1;
    }
    i > 0
}

// Until the next older row settles the question, the selected tip (if any)
// is the last row consumed. Keep its timestamp across page boundaries.
pub(crate) struct Target<T> {
    pub previous:Option<String>,
    pub nearest:Option<T>,
}

pub(crate) struct Interval<'a> {
    pub branch:&'a str,
    pub created:&'a str,
    pub published:&'a str,
}

pub(crate) open spec fn target_decision<T>(w:Interval, s:Target<T>, raw:T, name:Option<&str>, id:Option<u64>,
    time:Option<&str>, prev:Option<&str>, out:Result<(Target<T>,bool),&str>) -> bool {
    let t = time.unwrap();
    if !valid_activity(w.branch,name,id) {
        out matches Err(e) && e@ == "GitHub branch activity identity mismatch"@
    } else if !valid_time(time) {
        out matches Err(e) && e@ == "invalid branch activity timestamp"@
    } else if prev matches Some(last) && newer(t,last) {
        out matches Err(e) && e@ == "target activity is not in descending time order"@
    } else if (!newer(w.created,t) && !newer(t,w.published))
        || (s.nearest is Some && optional_text_is(prev,t)) {
        out matches Err(e) && e@ == "target branch update time is ambiguous"@
    } else if s.nearest is Some {
        out == Ok::<_,&str>((s,true))
    } else {
        out matches Ok((n,false)) && n.previous is Some && n.previous.unwrap()@ == t@
            && n.nearest == if newer(w.published,t) { Some(raw) } else { None }
    }
}

pub(crate) open spec fn same_stamp(s:Option<String>, prev:Option<&str>) -> bool {
    match s { None => prev is None, Some(p) => prev matches Some(last) && last@ == p@ }
}

#[verifier::prophetic]
pub(crate) open spec fn target_step<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>)>(
    w:Interval, s:Target<T>, raw:T, read:R, out:Result<(Target<T>,bool),&str>,
) -> bool {
    exists|r:(Option<&str>,Option<u64>,Option<&str>),prev:Option<&str>|
        #[trigger] read.ensures((&raw,),r) && #[trigger] same_stamp(s.previous,prev)
        && target_decision(w,s,raw,r.0,r.1,r.2,prev,out)
}

pub(crate) fn target_row<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>)>(
    w:&Interval, s:Target<T>, raw:T, read:&R,
) -> (out:Result<(Target<T>,bool),&'static str>)
    requires (*read).requires((&raw,)),
    ensures target_step(*w,s,raw,*read,out),
{
    let fields = read(&raw);
    assert((*read).ensures((&raw,),fields));
    let prev = match &s.previous { Some(p) => Some(p.as_str()), None => None };
    assert(same_stamp(s.previous,prev));
    let t = checked_activity(w.branch,fields.0,fields.1,fields.2)?;
    let unordered = match prev { Some(last) => later(t,last), None => false };
    let in_window = !later(w.created,t) && !later(t,w.published);
    let tied = s.nearest.is_some() && text_is(prev,t);
    match target_activity(unordered,in_window,tied,s.nearest.is_some(),later(w.published,t)) {
        Tip::Unordered => Err("target activity is not in descending time order"),
        Tip::Ambiguous => Err("target branch update time is ambiguous"),
        Tip::Done => Ok((s,true)),
        Tip::Nearest => {
            let previous = Some(t.to_string());
            Ok((Target { previous, nearest:Some(raw) },false))
        },
        Tip::Newer => Ok((Target { previous:Some(t.to_string()), nearest:None },false)),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn target_prefix<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>)>(
    w:Interval, rows:Seq<T>, read:R, start:Target<T>, trace:Seq<Target<T>>,
) -> bool {
    &&& 1 <= trace.len() <= rows.len()+1 && trace[0] == start
    &&& forall|j:int| 0 <= j < trace.len()-1 ==>
        #[trigger] target_step(w,trace[j],rows[j],read,Ok((trace[j+1],false)))
}

#[verifier::prophetic]
pub(crate) open spec fn target_result<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>)>(
    w:Interval, rows:Seq<T>, read:R, start:Target<T>, out:Result<(Target<T>,bool),&str>,
) -> bool {
    exists|trace:Seq<Target<T>>| #[trigger] target_prefix(w,rows,read,start,trace) &&
        if trace.len() == rows.len()+1 { out == Ok::<_,&str>((trace.last(),false)) }
        else { !(out matches Ok((_,false))) &&
            target_step(w,trace.last(),rows[trace.len()-1],read,out) }
}

fn scan_target<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>)>(
    w:&Interval, rows:Vec<T>, read:&R, start:Target<T>,
) -> (out:Result<(Target<T>,bool),&'static str>)
    requires forall|r:&T| (*read).requires((r,)),
    ensures target_result(*w,rows@,*read,start,out),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut iter = rows.into_iter();
    let mut state = start;
    let ghost mut trace = seq![start];
    let ghost mut i = 0int;
    loop
        invariant 0 <= i <= rows@.len(), iter.remaining() == rows@.skip(i),
            trace.len() == i+1, state == trace.last(), target_prefix(*w,rows@,*read,start,trace),
            forall|r:&T| (*read).requires((r,)),
        decreases iter.remaining().len(),
    {
        let Some(raw) = iter.next() else {
            assert(target_prefix(*w,rows@,*read,start,trace));
            return Ok((state,false));
        };
        assert(raw == rows@[i]);
        let step = target_row(w,state,raw,read);
        match step {
            Ok((next,false)) => {
                proof {
                    let t = trace.push(next);
                    assert forall|j:int| 0 <= j < t.len()-1 implies
                        #[trigger] target_step(*w,t[j],rows@[j],*read,Ok((t[j+1],false))) by {
                        if j < i { assert(target_step(*w,trace[j],rows@[j],*read,Ok((trace[j+1],false)))); }
                    }
                    assert(t[0] == start);
                    trace = t;
                    i = i+1;
                    assert(iter.remaining() =~= rows@.skip(i));
                }
                state = next;
            },
            _ => {
                assert(target_prefix(*w,rows@,*read,start,trace));
                return step;
            },
        }
    }
}
pub(crate) enum TargetPage<T> {
    Done(Option<T>),
    Next(String,Target<T>),
}

// No next Link ends the search. A next Link without an after field is invalid.
pub(crate) open spec fn follow_link<T>(s:Target<T>, link:Option<Option<&str>>, before:Set<Seq<char>>,
    after:Set<Seq<char>>, out:Result<TargetPage<T>,String>) -> bool {
    match link {
        None => after == before && out == Ok::<_,String>(TargetPage::Done(s.nearest)),
        Some(field) => if !(field matches Some(c) && cursor_text(c.spec_bytes())) {
            after == before && (out matches Err(e) && e@ == "missing or invalid GitHub activity cursor"@)
        } else {
            let c = field.unwrap();
            after == before.insert(c@) && if before.contains(c@) {
                out matches Err(e) && e@ == "repeated GitHub activity cursor"@
            } else {
                out matches Ok(TargetPage::Next(text,state)) && text@ == c@ && state == s
            }
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn target_reply<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>),
    F:FnOnce(&str)->Option<Option<&str>>>(
    w:Interval, rows:Seq<T>, read:R, start:Target<T>, headers:&str, link:F, before:Set<Seq<char>>,
    after:Set<Seq<char>>, out:Result<TargetPage<T>,String>,
) -> bool {
    exists|step:Result<(Target<T>,bool),&str>| #[trigger] target_result(w,rows,read,start,step)
        && match step {
            Err(e) => after == before && (out matches Err(msg) && msg@ == e@),
            Ok((s,true)) => after == before && out == Ok::<_,String>(TargetPage::Done(s.nearest)),
            Ok((s,false)) => exists|next:Option<Option<&str>>| #[trigger] link.ensures((headers,),next)
                && follow_link(s,next,before,after,out),
        }
}

fn target_page<T,R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>),
    F:FnOnce(&str)->Option<Option<&str>>>(
    w:&Interval, rows:Vec<T>, read:R, start:Target<T>, headers:&str, link:F, used:&mut BTreeSet<String>,
) -> (out:Result<TargetPage<T>,String>)
    requires forall|r:&T| read.requires((r,)), link.requires((headers,)),
        vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(old(used)),
    ensures btree_set_inv(final(used)),
        target_reply(*w,rows@,read,start,headers,link,old(used).deep_view(),final(used).deep_view(),out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let step = scan_target(w,rows,&read,start);
    let (state,done) = match step { Err(e) => return Err(e.to_string()), Ok(pair) => pair };
    assert(target_result(*w,rows@,read,start,Ok((state,done))));
    if done { return Ok(TargetPage::Done(state.nearest)); }
    let field = link(headers);
    assert(link.ensures((headers,),field));
    let Some(next) = field else { return Ok(TargetPage::Done(state.nearest)); };
    let c = match next {
        Some(c) if valid_cursor(c) => c,
        _ => return Err("missing or invalid GitHub activity cursor".to_string()),
    };
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    if !used.insert(c.to_string()) { return Err("repeated GitHub activity cursor".to_string()); }
    Ok(TargetPage::Next(c.to_string(),state))
}
// One request and one decoded page. Only Next may resume the native driver.
#[verifier::prophetic]
pub(crate) open spec fn target_exchange<T,Q:FnOnce(&[String])->Result<Vec<u8>,String>,
    D:FnOnce(&[u8])->Result<(&str,Vec<T>),String>, R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>),
    F:FnOnce(&str)->Option<Option<&str>>>(
    repo:&str, w:Interval, cursor:Option<&str>, start:Target<T>, request:Q, decode:D,
    read:R, link:F, before:Set<Seq<char>>, after:Set<Seq<char>>, out:Result<TargetPage<T>,String>,
) -> bool {
    exists|args:&[String],reply:Result<Vec<u8>,String>| target_query(args@,repo,w.branch,cursor)
        && #[trigger] request.ensures((args,),reply) && match reply {
            Err(e) => out == Err::<TargetPage<T>,_>(e) && after == before,
            Ok(bytes) => exists|data:&[u8],parsed:Result<(&str,Vec<T>),String>| data@ == bytes@
                && #[trigger] decode.ensures((data,),parsed) && match parsed {
                    Err(e) => out == Err::<TargetPage<T>,_>(e) && after == before,
                    Ok((headers,rows)) => target_reply(w,rows@,read,start,headers,link,before,after,out),
                },
        }
}

pub(crate) fn target_turn<T,Q:FnOnce(&[String])->Result<Vec<u8>,String>,
    D:FnOnce(&[u8])->Result<(&str,Vec<T>),String>, R:Fn(&T)->(Option<&str>,Option<u64>,Option<&str>),
    F:FnOnce(&str)->Option<Option<&str>>>(
    repo:&str, w:&Interval, cursor:Option<&str>, start:Target<T>, used:&mut BTreeSet<String>,
    request:Q, decode:D, read:R, link:F,
) -> (out:Result<TargetPage<T>,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(old(used)),
        forall|args:&[String]| target_query(args@,repo,w.branch,cursor) ==> #[trigger] request.requires((args,)),
        forall|bytes:&[u8]| decode.requires((bytes,)),
        forall|r:&T| read.requires((r,)), forall|h:&str| link.requires((h,)),
    ensures btree_set_inv(final(used)),
        target_exchange(repo,*w,cursor,start,request,decode,read,link,old(used).deep_view(),final(used).deep_view(),out),
{
    let mut args = activity(repo,w.branch,cursor);
    args.push("-f".to_string());
    args.push("per_page=100".to_string());
    args.push("--include".to_string());
    let query = args.as_slice();
    assert(target_query(query@,repo,w.branch,cursor));
    let reply = request(query);
    assert(request.ensures((query,),reply));
    let bytes = reply?;
    let data = bytes.as_slice();
    let parsed = decode(data);
    assert(decode.ensures((data,),parsed));
    let (headers,rows) = parsed?;
    target_page(w,rows,read,start,headers,link,used)
}
struct Activity<'a> {
    name:Option<&'a str>,
    id:Option<u64>,
    time:Option<&'a str>,
    kind:Option<&'a str>,
    before:Option<&'a str>,
    after:Option<&'a str>,
}

struct SourceChain<'a,T> {
    previous:Option<&'a str>,
    expected:&'a str,
    forced:bool,
    ids:BTreeSet<u64>,
    rows:Vec<T>,
}

struct Window<'a> {
    branch:&'a str,
    published:&'a str,
    first:&'a str,
    creation:u64,
    observed:&'a str,
    require_force:bool,
}

pub(crate) open spec fn newer(a:&str,b:&str) -> bool {
    after_time(a.spec_bytes(),b.spec_bytes())
}

pub(crate) open spec fn pushes(kind:Option<&str>) -> bool {
    optional_text_is(kind,"push") || optional_text_is(kind,"force_push")
}

// None skips a future row. A true result records and stops at creation.
spec fn source_decision<T>(w:Window, state:SourceChain<T>, r:Activity,
    out:Result<Option<bool>,&str>) -> bool {
    let t = r.time.unwrap();
    let id = r.id.unwrap();
    if !valid_activity(w.branch,r.name,r.id) {
        out matches Err(e) && e@ == "GitHub branch activity identity mismatch"@
    } else if !valid_time(r.time) {
        out matches Err(e) && e@ == "invalid branch activity timestamp"@
    } else if state.previous matches Some(last) && newer(t,last) {
        out matches Err(e) && e@ == "source activity is not in descending time order"@
    } else if newer(t,w.observed) {
        out == Ok::<_,&str>(None)
    } else if state.ids@.contains(id) || !optional_text_is(r.after,state.expected) {
        out matches Err(e) && e@ == "source activity chain is ambiguous or discontinuous"@
    } else if id == w.creation {
        if (!w.require_force || state.forced) && t@ == w.published@
            && optional_text_is(r.kind,"branch_creation")
            && optional_text_is(r.before,"0000000000000000000000000000000000000000")
            && state.expected@ == w.first@ {
            out == Ok::<_,&str>(Some(true))
        } else {
            out matches Err(e) && e@ == "source activity does not end at its recorded creation"@
        }
    } else if !(pushes(r.kind) || optional_text_is(r.kind,"pr_merge")
        || optional_text_is(r.kind,"merge_queue_merge")) || newer(w.published,t) {
        out matches Err(e) && e@ == "invalid source update in published branch history"@
    } else if !full_endpoint(r.before) {
        out matches Err(e) && e@ == "missing source update before commit"@
    } else { out == Ok::<_,&str>(Some(false)) }
}

fn is_push(kind:Option<&str>) -> (ok:bool)
    ensures ok == pushes(kind),
{
    text_is(kind,"push") || text_is(kind,"force_push")
}

fn source_row<'a,T>(w:&Window, state:&mut SourceChain<'a,T>, r:&Activity<'a>)
    -> (out:Result<Option<bool>,&'static str>)
    requires btree_set_inv(&old(state).ids),
    ensures source_decision(*w,*old(state),*r,out),
        btree_set_inv(&final(state).ids),
        final(state).rows == old(state).rows,
        out is Ok ==> {
            &&& final(state).previous == r.time
            &&& final(state).ids@ == if out.unwrap() is None {old(state).ids@}
                else {old(state).ids@.insert(r.id.unwrap())}
            &&& final(state).expected == if out.unwrap() == Some(false) {r.before.unwrap()} else {old(state).expected}
            &&& final(state).forced == (old(state).forced || (out.unwrap() == Some(false)
                && optional_text_is(r.kind,"force_push")))
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let time = checked_activity(w.branch,r.name,r.id,r.time)?;
    if let Some(prev) = state.previous {
        if later(time,prev) { return Err("source activity is not in descending time order"); }
    }
    state.previous = Some(time);
    if later(time,w.observed) { return Ok(None); }
    let id = r.id.unwrap();
    let unique = state.ids.insert(id);
    let end = source_activity(
        unique, text_is(r.after,state.expected), id == w.creation,
        w.require_force, state.forced, time == w.published,
        text_is(r.kind,"branch_creation"), text_is(r.before,"0000000000000000000000000000000000000000"),
        state.expected == w.first,
        is_push(r.kind) || text_is(r.kind,"pr_merge") || text_is(r.kind,"merge_queue_merge"),
        !later(w.published,time),
    )?;
    if !end {
        state.forced = state.forced || text_is(r.kind,"force_push");
        state.expected = match r.before {
            Some(oid) if full_oid(oid) => oid,
            _ => return Err("missing source update before commit"),
        };
    }
    Ok(Some(end))
}

// Each prefix is a chain of successful, non-terminal transitions on
// consecutive original rows. A terminal row belongs to the returned receipt.
#[verifier::prophetic]
spec fn transition<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T>(
    w:Window, raw:&'a T, read:R, pack:P, s:SourceChain<T>, out:Result<(SourceChain<T>,bool),&str>,
) -> bool {
    exists|r:Activity<'a>| #[trigger] read.ensures((raw,),r) && match out {
        Err(e) => source_decision(w,s,r,Err(e)),
        Ok((n,stop)) => {
            &&& n.previous == r.time
            &&& if source_decision(w,s,r,Ok(None)) {
                !stop && n.ids@ == s.ids@ && n.expected == s.expected && n.forced == s.forced && n.rows@ == s.rows@
            } else {
                &&& source_decision(w,s,r,Ok(Some(stop)))
                &&& n.ids@ == s.ids@.insert(r.id.unwrap())
                &&& n.expected == if stop {s.expected} else {r.before.unwrap()}
                &&& n.forced == (s.forced || (!stop && optional_text_is(r.kind,"force_push")))
                &&& exists|v:T| #[trigger] pack.ensures((raw,),v) && n.rows@ == s.rows@.push(v)
            }
        },
    }
}

fn advance<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T>(
    w:&Window, raw:&'a T, read:&R, pack:&P, state:SourceChain<'a,T>
) -> (out:Result<(SourceChain<'a,T>,bool),&'static str>)
    requires btree_set_inv(&state.ids), (*read).requires((raw,)), (*pack).requires((raw,)),
    ensures transition(*w,raw,*read,*pack,state,out),
        out matches Ok((n,_)) ==> btree_set_inv(&n.ids),
{
    let mut state = state;
    let r = read(raw);
    assert((*read).ensures((raw,),r));
    let step = source_row(w,&mut state,&r)?;
    match step {
        None => Ok((state,false)),
        Some(stop) => {
            let item = pack(raw);
            assert((*pack).ensures((raw,),item));
            state.rows.push(item);
            Ok((state,stop))
        },
    }
}

#[verifier::prophetic]
spec fn row_prefix<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T>(
    w:Window, rows:&'a Vec<T>, read:R, pack:P, start:SourceChain<T>, trace:Seq<SourceChain<T>>,
) -> bool {
    &&& 1 <= trace.len() <= rows.len()+1 && trace[0] == start
    &&& forall|j:int| 0 <= j < trace.len()-1 ==>
        #[trigger] transition(w,&rows[j],read,pack,trace[j],Ok((trace[j+1],false)))
}

#[verifier::prophetic]
spec fn page_result<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T>(
    w:Window, rows:&'a Vec<T>, read:R, pack:P, start:SourceChain<T>, out:Result<(SourceChain<T>,bool),&str>,
) -> bool {
    exists|trace:Seq<SourceChain<T>>| #[trigger] row_prefix(w,rows,read,pack,start,trace) &&
        if trace.len() == rows.len()+1 { out == Ok::<_,&str>((trace.last(),false)) }
        else { !(out matches Ok((_,false))) &&
            transition(w,&rows[trace.len()-1],read,pack,trace.last(),out) }
}

fn scan_page<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T>(
    w:&Window, rows:&'a Vec<T>, read:&R, pack:&P, start:SourceChain<'a,T>
) -> (out:Result<(SourceChain<'a,T>,bool),&'static str>)
    requires btree_set_inv(&start.ids),
        forall|r:&'a T| (*read).requires((r,)), forall|r:&'a T| (*pack).requires((r,)),
    ensures page_result(*w,rows,*read,*pack,start,out),
        out matches Ok((n,_)) ==> btree_set_inv(&n.ids),
{
    let mut state = start;
    let ghost mut trace = seq![start];
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), trace.len() == i+1, state == trace.last(), btree_set_inv(&state.ids),
            row_prefix(*w,rows,*read,*pack,start,trace),
            forall|r:&'a T| (*read).requires((r,)), forall|r:&'a T| (*pack).requires((r,)),
        decreases rows.len()-i,
    {
        let step = advance(w,&rows[i],read,pack,state);
        match step {
            Ok((next,false)) => {
                proof {
                    let t = trace.push(next);
                    assert forall|j:int| 0 <= j < t.len()-1 implies
                        #[trigger] transition(*w,&rows[j],*read,*pack,t[j],Ok((t[j+1],false))) by {
                        if j < i { assert(transition(*w,&rows[j],*read,*pack,trace[j],Ok((trace[j+1],false)))); }
                    }
                    assert(t[0] == start);
                    trace = t;
                }
                state = next;
            },
            _ => {
                assert(row_prefix(*w,rows,*read,*pack,start,trace));
                return step;
            },
        }
        i += 1;
    }
    assert(row_prefix(*w,rows,*read,*pack,start,trace));
    Ok((state,false))
}

#[verifier::prophetic]
spec fn page_step<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T,A:Fn(&'a T)->Option<&'a Vec<T>>>(
    w:Window, page:&'a T, read:R, pack:P, array:A, start:SourceChain<T>, out:Result<(SourceChain<T>,bool),&str>,
) -> bool {
    (array.ensures((page,),None) && (out matches Err(e) && e@ == "invalid branch activity page"@))
    || exists|rows:&'a Vec<T>| #[trigger] array.ensures((page,),Some(rows)) &&
        page_result(w,rows,read,pack,start,out)
}

#[verifier::prophetic]
spec fn page_prefix<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T,A:Fn(&'a T)->Option<&'a Vec<T>>>(
    w:Window, head:&str, pages:&'a Vec<T>, read:R, pack:P, array:A, trace:Seq<SourceChain<T>>,
) -> bool {
    &&& 1 <= trace.len() <= pages.len()+1
    &&& trace[0].expected == head && trace[0].previous is None && !trace[0].forced
    &&& trace[0].ids@ == Set::<u64>::empty() && trace[0].rows@.len() == 0
    &&& forall|j:int| 0 <= j < trace.len()-1 ==>
        #[trigger] page_step(w,&pages[j],read,pack,array,trace[j],Ok((trace[j+1],false)))
}

#[verifier::prophetic]
spec fn pages_finish<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T,A:Fn(&'a T)->Option<&'a Vec<T>>>(
    w:Window, v:&'a Vec<T>, read:R, pack:P, array:A, trace:Seq<SourceChain<T>>, out:Result<Vec<T>,&str>,
) -> bool {
    if trace.len() == v.len()+1 {
        out matches Err(e) && e@ == "source activity does not reach its recorded creation"@
    } else {
        let page = &v[trace.len()-1];
        match out {
            Err(e) => page_step(w,page,read,pack,array,trace.last(),Err(e)),
            Ok(rows) => exists|end:SourceChain<T>|
                #[trigger] page_step(w,page,read,pack,array,trace.last(),Ok((end,true))) && rows == end.rows,
        }
    }
}

fn source_pages<'a,T,R:Fn(&'a T)->Activity<'a>,P:Fn(&'a T)->T,A:Fn(&'a T)->Option<&'a Vec<T>>>(
    birth:&'a GithubBranchPublication, observed:&'a str, require_force:bool, head:&'a str, pages:Option<&'a Vec<T>>, read:R, pack:P, array:A,
) -> (out:Result<Vec<T>,&'static str>)
    requires forall|r:&'a T| read.requires((r,)), forall|r:&'a T| pack.requires((r,)),
        forall|r:&'a T| array.requires((r,)),
    ensures pages is None ==> (out matches Err(e) && e@ == "invalid branch activity pages"@),
        pages is Some ==> (exists|w:Window,v:&'a Vec<T>, trace:Seq<SourceChain<T>>| pages == Some(v) &&
            w.branch@ == birth.source_ref@ && w.published@ == birth.published_at@ && w.first@ == birth.first_remote_commit@ &&
            w.creation == birth.publication_activity && w.observed == observed && w.require_force == require_force &&
            #[trigger] page_prefix(w,head,v,read,pack,array,trace) && pages_finish(w,v,read,pack,array,trace,out)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let Some(v) = pages else { return Err("invalid branch activity pages"); };
    let w = Window { branch:birth.source_ref.as_str(),published:birth.published_at.as_str(),
        first:birth.first_remote_commit.as_str(),creation:birth.publication_activity, observed,require_force };
    let mut state = SourceChain {
        previous:None, expected:head, forced:false, ids:BTreeSet::new(), rows:Vec::new(),
    };
    let ghost mut trace = seq![state];
    let mut i = 0;
    while i < v.len()
        invariant w.branch@ == birth.source_ref@, w.published@ == birth.published_at@, w.first@ == birth.first_remote_commit@,
            w.creation == birth.publication_activity, w.observed == observed, w.require_force == require_force,
            pages == Some(v), i <= v.len(), trace.len() == i+1, state == trace.last(),
            btree_set_inv(&state.ids), page_prefix(w,head,v,read,pack,array,trace),
            forall|r:&'a T| read.requires((r,)), forall|r:&'a T| pack.requires((r,)),
            forall|r:&'a T| array.requires((r,)),
        decreases v.len()-i,
    {
        let rows = array(&v[i]);
        assert(array.ensures((&v[i as int],),rows));
        let result = match rows {
            Some(items) => scan_page(&w,items,&read,&pack,state),
            None => Err("invalid branch activity page"),
        };
        assert(page_step(w,&v[i as int],read,pack,array,trace.last(),result));
        match result {
            Err(e) => {
                return Err(e);
            },
            Ok((next,true)) => {
                return Ok(next.rows);
            },
            Ok((next,false)) => {
                proof {
                    let t = trace.push(next);
                    assert forall|j:int| 0 <= j < t.len()-1 implies
                        #[trigger] page_step(w,&v[j],read,pack,array,t[j],Ok((t[j+1],false))) by {
                        if j < i { assert(page_step(w,&v[j],read,pack,array,trace[j],Ok((trace[j+1],false)))); }
                    }
                    assert(t[0] == trace[0]);
                    trace = t;
                }
                state = next;
            },
        }
        i += 1;
    }
    assert(page_prefix(w,head,v,read,pack,array,trace));
    assert(pages_finish(w,v,read,pack,array,trace,Err("source activity does not reach its recorded creation")));
    Err("source activity does not reach its recorded creation")
}

// Fixed-head admission runs only after a complete source history. The
// creation row is part of the tail checked for a second occurrence.
pub(crate) struct PushFields<'a> {
    pub kind:Option<&'a str>,
    pub id:Option<u64>,
    pub name:Option<&'a str>,
    pub time:Option<&'a str>,
}

#[verifier::prophetic]
pub(crate) open spec fn different_head<T,A:Fn(&T)->Option<&str>>(row:&T, head:&str, after:A) -> bool {
    exists|s:Option<&str>| #[trigger] after.ensures((row,),s) && !optional_text_is(s,head)
}

#[verifier::prophetic]
pub(crate) open spec fn different_heads<T,A:Fn(&T)->Option<&str>>(rows:&Vec<T>, head:&str, after:A, n:int) -> bool {
    forall|i:int| 1 <= i < n ==> #[trigger] different_head(&rows[i],head,after)
}

#[verifier::prophetic]
pub(crate) open spec fn fixed_result<T,R:Fn(&T)->PushFields<'_>,A:Fn(&T)->Option<&str>>(
    rows:&Vec<T>, branch:&str, head:&str, read:R, after:A, out:Result<HeadPublication,&str>,
) -> bool {
    if rows.len() == 0 {
        out matches Err(e) && e@ == "missing fixed head activity"@
    } else {
        exists|first:PushFields| #[trigger] read.ensures((&rows[0],),first) && {
            let ambiguous = out matches Err(e) && e@ == "missing or ambiguous fixed head push"@;
            if !pushes(first.kind) { ambiguous }
            else {
                (ambiguous && exists|i:int, s:Option<&str>| 1 <= i < rows.len() &&
                    #[trigger] after.ensures((&rows[i],),s) && optional_text_is(s,head)
                    && different_heads(rows,head,after,i))
                || (different_heads(rows,head,after,rows.len() as int) && if first.id is None {
                    out matches Err(e) && e@ == "missing fixed head activity ID"@
                } else if !valid_activity(branch,first.name,first.id) {
                    out matches Err(e) && e@ == "GitHub branch activity identity mismatch"@
                } else if !valid_time(first.time) {
                    out matches Err(e) && e@ == "invalid branch activity timestamp"@
                } else {
                    out matches Ok(p) && p.head@ == head@ && p.activity == first.id.unwrap()
                        && p.published_at@ == first.time.unwrap()@
                })
            }
        }
    }
}

pub(crate) fn fixed_push<T,R:Fn(&T)->PushFields<'_>,A:Fn(&T)->Option<&str>>(
    rows:&Vec<T>, branch:&str, head:&str, read:R, after:A,
) -> (out:Result<HeadPublication,&'static str>)
    requires forall|r:&T| read.requires((r,)), forall|r:&T| after.requires((r,)),
    ensures fixed_result(rows,branch,head,read,after,out),
{
    if rows.len() == 0 { return Err("missing fixed head activity"); }
    let first = read(&rows[0]);
    assert(read.ensures((&rows[0],),first));
    if !is_push(first.kind) { return Err("missing or ambiguous fixed head push"); }
    let mut i = 1;
    while i < rows.len()
        invariant 1 <= i <= rows.len(), read.ensures((&rows[0],),first), pushes(first.kind),
            forall|r:&T| after.requires((r,)), different_heads(rows,head,after,i as int),
        decreases rows.len()-i,
    {
        let oid = after(&rows[i]);
        assert(after.ensures((&rows[i as int],),oid));
        if text_is(oid,head) { return Err("missing or ambiguous fixed head push"); }
        assert(different_head(&rows[i as int],head,after));
        i += 1;
    }
    let Some(activity) = first.id else { return Err("missing fixed head activity ID"); };
    let time = checked_activity(branch,first.name,first.id,first.time)?;
    Ok(HeadPublication { head:head.to_string(), activity, published_at:time.to_string() })
}

pub fn history(fixed:bool,published:bool,descendant:bool) -> (lookup:Result<bool,&'static str>)
    ensures (lookup is Ok) == (fixed || !published),
        lookup is Ok ==> lookup.unwrap() == (fixed || !descendant),
        lookup is Err ==> lookup->Err_0@ == "unexpected fixed head publication"@,
{
    if published && !fixed { return Err("unexpected fixed head publication"); }
    Ok(fixed || !descendant)
}

pub(crate) open spec fn fixed_source(o:WorktreeOrigin, configured:bool, base:&str, head:&str) -> bool {
    let b = o.publication.unwrap();
    configured && b.repository@ == b.target_repository@ && base@ == b.target_commit@
        && base@ == o.fork_point@ && head@ != b.first_remote_commit@
}

// The digest is over the changed publication. On a digest error the
// publication has already changed but the previously stored digest remains.
#[verifier::prophetic]
pub(crate) open spec fn head_delivery<T,R:Fn(&T)->PushFields<'_>,A:Fn(&T)->Option<&str>,H:FnOnce(&GithubBranchPublication)->Result<String,String>>(
    o:WorktreeOrigin, next:WorktreeOrigin, head:&str, read:R, after:A, hash:H,
    rows:Vec<T>, out:Result<Vec<T>,String>,
) -> bool {
    let b = o.publication.unwrap();
    exists|branch:&str, selected:Result<HeadPublication,&str>|
        branch@ == b.source_ref@ && #[trigger] fixed_result(&rows,branch,head,read,after,selected) &&
        match selected {
            Err(message) => next == o && (out matches Err(e) && e@ == message@),
            Ok(item) => {
                let bound = GithubBranchPublication { head_publication:Some(item), ..b };
                let updated = WorktreeOrigin { publication:Some(bound), ..o };
                match out {
                    Err(e) => next == updated && hash.ensures((&bound,),Err(e)),
                    Ok(sent) => sent == rows && hash.ensures((&bound,),Ok(next.source_context_sha256))
                        && next == (WorktreeOrigin { source_context_sha256:next.source_context_sha256, ..updated }),
                }
            },
        }
}

#[verifier::prophetic]
pub(crate) open spec fn history_result<T,F:FnOnce(&GithubBranchPublication,&str,&str,bool)->Result<Vec<T>,String>,
    R:Fn(&T)->PushFields<'_>,A:Fn(&T)->Option<&str>,H:FnOnce(&GithubBranchPublication)->Result<String,String>>(
    o:WorktreeOrigin, next:WorktreeOrigin, configured:bool, base:&str, head:&str, observed:&str, descendant:bool,
    fetch:F, read:R, after:A, hash:H, out:Result<Vec<T>,String>,
) -> bool {
    let b = o.publication.unwrap();
    let fixed = fixed_source(o,configured,base,head);
    if o.publication is None {
        next == o && (out matches Err(e) && e@ == "missing PR publication"@)
    } else if !fixed && b.head_publication is Some {
        next == o && (out matches Err(e) && e@ == "unexpected fixed head publication"@)
    } else if !fixed && descendant {
        next == o && (out matches Ok(rows) && rows.len() == 0)
    } else if !fixed {
        next == o && fetch.ensures((&b,head,observed,!descendant),out)
    } else {
        (next == o && out is Err && fetch.ensures((&b,head,observed,!descendant),out))
        || exists|rows:Vec<T>, need:bool| need == !descendant &&
            #[trigger] fetch.ensures((&b,head,observed,need),Ok(rows))
            && head_delivery(o,next,head,read,after,hash,rows,out)
    }
}

pub(crate) fn bind_history<T,F:FnOnce(&GithubBranchPublication,&str,&str,bool)->Result<Vec<T>,String>,
    R:Fn(&T)->PushFields<'_>,A:Fn(&T)->Option<&str>,H:FnOnce(&GithubBranchPublication)->Result<String,String>>(
    o:&mut WorktreeOrigin, configured:bool, base:&str, head:&str, observed:&str, descendant:bool,
    fetch:F, read:R, after:A, hash:H,
) -> (out:Result<Vec<T>,String>)
    requires old(o).publication is Some && (fixed_source(*old(o),configured,base,head)
            || (!descendant && old(o).publication.unwrap().head_publication is None)) ==>
        fetch.requires((&old(o).publication.unwrap(),head,observed,!descendant)),
        forall|r:&T| read.requires((r,)), forall|r:&T| after.requires((r,)),
        forall|p:&GithubBranchPublication| hash.requires((p,)),
    ensures history_result(*old(o),*final(o),configured,base,head,observed,descendant,fetch,read,after,hash,out),
{
    let Some(birth) = &mut o.publication else { return Err("missing PR publication".to_string()); };
    let fixed = configured && fixed_publication_candidate(
        birth.repository.as_str() == birth.target_repository.as_str(),base,birth.target_commit.as_str(),
        o.fork_point.as_str(),head,birth.first_remote_commit.as_str());
    match history(fixed,birth.head_publication.is_some(),descendant) {
        Err(e) => return Err(e.to_string()),
        Ok(false) => return Ok(Vec::new()),
        Ok(true) => {},
    }
    let rows = fetch(birth,head,observed,!descendant)?;
    assert(fetch.ensures((&*birth,head,observed,!descendant),Ok(rows)));
    if fixed {
        let branch = birth.source_ref.as_str();
        let selected = fixed_push(&rows,branch,head,read,after);
        assert(fixed_result(&rows,branch,head,read,after,selected));
        let item = match selected {
            Err(e) => return Err(e.to_string()),
            Ok(p) => p,
        };
        birth.head_publication = Some(item);
        o.source_context_sha256 = hash(birth)?;
    }
    Ok(rows)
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

// GitHub emits exactly YYYY-MM-DDTHH:MM:SSZ. Validate bytes before
// interpreting the fields, so neither Unicode nor short inputs need slicing.
pub(crate) open spec fn two_digits(b:Seq<u8>, i:int) -> bool {
    48 <= b[i] <= 57 && 48 <= b[i+1] <= 57
}

pub(crate) open spec fn decimal(b:Seq<u8>, i:int) -> int {
    10 * (b[i] as int - 48) + (b[i+1] as int - 48)
}

fn pair(b:&[u8], i:usize) -> (v:Option<u8>)
    requires i + 1 < b.len(),
    ensures (v is Some) == two_digits(b@,i as int),
        v is Some ==> v.unwrap() == decimal(b@,i as int) && v.unwrap() <= 99,
{
    let a = b[i];
    let c = b[i+1];
    if a < 48 || a > 57 || c < 48 || c > 57 {
        None
    } else {
        Some((a-48)*10 + (c-48))
    }
}

pub(crate) open spec fn utc_bytes(b:Seq<u8>) -> bool {
    &&& b.len() == 20
    &&& b[4] == 45 && b[7] == 45 && b[10] == 84 && b[13] == 58 && b[16] == 58 && b[19] == 90
    &&& two_digits(b,0) && two_digits(b,2) && two_digits(b,5) && two_digits(b,8)
    &&& two_digits(b,11) && two_digits(b,14) && two_digits(b,17)
    &&& calendar_date(decimal(b,0)*100 + decimal(b,2),decimal(b,5),decimal(b,8))
    &&& decimal(b,11) < 24 && decimal(b,14) < 60 && decimal(b,17) < 60
}

pub(crate) fn timestamp(s:&str) -> (out:Option<&str>)
    ensures out == if utc_bytes(s.spec_bytes()) { Some(s) } else { None },
{
    let b = s.as_bytes();
    if b.len() != 20 || b[4] != b'-' || b[7] != b'-' || b[10] != b'T'
        || b[13] != b':' || b[16] != b':' || b[19] != b'Z' {
        return None;
    }
    let century = pair(b,0)?;
    let year = pair(b,2)?;
    let month = pair(b,5)?;
    let day = pair(b,8)?;
    let hour = pair(b,11)?;
    let minute = pair(b,14)?;
    let second = pair(b,17)?;
    let y = (century as u16)*100 + year as u16;
    if date_valid(y,month,day,hour < 24 && minute < 60 && second < 60) {
        Some(s)
    } else {
        None
    }
}

pub(crate) open spec fn valid_time(t:Option<&str>) -> bool {
    t matches Some(s) && utc_bytes(s.spec_bytes())
}

pub(crate) open spec fn valid_activity(branch:&str, name:Option<&str>, id:Option<u64>) -> bool {
    (name matches Some(r) && r@ == "refs/heads/"@ + branch@)
        && (id matches Some(n) && n != 0)
}

pub(crate) fn checked_activity<'a>(branch:&str, name:Option<&str>, id:Option<u64>, time:Option<&'a str>)
    -> (out:Result<&'a str,&'static str>)
    ensures if !valid_activity(branch,name,id) {
        out matches Err(e) && e@ == "GitHub branch activity identity mismatch"@
    } else if !valid_time(time) {
        out matches Err(e) && e@ == "invalid branch activity timestamp"@
    } else { out == Ok::<_,&str>(time.unwrap()) },
{
    let mut expected = "refs/heads/".to_string();
    expected.push_str(branch);
    if !activity_id(text_is(name,expected.as_str()),id) {
        return Err("GitHub branch activity identity mismatch");
    }
    if let Some(t) = time {
        if timestamp(t).is_some() { return Ok(t); }
    }
    Err("invalid branch activity timestamp")
}

// GitHub timestamps have a fixed width. The public history API also accepts
// caller-supplied cutoffs, so retain str ordering for a proper prefix.
pub(crate) open spec fn after_time(a:Seq<u8>, b:Seq<u8>) -> bool {
    exists|i:int| 0 <= i < a.len() && i <= b.len() && (i == b.len() || a[i] > b[i]) &&
        forall|j:int| 0 <= j < i ==> a[j] == b[j]
}

pub(crate) fn later(left:&str, right:&str) -> (late:bool)
    ensures late == after_time(left.spec_bytes(),right.spec_bytes()),
{
    let a = left.as_bytes();
    let b = right.as_bytes();
    let mut i = 0;
    while i < a.len()
        invariant a@ == left.spec_bytes(), b@ == right.spec_bytes(), i <= a.len(), i <= b.len(),
            forall|j:int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len()-i,
    {
        if i == b.len() || a[i] > b[i] {
            assert(after_time(a@,b@)) by {
                assert(i == b.len() || a@[i as int] > b@[i as int]);
            }
            return true;
        }
        if a[i] < b[i] {
            assert forall|k:int| 0 <= k < a.len() && k <= b.len() && (k == b.len() || a@[k] > b@[k]) implies
                !(forall|j:int| 0 <= j < k ==> a@[j] == b@[j]) by {
                if k > i { assert(a@[i as int] != b@[i as int]); }
            }
            return false;
        }
        i += 1;
    }
    false
}

// A repository has exactly one slash. Both components use the existing
// identifier alphabet, excluding empty components and the two dot names.
pub(crate) open spec fn named_part(b:Seq<u8>, start:int, end:int) -> bool {
    start < end && !(end-start == 1 && b[start] == 46)
        && !(end-start == 2 && b[start] == 46 && b[start+1] == 46)
}

fn named(b:&[u8], start:usize, end:usize) -> (ok:bool)
    requires start <= end <= b.len(),
    ensures ok == named_part(b@,start as int,end as int),
{
    start < end && !(end-start == 1 && b[start] == b'.')
        && !(end-start == 2 && b[start] == b'.' && b[start+1] == b'.')
}

pub(crate) open spec fn separator(b:Seq<u8>, k:int) -> bool {
    0 <= k < b.len() && b[k] == 47 &&
        forall|i:int| 0 <= i < b.len() && b[i] == 47 ==> i == k
}

pub(crate) open spec fn repository_name(b:Seq<u8>) -> bool {
    (forall|i:int| 0 <= i < b.len() ==> identifier_byte(#[trigger] b[i],true)) &&
    exists|k:int| #[trigger] separator(b,k) && named_part(b,0,k) && named_part(b,k+1,b.len() as int)
}

fn published_repository(name:&str) -> (ok:bool)
    ensures ok == repository_name(name.spec_bytes()),
{
    let b = name.as_bytes();
    if !identifier(b,true) { return false; }
    let mut slash = b.len();
    let mut i = 0;
    while i < b.len()
        invariant
            b@ == name.spec_bytes(),
            forall|k:int| 0 <= k < b.len() ==> identifier_byte(#[trigger] b@[k],true),
            i <= b.len(),
            slash == b.len() || (slash < i && b@[slash as int] == 47),
            forall|j:int| 0 <= j < i && b@[j] == 47 ==> j == slash,
        decreases b.len()-i,
    {
        if b[i] == b'/' {
            if slash < b.len() {
                assert forall|k:int| !(#[trigger] separator(b@,k)) by {
                    if separator(b@,k) { assert(i == k && slash == k); }
                }
                return false;
            }
            slash = i;
        }
        i += 1;
    }
    assert forall|k:int| #[trigger] separator(b@,k) implies k == slash by {}
    if slash == b.len() { return false; }
    assert(separator(b@,slash as int));
    named(b,0,slash) && named(b,slash+1,b.len())
}

pub(crate) struct PullFields<'a> {
    pub source_ref:Option<&'a str>,
    pub target_ref:Option<&'a str>,
    pub repository:Option<&'a str>,
    pub target_repository:Option<&'a str>,
    pub run_repository:Option<&'a str>,
    pub head_repository:Option<&'a str>,
    pub head_branch:Option<&'a str>,
    pub head:Option<&'a str>,
    pub run_head:Option<&'a str>,
    pub opened:Option<&'a str>,
    pub observed:Option<&'a str>,
}

pub(crate) open spec fn matches_run(repo:&str, f:PullFields) -> bool {
    &&& repository_name(f.repository.unwrap().spec_bytes())
    &&& optional_text_is(f.target_repository,repo)
    &&& optional_text_is(f.run_repository,repo)
    &&& optional_text_is(f.head_repository,f.repository.unwrap())
    &&& optional_text_is(f.head_branch,f.source_ref.unwrap())
    &&& full_endpoint(f.head) && optional_text_is(f.run_head,f.head.unwrap())
}

pub(crate) fn publication_input<'a>(repo:&str, f:PullFields<'a>)
    -> (out:Result<(&'a str,&'a str,&'a str,&'a str),&'static str>)
    ensures if !(f.source_ref matches Some(s) && portable(s))
        || !(f.target_ref matches Some(t) && portable(t)) {
        out matches Err(e) && e@ == "missing published branch"@
    } else if f.repository is None {
        out matches Err(e) && e@ == "missing publication repository"@
    } else if !matches_run(repo,f) {
        out matches Err(e) && e@ == "published PR repository, branch or head differs from the native run"@
    } else if !valid_time(f.opened) {
        out matches Err(e) && e@ == "invalid PR creation time"@
    } else if !valid_time(f.observed) {
        out matches Err(e) && e@ == "invalid native observation time"@
    } else if after_time(f.opened.unwrap().spec_bytes(),f.observed.unwrap().spec_bytes()) {
        out matches Err(e) && e@ == "PR creation follows the native observation"@
    } else {
        out == Ok::<_,&str>((f.repository.unwrap(),f.source_ref.unwrap(),f.target_ref.unwrap(),f.opened.unwrap()))
    },
{
    let source = match f.source_ref {
        Some(s) if portable_text(s) => s,
        _ => return Err("missing published branch"),
    };
    let target = match f.target_ref {
        Some(s) if portable_text(s) => s,
        _ => return Err("missing published branch"),
    };
    let Some(name) = f.repository else { return Err("missing publication repository"); };
    if !published_repository(name) || !text_is(f.target_repository,repo)
        || !text_is(f.run_repository,repo) || !text_is(f.head_repository,name)
        || !text_is(f.head_branch,source)
        || !matches!(f.head,Some(h) if full_oid(h) && text_is(f.run_head,h)) {
        return Err("published PR repository, branch or head differs from the native run");
    }
    let opened = match f.opened {
        Some(t) if timestamp(t).is_some() => t,
        _ => return Err("invalid PR creation time"),
    };
    let observed = match f.observed {
        Some(t) if timestamp(t).is_some() => t,
        _ => return Err("invalid native observation time"),
    };
    if later(opened,observed) {
        return Err("PR creation follows the native observation");
    }
    Ok((name,source,target,opened))
}

pub(crate) fn one_creation<T>(rows:Option<&Vec<T>>) -> (out:Result<&T,&'static str>)
    ensures match rows {
        None => out matches Err(e) && e@ == "missing source branch activity"@,
        Some(v) => if v.len() != 1 {
            out matches Err(e) && e@ == "missing or ambiguous GitHub branch creation"@
        } else { out == Ok::<_,&str>(&v@[0]) },
    },
{
    let Some(rows) = rows else { return Err("missing source branch activity"); };
    if rows.len() != 1 { return Err("missing or ambiguous GitHub branch creation"); }
    Ok(&rows[0])
}

// A parentless template push is distinct from a PR branch publication.
// Missing destination identity is an error, unrelated events stay initial.
pub(crate) fn template_event<'a>(
    enabled:bool, id:Option<u64>, branch:Option<&'a str>, reference:Option<&str>,
    repository:&str, name:Option<&str>, created:Option<bool>, deleted:Option<bool>,
    before:&str, after:Option<&str>, candidate:&str,
) -> (out:Result<Option<(u64,&'a str)>,&'static str>)
    ensures if id is None || id.unwrap() == 0 {
        out matches Err(e) && e@ == "missing destination repository ID"@
    } else if branch is None {
        out matches Err(e) && e@ == "missing destination default branch"@
    } else if enabled && (reference matches Some(r) && r@ == "refs/heads/"@ + branch.unwrap()@)
        && optional_text_is(name,repository) && created == Some(true) && deleted == Some(false)
        && optional_text_is(after,candidate) && before@ == "0000000000000000000000000000000000000000"@
        && object_id(candidate.spec_bytes()) {
        out == Ok::<_,&str>(Some((id.unwrap(),branch.unwrap())))
    } else { out == Ok::<_,&str>(None) },
{
    let id = match id { Some(x) if x > 0 => x, _ => return Err("missing destination repository ID") };
    let Some(branch) = branch else { return Err("missing destination default branch"); };
    if !enabled { return Ok(None); }
    let mut expected = "refs/heads/".to_string();
    expected.push_str(branch);
    if text_is(reference,expected.as_str()) && text_is(name,repository)
        && created == Some(true) && deleted == Some(false)
        && text_is(after,candidate) && published_branch_ids(before,candidate) {
        Ok(Some((id,branch)))
    } else { Ok(None) }
}

pub(crate) fn template_repository<'a>(
    id:u64, repository:&str, branch:&str, observed_id:Option<u64>, name:Option<&str>,
    observed_branch:Option<&str>, absent:bool, generator:Option<u64>, source:Option<&'a str>,
    default_branch:Option<&'a str>, created:Option<&'a str>,
) -> (out:Result<Option<(u64,&'a str,&'a str,&'a str)>,&'static str>)
    ensures if observed_id != Some(id) || !optional_text_is(name,repository) ||
        !optional_text_is(observed_branch,branch) {
        out matches Err(e) && e@ == "destination repository differs from branch creation"@
    } else if absent { out == Ok::<_,&str>(None) }
    else if generator is None || generator.unwrap() == 0 || generator == Some(id) {
        out matches Err(e) && e@ == "invalid generating repository ID"@
    } else if source is None {
        out matches Err(e) && e@ == "missing generating repository name"@
    } else if !repository_name(source.unwrap().spec_bytes()) {
        out matches Err(e) && e@ == "invalid generating repository name"@
    } else if default_branch is None {
        out matches Err(e) && e@ == "missing template default branch"@
    } else if !valid_time(created) {
        out matches Err(e) && e@ == "invalid destination creation time"@
    } else {
        out == Ok::<_,&str>(Some((generator.unwrap(),source.unwrap(),default_branch.unwrap(),created.unwrap())))
    },
{
    if observed_id != Some(id) || !text_is(name,repository) || !text_is(observed_branch,branch) {
        return Err("destination repository differs from branch creation");
    }
    if absent { return Ok(None); }
    let generator = match generator {
        Some(n) if n > 0 && n != id => n,
        _ => return Err("invalid generating repository ID"),
    };
    let Some(source) = source else { return Err("missing generating repository name"); };
    if !published_repository(source) { return Err("invalid generating repository name"); }
    let Some(branch) = default_branch else { return Err("missing template default branch"); };
    let created = match created {
        Some(t) if timestamp(t).is_some() => t,
        _ => return Err("invalid destination creation time"),
    };
    Ok(Some((generator,source,branch,created)))
}

pub(crate) struct TemplateBirth<'a> {
    pub branch:Option<&'a str>, pub id:Option<u64>, pub time:Option<&'a str>,
    pub kind:Option<&'a str>, pub before:Option<&'a str>, pub after:Option<&'a str>,
}

pub(crate) open spec fn birth_result(row:TemplateBirth, branch:&str, before:&str,
    candidate:&str, created:&str, out:Result<Option<(u64,&str)>,&str>) -> bool {
    if !valid_activity(branch,row.branch,row.id) {
        out matches Err(e) && e@ == "GitHub branch activity identity mismatch"@
    } else if !valid_time(row.time) {
        out matches Err(e) && e@ == "invalid branch activity timestamp"@
    } else if optional_text_is(row.kind,"branch_creation") && optional_text_is(row.before,before)
        && optional_text_is(row.after,candidate)
        && !after_time(created.spec_bytes(),row.time.unwrap().spec_bytes()) {
        out == Ok::<_,&str>(Some((row.id.unwrap(),row.time.unwrap())))
    } else { out == Ok::<_,&str>(None) }
}

pub(crate) fn template_birth<'a,T,F:FnOnce(&'a T)->TemplateBirth<'a>>(
    rows:Option<&'a Vec<T>>, branch:&str, before:&str, candidate:&str, created:&str, read:F,
) -> (out:Result<Option<(u64,&'a str)>,&'static str>)
    requires rows is Some && rows.unwrap().len() == 1 ==> read.requires((&rows.unwrap()[0],)),
    ensures match rows {
        None => out matches Err(e) && e@ == "missing destination branch history"@,
        Some(v) => if v.len() != 1 { out == Ok::<_,&str>(None) } else {
            exists|b:TemplateBirth| #[trigger] read.ensures((&v[0],),b) &&
                birth_result(b,branch,before,candidate,created,out)
        },
    },
{
    let Some(rows) = rows else { return Err("missing destination branch history"); };
    let Ok(row) = one_creation(Some(rows)) else { return Ok(None); };
    let b = read(row);
    assert(read.ensures((&rows[0],),b));
    let time = checked_activity(branch,b.branch,b.id,b.time)?;
    if !text_is(b.kind,"branch_creation") || !text_is(b.before,before)
        || !text_is(b.after,candidate) || later(created,time) {
        return Ok(None);
    }
    Ok(Some((b.id.unwrap(),time)))
}

pub(crate) fn template_tip(after:Option<&str>) -> (out:Option<&str>)
    ensures out == if full_endpoint(after) { after } else { None },
{
    match after {
        Some(sha) if full_oid(sha) => Some(sha),
        _ => None,
    }
}

pub(crate) fn creation<'a>(branch:&str, opened:&str, name:Option<&str>, id:Option<u64>,
    time:Option<&'a str>, kind:Option<&str>, before:Option<&str>, after:Option<&'a str>)
    -> (out:Result<(u64,&'a str,&'a str),&'static str>)
    requires utc_bytes(opened.spec_bytes()),
    ensures if !valid_activity(branch,name,id) {
        out matches Err(e) && e@ == "GitHub branch activity identity mismatch"@
    } else if !valid_time(time) {
        out matches Err(e) && e@ == "invalid branch activity timestamp"@
    } else if !optional_text_is(kind,"branch_creation")
        || after_time(time.unwrap().spec_bytes(),opened.spec_bytes())
        || !optional_text_is(before,"0000000000000000000000000000000000000000")
        || !full_endpoint(after) {
        out matches Err(e) && e@ == "invalid GitHub branch creation or publication after PR creation"@
    } else { out == Ok::<_,&str>((id.unwrap(),time.unwrap(),after.unwrap())) },
{
    let published = checked_activity(branch,name,id,time)?;
    let invalid = "invalid GitHub branch creation or publication after PR creation";
    if !text_is(kind,"branch_creation") || later(published,opened) { return Err(invalid); }
    match (before,after) {
        (Some(old),Some(first)) if published_branch_ids(old,first) => Ok((id.unwrap(),published,first)),
        _ => Err(invalid),
    }
}

pub(crate) fn publication_target<T>(prior:Option<(T,Option<&str>)>)
    -> (out:Result<(T,&str),&'static str>)
    ensures match prior {
        None => out matches Err(e) && e@ == "no target branch update before publication"@,
        Some((row,oid)) => if full_endpoint(oid) { out == Ok::<_,&str>((row,oid.unwrap())) }
            else { out matches Err(e) && e@ == "target branch was absent or invalid at publication"@ },
    },
{
    match prior {
        None => Err("no target branch update before publication"),
        Some((row,Some(s))) if full_oid(s) => Ok((row,s)),
        _ => Err("target branch was absent or invalid at publication"),
    }
}

// The same comparison is used for PR origins, protected baselines and promotions.
pub(crate) open spec fn comparison_result(ancestor:&str, base:Option<&str>, fork:Option<&str>,
    status:Option<&str>, out:Result<bool,String>) -> bool {
    if optional_text_is(base,ancestor) && optional_text_is(fork,ancestor)
        && (optional_text_is(status,"ahead") || optional_text_is(status,"identical")) {
        out == Ok::<_,String>(true)
    } else if optional_text_is(base,ancestor) && full_endpoint(fork) && !optional_text_is(fork,ancestor)
        && (optional_text_is(status,"behind") || optional_text_is(status,"diverged")) {
        out == Ok::<_,String>(false)
    } else { out matches Err(e) && e@ == "invalid native Git history comparison"@ }
}

pub(crate) fn ancestry_result(ancestor:&str, base:Option<&str>, fork:Option<&str>, status:Option<&str>)
    -> (out:Result<bool,String>)
    ensures comparison_result(ancestor,base,fork,status,out),
{
    if worktree_ancestor(ancestor,base,fork,status) { return Ok(true); }
    if text_is(base,ancestor) && matches!(fork,Some(oid) if full_oid(oid) && oid != ancestor)
        && (text_is(status,"behind") || text_is(status,"diverged")) {
        return Ok(false);
    }
    Err("invalid native Git history comparison".to_string())
}

pub(crate) open spec fn comparison_query(args:Seq<String>, repo:&str, ancestor:&str, head:&str) -> bool {
    &&& args.len() == 4 && args[0]@ == "api"@ && args[2]@ == "--jq"@
    &&& args[1]@ == "repos/"@ + repo@ + "/compare/"@ + ancestor@ + "..."@ + head@ + "?per_page=1"@
    &&& args[3]@ == "{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}"@
}

#[verifier::prophetic]
pub(crate) open spec fn comparison_exchange<T,Q:FnOnce(&[String])->Result<Vec<u8>,String>,
    D:FnOnce(&[u8])->Result<T,String>,R:FnOnce(&T)->(Option<&str>,Option<&str>,Option<&str>)>(
    repo:&str, ancestor:&str, head:&str, request:Q, decode:D, read:R, out:Result<bool,String>,
) -> bool {
    if ancestor@ == head@ { out == Ok::<_,String>(true) } else {
        exists|args:&[String],reply:Result<Vec<u8>,String>| comparison_query(args@,repo,ancestor,head)
            && #[trigger] request.ensures((args,),reply) && match reply {
                Err(e) => out == Err::<bool,_>(e),
                Ok(bytes) => exists|data:&[u8],parsed:Result<T,String>| data@ == bytes@
                    && #[trigger] decode.ensures((data,),parsed) && match parsed {
                        Err(e) => out == Err::<bool,_>(e),
                        Ok(row) => exists|f:(Option<&str>,Option<&str>,Option<&str>)|
                            #[trigger] read.ensures((&row,),f) && comparison_result(ancestor,f.0,f.1,f.2,out),
                    },
            }
    }
}

pub(crate) fn compare_history<T,Q:FnOnce(&[String])->Result<Vec<u8>,String>,
    D:FnOnce(&[u8])->Result<T,String>,R:FnOnce(&T)->(Option<&str>,Option<&str>,Option<&str>)>(
    repo:&str, ancestor:&str, head:&str, request:Q, decode:D, read:R,
) -> (out:Result<bool,String>)
    requires forall|args:&[String]| ancestor@ != head@ && comparison_query(args@,repo,ancestor,head)
            ==> #[trigger] request.requires((args,)),
        forall|data:&[u8]| decode.requires((data,)), forall|row:&T| read.requires((row,)),
    ensures comparison_exchange(repo,ancestor,head,request,decode,read,out),
{
    if ancestor == head { return Ok(true); }
    let mut endpoint = "repos/".to_string();
    endpoint.push_str(repo);
    endpoint.push_str("/compare/");
    endpoint.push_str(ancestor);
    endpoint.push_str("...");
    endpoint.push_str(head);
    endpoint.push_str("?per_page=1");
    let mut args = Vec::new();
    args.push("api".to_string());
    args.push(endpoint);
    args.push("--jq".to_string());
    args.push("{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}".to_string());
    let query = args.as_slice();
    assert(comparison_query(query@,repo,ancestor,head));
    let reply = request(query);
    assert(request.ensures((query,),reply));
    let bytes = reply?;
    let data = bytes.as_slice();
    let parsed = decode(data);
    assert(decode.ensures((data,),parsed));
    let row = parsed?;
    let f = read(&row);
    assert(read.ensures((&row,),f));
    ancestry_result(ancestor,f.0,f.1,f.2)
}

pub(crate) open spec fn history_failure(reply:Result<bool,String>, error:String) -> bool {
    reply == Err::<bool,_>(error) ||
        (reply == Ok::<_,String>(false) && error@ == "worktree origin is outside the native Git history"@)
}

pub(crate) fn shared_history(reply:Result<bool,String>) -> (out:Result<(),String>)
    ensures match out {
        Ok(()) => reply == Ok::<_,String>(true),
        Err(e) => history_failure(reply,e),
    },
{
    if !reply? { return Err("worktree origin is outside the native Git history".to_string()); }
    Ok(())
}


// The first comparison selects the history mode. A negative result is allowed
// only there. Each remaining edge must hold before the publication is used.
#[verifier::prophetic]
pub(crate) open spec fn required_edge<S,C:Fn(S,&str,&str,&str)->(S,Result<bool,String>)>(
    cmp:C, s:S, repo:&str, fork:&str, tip:&str, out:Result<S,String>,
) -> bool {
    exists|next:S,r:Result<bool,String>| #[trigger] cmp.ensures((s,repo,fork,tip),(next,r)) &&
        match out {
            Ok(t) => r == Ok::<_,String>(true) && next == t,
            Err(e) => history_failure(r,e),
        }
}

fn require_edge<S,C:Fn(S,&str,&str,&str)->(S,Result<bool,String>)>(
    cmp:&C, s:S, repo:&str, fork:&str, tip:&str,
) -> (out:Result<S,String>)
    requires (*cmp).requires((s,repo,fork,tip)),
    ensures required_edge(*cmp,s,repo,fork,tip,out),
{
    let (next,r) = cmp(s,repo,fork,tip);
    assert((*cmp).ensures((s,repo,fork,tip),(next,r)));
    shared_history(r)?;
    Ok(next)
}

#[verifier::prophetic]
pub(crate) open spec fn confirmed_fork<S,C:Fn(S,&str,&str,&str)->(S,Result<bool,String>)>(
    cmp:C, s:S, repo:&str, fork:&str, first:&str, base:&str, out:Result<S,String>,
) -> bool {
    (out is Err && required_edge(cmp,s,repo,fork,first,out)) ||
    exists|t:S| #[trigger] required_edge(cmp,s,repo,fork,first,Ok(t)) && required_edge(cmp,t,repo,fork,base,out)
}

#[verifier::prophetic]
pub(crate) open spec fn pull_edges<S,C:Fn(S,&str,&str,&str)->(S,Result<bool,String>)>(
    cmp:C, s:S, repo:&str, fork:&str, first:&str, base:&str, head:&str, out:Result<(S,bool),String>,
) -> bool {
    exists|next:S,r:Result<bool,String>| #[trigger] cmp.ensures((s,repo,first,head),(next,r)) && match r {
        Err(e) => out == Err::<_,String>(e),
        Ok(descendant) =>
            (!descendant && (out matches Err(e) && required_edge(cmp,next,repo,fork,head,Err(e)))) ||
            exists|t:S,last:Result<S,String>|
                (if descendant { t == next } else { required_edge(cmp,next,repo,fork,head,Ok(t)) }) &&
                #[trigger] confirmed_fork(cmp,t,repo,fork,first,base,last) &&
                out == match last { Err(e) => Err(e), Ok(end) => Ok((end,descendant)) },
    }
}

pub(crate) fn pull_history<S,C:Fn(S,&str,&str,&str)->(S,Result<bool,String>)>(
    cmp:C, s:S, repo:&str, fork:&str, first:&str, base:&str, head:&str,
) -> (out:Result<(S,bool),String>)
    requires cmp.requires((s,repo,first,head)),
        forall|state:S,tip:&str| (tip == head || tip == first || tip == base) ==>
            #[trigger] cmp.requires((state,repo,fork,tip)),
    ensures pull_edges(cmp,s,repo,fork,first,base,head,out),
{
    let (next,r) = cmp(s,repo,first,head);
    assert(cmp.ensures((s,repo,first,head),(next,r)));
    let descendant = r?;
    let t = if descendant { next } else { require_edge(&cmp,next,repo,fork,head)? };
    let step = require_edge(&cmp,t,repo,fork,first);
    let next = match step {
        Err(e) => {
            assert(confirmed_fork(cmp,t,repo,fork,first,base,Err(e)));
            return Err(e);
        },
        Ok(next) => next,
    };
    let last = require_edge(&cmp,next,repo,fork,base);
    assert(confirmed_fork(cmp,t,repo,fork,first,base,last));
    Ok((last?,descendant))
}


// The parent and publication readers keep their original errors. Both use the
// same attempt response, including the clock supplied to source history.
#[verifier::prophetic]
pub(crate) open spec fn bound_pull<S,C:Fn(S,&str,&str,&str)->(S,Result<bool,String>),
    B:FnOnce(S,OriginObservation,&str,&str,bool)->Result<OriginObservation,String>>(
    state:S, repo:&str, base:&str, head:&str, reported:Option<&str>, number:Option<u64>,
    origin:WorktreeOrigin, stamp:&str, cmp:C, bind:B, out:Result<OriginObservation,String>,
) -> bool {
    if !optional_text_is(reported,head) || number is None || number.unwrap() == 0 {
        out matches Err(e) && e@ == "published source disagrees with the native pull request"@
    } else {
        exists|fork:&str,first:&str,edges:Result<(S,bool),String>|
            fork@ == origin.fork_point@ && first@ == origin.source_head@ &&
            #[trigger] pull_edges(cmp,state,repo,fork,first,base,head,edges) &&
            match edges {
                Err(e) => out == Err::<_,String>(e),
                Ok((end,descendant)) => exists|obs:OriginObservation| obs.origin == origin
                    && obs.observed_at@ == stamp@ && #[trigger] bind.ensures((end,obs,base,head,descendant),out),
            }
    }
}

#[verifier::prophetic]
pub(crate) open spec fn observed_pull<S,T,M:FnOnce(S,&str,u64,u64)->Result<(S,T),String>,
    R:FnOnce(&T)->Option<&str>,P:FnOnce(S,&str,&T)->Result<(S,WorktreeOrigin),String>,
    C:Fn(S,&str,&str,&str)->(S,Result<bool,String>),
    B:FnOnce(S,OriginObservation,&str,&str,bool)->Result<OriginObservation,String>>(
    state:S, repo:&str, run:u64, attempt:u64, base:Option<&str>, head:&str, reported:Option<&str>,
    number:Option<u64>, metadata:M, time:R, publish:P, cmp:C, bind:B, out:Result<OriginObservation,String>,
) -> bool {
    match base {
        None => out matches Err(e) && e@ == "initial inventory cannot supply a branch origin"@,
        Some(base) => exists|reply:Result<(S,T),String>| #[trigger] metadata.ensures((state,repo,run,attempt),reply)
            && match reply {
                Err(e) => out == Err::<_,String>(e),
                Ok((s,data)) => exists|stamp:Option<&str>| #[trigger] time.ensures((&data,),stamp) &&
                    if stamp is None || stamp.unwrap()@.len() == 0 {
                        out matches Err(e) && e@ == "native attempt start time missing"@
                    } else {
                        exists|result:Result<(S,WorktreeOrigin),String>| #[trigger] publish.ensures((s,repo,&data),result)
                            && match result {
                                Err(e) => out == Err::<_,String>(e),
                                Ok((t,origin)) => bound_pull(t,repo,base,head,reported,number,origin,stamp.unwrap(),cmp,bind,out),
                            }
                    },
            },
    }
}

pub(crate) fn observe_pull<S,T,M:FnOnce(S,&str,u64,u64)->Result<(S,T),String>,
    R:FnOnce(&T)->Option<&str>,P:FnOnce(S,&str,&T)->Result<(S,WorktreeOrigin),String>,
    C:Fn(S,&str,&str,&str)->(S,Result<bool,String>),
    B:FnOnce(S,OriginObservation,&str,&str,bool)->Result<OriginObservation,String>>(
    state:S, repo:&str, run:u64, attempt:u64, base:Option<&str>, head:&str, reported:Option<&str>,
    number:Option<u64>, metadata:M, time:R, publish:P, cmp:C, bind:B,
) -> (out:Result<OriginObservation,String>)
    requires base is Some ==> metadata.requires((state,repo,run,attempt)),
        forall|data:&T| time.requires((data,)),
        forall|s:S,data:&T| publish.requires((s,repo,data)),
        forall|s:S,from:&str,to:&str| cmp.requires((s,repo,from,to)),
        forall|s:S,o:OriginObservation,d:bool| base is Some ==> #[trigger] bind.requires((s,o,base.unwrap(),head,d)),
    ensures observed_pull(state,repo,run,attempt,base,head,reported,number,metadata,time,publish,cmp,bind,out),
{
    let Some(base) = base else { return Err("initial inventory cannot supply a branch origin".to_string()); };
    let reply = metadata(state,repo,run,attempt);
    assert(metadata.ensures((state,repo,run,attempt),reply));
    let (s,data) = reply?;
    let stamp = time(&data);
    assert(time.ensures((&data,),stamp));
    let at = match stamp {
        Some(t) if !t.is_empty() => t,
        _ => return Err("native attempt start time missing".to_string()),
    };
    let result = publish(s,repo,&data);
    assert(publish.ensures((s,repo,&data),result));
    let (t,origin) = result?;
    if !text_is(reported,head) || !matches!(number,Some(n) if n > 0) {
        return Err("published source disagrees with the native pull request".to_string());
    }
    let fork = origin.fork_point.as_str();
    let first = origin.source_head.as_str();
    let edges = pull_history(cmp,t,repo,fork,first,base,head);
    assert(pull_edges(cmp,t,repo,fork,first,base,head,edges));
    let (end,descendant) = edges?;
    let obs = OriginObservation { origin, observed_at:at.to_string() };
    let out = bind(end,obs,base,head,descendant);
    assert(bind.ensures((end,obs,base,head,descendant),out));
    out
}

pub(crate) fn publication_fork<'a>(target:&str, base:Option<&str>, fork:Option<&'a str>)
    -> (out:Result<&'a str,&'static str>)
    ensures if !optional_text_is(base,target) {
        out matches Err(e) && e@ == "publication comparison base mismatch"@
    } else if !full_endpoint(fork) {
        out matches Err(e) && e@ == "missing common ancestor at branch publication"@
    } else { out == Ok::<_,&str>(fork.unwrap()) },
{
    if !text_is(base,target) { return Err("publication comparison base mismatch"); }
    match fork {
        Some(s) if full_oid(s) => Ok(s),
        _ => Err("missing common ancestor at branch publication"),
    }
}

pub(crate) fn publication_origin<F:FnOnce(&GithubBranchPublication)->Result<String,String>>(
    publication:GithubBranchPublication, fork:&str, hash:F,
) -> (out:Result<WorktreeOrigin,String>)
    requires hash.requires((&publication,)),
    ensures match out {
        Err(e) => hash.ensures((&publication,),Err(e)),
        Ok(o) => {
            &&& o.publication == Some(publication)
            &&& o.source_head@ == publication.first_remote_commit@
            &&& o.branch_ref@ == publication.source_ref@
            &&& o.branch_started_at@ == publication.published_at@
            &&& o.fork_point@ == fork@
            &&& o.run_kind@ == "integration"@
            &&& hash.ensures((&publication,),Ok(o.source_context_sha256))
        },
    },
{
    let digest = hash(&publication)?;
    assert(hash.ensures((&publication,),Ok(digest)));
    Ok(WorktreeOrigin {
        source_context_sha256: digest,
        branch_ref: publication.source_ref.clone(),
        branch_started_at: publication.published_at.clone(),
        source_head: publication.first_remote_commit.clone(),
        fork_point: fork.to_owned(),
        run_kind: "integration".to_string(),
        publication: Some(publication),
    })
}

pub open spec fn calendar_date(year:int,month:int,day:int) -> bool {
    1 <= month <= 12 && 1 <= day && day <= if month == 2 {
        if year % 400 == 0 || year % 4 == 0 && year % 100 != 0 { 29int } else { 28int }
    } else if month == 4 || month == 6 || month == 9 || month == 11 { 30int } else { 31int }
}

pub fn date_valid(year:u16,month:u8,day:u8,clock:bool) -> (valid:bool)
    ensures valid == (clock && calendar_date(year as int,month as int,day as int)),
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

// Each projection borrows the original row. A duplicate is diagnosed only
// after validating its identity, even when the first match was on another page.
pub(crate) struct PullQuery<'a> {
    pub repo:&'a str, pub target:&'a str, pub after:&'a str, pub head:Option<&'a str>,
}
pub(crate) struct LandedFields<'a> {
    pub repo:Option<&'a str>, pub target:Option<&'a str>, pub commit:Option<&'a str>,
    pub merged:bool, pub head:Option<&'a str>, pub number:Option<u64>,
}

pub(crate) open spec fn pull_choice<T>(q:PullQuery, row:LandedFields, raw:&T, prev:Option<&T>,
    out:Result<Option<&T>,&str>) -> bool {
    let matches = optional_text_is(row.repo,q.repo) && optional_text_is(row.target,q.target)
        && optional_text_is(row.commit,q.after) && row.merged
        && (q.head is Some ==> optional_text_is(row.head,q.head.unwrap()));
    if !matches { out == Ok::<_,&str>(prev) }
    else if !full_endpoint(row.head) || row.number is None || row.number.unwrap() == 0 {
        out matches Err(e) && e@ == "invalid landed pull request identity"@
    } else if prev is Some {
        out matches Err(e) && e@ == "delivery merge needs one matching merged pull request"@
    } else { out == Ok::<_,&str>(Some(raw)) }
}

pub(crate) fn choose_pull<'a,T>(q:&PullQuery, row:LandedFields, raw:&'a T, prev:Option<&'a T>)
    -> (out:Result<Option<&'a T>,&'static str>)
    ensures pull_choice(*q,row,raw,prev,out),
{
    let same = match q.head { None => true, Some(head) => text_is(row.head,head) };
    let valid = match row.head { None => false, Some(s) => full_oid(s) };
    if merged_pull(text_is(row.commit,q.after),text_is(row.repo,q.repo),text_is(row.target,q.target),
        row.merged,same,valid,row.number,prev.is_some())? {
        Ok(Some(raw))
    } else { Ok(prev) }
}

#[verifier::prophetic]
spec fn pull_step<'a,T,R:Fn(&'a T)->LandedFields<'a>>(q:PullQuery, raw:&'a T, read:R,
    prev:Option<&T>, out:Result<Option<&T>,&str>) -> bool {
    exists|fields:LandedFields| #[trigger] read.ensures((raw,),fields) && pull_choice(q,fields,raw,prev,out)
}

#[verifier::prophetic]
spec fn pull_rows<'a,T,R:Fn(&'a T)->LandedFields<'a>>(q:PullQuery, rows:&'a Vec<T>, read:R,
    start:Option<&T>, out:Result<Option<&T>,&str>) -> bool {
    exists|path:Seq<Option<&T>>| 1 <= #[trigger] path.len() <= rows.len()+1 && path[0] == start
        && (forall|j:int| 0 <= j < path.len()-1 ==>
            #[trigger] pull_step(q,&rows[j],read,path[j],Ok(path[j+1])))
        && if path.len() == rows.len()+1 { out == Ok::<_,&str>(path.last()) }
           else { out is Err && pull_step(q,&rows[path.len()-1],read,path.last(),out) }
}

fn pull_list<'a,T,R:Fn(&'a T)->LandedFields<'a>+Copy>(q:&PullQuery, rows:&'a Vec<T>, read:&R, start:Option<&'a T>)
    -> (out:Result<Option<&'a T>,&'static str>)
    requires forall|r:&'a T| (*read).requires((r,)),
    ensures pull_rows(*q,rows,*read,start,out),
{
    let step = |prev:Option<&'a T>,i:usize| -> (out:Result<Option<&'a T>,&'static str>)
        requires i < rows.len(),
        ensures pull_step(*q,&rows[i as int],*read,prev,out),
    {
        let fields = read(&rows[i]);
        assert((*read).ensures((&rows[i as int],),fields));
        choose_pull(q,fields,&rows[i],prev)
    };
    let result = visit(start,rows.len(),step);
    proof {
        let path = choose|p:Seq<Option<&T>>| #[trigger] visited(step,start,p) && match result {
            Ok(last) => p.len() == rows.len()+1 && last == p.last(),
            Err(e) => p.len() <= rows.len() && step.ensures((p.last(),(p.len()-1) as usize),Err(e)),
        };
        assert forall|j:int| 0 <= j < path.len()-1 implies
            #[trigger] pull_step(*q,&rows[j],*read,path[j],Ok(path[j+1])) by {
            assert(step.ensures((path[j],j as usize),Ok(path[j+1])));
        }
        assert(pull_rows(*q,rows,*read,start,result));
    }
    result
}

#[verifier::prophetic]
spec fn pull_page<'a,T,P:Fn(&'a T)->Option<&'a Vec<T>>,R:Fn(&'a T)->LandedFields<'a>>(
    q:PullQuery, page:&'a T, project:P, read:R, prev:Option<&T>, out:Result<Option<&T>,&str>,
) -> bool {
    exists|rows:Option<&Vec<T>>| #[trigger] project.ensures((page,),rows) && match rows {
        None => out matches Err(e) && e@ == "invalid delivery pull request page"@,
        Some(list) => pull_rows(q,list,read,prev,out),
    }
}

#[verifier::prophetic]
spec fn pull_inventory<'a,T,P:Fn(&'a T)->Option<&'a Vec<T>>,R:Fn(&'a T)->LandedFields<'a>>(
    q:PullQuery, pages:Option<&'a Vec<T>>, project:P, read:R, out:Result<&T,&str>,
) -> bool {
    match pages {
        None => out matches Err(e) && e@ == "delivery pull request inventory missing"@,
        Some(ps) => exists|path:Seq<Option<&T>>| 1 <= #[trigger] path.len() <= ps.len()+1 && path[0] is None
            && (forall|j:int| 0 <= j < path.len()-1 ==>
                #[trigger] pull_page(q,&ps[j],project,read,path[j],Ok(path[j+1])))
            && if path.len() == ps.len()+1 {
                match path.last() {
                    Some(raw) => out == Ok::<_,&str>(raw),
                    None => out matches Err(e) && e@ == "delivery merge needs one matching merged pull request"@,
                }
            } else {
                out matches Err(e) && pull_page(q,&ps[path.len()-1],project,read,path.last(),Err(e))
            },
    }
}

fn unique_pull<'a,T,P:Fn(&'a T)->Option<&'a Vec<T>>+Copy,R:Fn(&'a T)->LandedFields<'a>+Copy>(
    q:&PullQuery, pages:Option<&'a Vec<T>>, project:P, read:R,
) -> (out:Result<&'a T,&'static str>)
    requires forall|p:&'a T| project.requires((p,)), forall|r:&'a T| read.requires((r,)),
    ensures pull_inventory(*q,pages,project,read,out),
{
    let Some(ps) = pages else { return Err("delivery pull request inventory missing"); };
    let step = |prev:Option<&'a T>,i:usize| -> (out:Result<Option<&'a T>,&'static str>)
        requires i < ps.len(),
        ensures pull_page(*q,&ps[i as int],project,read,prev,out),
    {
        let rows = project(&ps[i]);
        assert(project.ensures((&ps[i as int],),rows));
        match rows {
            None => Err("invalid delivery pull request page"),
            Some(list) => pull_list(q,list,&read,prev),
        }
    };
    let result = visit(None,ps.len(),step);
    proof {
        let path = choose|p:Seq<Option<&T>>| #[trigger] visited(step,None,p) && match result {
            Ok(last) => p.len() == ps.len()+1 && last == p.last(),
            Err(e) => p.len() <= ps.len() && step.ensures((p.last(),(p.len()-1) as usize),Err(e)),
        };
        assert forall|j:int| 0 <= j < path.len()-1 implies
            #[trigger] pull_page(*q,&ps[j],project,read,path[j],Ok(path[j+1])) by {
            assert(step.ensures((path[j],j as usize),Ok(path[j+1])));
        }
    }
    match result? {
        None => Err("delivery merge needs one matching merged pull request"),
        Some(raw) => Ok(raw),
    }
}

// A transport is threaded through the lookups. Only an absent successful
// development run permits the merge fallback; an API error is terminal.
pub(crate) struct Delivery {
    pub same_repo:bool, pub development:bool, pub number:Option<u64>,
}

pub(crate) struct Promotion<T> {
    pub kind:&'static str, pub pull:Option<u64>, pub run:T,
}

pub(crate) open spec fn promoted<T>(kind:&str, pull:Option<u64>, run:T,
    out:Result<Option<Promotion<T>>,String>) -> bool {
    out matches Ok(Some(p)) && p.kind@ == kind@ && p.pull == pull && p.run == run
}

#[verifier::prophetic]
pub(crate) open spec fn required_check<S,T,F:Fn(S,&str)->Result<(S,Option<T>),String>>(
    state:S, source:&str, number:u64, pr:bool, check:F, out:Result<Option<Promotion<T>>,String>,
) -> bool {
    (out matches Err(e) && check.ensures((state,source),Err(e))) ||
    exists|next:S, run:Option<T>| #[trigger] check.ensures((state,source),Ok((next,run))) &&
        match run {
            None => out matches Err(e) && e@ == if pr {
                "promotion PR source has no successful development check"@
            } else { "delivery merge source has no successful development check"@ },
            Some(r) => promoted(if pr { "pull_request" } else { "delivery_merge" },Some(number),r,out),
        }
}

fn require_development<S,T,F:Fn(S,&str)->Result<(S,Option<T>),String>>(
    state:S, source:&str, number:u64, pr:bool, check:&F,
) -> (out:Result<Option<Promotion<T>>,String>)
    requires (*check).requires((state,source)),
    ensures required_check(state,source,number,pr,*check,out),
{
    let result = check(state,source);
    assert((*check).ensures((state,source),result));
    let (_,run) = result?;
    match run {
        None => Err(if pr { "promotion PR source has no successful development check" }
                    else { "delivery merge source has no successful development check" }.to_string()),
        Some(run) => Ok(Some(Promotion {kind:if pr {"pull_request"} else {"delivery_merge"},
            pull:Some(number),run})),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn delivery_choice<S,T,F:Fn(S,&str)->Result<(S,Option<T>),String>,
    L:FnOnce(S,&str,&str)->Result<(S,Delivery),String>>(
    state:S, before:&str, after:&str, parents:Seq<String>, check:F, lookup:L,
    out:Result<Option<Promotion<T>>,String>,
) -> bool {
    if parents.len() != 2 {
        out matches Err(e) && e@ == "promotion has no verified development source or delivery merge"@
    } else if parents[0]@ != before@ {
        out matches Err(e) && e@ == "promotion range has no verified development source"@
    } else {
        exists|source:&str| #[trigger] source@ == parents[1]@ && (
            (out matches Err(e) && lookup.ensures((state,after,source),Err(e))) ||
            exists|next:S, pr:Delivery| #[trigger] lookup.ensures((state,after,source),Ok((next,pr))) &&
                if !pr.same_repo || !pr.development { out == Ok::<_,String>(None) }
                else if pr.number is None || pr.number.unwrap() == 0 {
                    out matches Err(e) && e@ == "delivery PR number missing"@
                } else { required_check(next,source,pr.number.unwrap(),false,check,out) })
    }
}

fn delivery_source<S,T,F:Fn(S,&str)->Result<(S,Option<T>),String>,
    L:FnOnce(S,&str,&str)->Result<(S,Delivery),String>>(
    state:S, before:&str, after:&str, parents:&[String], check:&F, lookup:L,
) -> (out:Result<Option<Promotion<T>>,String>)
    requires forall|s:S,h:&str| (*check).requires((s,h)),
        forall|h:&str| lookup.requires((state,after,h)),
    ensures delivery_choice(state,before,after,parents@,*check,lookup,out),
{
    if parents.len() != 2 {
        return Err("promotion has no verified development source or delivery merge".to_string());
    }
    if parents[0].as_str() != before {
        return Err("promotion range has no verified development source".to_string());
    }
    let source = parents[1].as_str();
    let result = lookup(state,after,source);
    assert(lookup.ensures((state,after,source),result));
    let (next,pr) = result?;
    if !pr.same_repo || !pr.development { return Ok(None); }
    let number = match pr.number {
        Some(n) if n > 0 => n,
        _ => return Err("delivery PR number missing".to_string()),
    };
    require_development(next,source,number,false,check)
}

#[verifier::prophetic]
pub(crate) open spec fn promotion_result<S,T,F:Fn(S,&str)->Result<(S,Option<T>),String>,
    L:FnOnce(S,&str,&str)->Result<(S,Delivery),String>>(
    state:S, event:&str, before:&str, after:&str, parents:Seq<String>, head:Option<&str>, number:Option<u64>,
    check:F, lookup:L, out:Result<Option<Promotion<T>>,String>,
) -> bool {
    if event@ == "pull_request"@ {
        if head is None { out matches Err(e) && e@ == "promotion PR head missing"@ }
        else if number is None || number.unwrap() == 0 { out matches Err(e) && e@ == "promotion PR number missing"@ }
        else if parents.len() != 2 || parents[0]@ != before@ || parents[1]@ != head.unwrap()@
            || !object_id(vstd::utf8::encode_utf8(parents[0]@)) || !full_endpoint(head) {
            out matches Err(e) && e@ == "promotion PR parents differ from the fixed range"@
        } else { required_check(state,head.unwrap(),number.unwrap(),true,check,out) }
    } else {
        (out matches Err(e) && check.ensures((state,after),Err(e))) ||
        exists|next:S, run:Option<T>| #[trigger] check.ensures((state,after),Ok((next,run))) &&
            match run {
                Some(r) => promoted("fast_forward",None,r,out),
                None => delivery_choice(next,before,after,parents,check,lookup,out),
            }
    }
}

pub(crate) fn promotion_route<S,T,F:Fn(S,&str)->Result<(S,Option<T>),String>,
    L:FnOnce(S,&str,&str)->Result<(S,Delivery),String>>(
    state:S, event:&str, before:&str, after:&str, parents:&[String], head:Option<&str>,
    number:Option<u64>, check:F, lookup:L,
) -> (out:Result<Option<Promotion<T>>,String>)
    requires forall|s:S,h:&str| check.requires((s,h)),
        forall|s:S,h:&str| lookup.requires((s,after,h)),
    ensures promotion_result(state,event,before,after,parents@,head,number,check,lookup,out),
{
    if event == "pull_request" {
        let Some(source) = head else { return Err("promotion PR head missing".to_string()); };
        let n = match number {
            Some(n) if n > 0 => n,
            _ => return Err("promotion PR number missing".to_string()),
        };
        if !text_is(pull_request_base(parents,source),before) {
            return Err("promotion PR parents differ from the fixed range".to_string());
        }
        return require_development(state,source,n,true,&check);
    }
    let result = check(state,after);
    assert(check.ensures((state,after),result));
    let (next,run) = result?;
    match run {
        Some(run) => Ok(Some(Promotion {kind:"fast_forward",pull:None,run})),
        None => delivery_source(next,before,after,parents,&check,lookup),
    }
}

pub fn policy_path(host:bool,root:bool,state:bool,overlap:bool) -> (valid:bool)
    ensures valid == (host && !root && !state && !overlap),
{
    host && !(root || state || overlap)
}

pub(crate) fn check_scope_manifest<F: FnOnce(&String) -> Result<(),String>>(
    scope: &Option<Scope>, check: F,
) -> (out: Result<(),String>)
    requires scope matches Some(Scope::Collect{manifest}) ==> check.requires((manifest,)),
    ensures match scope {
        Some(Scope::Collect{manifest}) => check.ensures((manifest,),out),
        _ => out == Ok::<(),String>(()),
    },
{
    match scope {
        Some(Scope::Collect{manifest}) => check(manifest),
        _ => Ok(()),
    }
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
