//! GitHub transports fixed unit artifacts. The scoped judge decides their acceptance.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Debug, PartialEq, Eq)]
pub enum LatestAttempt {
    Missing,
    Ambiguous,
    Selected(usize),
}

/// GitHub job pages may contain earlier executions and carry successful jobs forward.
pub fn latest_attempt(attempts: &[Option<u64>]) -> (result: LatestAttempt)
    ensures
        match result {
            LatestAttempt::Missing =>
                forall|i: int| 0 <= i < attempts.len() ==> attempts@[i] is None,
            LatestAttempt::Ambiguous =>
                exists|i: int, j: int| 0 <= i < attempts.len() && 0 <= j < attempts.len()
                    && i != j && attempts@[i] is Some && attempts@[j] == attempts@[i]
                    && forall|k: int| 0 <= k < attempts.len() && attempts@[k] is Some
                        ==> attempts@[k].unwrap() <= attempts@[i].unwrap(),
            LatestAttempt::Selected(i) =>
                i < attempts.len() && attempts@[i as int] is Some
                    && forall|j: int| 0 <= j < attempts.len() && j != i && attempts@[j] is Some
                        ==> attempts@[j].unwrap() < attempts@[i as int].unwrap(),
        },
{
    let mut latest: Option<(usize, u64)> = None;
    let mut tied = false;
    let mut i = 0;
    while i < attempts.len()
        invariant
            i <= attempts.len(),
            match latest {
                None => forall|j: int| 0 <= j < i ==> attempts@[j] is None,
                Some((index, value)) =>
                    index < i && attempts@[index as int] == Some(value)
                    && (forall|j: int| 0 <= j < i && attempts@[j] is Some
                        ==> attempts@[j].unwrap() <= value)
                    && (tied <==> exists|j: int| 0 <= j < i && j != index
                        && attempts@[j] == Some(value)),
            },
        decreases attempts.len() - i,
    {
        if let Some(attempt) = attempts[i] {
            match latest {
                Some((_, value)) if attempt <= value => {
                    tied = tied || attempt == value;
                }
                _ => {
                    latest = Some((i, attempt));
                    tied = false;
                }
            }
        }
        i += 1;
    }
    match latest {
        None => LatestAttempt::Missing,
        Some((index, value)) => {
            if tied {
                assert(exists|j: int| 0 <= j < attempts.len() && j != index
                    && attempts@[j] == Some(value));
                LatestAttempt::Ambiguous
            } else {
                LatestAttempt::Selected(index)
            }
        }
    }
}

pub fn execution_identity(
    observed_run: Option<u64>, run: u64, observed_head: Option<&str>, head: &str,
    id: Option<u64>, attempt: Option<u64>, earliest: u64, parent: u64,
) -> (valid: bool)
    ensures valid == (observed_run == Some(run) && observed_head is Some
        && observed_head.unwrap()@ == head@ && id is Some && id.unwrap() > 0
        && attempt is Some && earliest <= attempt.unwrap() <= parent),
{
    if let (Some(r), Some(h), Some(id), Some(attempt)) = (observed_run, observed_head, id, attempt) {
        r == run && str::eq(h, head) && id > 0 && earliest <= attempt && attempt <= parent
    } else {
        false
    }
}

/// The producer may be older than the listed job, within the selected detector's history.
pub fn original_attempt(detector: u64, producer: u64, execution: u64) -> (valid: bool)
    ensures valid == (detector <= producer <= execution),
{
    detector <= producer && producer <= execution
}

pub fn run_attempt_matches(observed_run: Option<u64>, observed_attempt: Option<u64>,
    run: u64, attempt: u64) -> (matches: bool)
    ensures matches == (observed_run == Some(run) && observed_attempt == Some(attempt)),
{
    observed_run == Some(run) && observed_attempt == Some(attempt)
}

pub fn original_field(observed: Option<&str>, expected: &str) -> (matches: bool)
    ensures matches == (observed is Some && observed.unwrap()@ == expected@),
{
    match observed {
        Some(value) => str::eq(value, expected),
        None => false,
    }
}

pub struct AcquisitionBudget<D> {
    pub deadline: D,
    pub stdout_remaining: usize,
    pub stderr_remaining: usize,
}

impl<D> AcquisitionBudget<D> {
    pub fn start(deadline: Option<D>, limit: usize) -> (result: Result<Self, &'static str>)
        ensures match deadline {
            Some(value) => result is Ok && result.unwrap().deadline == value
                && result.unwrap().stdout_remaining == limit && result.unwrap().stderr_remaining == limit,
            None => result is Err && result->Err_0@ == "artifact acquisition deadline overflow"@,
        },
    {
        match deadline {
            Some(deadline) => Ok(Self { deadline, stdout_remaining: limit, stderr_remaining: limit }),
            None => Err("artifact acquisition deadline overflow"),
        }
    }

    pub fn charge(&mut self, stdout: usize, stderr: usize)
        ensures final(self).deadline == old(self).deadline,
            final(self).stdout_remaining as int == if stdout <= old(self).stdout_remaining {
                old(self).stdout_remaining - stdout } else { 0 },
            final(self).stderr_remaining as int == if stderr <= old(self).stderr_remaining {
                old(self).stderr_remaining - stderr } else { 0 },
    {
        self.stdout_remaining = self.stdout_remaining.saturating_sub(stdout);
        self.stderr_remaining = self.stderr_remaining.saturating_sub(stderr);
    }
}

/// Durations come from the monotonic clock. A zero observation includes a past deadline.
pub fn available_time<T>(value: T, nanos: u128) -> (result: Result<T, &'static str>)
    ensures if nanos == 0 {
        result is Err && result->Err_0@ == "artifact acquisition cumulative deadline exhausted"@
    } else { result == Ok::<T, &'static str>(value) },
{
    if nanos == 0 { Err("artifact acquisition cumulative deadline exhausted") } else { Ok(value) }
}

pub fn transport_limits<T>(requested: T, requested_nanos: u128, output_limit: usize,
    budget: Option<(T, u128, usize, usize)>) -> (result: Result<(T, usize), &'static str>)
    ensures match budget {
        None => result == Ok::<(T, usize), &'static str>((requested, output_limit)),
        Some((time, nanos, stdout, stderr)) =>
            if output_limit == 0 || stdout == 0 || stderr == 0 {
                result is Err && result->Err_0@ == "artifact acquisition cumulative stream limit exhausted"@
            } else if nanos == 0 {
                result is Err && result->Err_0@ == "artifact acquisition cumulative deadline exhausted"@
            } else {
                result is Ok && result.unwrap().0 == if requested_nanos <= nanos { requested } else { time }
                    && result.unwrap().1 as int == vstd::math::min(output_limit as int, vstd::math::min(stdout as int, stderr as int))
            },
    },
{
    let Some((time, nanos, stdout, stderr)) = budget else { return Ok((requested, output_limit)); };
    let limit = output_limit.min(stdout).min(stderr);
    if limit == 0 { return Err("artifact acquisition cumulative stream limit exhausted"); }
    let available = available_time(time, nanos)?;
    let chosen = if requested_nanos <= nanos { requested } else { available };
    Ok((chosen, limit))
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::observed::Observation;
#[cfg(not(verus_keep_ghost))]
use crate::{
    files::{file_identity, sha256},
    observed::CommandSpec,
};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
struct ArtifactPage<'a>(&'a [Value]);

#[cfg(not(verus_keep_ghost))]
impl crate::verified_download::ArtifactPage for ArtifactPage<'_> {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn name(&self, i: usize) -> Option<&str> {
        self.0[i]["name"].as_str()
    }
}

#[cfg(not(verus_keep_ghost))]
impl AcquisitionBudget<Instant> {
    fn remaining(&self) -> Result<Duration, String> {
        let value = self.deadline.saturating_duration_since(Instant::now());
        Ok(available_time(value, value.as_nanos())?)
    }
}

/// The gather report retains each opened artifact, including failed acquisitions.
#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub struct GatherOriginals {
    pub paths: Vec<String>,
    pub storage_error: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl GatherOriginals {
    pub fn acquire(
        &mut self,
        create: impl FnOnce() -> Result<(String, bool), String>,
        download: impl FnOnce(&str, Option<&str>) -> Result<String, String>,
        complete: impl FnOnce(&str, &Result<String, String>) -> Result<(), String>,
    ) -> Result<String, String> {
        let (path, adopted) = create()?;
        self.paths.push(path.clone());
        let result = download(&path, adopted.then_some(path.as_str()));
        if adopted {
            if let Err(error) = complete(&path, &result) {
                self.storage_error = Some(error.clone());
                return result.and(Err(error));
            }
        }
        result
    }
}

/// Keep each process and its matching download decision together, including failed reads.
#[cfg(not(verus_keep_ghost))]
pub fn record_download(
    observation: &mut Value,
    artifact: &str,
    directory: &str,
    (attempt, max_attempts): (u32, u32),
    elapsed: Duration,
    status: Option<u16>,
    (success, retry): (bool, bool),
) {
    observation["download"] = json!({"artifact":artifact,"attempt":attempt,"max_attempts":max_attempts,
        "directory":directory,"http_status":status,"elapsed_ms":elapsed.as_millis(),
        "action":if success {"completed"} else if retry {"retry"} else {"failed"}});
}

#[cfg(not(verus_keep_ghost))]
pub fn transport_failure(
    args: &[String],
    reply: crate::requirements::Reply<'_>,
) -> Option<&'static str> {
    use crate::requirements::Reply;
    const DENIED: &str = "gh: Resource not accessible by integration (HTTP 403)";
    match reply {
        Reply::Output(_) => None,
        Reply::Exited(1, stderr)
            if std::str::from_utf8(stderr).is_ok_and(|text| text.lines().eq([DENIED]))
                && matches!(args, [command, endpoint, paginate, slurp]
                    if command == "api" && paginate == "--paginate" && slurp == "--slurp"
                        && commit_pulls_endpoint(endpoint)) =>
        {
            Some(
                "GitHub denied GET /commits/{sha}/pulls (HTTP 403). This endpoint requires pull-requests: read. Original bounded process evidence retained.",
            )
        }
        Reply::Exited(..) | Reply::Failed(_) => {
            Some("GitHub transport failed; original bounded process evidence retained")
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn commit_pulls_endpoint(endpoint: &str) -> bool {
    let path = endpoint.split_once('?').map_or(endpoint, |(path, _)| path);
    let Some((repository, commit)) = path
        .strip_prefix("repos/")
        .and_then(|path| path.strip_suffix("/pulls"))
        .and_then(|path| path.rsplit_once("/commits/"))
    else {
        return false;
    };
    full_oid(commit)
        && repository.split_once('/').is_some_and(|(owner, name)| {
            !owner.is_empty() && !name.is_empty() && !name.contains('/')
        })
}

#[cfg(not(verus_keep_ghost))]
struct Transport<'a> {
    root: &'a Path,
    config: &'a units::Gather,
    environment: BTreeMap<String, String>,
    executable: String,
    digest: String,
    observations: Vec<Value>,
    runner: std::path::PathBuf,
    storage: crate::storage::Storage,
    acquisition: Option<AcquisitionBudget<Instant>>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Transport<'a> {
    fn new(root: &'a Path, runner: &str, c: &'a units::Gather) -> Result<Self, String> {
        let mut environment = BTreeMap::new();
        for key in &c.inherit_environment {
            if let Ok(value) = std::env::var(key) {
                environment.insert(key.clone(), value);
            }
        }
        environment.extend(c.environment.clone());
        let exe = crate::files::resolve_program(
            root,
            &c.program,
            Some(environment.get("PATH").map(String::as_str).unwrap_or("")),
        )?;
        Ok(Self {
            root,
            config: c,
            environment,
            executable: exe.to_str().ok_or("non UTF-8 transport")?.into(),
            digest: file_identity(&exe)?.0,
            observations: vec![],
            runner: root.join(runner),
            storage: crate::storage::Storage::open(
                root,
                &units::installed_runner_path(root, runner)?,
            )?,
            acquisition: None,
        })
    }

    fn run(&mut self, args: &[String]) -> Result<Vec<u8>, String> {
        let p = self.process(
            args,
            Duration::from_secs(self.config.timeout_seconds),
            self.config.output_limit_bytes,
        )?;
        if let Some(budget) = &self.acquisition {
            budget.remaining()?;
        }
        let reply = crate::requirements::query_reply(
            p.capture_error(),
            p.exit_code,
            &p.stdout_bytes,
            &p.stderr_bytes,
        );
        if let Some(error) = transport_failure(args, reply) {
            return Err(error.into());
        }
        Ok(p.stdout_bytes)
    }

    fn process(
        &mut self,
        args: &[String],
        remaining: Duration,
        output_limit: usize,
    ) -> Result<Observation, String> {
        let budget = self.acquisition.as_ref().map(|budget| {
            let time = budget.deadline.saturating_duration_since(Instant::now());
            (
                time,
                time.as_nanos(),
                budget.stdout_remaining,
                budget.stderr_remaining,
            )
        });
        let (remaining, output_limit) =
            transport_limits(remaining, remaining.as_nanos(), output_limit, budget)?;
        let spec = CommandSpec {
            program: self.executable.clone(),
            args: args.to_vec(),
            env: self.environment.clone(),
            timeout_seconds: self.config.timeout_seconds,
            output_limit_bytes: output_limit,
        };
        let p = crate::observed::run(self.root, &self.runner, &spec, &[], &self.digest, remaining)?;
        let mut observed_environment = spec.env;
        observed_environment.remove("CHRONO_PROCESS_FDS");
        if crate::codec::digest(&observed_environment)? != p.environment_digest {
            return Err("transport environment differs from the observed command".into());
        }
        observed_environment.retain(|key, _| !self.config.credential_environment.contains(key));
        self.observations.push(json!({"argv":p.argv,"cwd":p.cwd,"executable":p.executable,"sha256":p.sha256,
            "environment":observed_environment,"omitted_credentials":self.config.credential_environment,"original_environment_digest":p.environment_digest,
            "stdin_sha256":sha256(&[]),"stdout_complete":p.stdout_complete,"stderr_complete":p.stderr_complete,
            "stdout_bytes":p.stdout_bytes,"stderr_bytes":p.stderr_bytes,
            "stdout_sha256":p.stdout_sha256,"stderr_sha256":p.stderr_sha256,"exit_code":p.exit_code,"failure":p.failure}));
        if let Some(budget) = &mut self.acquisition {
            budget.charge(p.stdout_bytes.len(), p.stderr_bytes.len());
        }
        Ok(p)
    }

    fn begin_artifact(&mut self) -> Result<(), String> {
        let deadline = Instant::now().checked_add(Duration::from_secs(self.config.timeout_seconds));
        self.acquisition = Some(AcquisitionBudget::start(
            deadline,
            self.config.output_limit_bytes,
        )?);
        Ok(())
    }

    fn artifact_metadata(
        pages: &Value,
        run: u64,
        repository: &str,
        name: &str,
        candidate: &str,
    ) -> Result<(), String> {
        use crate::verified_download::{ArtifactError, admit_artifact, unique_artifact};

        let pages = pages
            .as_array()
            .ok_or("artifact metadata pages missing")?
            .iter()
            .map(|page| {
                page["artifacts"]
                    .as_array()
                    .map(|rows| ArtifactPage(rows))
                    .ok_or("artifact metadata list missing")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let identity = "artifact missing/ambiguous/expired or run/source binding differs";
        let (page, row) = unique_artifact(&pages, name).ok_or(identity)?;
        let artifact = &pages[page].0[row];
        let id = artifact["id"].as_u64();
        let url = id.map(|id| {
            format!("https://api.github.com/repos/{repository}/actions/artifacts/{id}/zip")
        });
        admit_artifact(
            artifact["expired"].as_bool(),
            artifact["workflow_run"]["id"].as_u64(),
            run,
            artifact["workflow_run"]["head_sha"].as_str(),
            candidate,
            id,
            artifact["archive_download_url"].as_str(),
            url.as_deref().unwrap_or(""),
        )
        .map_err(|cause| {
            match cause {
                ArtifactError::Identity => identity,
                ArtifactError::MissingId => "artifact ID missing",
                ArtifactError::Endpoint => "artifact archive endpoint differs from selected ID",
            }
            .into()
        })
    }

    fn gather_artifact(
        &mut self,
        originals: &mut GatherOriginals,
        repository: &str,
        run: u64,
        artifact: &str,
        member: &str,
        restore: impl FnOnce(&Path, &str) -> Result<(), String>,
    ) -> Result<String, String> {
        let parent = no_symlink_parents(self.root, &self.config.download_directory)?;
        fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
        let parent = parent
            .strip_prefix(self.root)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("download parent UTF-8")?;
        let storage = self.storage.clone();
        originals.acquire(
            || storage.start(parent, "gather-", Some("publication-recheck"),
                json!({"kind":"native-acquisition","artifact":artifact,"outcome":"not-established"})),
            |path, publication| {
                let destination = self.download(run, repository, artifact, &format!("{path}/{member}"), publication)?;
                restore(self.root, &destination)?;
                Ok(destination)
            },
            |path, result| storage.publication(json!({
                "kind":"complete","path":path,"outcome":{"kind":"native-acquisition",
                "artifact":artifact,"result":result.as_ref().ok(),"error":result.as_ref().err(),"completion":"not-established"}
            })),
        )
    }

    fn download(
        &mut self,
        run: u64,
        repository: &str,
        artifact: &str,
        directory: &str,
        publication: Option<&str>,
    ) -> Result<String, String> {
        let deadline = if let Some(budget) = &self.acquisition {
            budget.deadline
        } else {
            Instant::now()
                .checked_add(Duration::from_secs(self.config.timeout_seconds))
                .ok_or("artifact download deadline overflow")?
        };
        let absolute = no_symlink_parents(self.root, directory)?;
        if absolute.exists() {
            return Err("artifact download destination exists; retain original acquisition".into());
        }
        self.storage.directory(self.root, publication, directory)?;
        let policy = self.config.download_retry.clone();
        let attempts = policy.as_ref().map_or(1, |p| p.max_attempts);
        let mut stdout_remaining = self.config.output_limit_bytes;
        let mut stderr_remaining = self.config.output_limit_bytes;
        for attempt in 1..=attempts {
            let destination = if policy.is_some() {
                let path = format!("{directory}/attempt-{attempt}");
                self.storage.directory(self.root, publication, &path)?;
                path
            } else {
                directory.into()
            };
            let output_limit = stdout_remaining.min(stderr_remaining);
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() || output_limit == 0 {
                return Err(
                    "artifact download budget exhausted; original attempts retained".into(),
                );
            }
            let args = vec![
                "run".into(),
                "download".into(),
                run.to_string(),
                "--repo".into(),
                repository.into(),
                "--name".into(),
                artifact.into(),
                "--dir".into(),
                no_symlink_parents(self.root, &destination)?
                    .to_str()
                    .ok_or("download path UTF-8")?
                    .into(),
            ];
            let started = Instant::now();
            let p = self.process(&args, remaining, output_limit)?;
            let elapsed = started.elapsed();
            let budget = self.acquisition.as_ref().map(|b| b.remaining()).transpose();
            stdout_remaining = stdout_remaining.saturating_sub(p.stdout_bytes.len());
            stderr_remaining = stderr_remaining.saturating_sub(p.stderr_bytes.len());
            let success = budget.is_ok() && p.capture_error().is_none() && p.exit_code == 0;
            let status = super::verified_download::http_status(&p.stderr_bytes);
            let delay = policy
                .as_ref()
                .map(|p| Duration::from_secs(p.delay_seconds));
            let retry = super::verified_download::retry(
                p.exit_code == 0,
                p.capture_error().is_some(),
                attempt < attempts,
                policy.as_ref().is_some_and(|policy| {
                    status.is_some_and(|s| policy.http_statuses.contains(&s))
                }),
                stdout_remaining,
                stderr_remaining,
                delay.is_some_and(|d| d < deadline.saturating_duration_since(Instant::now())),
            );
            if policy.is_some() {
                record_download(
                    self.observations
                        .last_mut()
                        .ok_or("download observation missing")?,
                    artifact,
                    &destination,
                    (attempt, attempts),
                    elapsed,
                    status,
                    (success, retry),
                );
            }
            budget?;
            if success {
                return Ok(destination);
            }
            if !retry {
                return Err(
                    "GitHub transport failed; original bounded process evidence retained".into(),
                );
            }
            std::thread::sleep(delay.ok_or("retry delay missing")?);
        }
        Err("artifact download attempts exhausted; original attempts retained".into())
    }

    fn api(&mut self, endpoint: &str, paginate: bool) -> Result<Value, String> {
        let mut args = vec!["api".into(), endpoint.into()];
        if paginate {
            args.extend(["--paginate".into(), "--slurp".into()]);
        }
        crate::codec::json(&self.run(&args)?)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct PullOriginReceipt {
    pull_number: u64,
    repository: String,
    target_ref: String,
    head: String,
    run: u64,
    attempt: u64,
    origin: crate::full::WorktreeOrigin,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    source_updates: Vec<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    admission_range: Option<crate::full::AdmissionRange>,
}

#[cfg(not(verus_keep_ghost))]
fn github_ancestor(
    run: &mut impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    repo: &str,
    ancestor: &str,
    head: &str,
) -> Result<bool, String> {
    if ancestor == head {
        return Ok(true);
    }
    let endpoint = format!("repos/{repo}/compare/{ancestor}...{head}?per_page=1");
    let raw = run(&[
        "api".into(),
        endpoint,
        "--jq".into(),
        "{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}".into(),
    ])?;
    let result = crate::codec::json(&raw)?;
    if crate::verified_literals::worktree_ancestor(
        ancestor,
        result["base"].as_str(),
        result["merge_base"].as_str(),
        result["status"].as_str(),
    ) {
        return Ok(true);
    }
    if result["base"] == ancestor
        && result["merge_base"]
            .as_str()
            .is_some_and(|oid| full_oid(oid) && oid != ancestor)
        && matches!(result["status"].as_str(), Some("behind" | "diverged"))
    {
        return Ok(false);
    }
    Err("invalid native Git history comparison".into())
}

#[cfg(not(verus_keep_ghost))]
impl Transport<'_> {
    fn ancestry(&mut self, repo: &str, ancestor: &str, head: &str) -> Result<bool, String> {
        github_ancestor(&mut |args| self.run(args), repo, ancestor, head)
    }

    fn shared_history(&mut self, repo: &str, ancestor: &str, head: &str) -> Result<(), String> {
        if !self.ancestry(repo, ancestor, head)? {
            return Err("worktree origin is outside the native Git history".into());
        }
        Ok(())
    }

    fn merged_origin(
        &mut self,
        repo: &str,
        config: &units::Config,
        target: &str,
        head: &str,
        expected_pull: Option<u64>,
        landed: &str,
        directory: &str,
    ) -> Result<PullOriginReceipt, String> {
        let workflow = config.run_workflow();
        let name = workflow.rsplit('/').next().ok_or("missing workflow name")?;
        let endpoint = format!(
            "repos/{repo}/actions/workflows/{name}/runs?event=pull_request&head_sha={head}&per_page=100"
        );
        let list = self.api(&endpoint, false)?;
        let runs = list["workflow_runs"]
            .as_array()
            .ok_or("missing native PR runs")?;
        if list["total_count"].as_u64() != Some(runs.len() as u64) {
            return Err("incomplete native PR run inventory for worktree origin".into());
        }
        let mut referenced_pull = expected_pull;
        let mut successful = Vec::new();
        for run in runs.iter().filter(|run| {
            run["repository"]["full_name"] == repo
                && run["path"] == workflow
                && run["event"] == "pull_request"
                && run["head_sha"] == head
        }) {
            let prs = run["pull_requests"]
                .as_array()
                .ok_or("PR run has no associations")?;
            let mut matched = None;
            for pr in prs
                .iter()
                .filter(|pr| pr["base"]["ref"] == target && pr["head"]["sha"] == head)
            {
                let number = pr["number"]
                    .as_u64()
                    .filter(|n| *n > 0)
                    .ok_or("missing PR number")?;
                if !crate::verified_literals::matches_landed_pull(expected_pull, number) {
                    continue;
                }
                record_pull_number(&mut referenced_pull, number)?;
                matched = Some(number);
            }
            let reused = crate::full::reassociated_pull_run(run, prs, target, head);
            if (prs.is_empty() || matched.is_some() || reused)
                && run["status"] == "completed"
                && run["conclusion"] == "success"
            {
                successful.push((run, matched, reused));
            }
        }
        successful.sort_by_key(|(run, _, _)| std::cmp::Reverse(run["id"].as_u64()));
        let mut selected = None;
        let mut merged_pull = expected_pull;
        for (source, association, reused) in successful {
            if association.is_some() && selected.is_some() {
                continue;
            }
            let receipt = self.pull_origin_receipt(repo, head, source, directory, config)?;
            if let Some(number) = association {
                if receipt.pull_number != number || receipt.target_ref != target {
                    return Err("worktree origin receipt disagrees with its native PR".into());
                }
            } else {
                if reused && merged_pull.is_none() {
                    let pages = self.api(
                        &format!("repos/{repo}/commits/{landed}/pulls?per_page=100"),
                        true,
                    )?;
                    merged_pull = crate::full::landed_pull(
                        &pages,
                        repo,
                        target,
                        landed,
                        Some(head),
                    )?["number"]
                        .as_u64();
                }
                if receipt.target_ref != target
                    || !crate::verified_literals::matches_landed_pull(
                        merged_pull,
                        receipt.pull_number,
                    )
                {
                    continue;
                }
                let reference = format!("pull/{}/head", receipt.pull_number);
                let native = self.api(&format!("repos/{repo}/git/ref/{reference}"), false)?;
                crate::full::verify_landed_pull_reference(receipt.pull_number, head, &native)?;
            }
            record_pull_number(&mut referenced_pull, receipt.pull_number)?;
            if selected.is_none() {
                selected = Some(receipt);
            }
        }
        selected.ok_or_else(|| "no successful PR check for the landed worktree source".into())
    }

    fn pull_origin_receipt(
        &mut self,
        repo: &str,
        head: &str,
        source: &Value,
        directory: &str,
        config: &units::Config,
    ) -> Result<PullOriginReceipt, String> {
        let run = source["id"]
            .as_u64()
            .filter(|id| *id > 0)
            .ok_or("missing PR check ID")?;
        let parent_attempt = source["run_attempt"]
            .as_u64()
            .filter(|id| *id > 0)
            .ok_or("missing PR check attempt")?;
        let jobs = self.api(
            &format!("repos/{repo}/actions/runs/{run}/jobs?filter=all&per_page=100"),
            true,
        )?;
        let rows = job_rows(&jobs)?;
        let detector = checked_job(
            &rows,
            &config.run_job_name("Detect registered DELTA"),
            run,
            head,
            1,
            parent_attempt,
        )?;
        let attempt = crate::full::detector_upload_attempt(detector, &rows)?;
        if !detector["steps"].as_array().is_some_and(|steps| {
            steps.iter().any(|step| {
                step["name"] == "Preserve detector evidence" && step["conclusion"] == "success"
            })
        }) {
            return Err("worktree origin detector publication did not succeed".into());
        }
        let artifact = format!("chrono-detector-evidence-{run}-{attempt}");
        let pages = self.api(
            &format!("repos/{repo}/actions/runs/{run}/artifacts?per_page=100"),
            true,
        )?;
        Self::artifact_metadata(&pages, run, repo, &artifact, head)?;
        let destination = self.download(
            run,
            repo,
            &artifact,
            &format!("{directory}prior-{run}-{attempt}"),
            None,
        )?;
        let receipt: PullOriginReceipt = decode(
            &fs::read(no_symlink_parents(
                self.root,
                &format!("{destination}/worktree-origin.json"),
            )?)
            .map_err(|e| e.to_string())?,
        )?;
        if let Some(publication) = &receipt.origin.publication {
            if publication.target_repository != repo
                || publication.target_ref != receipt.target_ref
                || source["head_repository"]["full_name"] != publication.repository
            {
                return Err("publication source differs from the native PR run".into());
            }
        }
        if receipt.repository != repo
            || receipt.pull_number == 0
            || receipt.head != head
            || receipt.run != run
            || receipt.attempt != attempt
            || source["head_branch"].as_str() != Some(receipt.origin.branch_ref.as_str())
        {
            return Err("worktree origin receipt disagrees with its native PR".into());
        }
        Ok(receipt)
    }
}

#[cfg(not(verus_keep_ghost))]
fn record_pull_number(previous: &mut Option<u64>, current: u64) -> Result<(), String> {
    if previous
        .replace(current)
        .is_some_and(|number| number != current)
    {
        return Err("multiple pull requests claim the landed worktree head and target".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn qualify_baseline_unit(
    root: &Path,
    config: &units::Config,
    repository: &str,
    unit: &str,
    source: &units::BaselineUnitOriginal,
) -> Result<(), String> {
    let directory = config
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("protected baseline detector evidence directory missing")?;
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let mut transport = Transport::new(&root, &config.collection.runner, &config.gather)?;
    let result = qualify_baseline_source(&mut transport, config, repository, unit, source);
    let report = json!({"schema":"chrono-ci-baseline-acquisition/v1","unit":unit,"source":source,
        "processes":transport.observations,"error":result.as_ref().err()});
    let saved = write_file(
        &root,
        &format!("{directory}baseline-{unit}.json"),
        &serde_json::to_vec(&report).map_err(|e| e.to_string())?,
    );
    let closed = transport.storage.close();
    match (result, saved.and(closed)) {
        (Err(error), Err(retention)) => {
            Err(format!("{error}; protected baseline evidence: {retention}"))
        }
        (Ok(()), Err(error)) | (Err(error), Ok(())) => Err(error),
        (Ok(()), Ok(())) => Ok(()),
    }
}

#[cfg(not(verus_keep_ghost))]
impl units::ProtectedBaselineRegistration {
    pub fn qualify(
        &self,
        mut run: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
        repository: &str,
        repository_id: u64,
        workflow: &str,
        unit: &str,
        source: &units::BaselineUnitOriginal,
    ) -> Result<(), String> {
        let owner: Value =
            crate::codec::json(&run(&["api".into(), format!("repos/{repository}")])?)?;
        if owner["id"].as_u64() != Some(repository_id) || owner["default_branch"] != source.branch {
            return Err("registered baseline push is outside the repository default branch".into());
        }
        let anchor: Value = crate::codec::json(&run(&[
            "api".into(),
            format!(
                "repos/{repository}/branches/{}",
                crate::artifact_source::github_path_segment(&self.branch)
            ),
        ])?)?;
        let tip = anchor["commit"]["sha"]
            .as_str()
            .filter(|oid| crate::full_oid(oid))
            .ok_or("protected registration branch tip missing")?;
        if anchor["name"] != self.branch
            || anchor["protected"] != true
            || !github_ancestor(&mut run, repository, &self.commit, tip)?
        {
            return Err("baseline registration is outside authorized protected history".into());
        }
        let path = self
            .path
            .split('/')
            .map(crate::artifact_source::github_path_segment)
            .collect::<Vec<_>>()
            .join("/");
        let bytes = run(&[
            "api".into(),
            "-H".into(),
            "Accept: application/vnd.github.raw+json".into(),
            format!("repos/{repository}/contents/{path}?ref={}", self.commit),
        ])?;
        let declaration: Value = crate::codec::json(&bytes)?;
        let mut expected = json!({
            "schema": "chrono-ci-default-branch-baseline/v1",
            "repository": repository, "workflow": workflow, "unit": unit,
            "branch": source.branch, "commit": source.commit, "run": source.run,
            "attempt": source.attempt, "artifact_id": source.artifact_id,
            "archive_sha256": source.archive_sha256
        });
        if let Some(detector) = &source.detector_artifact {
            expected["detector_artifact"] = json!(detector);
        }
        if declaration != expected {
            return Err("protected registration differs from the requested baseline source".into());
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn qualify_baseline_source(
    transport: &mut Transport<'_>,
    config: &units::Config,
    repository: &str,
    unit: &str,
    source: &units::BaselineUnitOriginal,
) -> Result<(), String> {
    transport.begin_artifact()?;
    let branch = transport.api(
        &format!(
            "repos/{repository}/branches/{}",
            crate::artifact_source::github_path_segment(&source.branch)
        ),
        false,
    )?;
    let run = transport.api(
        &format!(
            "repos/{repository}/actions/runs/{}/attempts/{}",
            source.run, source.attempt
        ),
        false,
    )?;
    let repository_id = run["repository"]["id"]
        .as_u64()
        .filter(|id| *id != 0)
        .ok_or("protected baseline repository ID missing")?;
    if branch["name"] != source.branch
        || run["head_repository"]["id"].as_u64() != Some(repository_id)
        || run["repository"]["full_name"] != repository
        || run["head_repository"]["full_name"] != repository
        || run["id"] != source.run
        || run["run_attempt"] != source.attempt
        || run["event"] != "push"
        || run["path"] != config.run_workflow()
        || run["head_branch"] != source.branch
        || run["head_sha"] != source.commit
        || run["status"] != "completed"
        || run["conclusion"] != "success"
    {
        return Err("protected baseline push identity or conclusion differs".into());
    }
    match &source.protected_registration {
        Some(registration) => registration.qualify(
            |args| transport.run(args),
            repository,
            repository_id,
            config.run_workflow(),
            unit,
            source,
        )?,
        None if branch["protected"] != true => {
            return Err(
                "baseline push requires a protected branch or its protected registration".into(),
            );
        }
        None => {}
    }
    let tip = branch["commit"]["sha"]
        .as_str()
        .filter(|sha| crate::full_oid(sha))
        .ok_or("protected baseline branch tip missing")?;
    if !transport.ancestry(repository, &source.commit, tip)? {
        return Err("baseline commit is outside current protected history".into());
    }
    let mut qualify = |id: u64, digest: &str, name: &str| {
        let artifact = transport.api(
            &format!("repos/{repository}/actions/artifacts/{}", id),
            false,
        )?;
        let expected = format!("sha256:{digest}");
        if artifact["id"] != id
            || artifact["digest"] != expected
            || artifact["workflow_run"]["repository_id"] != run["repository"]["id"]
            || artifact["workflow_run"]["head_repository_id"] != run["repository"]["id"]
        {
            return Err("protected baseline artifact digest or repository differs".into());
        }
        Transport::artifact_metadata(
            &json!([{"artifacts":[artifact]}]),
            source.run,
            repository,
            name,
            &source.commit,
        )
    };
    qualify(
        source.artifact_id,
        &source.archive_sha256,
        &format!("chrono-unit-{unit}-{}-{}", source.run, source.attempt),
    )?;
    if let Some(detector) = &source.detector_artifact {
        qualify(
            detector.artifact_id,
            &detector.archive_sha256,
            &format!("chrono-detector-evidence-{}-{}", source.run, source.attempt),
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn worktree_observation(
    root: &Path,
    c: &units::Config,
    facts: &crate::event_git::EventGit,
    detection: &crate::gating::Detection,
    payload: &Value,
) -> Result<crate::full::OriginObservation, String> {
    let dir = c
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("worktree origin detector directory missing")?;
    let root = fs::canonicalize(root).map_err(|error| error.to_string())?;
    let mut access = Transport::new(&root, &c.collection.runner, &c.gather)?;
    let result = observe_worktree(&mut access, c, facts, detection, payload, dir);
    let report = json!({"repository":detection.repository,"run":detection.run_id,"attempt":detection.run_attempt,
        "commands":access.observations,"observation":result.as_ref().ok(),"error":result.as_ref().err()});
    let saved = write_file(
        &root,
        &format!("{dir}origin-transport.json"),
        &serde_json::to_vec(&report).map_err(|error| error.to_string())?,
    );
    let closed = access.storage.close();
    match (result, saved.and(closed)) {
        (Err(error), Err(retention)) => Err(format!("{error}; origin evidence: {retention}")),
        (Ok(_), Err(error)) | (Err(error), Ok(())) => Err(error),
        (Ok(value), Ok(())) => Ok(value),
    }
}

/// A repository can acquire its first publication before pull requests open. Bind
/// this single range to the original GitHub repository and its oldest ref activity.
#[cfg(not(verus_keep_ghost))]
impl units::InitialPublication {
    pub fn matches_receipt(&self, proof: &Value, payload: &Value) -> bool {
        let range = match (
            proof.get("registration_path"),
            proof.get("registration_activity"),
            proof.get("correction"),
        ) {
            (None, None, None) => true,
            (Some(path), Some(id), None) => {
                self.registration_path
                    .as_deref()
                    .is_some_and(|expected| path == expected)
                    && proof["publication_activity"]
                        .as_u64()
                        .zip(id.as_u64())
                        .is_some_and(|(first, second)| first < second)
            }
            (None, None, Some(correction)) => {
                self.correction_path
                    .as_deref()
                    .is_some_and(|expected| correction["path"] == expected)
                    && correction["signed_commit"] == payload["after"]
                    && correction["parent"] == payload["before"]
            }
            _ => false,
        };
        range
            && proof["actor_id"] == self.actor_id
            && proof["template_id"] == self.template_id
            && proof["owner_id"] == self.owner_id
            && proof["repository_id"] == payload["repository"]["id"]
            && proof["creation_activity"]
                .as_u64()
                .zip(proof["publication_activity"].as_u64())
                .is_some_and(|(creation, publication)| creation > 0 && creation < publication)
    }

    pub fn resolve(
        &self,
        repository: &str,
        payload: &Value,
        before: &str,
        after: &str,
        changed_paths: impl FnOnce() -> Result<Vec<String>, String>,
        git: impl FnOnce(&[&str]) -> Result<String, String>,
        mut read: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Option<Value>, String> {
        let mut request = |args: &[String]| crate::codec::json(&read(args)?);
        let metadata = request(&["api".into(), format!("repos/{repository}")])?;
        if metadata["id"] != payload["repository"]["id"]
            || metadata["full_name"] != repository
            || metadata["owner"]["id"] != self.owner_id
            || metadata["template_repository"]["id"] != self.template_id
        {
            return Ok(None);
        }
        let reference = payload["ref"]
            .as_str()
            .ok_or("missing initial publication ref")?;
        let rows = request(&[
            "api".into(),
            "--method".into(),
            "GET".into(),
            format!("repos/{repository}/activity"),
            "-f".into(),
            format!("ref={reference}"),
            "-f".into(),
            "direction=asc".into(),
            "-f".into(),
            if self.registration_path.is_some() {
                "per_page=3"
            } else {
                "per_page=2"
            }
            .into(),
        ])?;
        let rows = rows.as_array().ok_or("invalid initial branch activities")?;
        let [birth, first, tail @ ..] = rows.as_slice() else {
            return Ok(None);
        };
        let root_oid = birth["after"]
            .as_str()
            .filter(|oid| full_oid(oid))
            .ok_or("invalid initial branch commit")?;
        let id = |row: &Value| {
            row["id"]
                .as_u64()
                .filter(|id| *id > 0)
                .ok_or("missing initial branch activity ID")
        };
        let push_from = |row: &Value, start: &str| {
            row["activity_type"] == "push"
                && row["actor"]["id"] == self.actor_id
                && row["ref"] == reference
                && row["before"] == start
        };
        if birth["activity_type"] != "branch_creation"
            || birth["actor"]["id"] != self.actor_id
            || birth["ref"] != reference
            || birth["before"] != "0".repeat(root_oid.len())
            || !push_from(first, root_oid)
        {
            return Ok(None);
        }
        let creation = id(birth)?;
        let publication = id(first)?;
        if creation >= publication {
            return Err("unordered initial branch activity".into());
        }
        let mut source = json!({"creation_activity":creation,"publication_activity":publication,
            "repository_id":metadata["id"],"template_id":self.template_id,"actor_id":self.actor_id,"owner_id":self.owner_id});
        if root_oid != before && first["after"] != before {
            let Some(path) = self.correction_path.as_deref() else {
                return Ok(None);
            };
            if payload["after"] != after || payload["before"] != before {
                return Ok(None);
            }
            // Compare both fixed trees, including file modes and any unregistered siblings.
            let delta = git(&[
                "diff-tree",
                "--raw",
                "--no-abbrev",
                "--no-renames",
                "-r",
                "-z",
                before,
                after,
                "--",
            ])?;
            let Some((header, paths)) = delta.split_once('\0') else {
                return Ok(None);
            };
            let fields: Vec<_> = header.split(' ').collect();
            if paths.strip_suffix('\0') != Some(path)
                || !matches!(fields.as_slice(), [":100644", "100644", old, new, "M"]
                    if old != new && full_oid(old) && full_oid(new))
            {
                return Ok(None);
            }
            let commit = request(&["api".into(), format!("repos/{repository}/commits/{after}")])?;
            if commit["sha"] != after
                || commit["author"]["id"] != self.actor_id
                || commit["author"]["type"] != "Bot"
                || commit["commit"]["verification"]["verified"] != true
                || commit["commit"]["verification"]["reason"] != "valid"
                || !commit["parents"].as_array().is_some_and(
                    |parents| matches!(parents.as_slice(), [parent] if parent["sha"] == before),
                )
            {
                return Ok(None);
            }
            source["correction"] = json!({"path":path,"signed_commit":after,"parent":before});
        } else if root_oid != before || first["after"] != after {
            let (Some(path), Some(registration)) =
                (self.registration_path.as_deref(), tail.first())
            else {
                return Ok(None);
            };
            if first["after"] != before
                || !push_from(registration, before)
                || registration["after"] != after
                || changed_paths()? != [path]
            {
                return Ok(None);
            }
            let registered = id(registration)?;
            if registered <= publication {
                return Err("unordered initial registration activity".into());
            }
            let first_commit = request(&[
                "api".into(),
                format!("repos/{repository}/git/commits/{before}"),
            ])?;
            if first_commit["sha"] != before
                || !first_commit["parents"].as_array().is_some_and(
                    |parents| matches!(parents.as_slice(), [parent] if parent["sha"] == root_oid),
                )
            {
                return Err(
                    "publication commit is not the direct child of the original root".into(),
                );
            }
            source["registration_activity"] = json!(registered);
            source["registration_path"] = json!(path);
        }
        // A depth-two detector checkout may have the true root at or beyond its shallow boundary.
        let root = request(&[
            "api".into(),
            format!("repos/{repository}/git/commits/{root_oid}"),
        ])?;
        if root["sha"] != root_oid || !root["parents"].as_array().is_some_and(Vec::is_empty) {
            return Err("first publication base is not the original root".into());
        }
        Ok(Some(source))
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn first_publication(
    root: &Path,
    config: &units::Config,
    facts: &crate::event_git::EventGit,
    repository: &str,
    payload: &Value,
    before: &str,
    after: &str,
) -> Result<Option<Value>, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let mut access = Transport::new(&root, &config.collection.runner, &config.gather)?;
    let policy = config
        .initial_publication()
        .ok_or("missing initial publication selection")?;
    let result = policy.resolve(
        repository,
        payload,
        before,
        after,
        || facts.changed_paths(Some(before), after),
        |args| crate::event_git::git_text(&root, args),
        |args| access.run(args),
    );
    let dir = config
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("missing detector evidence directory")?;
    let report = json!({"repository":repository,"base":before,"candidate":after,"commands":access.observations,
        "source":result.as_ref().ok(),"error":result.as_ref().err()});
    let saved = write_file(
        &root,
        &format!("{dir}first-publication.json"),
        &serde_json::to_vec(&report).map_err(|e| e.to_string())?,
    );
    let closed = access.storage.close();
    match (result, saved.and(closed)) {
        (Err(error), Err(retention)) => {
            Err(format!("{error}; first publication evidence: {retention}"))
        }
        (Err(error), Ok(())) | (Ok(_), Err(error)) => Err(error),
        (Ok(value), Ok(())) => Ok(value),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn generated_template(
    root: &Path,
    config: &units::Config,
    repo: &str,
    event: &Value,
    candidate: &str,
    facts: &crate::event_git::EventGit,
) -> Result<Option<Value>, String> {
    let mut access = Transport::new(root, &config.collection.runner, &config.gather)?;
    let result = (|| {
        let tree = crate::event_git::git_text(
            root,
            &["rev-parse", "--verify", &format!("{candidate}^{{tree}}")],
        )?;
        let Some(proof) =
            config.generated_template_source(repo, event, candidate, tree.trim(), |args| {
                access.run(args)
            })?
        else {
            return Ok(None);
        };
        let base = proof["source_commit"]
            .as_str()
            .ok_or("missing template commit")?;
        let source = proof["source_repository"]
            .as_str()
            .ok_or("missing template repository")?;
        if !facts.available(base)? {
            crate::event_git::git_text(
                root,
                &[
                    "fetch",
                    "--no-write-fetch-head",
                    "--no-tags",
                    "--no-recurse-submodules",
                    "--depth=1",
                    &format!("https://github.com/{source}.git"),
                    base,
                ],
            )?;
        }
        facts.require_commit(base)?;
        let fetched = crate::event_git::git_text(
            root,
            &["rev-parse", "--verify", &format!("{base}^{{tree}}")],
        )?;
        if fetched.trim() != tree.trim() {
            return Err("fetched template tree differs from the generated root".into());
        }
        Ok(Some(proof))
    })();
    let report = json!({"repository":repo, "candidate":candidate, "source":result.as_ref().ok(),
        "error":result.as_ref().err(), "commands":access.observations});
    let path = format!(
        "{}generated-template.json",
        config.collection.artifact_directory
    );
    let saved = write_file(
        root,
        &path,
        &serde_json::to_vec(&report).map_err(|e| e.to_string())?,
    );
    let closed = access.storage.close();
    match (result, saved.and(closed)) {
        (Err(error), Err(retention)) => Err(format!("{error}; template evidence: {retention}")),
        (Err(error), Ok(())) | (Ok(_), Err(error)) => Err(error),
        (Ok(source), Ok(())) => Ok(source),
    }
}

#[cfg(not(verus_keep_ghost))]
impl units::Config {
    /// Resolve only a checked source tree from the generating repository recorded by GitHub.
    pub fn generated_template_source(
        &self,
        repository: &str,
        event: &Value,
        candidate: &str,
        tree: &str,
        mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Option<Value>, String> {
        let id = event["repository"]["id"]
            .as_u64()
            .filter(|id| *id > 0)
            .ok_or("missing destination repository ID")?;
        let branch = event["repository"]["default_branch"]
            .as_str()
            .ok_or("missing destination default branch")?;
        if !self.generated_template_baseline
            || event["ref"] != format!("refs/heads/{branch}")
            || event["repository"]["full_name"] != repository
            || event["created"] != true
            || event["deleted"] != false
            || event["after"] != candidate
            || !crate::verified_literals::published_branch_ids(
                event["before"].as_str().unwrap_or_default(),
                candidate,
            )
        {
            return Ok(None);
        }
        let destination =
            crate::codec::json(&request(&["api".into(), format!("repositories/{id}")])?)?;
        if destination["id"] != id
            || destination["full_name"] != repository
            || destination["default_branch"] != branch
        {
            return Err("destination repository differs from branch creation".into());
        }
        let template = &destination["template_repository"];
        if template.is_null() {
            return Ok(None);
        }
        let source_id = template["id"]
            .as_u64()
            .filter(|i| *i > 0 && *i != id)
            .ok_or("invalid generating repository ID")?;
        let source = template["full_name"]
            .as_str()
            .ok_or("missing generating repository name")?;
        if !source.split_once('/').is_some_and(|(owner, name)| {
            units::valid_id(owner)
                && units::valid_id(name)
                && owner != "."
                && owner != ".."
                && name != "."
                && name != ".."
        }) {
            return Err("invalid generating repository name".into());
        }
        let source_branch = template["default_branch"]
            .as_str()
            .ok_or("missing template default branch")?;
        let created = crate::full::job_time(&destination, "created_at")
            .ok_or("invalid destination creation time")?;
        let workflow = self.run_workflow();
        let workflow_file = workflow.rsplit('/').next().ok_or("missing workflow file")?;
        let mut birth_request = crate::full::activity(repository, branch, None);
        birth_request.extend([
            "-f".into(),
            "activity_type=branch_creation".into(),
            "-f".into(),
            "per_page=2".into(),
        ]);
        let births = crate::codec::json(&request(&birth_request)?)?;
        let [birth] = births
            .as_array()
            .ok_or("missing destination branch history")?
            .as_slice()
        else {
            return Ok(None);
        };
        let published = crate::full::activity_time(birth, branch)?;
        if birth["activity_type"] != "branch_creation"
            || birth["before"] != event["before"]
            || birth["after"] != candidate
            || published < created
        {
            return Ok(None);
        }
        let Some(tip) = crate::full::branch_tip_before(
            source,
            source_branch,
            created,
            published,
            &mut request,
        )?
        else {
            return Ok(None);
        };
        let Some(sha) = tip["after"]
            .as_str()
            .filter(|s| crate::verified_literals::full_oid(s))
        else {
            return Ok(None);
        };
        let runs = crate::codec::json(&request(&[
            "api".into(),
            "--method".into(),
            "GET".into(),
            format!("repositories/{source_id}/actions/workflows/{workflow_file}/runs"),
            "-f".into(),
            "event=push".into(),
            "-f".into(),
            format!("branch={source_branch}"),
            "-f".into(),
            format!("head_sha={sha}"),
            "-f".into(),
            "per_page=1".into(),
        ])?)?;
        let rows = runs["workflow_runs"]
            .as_array()
            .ok_or("missing template workflow runs")?;
        let [run] = rows.as_slice() else {
            return Ok(None);
        };
        let run_id = run["id"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("missing template run identity")?;
        let attempt = run["run_attempt"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("missing template attempt")?;
        if run["repository"]["id"] != source_id
            || run["head_repository"]["id"] != source_id
            || run["event"] != "push"
            || run["head_branch"] != source_branch
            || run["path"] != workflow
            || run["status"] != "completed"
            || run["conclusion"] != "success"
            || run["head_commit"]["id"] != sha
            || run["head_sha"] != sha
            || run["head_commit"]["tree_id"] != tree
        {
            return Ok(None);
        }
        let jobs = crate::codec::json(&request(&[
            "api".into(),
            format!(
                "repositories/{source_id}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100"
            ),
            "--paginate".into(),
            "--slurp".into(),
        ])?)?;
        let jobs = job_rows(&jobs)?;
        let Ok(job) = checked_job(
            &jobs,
            &self.run_job_name(&self.collection.name),
            run_id,
            sha,
            attempt,
            attempt,
        ) else {
            return Ok(None);
        };
        let steps = job["steps"]
            .as_array()
            .ok_or("missing source check steps")?;
        let mut checks = steps
            .iter()
            .filter(|step| step["name"] == "Canonical harness check");
        if !checks
            .next()
            .is_some_and(|step| step["conclusion"] == "success" && step["status"] == "completed")
            || checks.next().is_some()
        {
            return Ok(None);
        }
        Ok(Some(
            json!({"repository_id":id, "created_at":created, "source_repository_id":source_id,
            "source_repository":source, "source_branch":source_branch,"source_commit":sha,"tree":tree,
            "workflow":workflow,"run":run_id,"attempt":attempt,"job":job["id"],
            "publication":birth["id"],"source_activity":tip["id"]}),
        ))
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn promotion(
    root: &Path,
    config: &units::Config,
    facts: &crate::event_git::EventGit,
    repo: &str,
    event: &str,
    payload: &Value,
    target: &str,
    development: &str,
    before: &str,
    after: &str,
) -> Result<Option<Value>, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let mut access = Transport::new(&root, &config.collection.runner, &config.gather)?;
    let result = (|| {
        access.shared_history(repo, before, after)?;
        let parents = facts.parents(after)?;
        config.promotion_source(
            event,
            payload,
            repo,
            before,
            after,
            &parents,
            |endpoint, paginate| access.api(endpoint, paginate),
        )
    })();
    let dir = config
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("promotion detector evidence directory missing")?;
    let report = json!({"repository":repo,"base":before,"candidate":after,"development":development,"target":target,
        "commands":access.observations,"source":result.as_ref().ok(),"error":result.as_ref().err()});
    let saved = write_file(
        &root,
        &format!("{dir}promotion.json"),
        &serde_json::to_vec(&report).map_err(|e| e.to_string())?,
    );
    let closed = access.storage.close();
    match (result, saved.and(closed)) {
        (Err(error), Err(retention)) => Err(format!("{error}; promotion evidence: {retention}")),
        (Err(error), Ok(())) | (Ok(_), Err(error)) => Err(error),
        (Ok(result), Ok(())) => Ok(result),
    }
}

#[cfg(not(verus_keep_ghost))]
impl units::Config {
    /// Resolve the immutable event using registered branch names and the read-only GitHub API.
    pub fn promotion_source(
        &self,
        event: &str,
        payload: &Value,
        repo: &str,
        before: &str,
        after: &str,
        parents: &[String],
        mut api: impl FnMut(&str, bool) -> Result<Value, String>,
    ) -> Result<Option<Value>, String> {
        let (target, development) = self
            .promotion_branches(event, payload, repo)
            .ok_or("unregistered promotion event")?;
        if event == "pull_request" {
            let pr = &payload["pull_request"];
            let source = pr["head"]["sha"]
                .as_str()
                .ok_or("promotion PR head missing")?;
            let number = pr["number"]
                .as_u64()
                .filter(|n| *n > 0)
                .ok_or("promotion PR number missing")?;
            if crate::event_git::pull_request_base(parents, source) != Some(before) {
                return Err("promotion PR parents differ from the fixed range".into());
            }
            let run = development_check(self, repo, development, source, &mut api)?
                .ok_or("promotion PR source has no successful development check")?;
            return Ok(Some(
                json!({"kind":"pull_request","pull":number,"development":run}),
            ));
        }
        if let Some(run) = development_check(self, repo, development, after, &mut api)? {
            return Ok(Some(json!({"kind":"fast_forward","development":run})));
        }
        let [first, source] = parents else {
            return Err("promotion has no verified development source or delivery merge".into());
        };
        if first != before {
            return Err("promotion range has no verified development source".into());
        }
        let pages = api(
            &format!("repos/{repo}/commits/{after}/pulls?per_page=100"),
            true,
        )?;
        let pr = crate::full::landed_pull(&pages, repo, target, after, Some(source))?;
        if pr["head"]["repo"]["full_name"] != repo || pr["head"]["ref"] != development {
            // A worktree delivery and its original receipt follow the ordinary detector.
            return Ok(None);
        }
        let number = pr["number"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("delivery PR number missing")?;
        let run = development_check(self, repo, development, source, &mut api)?
            .ok_or("delivery merge source has no successful development check")?;
        Ok(Some(
            json!({"kind":"delivery_merge","pull":number,"development":run}),
        ))
    }
}
#[cfg(not(verus_keep_ghost))]
fn development_check(
    config: &units::Config,
    repo: &str,
    development: &str,
    head: &str,
    api: &mut impl FnMut(&str, bool) -> Result<Value, String>,
) -> Result<Option<Value>, String> {
    let workflow = config.run_workflow();
    let name = workflow
        .rsplit('/')
        .next()
        .ok_or("promotion workflow name missing")?;
    let endpoint = format!(
        "repos/{repo}/actions/workflows/{name}/runs?branch={development}&event=push&head_sha={head}&per_page=100"
    );
    let pages = api(&endpoint, true)?;
    let pages = pages
        .as_array()
        .filter(|pages| !pages.is_empty())
        .ok_or("promotion source workflow pages missing")?;
    let mut count = 0;
    let mut selected = None;
    let total = pages[0]["total_count"]
        .as_u64()
        .ok_or("promotion source workflow count missing")?;
    for page in pages {
        let runs = page["workflow_runs"]
            .as_array()
            .ok_or("promotion source workflow runs missing")?;
        if page["total_count"].as_u64() != Some(total) {
            return Err("inconsistent promotion source workflow count".into());
        }
        count += runs.len() as u64;
        if selected.is_none() {
            selected = runs
                .iter()
                .find(|run| run["status"] == "completed" && run["conclusion"] == "success");
        }
    }
    if count != total {
        return Err("incomplete promotion source workflow runs".into());
    }
    let Some(run) = selected else {
        return Ok(None);
    };
    if run["head_sha"] != head
        || run["head_branch"] != development
        || run["repository"]["full_name"] != repo
        || run["head_repository"]["full_name"] != repo
        || run["event"] != "push"
        || run["path"] != workflow
    {
        return Err("accepted promotion source differs from declared development check".into());
    }
    let id = run["id"]
        .as_u64()
        .filter(|n| *n > 0)
        .ok_or("development run ID missing")?;
    let attempt = run["run_attempt"]
        .as_u64()
        .filter(|n| *n > 0)
        .ok_or("development attempt missing")?;
    let pages = api(
        &format!("repos/{repo}/actions/runs/{id}/jobs?filter=all&per_page=100"),
        true,
    )?;
    let name = if config.job_gating.aggregate_name_by_event {
        format!("{} / push", config.collection.name)
    } else {
        config.collection.name.clone()
    };
    let jobs = job_rows(&pages)?;
    let aggregate = checked_job(&jobs, &config.run_job_name(&name), id, head, 1, attempt)?;
    Ok(Some(
        json!({"branch":development,"head":head,"run":id,"attempt":attempt,"workflow":workflow,"aggregate_job":aggregate["id"]}),
    ))
}

#[cfg(not(verus_keep_ghost))]
fn observe_worktree(
    access: &mut Transport<'_>,
    c: &units::Config,
    facts: &crate::event_git::EventGit,
    detection: &crate::gating::Detection,
    payload: &Value,
    dir: &str,
) -> Result<crate::full::OriginObservation, String> {
    let base = detection
        .base
        .as_deref()
        .ok_or("initial inventory cannot supply a branch origin")?;
    let repo = &detection.repository;
    let run = detection.run_id;
    let attempt = detection.run_attempt;
    let metadata = access.api(
        &format!("repos/{repo}/actions/runs/{run}/attempts/{attempt}"),
        false,
    )?;
    parent_run(&metadata, repo, detection, c, attempt)?;
    let observed_at = metadata["run_started_at"]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or("native attempt start time missing")?
        .to_owned();
    let selected = c
        .full_contexts
        .as_ref()
        .and_then(|ctx| ctx.worktree_origin.as_ref())
        .and_then(|input| input.source);
    let (origin, head, mut receipt, pull_admission, retained_updates) =
        match detection.event.as_str() {
            "pull_request" => {
                let pr = &payload["pull_request"];
                let origin = match selected {
                    Some(
                        units::BranchSource::GithubBranchPublication
                        | units::BranchSource::GithubFixedHeadPublication,
                    ) => crate::full::github_pull_publication(repo, pr, &metadata, |args| {
                        access.run(args)
                    })?,
                    None => crate::full::WorktreeOrigin::from_pull_request(
                        pr["body"].as_str().ok_or("missing pull request body")?,
                    )?,
                };
                if pr["head"]["ref"].as_str() != Some(origin.branch_ref.as_str())
                    || pr["head"]["sha"] != detection.event_head
                {
                    return Err("portable origin disagrees with the pull request source".into());
                }
                let receipt = PullOriginReceipt {
                    pull_number: pr["number"]
                        .as_u64()
                        .filter(|n| *n > 0)
                        .ok_or("missing original pull request number")?,
                    repository: repo.clone(),
                    target_ref: pr["base"]["ref"]
                        .as_str()
                        .ok_or("missing PR target")?
                        .into(),
                    head: detection.event_head.clone(),
                    run,
                    attempt,
                    origin: origin.clone(),
                    source_updates: Vec::new(),
                    admission_range: Some(crate::full::AdmissionRange {
                        base: base.to_owned(),
                        candidate: detection.candidate.clone(),
                        observed_at: observed_at.clone(),
                    }),
                };
                (
                    origin,
                    detection.event_head.clone(),
                    Some(receipt),
                    None,
                    Vec::new(),
                )
            }
            "push" => {
                let target = payload["ref"]
                    .as_str()
                    .and_then(|s| s.strip_prefix("refs/heads/"))
                    .ok_or("missing landed target branch")?;
                let parents = facts.parents(&detection.candidate)?;
                let (head, pull) = crate::full::landed_worktree_head(
                    &parents,
                    base,
                    &detection.candidate,
                    repo,
                    target,
                    |endpoint| access.api(endpoint, true),
                )?;
                let receipt = access.merged_origin(
                    repo,
                    c,
                    target,
                    &head,
                    pull,
                    &detection.candidate,
                    &c.gather.download_directory,
                )?;
                let admission = if let Some(range) = receipt.admission_range {
                    if !crate::verified_literals::valid_admission_range(
                        &range.base,
                        &range.candidate,
                        &range.observed_at,
                    ) {
                        return Err("invalid original PR detector admission range".into());
                    }
                    access.shared_history(repo, &receipt.origin.fork_point, &range.base)?;
                    access.shared_history(repo, &range.base, base)?;
                    Some(crate::full::PullAdmission {
                        range,
                        pull_number: receipt.pull_number,
                        head: receipt.head,
                        target_ref: receipt.target_ref,
                        run: receipt.run,
                        attempt: receipt.attempt,
                    })
                } else {
                    None
                };
                (
                    receipt.origin,
                    head,
                    None,
                    admission,
                    receipt.source_updates,
                )
            }
            _ => return Err("unsupported event for automatic worktree origin".into()),
        };
    let descendant = access.ancestry(repo, &origin.source_head, &head)?;
    if !descendant {
        access.shared_history(repo, &origin.fork_point, &head)?;
    }
    access.shared_history(repo, &origin.fork_point, &origin.source_head)?;
    access.shared_history(repo, &origin.fork_point, base)?;
    let mut observation = crate::full::OriginObservation {
        origin,
        observed_at,
        pull_admission,
    };
    let updates = observation.bind_source_history(
        selected,
        base,
        &head,
        descendant,
        receipt.is_none().then_some(retained_updates.as_slice()),
        |args| access.run(args),
    )?;
    if let Some(pr) = &mut receipt {
        pr.source_updates = updates;
        pr.origin = observation.origin.clone();
    }
    if let Some(receipt) = receipt {
        let raw = serde_json::to_vec(&receipt).map_err(|error| error.to_string())?;
        write_file(access.root, &format!("{dir}worktree-origin.json"), &raw)?;
    }
    Ok(observation)
}

#[cfg(not(verus_keep_ghost))]
fn parent_run(
    run: &Value,
    repository: &str,
    d: &super::gating::Detection,
    c: &units::Config,
    attempt: u64,
) -> Result<(), String> {
    if !run_attempt_matches(
        run["id"].as_u64(),
        run["run_attempt"].as_u64(),
        d.run_id,
        attempt,
    ) || run["head_sha"] != d.event_head
        || run["event"] != d.event
        || run["path"] != c.run_workflow()
        || run["repository"]["full_name"] != repository
    {
        return Err("parent run/repository/event/source/attempt mismatch".into());
    }
    // The aggregate is currently running. Waiting for parent completion would wait on itself.
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn job_rows(pages: &Value) -> Result<Vec<&Value>, String> {
    let mut rows = Vec::new();
    for page in pages.as_array().ok_or("job pages missing")? {
        rows.extend(page["jobs"].as_array().ok_or("job list missing")?);
    }
    Ok(rows)
}

#[cfg(not(verus_keep_ghost))]
fn checked_job<'a>(
    jobs: &[&'a Value],
    name: &str,
    run: u64,
    head: &str,
    earliest: u64,
    parent_attempt: u64,
) -> Result<&'a Value, String> {
    let detector: Vec<_> = jobs.iter().filter(|j| j["name"] == name).collect();
    let attempts: Vec<_> = detector.iter().map(|j| j["run_attempt"].as_u64()).collect();
    let latest = match latest_attempt(&attempts) {
        LatestAttempt::Missing => return Err("registered job API execution missing".into()),
        LatestAttempt::Ambiguous => {
            return Err("latest registered job execution did not uniquely succeed".into());
        }
        LatestAttempt::Selected(index) => detector[index],
    };
    if !execution_identity(
        latest["run_id"].as_u64(),
        run,
        latest["head_sha"].as_str(),
        head,
        latest["id"].as_u64(),
        latest["run_attempt"].as_u64(),
        earliest,
        parent_attempt,
    ) || !matches!(
        crate::verified_literals::native_job_state(
            latest["status"].as_str(),
            latest["conclusion"].as_str(),
            None,
            None,
        ),
        crate::verified_literals::NativeJobState::Succeeded
    ) {
        return Err("latest registered job execution did not uniquely succeed".into());
    }
    Ok(latest)
}
#[cfg(not(verus_keep_ghost))]
fn parent_units(
    root: &Path,
    c: &units::Config,
    repository: &str,
    context: &Value,
    d: &super::gating::Detection,
    transport: &mut Transport<'_>,
) -> Result<BTreeMap<String, Value>, String> {
    let needs: Value = decode(
        std::env::var(super::gating::NEEDS_ENV)
            .map_err(|_| "aggregate needs missing")?
            .as_bytes(),
    )?;
    super::gating::validate_statuses(c, d, &needs)?;
    if d.repository != repository {
        return Err("detection repository mismatch".into());
    }
    let requirements =
        super::gating::requirements(root, c, d.base.clone(), d.candidate.clone(), d.initial)?;
    if requirements["required_units"] != json!(d.required_units)
        || crate::value_digest(&requirements["global_selected"])? != d.selection_sha256
        || requirements["changed_paths"]
            .as_array()
            .ok_or("complete delta missing")?
            .len()
            != d.changed_paths_count
    {
        return Err("aggregate obligations disagree with fixed detection".into());
    }
    let native: super::gating::NativeRun = serde_json::from_value(context["native_run"].clone())
        .map_err(|e| format!("native parent binding missing: {e}"))?;
    if native != super::gating::native_run(None)?
        || native.run_id != d.run_id
        || native.repository != d.repository
        || native.run_attempt < d.run_attempt
    {
        return Err("aggregate parent run/attempt binding mismatch".into());
    }
    let run = transport.api(
        &format!("repos/{repository}/actions/runs/{}", d.run_id),
        false,
    )?;
    parent_run(&run, repository, d, c, native.run_attempt)?;
    let pages = transport.api(
        &format!(
            "repos/{repository}/actions/runs/{}/jobs?filter=all&per_page=100",
            d.run_id
        ),
        true,
    )?;
    let jobs = job_rows(&pages)?;
    checked_job(
        &jobs,
        &c.run_job_name("Detect registered DELTA"),
        d.run_id,
        &d.event_head,
        d.run_attempt,
        native.run_attempt,
    )?;
    let mut completed = BTreeMap::new();
    for (unit, workflow) in &c.units {
        // needs already binds every nonrequired skip. Only selected jobs need
        // execution metadata and artifacts; skipped jobs need no API row.
        if !d.required_units.contains(unit) {
            continue;
        }
        // Independent job retries keep successful prerequisites' original attempts.
        // Choose the last actual execution inside this exact parent run, never another run.
        let job_name = c.run_job_name(&workflow.name);
        let relevant: Vec<_> = jobs.iter().filter(|job| job["name"] == job_name).collect();
        let mut attempts = Vec::with_capacity(relevant.len());
        for job in &relevant {
            let attempt = job["run_attempt"].as_u64();
            if !execution_identity(
                job["run_id"].as_u64(),
                d.run_id,
                job["head_sha"].as_str(),
                &d.event_head,
                job["id"].as_u64(),
                attempt,
                1,
                native.run_attempt,
            ) {
                return Err(format!("unit {unit} job run/attempt identity malformed"));
            }
            attempts.push(attempt);
        }
        let index = match latest_attempt(&attempts) {
            LatestAttempt::Missing => {
                return Err(format!("unit {unit} job missing in parent history"));
            }
            LatestAttempt::Ambiguous => {
                return Err(format!(
                    "unit {unit} latest native execution did not uniquely succeed"
                ));
            }
            LatestAttempt::Selected(index) => index,
        };
        let latest_attempt = attempts[index].ok_or("selected native job attempt missing")?;
        let latest = super::gating::completed_native_job(relevant[index], |id| {
            transport.api(&format!("repos/{repository}/actions/jobs/{id}"), false)
        })
        .map_err(|error| format!("unit {unit} {error}"))?;
        // API attempts can describe carried jobs. needs outputs bind the actual
        // producer; API latest status remains a separate necessary predicate.
        let production: super::gating::Production = decode(
            needs[super::gating::job_id(unit)]["outputs"]["production"]
                .as_str()
                .ok_or("original unit production output missing")?
                .as_bytes(),
        )?;
        let p = &production.native_run;
        if production.schema != "chrono-ci-production/v1"
            || p.repository != repository
            || p.run_id != d.run_id
            || p.job != super::gating::job_id(unit)
            || !original_attempt(d.run_attempt, p.run_attempt, latest_attempt)
            || !original_field(
                Some(&production.artifact),
                &format!("chrono-unit-{unit}-{}-{}", p.run_id, p.run_attempt),
            )
            || !crate::codec::is_digest(&production.context_sha256)
            || !crate::codec::is_digest(&production.report_sha256)
        {
            return Err(format!("unit {unit} original producer binding invalid"));
        }
        let mut binding = run.clone();
        binding["conclusion"] = latest["conclusion"].clone();
        binding["unit_job_id"] = latest["id"].clone();
        binding["run_attempt"] = json!(p.run_attempt);
        binding["latest_job_attempt"] = json!(latest_attempt);
        binding["production"] = json!(production);
        completed.insert(unit.clone(), binding);
    }
    Ok(completed)
}

#[cfg(not(verus_keep_ghost))]
fn detector_inputs(
    c: &units::Config,
    d: &super::gating::Detection,
    original: &crate::preparation::Original,
    originals: &mut GatherOriginals,
    limit: u64,
    transport: &mut Transport<'_>,
) -> Result<(Value, BTreeMap<String, std::path::PathBuf>), String> {
    let directory = c
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("detector evidence directory missing")?;
    let member = original
        .path
        .strip_prefix(directory)
        .ok_or("detector original outside upload directory")?;
    let (id, attempt, repository) = (d.run_id, d.run_attempt, &d.repository);
    // A carried detector can appear in a later jobs listing. Its output identifies the upload.
    let artifact = format!("chrono-detector-evidence-{id}-{attempt}");
    transport.begin_artifact()?;
    let pages = transport.api(
        &format!("repos/{repository}/actions/runs/{id}/artifacts?per_page=100"),
        true,
    )?;
    Transport::artifact_metadata(&pages, id, repository, &artifact, &d.event_head)?;
    let destination = transport.gather_artifact(
        originals,
        repository,
        id,
        &artifact,
        &format!("detect/{id}/{attempt}"),
        |_, _| Ok(()),
    )?;
    let manifest: String = transport.storage.call(json!({
        "operation":"read-bounded-text", "path":format!("{destination}/{member}"), "limit":limit
    }))?;
    let source = super::native_inputs::detector_composition_source(
        original,
        &manifest,
        &json!({
            "source_directory":directory,"directory":format!("{destination}/")
        }),
    )?;
    let files =
        super::native_inputs::shared_detector_files(transport.root, &d.shared_blobs, &source)?;
    transport
        .acquisition
        .as_ref()
        .ok_or("artifact budget missing")?
        .remaining()?;
    transport.acquisition = None;
    Ok((source, files))
}

#[cfg(not(verus_keep_ghost))]
pub fn gathered_unit(
    unit: &str,
    run: &Value,
    revision: &str,
    source: &[u8],
    report_sha256: &str,
) -> Result<Value, String> {
    let production = &run["production"];
    if !original_field(production["report_sha256"].as_str(), report_sha256) {
        return Err(format!(
            "unit {unit} manifest digest differs from production"
        ));
    }
    // A carried job has a new GitHub identity but still consumes the original upload.
    Ok(json!({
        "unit": unit,
        "run": run["id"],
        "attempt": run["run_attempt"],
        "artifact": production["artifact"],
        "report_sha256": report_sha256,
        "latest_job_attempt": run["latest_job_attempt"],
        "job_id": run["unit_job_id"],
        "conclusion": run["conclusion"],
        "workflow_source_revision": revision,
        "workflow_sha256": sha256(source)
    }))
}

#[cfg(not(verus_keep_ghost))]
fn inner(
    root: &Path,
    path: &str,
    c: &units::Config,
    repository: &str,
    transport: &mut Transport<'_>,
    originals: &mut GatherOriginals,
) -> Result<Value, String> {
    units::generate(root, path, c, true)?;
    let context: Value = decode(
        &fs::read(no_symlink_parents(root, &c.collection.context_path)?)
            .map_err(|e| e.to_string())?,
    )?;
    let candidate = context["candidate"]
        .as_str()
        .filter(|v| full_oid(v))
        .ok_or("fixed collection candidate missing")?;
    let event_head = context["event_head"]
        .as_str()
        .filter(|v| full_oid(v))
        .ok_or("fixed event head missing")?;
    let event = context["event"]
        .as_str()
        .ok_or("collection event missing")?;
    if !matches!(event, "push" | "pull_request") {
        return Err("automatic gathering requires push/pull_request; manual unit checks use explicit collection manifests".into());
    }
    if context["scope"] != json!(c.scope(None))
        || context["provider_sha256"] != file_identity(&root.join(path))?.0
    {
        return Err(
            "collection context does not bind current provider and collection scope".into(),
        );
    }
    let registered = units::profile(root, c)?.units;
    if context["check_config_sha256"] != file_identity(&root.join(&c.collection.check_config))?.0 {
        return Err("collection check profile changed".into());
    }
    let canonical = vec![
        c.collection.runner.clone(),
        "check".into(),
        "--collect".into(),
    ];
    if context["canonical_argv"] != json!(canonical) {
        return Err("collection command context mismatch".into());
    }
    let retained_streams = if c.schema == units::SCHEMA {
        units::scoped_profile(root, c)?.retained_reference
    } else {
        false
    };
    let d: super::gating::Detection = serde_json::from_value(context["detection"].clone())
        .map_err(|e| format!("fixed detection missing: {e}"))?;
    let completed = parent_units(root, c, repository, &context, &d, transport)?;
    let detector_original = super::gating::detector_input_original(c, &d)?;
    let retained_inputs = super::native_inputs::registered_output(c);
    let report_limit = if retained_inputs.is_some() {
        crate::runtime_session::Session::selected_config(
            root,
            &c.collection.runner,
            &c.collection.check_config,
        )?["execution_units"]["collection_limits"]["report_bytes"]
            .as_u64()
            .ok_or("full report bound missing")?
    } else {
        0
    };
    let mut sources = Vec::new();
    let mut native_pairs = Vec::new();
    let mut cross_platform = false;
    let mut reports = vec![];
    let mut identities = vec![];
    let mut shared_files = BTreeMap::new();
    if let Some(original) = detector_original {
        let (detector_source, files) =
            detector_inputs(c, &d, original, originals, report_limit, transport)?;
        if d.required_units.is_empty() {
            sources.push(detector_source);
        } else {
            shared_files = files;
        }
    }
    // Parent jobs share a completed artifact inventory and immutable workflow
    // revision. Reuse those observations only within this one acquisition.
    let mut parent_artifacts = None;
    let mut workflow_source = None;
    for (unit, run) in completed {
        let id = run["id"].as_u64().ok_or("unit run ID missing")?;
        let attempt = run["run_attempt"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("unit run attempt missing")?;
        let w = &c.units[&unit];
        let artifact = run["production"]["artifact"]
            .as_str()
            .ok_or("original artifact name missing")?
            .to_owned();
        transport.begin_artifact()?;
        if parent_artifacts.is_none() {
            parent_artifacts = Some(transport.api(
                &format!("repos/{repository}/actions/runs/{id}/artifacts?per_page=100"),
                true,
            )?);
        }
        Transport::artifact_metadata(
            parent_artifacts.as_ref().unwrap(),
            id,
            repository,
            &artifact,
            event_head,
        )?;
        let destination = transport.gather_artifact(
            originals,
            repository,
            id,
            &artifact,
            &format!("{unit}/{id}/{attempt}"),
            |root, destination| {
                super::native_inputs::restore_shared_files(
                    root,
                    destination,
                    &run["production"],
                    &shared_files,
                )
            },
        )?;
        let downloaded = |input: &str| -> Result<String, String> {
            let relative = input
                .strip_prefix(&w.artifact_directory)
                .ok_or("report/context outside uploaded unit artifacts")?;
            relative_path(relative)?;
            Ok(format!("{destination}/{relative}"))
        };
        if !original_field(
            run["production"]["context_sha256"].as_str(),
            &file_identity(&no_symlink_parents(root, &downloaded(&w.context_path)?)?)?.0,
        ) || !original_field(
            run["production"]["report_sha256"].as_str(),
            &file_identity(&no_symlink_parents(
                root,
                &downloaded(&registered[&unit].report_path)?,
            )?)?
            .0,
        ) {
            return Err(format!(
                "unit {unit} artifact differs from original production output"
            ));
        }
        if retained_streams {
            let budget = transport
                .acquisition
                .as_ref()
                .ok_or("artifact budget missing")?;
            let digest = &run["production"]["report_sha256"];
            let query = json!({"operation":"unit-originals","profile_sha256":context["check_config_sha256"],
                "unit":unit,"report":{"path":registered[&unit].report_path,"sha256":digest},
                "transport":{"source_directory":w.artifact_directory,"directory":format!("{destination}/")}});
            let receipt = super::requirements::request(root, c, query, Some(budget.remaining()?))?;
            if receipt["unit"] != unit || receipt["report_sha256"] != *digest {
                return Err(format!("unit {unit} original report receipt mismatch"));
            }
            budget.remaining()?;
        }
        let unit_context: Value = decode(
            &fs::read(no_symlink_parents(root, &downloaded(&w.context_path)?)?)
                .map_err(|e| e.to_string())?,
        )?;
        let scope = c.scope(Some(&unit));
        let expected = vec![
            c.collection.runner.clone(),
            "check".into(),
            "--unit".into(),
            unit.clone(),
        ];
        if [
            "event",
            "base",
            "candidate",
            "event_head",
            "initial",
            "provider_sha256",
            "check_config_sha256",
        ]
        .iter()
        .any(|k| unit_context[*k] != context[*k])
            || unit_context["scope"] != json!(scope)
            || unit_context["canonical_argv"] != json!(expected)
        {
            return Err(format!(
                "unit {unit} context disagrees with fixed collection inputs"
            ));
        }
        if unit_context["detection"] != context["detection"]
            || unit_context["workflow_source_revision"] != context["workflow_source_revision"]
        {
            return Err(format!(
                "unit {unit} parent run/attempt/source detection mismatch"
            ));
        }
        let native: super::gating::NativeRun =
            serde_json::from_value(unit_context["native_run"].clone())
                .map_err(|e| format!("unit native run missing: {e}"))?;
        if native.repository != repository
            || native.run_id != id
            || native.run_attempt != attempt
            || native.job != super::gating::job_id(&unit)
        {
            return Err(format!("unit {unit} artifact run/attempt/job mismatch"));
        }
        let workflow_path = &c.collection.workflow_path;
        let revision = unit_context["workflow_source_revision"]
            .as_str()
            .filter(|v| full_oid(v))
            .ok_or("workflow source revision missing")?;
        let source_args = [
            "api".into(),
            format!(
                "repos/{repository}/contents/{}?ref={revision}",
                workflow_path
            ),
            "--header".into(),
            "Accept: application/vnd.github.raw".into(),
        ];
        if workflow_source.is_none() {
            let source = transport.run(&source_args)?;
            if source != fs::read(root.join(workflow_path)).map_err(|e| e.to_string())? {
                return Err(format!("unit {unit} executed a different workflow source"));
            }
            workflow_source = Some(source);
        }
        let source = workflow_source.as_ref().unwrap();
        let report_path = downloaded(&registered[&unit].report_path)?;
        let report_sha256 = file_identity(&no_symlink_parents(root, &report_path)?)?.0;
        let identity = gathered_unit(&unit, &run, revision, source, &report_sha256)?;
        let mut input = json!({"unit":unit,"path":report_path,"sha256":report_sha256,
            "runner_sha256":unit_context["executables"]["runner_sha256"],"judge_sha256":unit_context["executables"]["judge_sha256"],
            "artifacts":{"source_directory":w.artifact_directory,"directory":format!("{destination}/")}});
        if c.schema == units::FULL_SCHEMA {
            let collection_pins = &context["executables"]["judges"];
            let unit_pins = &unit_context["executables"]["judges"];
            if unit_context["full_context"]["semantic_digest"]
                != context["full_context"]["semantic_digest"]
            {
                return Err("full unit context differs from collection".into());
            }
            if let Some(config_path) = &w.judge_config {
                let facts = super::event_git::EventGit::new(root, &c.collection, candidate)?;
                crate::full::verify_unit_judges(
                    config_path,
                    &c.collection.check_config,
                    &unit_context,
                    collection_pins,
                    |path| facts.blob(candidate, path),
                )?;
                facts.close()?;
            } else if unit_pins != collection_pins {
                return Err("full unit context/seven-judge binding differs from collection".into());
            }
            if let Some(pair_path) = retained_inputs {
                let raw: String = transport.storage.call(json!({
                    "operation":"read-bounded-text", "path":report_path, "limit":report_limit
                }))?;
                if !original_field(
                    run["production"]["report_sha256"].as_str(),
                    &sha256(raw.as_bytes()),
                ) {
                    return Err(format!(
                        "unit {unit} report changed during input acquisition"
                    ));
                }
                let report: Value = decode(raw.as_bytes())?;
                let mut source = super::native_inputs::composition_source(
                    pair_path,
                    &report,
                    &input["artifacts"],
                )
                .map_err(|error| format!("unit {unit}: {error}"))?;
                source["unit_job"] = json!({"unit": unit, "job": native.job});
                if w.judge_config.is_some() {
                    let selection = &unit_context["git_facts"]["selection"];
                    if selection["platform"] != context["git_facts"]["selection"]["platform"] {
                        cross_platform = true;
                        let original: String = transport.storage.call(json!({
                            "operation":"read-original", "original":source["pair"],
                            "transport":source["transport"],"artifacts":source["artifacts"]
                        }))?;
                        if source["pair"]["sha256"] != sha256(original.as_bytes()) {
                            return Err(format!("unit {unit} native input pair changed"));
                        }
                        let facts =
                            super::event_git::EventGit::new(root, &c.collection, candidate)?;
                        crate::full::verify_native_pair(
                            &decode(original.as_bytes())?,
                            &c.collection.check_config,
                            &unit_context["git_facts"],
                            d.base.as_deref().ok_or("native pair has no base")?,
                            candidate,
                            |endpoint, path| facts.blob(endpoint, path),
                        )?;
                        facts.close()?;
                    }
                }
                native_pairs.push(json!({"unit":unit, "job":native.job,
                    "report":{"path":report_path,"sha256":input["sha256"]},
                    "pair":source["pair"], "transport":source["transport"],
                    "selection":unit_context["git_facts"]["selection"]}));
                sources.push(source);
            }
        }
        if input["artifacts"].is_null() {
            input.as_object_mut().unwrap().remove("artifacts");
        }
        reports.push(input);
        transport
            .acquisition
            .as_ref()
            .ok_or("artifact budget missing")?
            .remaining()?;
        identities.push(identity);
    }
    if !identities.is_empty() {
        let fresh = transport.api(
            &format!("repos/{repository}/actions/runs/{}", d.run_id),
            false,
        )?;
        parent_run(
            &fresh,
            repository,
            &d,
            c,
            context["native_run"]["run_attempt"]
                .as_u64()
                .ok_or("parent attempt missing")?,
        )?;
        transport
            .acquisition
            .as_ref()
            .ok_or("artifact budget missing")?
            .remaining()?;
        transport.acquisition = None;
    }
    if identities.iter().any(|i| i["conclusion"] != "success") {
        return Err(format!(
            "native unit workflow failed; original downloaded reports retained: {}",
            json!(identities)
        ));
    }
    let input_composition = if cross_platform {
        Some(super::native_inputs::capture_collection(root, c, &context)?)
    } else {
        retained_inputs
            .map(|_| super::native_inputs::compose_collection(root, c, &context, sources))
            .transpose()?
    };
    let manifest = json!({"schema":if c.schema==units::FULL_SCHEMA {"chrono-full-collection/v1"}else{"chrono-ci-collection/v1"},"reports":reports});
    let manifest_path = no_symlink_parents(root, &c.gather.manifest_path)?;
    write_file(
        root,
        &c.gather.manifest_path,
        &serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?,
    )?;
    let mut retained = crate::preparation::Originals::open(root, &c.collection.runner)?;
    let manifest_original = json!(retained.retain(
        &format!("{}preparation/", c.collection.artifact_directory),
        "manifest",
        &fs::read(&manifest_path).map_err(|e| e.to_string())?
    )?);
    retained.close()?;
    let mut result = json!({
        "status": "gathered-unjudged", "base": context["base"], "candidate": candidate,
        "run_attempt": context["native_run"]["run_attempt"], "units": identities,
        "manifest_path": c.gather.manifest_path,
        "manifest_sha256": file_identity(&manifest_path)?.0, "manifest_original": manifest_original
    });
    if cross_platform {
        result["native_input_sources"] = json!(native_pairs);
    }
    if let Some(composition) = input_composition {
        result["input_composition"] = json!(composition);
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn gather(
    root: &Path,
    path: &str,
    c: &units::Config,
    repository: &str,
) -> Result<String, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let root = root.as_path();
    units::validate(c)?;
    let parts: Vec<_> = repository.split('/').collect();
    if parts.len() != 2 || parts.iter().any(|p| !crate::units::valid_id(p)) {
        return Err("repository must be explicit owner/name".into());
    }
    let mut transport = Transport::new(root, &c.collection.runner, &c.gather)?;
    let mut originals = GatherOriginals::default();
    let result = inner(root, path, c, repository, &mut transport, &mut originals);
    let mut report = json!({"schema":"chrono-ci-gather/v1","repository":repository,"result":result.as_ref().ok(),"error":result.as_ref().err(),"storage_error":originals.storage_error,"processes":transport.observations});
    let mut retained = crate::preparation::Originals::open(root, &c.collection.runner)?;
    let gather_original = retained
        .retain(
            &format!("{}preparation/", c.collection.artifact_directory),
            "native-gather",
            &serde_json::to_vec(&report).map_err(|e| e.to_string())?,
        )?
        .path;
    retained.close()?;
    report["retained_report"] = json!(gather_original);
    if result.is_err() && transport.storage.adopted()? {
        transport
            .storage
            .publication::<()>(json!({"kind":"retain-diagnostic","path":gather_original}))?;
    }
    transport.storage.publication::<()>(json!({"kind":"reference","slot":c.gather.report_path,"path":gather_original,"inputs":originals.paths}))?;
    write_file(
        root,
        &c.gather.report_path,
        &serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
    )?;
    transport.storage.publication::<()>(
        json!({"kind":"settle","slot":c.gather.report_path,"path":gather_original}),
    )?;
    if let Err(error) = result {
        return Err(format!("{error}; original gather: {gather_original}"));
    }
    Ok(serde_json::to_string(&report).map_err(|e| e.to_string())? + "\n")
}
