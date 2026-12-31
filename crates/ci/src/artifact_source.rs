//! Read archives published by a successful job on protected GitHub branch history.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) open spec fn unreserved(b: u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122
        || b == 45 || b == 46 || b == 95 || b == 126
}

pub(crate) open spec fn upper_hex(n: int) -> char {
    if n < 10 { ((48 + n) as u8) as char } else { ((55 + n) as u8) as char }
}

fn hex_char(n: u8) -> (digit: char)
    requires n < 16,
    ensures digit == upper_hex(n as int),
{
    if n < 10 { (b'0' + n) as char } else { (b'A' + (n - 10)) as char }
}

pub(crate) open spec fn encoded_prefix(bytes: Seq<u8>, end: int) -> Seq<char>
    decreases end,
{
    if end <= 0 { Seq::empty() } else {
        let prefix = encoded_prefix(bytes, end - 1);
        let b = bytes[end - 1];
        if unreserved(b) { prefix.push(b as char) } else {
            prefix.push('%').push(upper_hex(b as int / 16)).push(upper_hex(b as int % 16))
        }
    }
}

/// Encode one GitHub path segment or one query value, byte by byte.
pub(crate) fn encode(value: &str) -> (out: String)
    ensures out@ == encoded_prefix(value.spec_bytes(), value.spec_bytes().len() as int),
{
    let bytes = value.as_bytes();
    let mut out = String::new();
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), out@ == encoded_prefix(bytes@, i as int),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if (b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z')
            || b == b'-' || b == b'.' || b == b'_' || b == b'~' {
            out.push(b as char);
        } else {
            out.push('%');
            out.push(hex_char(b / 16));
            out.push(hex_char(b % 16));
        }
        i += 1;
    }
    out
}

pub fn one_worker() -> (n:usize)
    ensures n == 1,
{ 1 }

pub fn limits(request:u64, workers:usize, timeout:u64, metadata:usize, archive:u64) -> (ok:bool)
    ensures ok == (request > 0 && 1 <= workers <= 4 && timeout > 0 && 0 < metadata <= 67108864 && archive <= 67108864),
{
    request > 0 && workers > 0 && workers <= 4 && timeout > 0 && metadata > 0 && metadata <= 67108864 && archive <= 67108864
}

pub fn same_origin(artifact:bool,expired:bool,branch:bool,repo:u64,head:u64,expected:u64,
        commit:bool,digest:bool) -> (ok:bool)
    ensures ok == (artifact && !expired && branch && repo == expected && head == expected && commit && digest),
{
    artifact && !expired && branch && repo == expected && head == expected && commit && digest
}

pub fn batch_width(workers:usize, max:usize, used:usize) -> (width:usize)
    ensures width <= workers, used >= max ==> width == 0,
        used < max ==> used + width <= max && (width == workers || width + used == max),
{
    if used >= max { 0 } else if workers < max-used { workers } else { max-used }
}

pub fn fits_artifact(size: u64, single: u64, used: u64, budget: u64) -> (ok: bool)
    ensures ok == (0 < size <= single && used as int + size <= budget),
{
    size > 0 && size <= single && used <= budget && size <= budget-used
}

pub fn reserve_artifact(size: u64, single: u64, reserved: u64, budget: u64) -> (next: Option<u64>)
    ensures
        next.is_some() == (0 < size <= single && reserved as int + size <= budget),
        next matches Some(value) ==> value as int == reserved as int + size && value <= budget,
{
    if fits_artifact(size, single, reserved, budget) { Some(reserved + size) } else { None }
}

pub fn published_job(run: u64, attempt: u64, job_run: Option<u64>, job_attempt: Option<u64>,
                     same_commit: bool, selected: bool, completed: bool, uploaded: bool) -> (ok: bool)
    ensures ok == (job_run == Some(run) && job_attempt == Some(attempt) && same_commit
                && selected && completed && uploaded),
{
    job_run == Some(run) && job_attempt == Some(attempt) && same_commit && selected && completed && uploaded
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{encode, fits_artifact, one_worker, published_job, reserve_artifact};
    use crate::verified_literals::hex_at_width as hex;
    use crate::{files, observed};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs, io,
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        repository: String,
        repository_id: u64,
        artifact: String,
        branches: BTreeSet<String>,
        workflow: String,
        job: String,
        step: String,
        timeout_ms: u64,
        request_timeout_ms: u64,
        metadata_bytes: usize,
        archive_bytes: u64,
        total_bytes: u64,
        max_candidates: usize,
        #[serde(default = "one_worker")]
        provenance_workers: usize,
    }

    struct Api<'a> {
        request: &'a Request,
        runner: PathBuf,
        executable: PathBuf,
        digest: String,
        deadline: Instant,
        tips: BTreeMap<String, Option<String>>,
    }

    impl<'a> Api<'a> {
        // verus-boundary cc68c3a5d9c15dbf763025ab58fa01a690d4372c5ef2f49efc45f19ecc434520 Resolves gh and runner identities and the monotonic deadline after identifier and limits checks.
        fn new(request: &'a Request) -> Result<Self> {
            let (owner, repo) = request
                .repository
                .split_once('/')
                .ok_or("expected OWNER/REPO")?;
            let segment = |s: &str| {
                s != "." && s != ".." && crate::verified_literals::identifier(s.as_bytes(), false)
            };
            if !segment(owner)
                || !segment(repo)
                || request.artifact.is_empty()
                || !super::limits(
                    request.request_timeout_ms,
                    request.provenance_workers,
                    request.timeout_ms,
                    request.metadata_bytes,
                    request.archive_bytes,
                )
            {
                return Err("invalid GitHub repository, artifact name or request limits".into());
            }
            let root = Path::new(".");
            let executable = files::resolve_program(root, "gh", None)?;
            let runner = files::resolve_program(root, "chrono-harness", None)?;
            let (digest, _) = files::file_identity(&executable)?;
            let deadline = Instant::now()
                .checked_add(Duration::from_millis(request.timeout_ms))
                .ok_or("invalid artifact deadline")?;
            Ok(Self {
                request,
                runner,
                executable,
                digest,
                deadline,
                tips: BTreeMap::new(),
            })
        }

        // verus-boundary 339ac341e5f0564284cc373d144f4f51909d41d8d31d1c825dee4df9c2a207aa Captures a bounded gh process under the remaining deadline and propagates stream or exit errors.
        fn read(&self, path: String, limit: usize) -> Result<Vec<u8>> {
            let left = self
                .deadline
                .checked_duration_since(Instant::now())
                .ok_or("GitHub artifact lookup expired")?;
            let timeout = left.min(Duration::from_millis(self.request.request_timeout_ms));
            let endpoint = format!("repos/{}/{}", self.request.repository, path);
            let spec = observed::CommandSpec {
                program: self
                    .executable
                    .to_str()
                    .ok_or("non-UTF-8 gh path")?
                    .to_owned(),
                args: vec!["api".into(), endpoint],
                env: env::vars_os()
                    .filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
                    .collect(),
                timeout_seconds: timeout.as_secs().saturating_add(1),
                output_limit_bytes: limit,
            };
            let result = observed::run(
                Path::new("."),
                &self.runner,
                &spec,
                &[],
                &self.digest,
                timeout,
            )?;
            if let Some(error) = result.capture_error() {
                return Err(error.to_owned().into());
            }
            if result.exit_code != 0 {
                return Err(format!("GitHub artifact read exited {}", result.exit_code).into());
            }
            Ok(result.stdout_bytes)
        }
        // verus-boundary fd28d447f31feaf3696b1e10a83ee6b89b3e7cdc094b3dfd23d275a10af93037 Parses the bounded API response with serde_json.
        fn document(&self, path: String) -> Result<Value> {
            Ok(serde_json::from_slice(
                &self.read(path, self.request.metadata_bytes)?,
            )?)
        }
        // verus-boundary 96816df4aa4ef660a76f71579350f1f8fa7be6a172ad6a228c66009f5e7af97a Caches observed protected GitHub branch OIDs by branch name.
        fn protected_tip(&mut self, branch: &str) -> Result<Option<String>> {
            if let Some(tip) = self.tips.get(branch) {
                return Ok(tip.clone());
            }
            let observed = self.document(format!("branches/{}", encode(branch)))?;
            let tip = if observed["name"] == branch && observed["protected"] == true {
                Some(
                    observed["commit"]["sha"]
                        .as_str()
                        .filter(|s| hex(s, 40))
                        .ok_or("invalid protected commit")?
                        .to_owned(),
                )
            } else {
                None
            };
            self.tips.insert(branch.into(), tip.clone());
            Ok(tip)
        }

        // verus-boundary c8bfc951a971092d0861710a4a9835d66c0df682dd5946c63ec3532261118c7d Reads run, history and job records for require_all and published_job, retaining the successful uploader identity.
        fn origin(&self, src: &Source, tip: &str) -> Result<Option<Producer>> {
            let id = src.id;
            let run = self.document(format!("actions/runs/{id}"))?;
            let matches = crate::verified_literals::require_all(
                &[
                    run["id"] == id,
                    run["repository"]["id"] == self.request.repository_id,
                    run["head_repository"]["id"] == self.request.repository_id,
                    run["head_sha"] == src.head_sha,
                    run["head_branch"] == src.head_branch,
                    run["event"] == "push",
                    run["path"] == self.request.workflow,
                    completed(&run),
                ],
                "run identity",
            )
            .is_ok();
            if !matches {
                return Ok(None);
            }
            let history = tip == src.head_sha
                || self.document(format!(
                    "compare/{}...{tip}?per_page=1&page=2",
                    src.head_sha
                ))?["status"]
                    == "ahead";
            if !history {
                return Ok(None);
            }
            let attempt = run["run_attempt"].as_u64().ok_or("missing run attempt")?;
            let page = self.document(format!(
                "actions/runs/{id}/attempts/{attempt}/jobs?per_page=100"
            ))?;
            for job in page["jobs"].as_array().ok_or("missing workflow jobs")? {
                let uploaded = job["steps"].as_array().is_some_and(|steps| {
                    steps
                        .iter()
                        .any(|s| s["name"] == self.request.step && s["conclusion"] == "success")
                });
                if published_job(
                    id,
                    attempt,
                    job["run_id"].as_u64(),
                    job["run_attempt"].as_u64(),
                    job["head_sha"] == src.head_sha,
                    job["name"] == self.request.job,
                    completed(job),
                    uploaded,
                ) {
                    return Ok(Some(Producer {
                        repository_id: src.repository_id,
                        run_id: id,
                        attempt,
                        sha: src.head_sha.clone(),
                        branch: src.head_branch.clone(),
                    }));
                }
            }
            Ok(None)
        }
    }

    // verus-boundary 8babb213431d931143ac496bb2561cc310c97abdf073ffcb5d0ebd6f014d09c4 Project the GitHub status and, on demand, conclusion from a JSON object.
    fn completed(row: &Value) -> bool {
        crate::verified_literals::completed_successfully(row["status"].as_str(), || {
            row["conclusion"].as_str()
        })
    }

    #[derive(Deserialize)]
    struct Source {
        id: u64,
        repository_id: u64,
        head_repository_id: u64,
        head_sha: String,
        head_branch: String,
    }
    #[derive(Deserialize)]
    struct Artifact {
        id: u64,
        name: String,
        expired: bool,
        digest: String,
        size_in_bytes: u64,
        workflow_run: Source,
    }
    #[derive(Serialize)]
    struct Producer {
        repository_id: u64,
        run_id: u64,
        attempt: u64,
        sha: String,
        branch: String,
    }

    impl Artifact {
        // verus-boundary 56997a508ca24c0a9d51eff9fdec1ec35093156933ee29c6908f9aada37922de Decodes the archive digest and request membership for same_origin.
        fn eligible(&self, request: &Request) -> bool {
            let src = &self.workflow_run;
            super::same_origin(
                self.name == request.artifact,
                self.expired,
                request.branches.contains(&src.head_branch),
                src.repository_id,
                src.head_repository_id,
                request.repository_id,
                hex(&src.head_sha, 40),
                self.digest
                    .strip_prefix("sha256:")
                    .is_some_and(|s| hex(s, 64)),
            )
        }
    }

    // verus-boundary 376def909d01880c247eaf37eef428f407e830aa51016ba823e1c6099ed5b1c5 Joins scoped provenance threads in input order and retains each API error.
    fn verified_origins(
        api: &mut Api<'_>,
        batch: &[Artifact],
    ) -> Result<Vec<std::result::Result<Option<Producer>, String>>> {
        let tips = batch
            .iter()
            .map(|item| {
                api.protected_tip(&item.workflow_run.head_branch)
                    .map_err(|e| e.to_string())
            })
            .collect::<Vec<_>>();
        let api = &*api;
        std::thread::scope(|scope| {
            let handles = batch
                .iter()
                .zip(tips)
                .map(|(item, tip)| {
                    scope.spawn(move || match tip? {
                        Some(tip) => api
                            .origin(&item.workflow_run, &tip)
                            .map_err(|e| e.to_string()),
                        None => Ok(None),
                    })
                })
                .collect::<Vec<_>>();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .map_err(|_| "artifact provenance worker failed".into())
                })
                .collect()
        })
    }

    // verus-boundary ce4894cd561813fd6ee73d50e90af257507142d3fe290db7808916d0c7bdca0d Stages GH archive bytes under batch_width and reserve_artifact, accepting only observed length and digest matches.
    pub(super) fn acquire(parent: &Path) -> Result<String> {
        let request: Request = serde_json::from_reader(io::stdin().lock())?;
        let mut api = Api::new(&request)?;
        let mut list = api.document(format!(
            "actions/artifacts?name={}&per_page=100",
            encode(&request.artifact)
        ))?;
        let rows = list["artifacts"]
            .as_array_mut()
            .ok_or("missing workflow artifacts")?;
        rows.sort_by_key(|row| std::cmp::Reverse(row["id"].as_u64()));
        let stage = tempfile::Builder::new()
            .prefix("artifacts-")
            .tempdir_in(parent)?;
        let mut candidates = 0;
        let mut transferred = 0;
        let mut accepted = Vec::new();
        let mut items = rows
            .drain(..)
            .filter_map(|row| serde_json::from_value::<Artifact>(row).ok())
            .filter(|item| item.eligible(&request))
            .peekable();
        while candidates < request.max_candidates && Instant::now() < api.deadline {
            // Reserve space for the whole batch so later candidates cannot displace
            // an earlier archive. Only actual download attempts consume the budget.
            let width = super::batch_width(
                request.provenance_workers,
                request.max_candidates,
                candidates,
            );
            let mut reserved = transferred;
            let mut batch = Vec::with_capacity(width);
            while batch.len() < width {
                let Some(item) = items.peek() else { break };
                if !fits_artifact(
                    item.size_in_bytes,
                    request.archive_bytes,
                    transferred,
                    request.total_bytes,
                ) {
                    items.next();
                    continue;
                }
                let Some(next) = reserve_artifact(
                    item.size_in_bytes,
                    request.archive_bytes,
                    reserved,
                    request.total_bytes,
                ) else {
                    break;
                };
                reserved = next;
                batch.push(items.next().expect("peeked artifact"));
            }
            if batch.is_empty() {
                break;
            }
            let origins = verified_origins(&mut api, &batch)?;
            for (item, origin) in batch.into_iter().zip(origins) {
                candidates += 1;
                let mut fetch = || -> Result<Option<(Producer, Vec<u8>)>> {
                    let Some(producer) = origin? else {
                        return Ok(None);
                    };
                    transferred += item.size_in_bytes;
                    let bytes = api.read(
                        format!("actions/artifacts/{}/zip", item.id),
                        item.size_in_bytes as usize,
                    )?;
                    if bytes.len() as u64 != item.size_in_bytes
                        || format!("sha256:{}", files::sha256(&bytes)) != item.digest
                    {
                        return Err("GitHub artifact archive size or digest differs".into());
                    }
                    Ok(Some((producer, bytes)))
                };
                match fetch() {
                    Ok(Some((producer, bytes))) => {
                        let name = format!("{}-{}.zip", candidates, item.id);
                        let path = stage.path().join(&name);
                        let mut dest = fs::File::create_new(path)?;
                        io::Write::write_all(&mut dest, &bytes)?;
                        accepted.push(json!({"id":item.id,"name":name,"producer":producer}));
                    }
                    Ok(None) => (),
                    Err(e) => eprintln!("Skipped GitHub artifact {}: {e}", item.id),
                }
            }
        }
        let response = json!({"path":stage.path(),"archives":accepted,"transferred":transferred})
            .to_string()
            + "\n";
        let _ = stage.keep();
        Ok(response)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 48fc5c66019d629867aec7629965d67f1309595a1c2656eedc57f745f89fb16c Passes the OS directory to acquisition and renders native errors.
pub(crate) fn run(parent: &str) -> Result<String, String> {
    native::acquire(std::path::Path::new(parent)).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use encode as github_path_segment;
