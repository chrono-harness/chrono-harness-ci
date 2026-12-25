//! Resolve retained collection evidence without dispatching or replaying work.
#[cfg(verus_keep_ghost)]
use super::gather::original_field;
#[cfg(not(verus_keep_ghost))]
use crate::gather::original_field;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn archive(duplicate:bool, run:bool, id:Option<u64>, current:bool)
        -> (result:Result<(),bool>)
    ensures result.is_ok() == (!duplicate && run && id.is_some() && id.unwrap() > 0 && current),
        (result == Err::<(),bool>(true)) == (duplicate || !run || id.is_none() || id == Some(0)),
        (result == Err::<(),bool>(false)) == (!duplicate && run && id.is_some() && id.unwrap() > 0 && !current),
{
    if duplicate || !run || id.is_none() || id == Some(0) { Err(true) }
    else if !current { Err(false) } else { Ok(()) }
}

pub fn bound_report(format_or_digest:bool, request_or_digest:bool, identity:bool, subject:bool, head:bool, base:bool)
    -> (ok:bool)
    ensures ok == (format_or_digest && request_or_digest && identity && subject && head && base),
{
    format_or_digest && request_or_digest && identity && subject && head && base
}

pub fn replace_status(resolved:bool, conflict:bool) -> (replace:bool)
    ensures replace == (resolved || conflict),
{ resolved || conflict }

/// Only the current artifact listing and independent read can supply these fields.
pub(crate) fn from_gather(key:&str) -> (keep:bool)
    ensures keep == (key@ != "artifact_id"@ && key@ != "original_report_sha256"@ &&
        key@ != "report_bytes_equal"@ && key@ != "original_gap"@),
{
    key != "artifact_id" && key != "original_report_sha256" &&
        key != "report_bytes_equal" && key != "original_gap"
}

/// All downloads, including the original producer's, are bound to this exact request.
pub(crate) fn download_args(repo:&str, run:&str, name:&str, directory:&str) -> (args:[String;9])
    ensures args[0]@ == "run"@ && args[1]@ == "download"@ && args[2]@ == run@ &&
        args[3]@ == "--repo"@ && args[4]@ == repo@ && args[5]@ == "--name"@ &&
        args[6]@ == name@ && args[7]@ == "--dir"@ && args[8]@ == directory@,
{
    ["run".to_string(), "download".to_string(), run.to_string(), "--repo".to_string(),
        repo.to_string(), "--name".to_string(), name.to_string(), "--dir".to_string(), directory.to_string()]
}

/// An absent report has no digest. A failed read preserves the transport diagnostic.
pub(crate) fn report_identity<F:FnOnce()->Result<(String,u64),String>>(file:bool, read:F)
    -> (out:Result<(String,u64),(&'static str,String)>)
    requires file ==> read.requires(()),
    ensures
        !file ==> out is Err && (out->Err_0).0@ == "missing"@ && (out->Err_0).1@ == "producer check.json"@,
        file && out is Err ==> (out->Err_0).0@ == "transport"@ && read.ensures((),Err((out->Err_0).1)),
        out is Ok ==> file && read.ensures((),Ok(out->Ok_0)),
{
    if !file { return Err(("missing","producer check.json".to_string())); }
    let identity = read();
    assert(read.ensures((),identity));
    match identity {
        Ok(pair) => Ok(pair),
        Err(e) => Err(("transport",e)),
    }
}

pub(crate) enum Gap<E> { Unavailable(E), Mismatch }

pub(crate) struct Original<A,E> {
    pub archive: Option<A>,
    pub comparison: Option<(String,bool)>,
    pub gap: Option<Gap<E>>,
}

/// Locate the archive even for a metadata-only request. Compare only a fresh digest.
pub(crate) fn observe_original<A,E,F:FnOnce()->Result<String,E>>(
    archive:Result<A,E>, verify:bool, collected:&str, read:F,
) -> (out:Original<A,E>)
    requires archive is Ok && verify ==> read.requires(()),
    ensures match archive {
        Err(e) => out.archive is None && out.comparison is None && out.gap == Some(Gap::Unavailable(e)),
        Ok(row) => out.archive == Some(row) && if !verify {
            out.comparison is None && out.gap is None
        } else {
            match out.comparison {
                None => exists|e:E| #[trigger] read.ensures((),Err(e)) && out.gap == Some(Gap::Unavailable(e)),
                Some((digest,same)) => read.ensures((),Ok(digest)) && same == (digest@ == collected@) &&
                    out.gap == if same { None } else { Some(Gap::Mismatch) },
            }
        },
    },
{
    let row = match archive {
        Err(e) => return Original { archive:None, comparison:None, gap:Some(Gap::Unavailable(e)) },
        Ok(row) => row,
    };
    if !verify { return Original { archive:Some(row), comparison:None, gap:None }; }
    let result = read();
    assert(read.ensures((),result));
    match result {
        Err(e) => {
            assert(read.ensures((),Err(e)));
            Original { archive:Some(row), comparison:None, gap:Some(Gap::Unavailable(e)) }
        },
        Ok(digest) => {
            let same = original_field(Some(digest.as_str()),collected);
            Original { archive:Some(row), comparison:Some((digest,same)),
                gap:if same { None } else { Some(Gap::Mismatch) } }
        },
    }
}

pub fn requested(unit_matches:bool, expected:Option<u64>, job:u64) -> (take:bool)
    ensures take == (unit_matches && (expected.is_none() || expected == Some(job))),
{ unit_matches && (expected.is_none() || expected == Some(job)) }

pub fn ordered(producer:u64, latest:u64, collection:u64) -> (ok:bool)
    ensures ok == (0 < producer <= latest <= collection),
{
    producer > 0 && producer <= latest && latest <= collection
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::dispatch;
#[cfg(not(verus_keep_ghost))]
pub use native::query;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::ordered;
    use crate::{files, observed, units};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{collections::BTreeSet, fs, io::Read, path::Path, time::Duration};

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        repository: String,
        run_id: u64,
        attempt: u64,
        unit: Option<String>,
        job_id: Option<u64>,
        failure_id: Option<String>,
        #[serde(default)]
        verify_originals: bool,
    }

    type Fault = (&'static str, String);
    type Result<T> = std::result::Result<T, Fault>;
    type ReadGh<'a> = dyn FnMut(&[String]) -> std::result::Result<Vec<u8>, String> + 'a;
    // verus-boundary a25dc6d5c549673bd7c5c0817ce484fb8fc723b53d698e09a3c35bb3c36d7eb9 Encodes the missing evidence diagnostic.
    fn missing(what: &str) -> Fault {
        ("missing", what.into())
    }
    // verus-boundary c94fd126d9d604f3eee578dd4a1f129aacb8b8041782b6b601f420665ce15711 Encodes the conflicting evidence diagnostic.
    fn conflict(what: &str) -> Fault {
        ("conflict", what.into())
    }

    // verus-boundary 7292366f9731bf98f880517a80febd1db3ae7050965c132f159090cbec191a0b Loads a retained JSON file and computes its raw digest, preserving missing, transport and decoding faults.
    fn document(root: &Path, name: &str) -> Result<(Value, String)> {
        let path = files::no_symlink_parents(root, name).map_err(|e| conflict(&e))?;
        if !path.is_file() {
            return Err(missing(name));
        }
        let bytes = fs::read(path).map_err(|e| ("transport", format!("{name}: {e}")))?;
        let value = crate::codec::json(&bytes).map_err(|e| conflict(&format!("{name}: {e}")))?;
        Ok((value, files::sha256(&bytes)))
    }

    // verus-boundary c6abbbd95f9c7f8ba9f541149435d1577cdc9854e7e43eaf8165a4639fbe41b5 Selects the matching JSON row and converts archive conflicts and expiry into trace diagnostics.
    fn artifact<'a>(artifacts: &[&'a Value], name: &str, run: u64) -> Result<&'a Value> {
        let mut matching = artifacts.iter().copied().filter(|r| r["name"] == name);
        let row = matching.next().ok_or_else(|| missing(name))?;
        super::archive(
            matching.next().is_some(),
            row["workflow_run"]["id"] == run,
            row["id"].as_u64(),
            row["expired"] == false,
        )
        .map_err(|collision| {
            if collision {
                conflict(name)
            } else {
                missing(name)
            }
        })?;
        Ok(row)
    }

    // verus-boundary e46c21a5d43bc42d3e14c52e7e58599234b250cb667ea7e0ba86749729b4206b Formats optional pagination arguments and separates transport failures from malformed JSON.
    fn api(read: &mut ReadGh<'_>, repo: &str, path: &str, paginate: bool) -> Result<Value> {
        let mut args = vec!["api".into(), format!("repos/{repo}/actions/{path}")];
        if paginate {
            args.extend(["--paginate".into(), "--slurp".into()]);
        }
        let bytes = read(&args).map_err(|e| ("transport", format!("{path}: {e}")))?;
        crate::codec::json(&bytes).map_err(|e| conflict(&format!("{path}: {e}")))
    }

    type Process<'a> = dyn FnMut(&Value) -> std::result::Result<Value, String> + 'a;

    // verus-boundary f2d304c17d39ed5b62f150caf8007b33203a589fa4a30e487c7f8ef355b20cea Projects the file type and file_identity into report_identity and returns its digest.
    fn producer_digest(read: &mut ReadGh<'_>, repo: &str, run: u64, name: &str) -> Result<String> {
        let dir = download(read, repo, run, name)?;
        let path = files::no_symlink_parents(dir.path(), "check.json").map_err(|e| conflict(&e))?;
        super::report_identity(path.is_file(), || files::file_identity(&path)).map(|(sha, _)| sha)
    }

    // verus-boundary c191bbae3bcc7652d7d24126802ca12e15c91e35d113a9d48fd3bd6de9653b86 Provides a fresh native directory and decimal run number to download_args and invokes the injected gh reader.
    fn download(
        read: &mut ReadGh<'_>,
        repo: &str,
        run: u64,
        name: &str,
    ) -> Result<tempfile::TempDir> {
        let temp = tempfile::tempdir().map_err(|e| ("transport", e.to_string()))?;
        let dir = temp
            .path()
            .to_str()
            .ok_or_else(|| conflict("non-UTF8 temporary directory"))?;
        let args = super::download_args(repo, &run.to_string(), name, dir);
        read(&args).map_err(|e| ("transport", e))?;
        Ok(temp)
    }

    // verus-boundary bc06df0a7dab04a7928c65797eef620ca7578853c8b67e61980c63106c602c75 Reads workflow YAML, job timings and standalone report originals for bound_report and operation trace projection.
    fn single(
        request: &Request,
        read: &mut ReadGh<'_>,
        project: &mut Process<'_>,
        artifacts: &[&Value],
        out: &mut Value,
    ) -> Result<()> {
        let (repo, run, attempt) = (&request.repository, request.run_id, request.attempt);
        let endpoint = format!("runs/{run}/attempts/{attempt}");
        let meta = api(read, repo, &endpoint, false)?;
        if meta["id"] != run
            || meta["run_attempt"] != attempt
            || meta["repository"]["full_name"] != *repo
        {
            return Err(conflict("workflow identity"));
        }
        let head = meta["head_sha"]
            .as_str()
            .filter(|s| s.len() == 40 && s.bytes().all(|v| v.is_ascii_hexdigit()))
            .ok_or_else(|| missing("workflow revision"))?;
        let path = meta["path"]
            .as_str()
            .filter(|s| {
                s.starts_with(".github/workflows/")
                    && s.split('/').count() == 3
                    && units::valid_id(s.split('/').next_back().unwrap_or(""))
            })
            .ok_or_else(|| conflict("workflow path"))?;
        let workflow = read(&[
            "api".into(),
            format!("repos/{repo}/contents/{path}?ref={head}"),
            "-H".into(),
            "Accept: application/vnd.github.raw+json".into(),
        ])
        .map_err(|e| ("transport", e))?;
        let spec: Value =
            serde_yaml_ng::from_slice(&workflow).map_err(|e| conflict(&e.to_string()))?;
        let mut declared = None;
        for (id, job) in spec["jobs"]
            .as_object()
            .ok_or_else(|| missing("workflow jobs"))?
        {
            for step in job["steps"].as_array().into_iter().flatten() {
                let Some(action) = step["uses"]
                    .as_str()
                    .filter(|s| s.starts_with("actions/upload-artifact@"))
                else {
                    continue;
                };
                let Some(name) = step["with"]["name"].as_str() else {
                    continue;
                };
                let name = name
                    .replace("${{ github.run_id }}", &run.to_string())
                    .replace("${{ github.run_attempt }}", &attempt.to_string());
                if !units::valid_id(&name) {
                    continue;
                }
                let paths = step["with"]["path"].as_str().unwrap_or("");
                if !paths.lines().any(|line| {
                    matches!(
                        line.trim(),
                        ".chrono-harness/state/check.json" | ".chrono-harness/state/collection/"
                    )
                }) {
                    continue;
                }
                let job_name = job["name"].as_str().unwrap_or(id);
                let step_name = step["name"]
                    .as_str()
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("Run {action}"));
                if declared.replace((name, job_name, step_name)).is_some() {
                    return Err(conflict("multiple standalone uploads"));
                }
            }
        }
        let (name, job_name, step) =
            declared.ok_or_else(|| missing("registered standalone report"))?;
        let source = artifact(artifacts, &name, run)?;
        let created = source["created_at"]
            .as_str()
            .ok_or_else(|| missing("archive creation time"))?;
        if source["workflow_run"]["head_sha"] != head {
            return Err(conflict("archive revision"));
        }
        let jobs = api(read, repo, &format!("{endpoint}/jobs?per_page=100"), true)?;
        let mut found = jobs
            .as_array()
            .into_iter()
            .flatten()
            .flat_map(|p| p["jobs"].as_array().into_iter().flatten())
            .filter(|j| {
                j["name"] == job_name
                    && j["run_id"] == run
                    && j["run_attempt"] == attempt
                    && j["head_sha"] == head
                    && j["steps"].as_array().into_iter().flatten().any(|s| {
                        s["name"] == step
                            && s["conclusion"] == "success"
                            && s["started_at"].as_str().is_some_and(|t| t <= created)
                            && j["completed_at"].as_str().is_some_and(|t| created <= t)
                    })
            });
        let job = found
            .next()
            .ok_or_else(|| missing("matching upload job for this attempt"))?;
        if found.next().is_some() {
            return Err(conflict("ambiguous standalone upload job"));
        }
        if request.job_id.is_some_and(|j| job["id"] != j) || request.unit.is_some() {
            return Err(missing("requested unit or job"));
        }
        let dir = download(read, repo, run, &name)?;
        let (doc, digest) = document(dir.path(), "check.json")?;
        let req = &doc["request"];
        let response = &doc["response"];
        let evidence = &response["evidence"];
        if !super::bound_report(
            doc["schema"] == "chrono-check-report/v1",
            req["request_id"].is_string(),
            req["request_id"] == response["request_id"],
            req["candidate"].is_string(),
            req["candidate"] == evidence["candidate"],
            req["base"] == evidence["base"],
        ) {
            return Err(conflict("standalone check identity"));
        }
        out["standalone"] = json!({"artifact":name,"artifact_id":source["id"],"workflow":path,"head_sha":head,"job_id":job["id"],"attempt":attempt,"report":"check.json","report_sha256":digest,"request_id":req["request_id"]});
        out["judgment"] = json!({"candidate":req["candidate"],"base":req["base"],"status":response["status"],"exit_code":doc["judge"]["exit_code"],"results":response["results"]});
        let mut ops = vec![];
        for (index, execution) in evidence["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .enumerate()
        {
            let op = execution["operation"]
                .as_str()
                .ok_or_else(|| missing("operation"))?;
            let receipt = &execution["receipt"];
            let mut rows = response["results"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|r| r["id"] == op);
            let row = rows.next().ok_or_else(|| missing(op))?;
            if rows.next().is_some() || receipt["operation"] != op {
                return Err(conflict("operation identity"));
            }
            if request
                .failure_id
                .as_ref()
                .is_some_and(|id| id != op || row["status"] == "passed")
            {
                continue;
            }
            let process = project(&receipt["process"])
                .unwrap_or_else(|gap| json!({"state":"unknown","gap":gap}));
            ops.push(json!({"operation":op,"status":row["status"],"cause":row["cause"],"exit_code":row["exit_code"],"process":process,"receipt":receipt["digest"],"plan":receipt["plan"],"source":format!("check.json#/response/evidence/executed/{index}")}));
        }
        if let Some(id) = &request.failure_id {
            let mut rows = response["results"]
                .as_array()
                .into_iter()
                .flatten()
                .enumerate()
                .filter(|(_, row)| row["id"] == id.as_str() && row["status"] == "failed");
            let (i, row) = rows.next().ok_or_else(|| missing("failure_id"))?;
            if rows.next().is_some() {
                return Err(conflict("ambiguous failure_id"));
            }
            out["judgment"]["failure"] =
                json!({"source":format!("check.json#/response/results/{i}"),"result":row});
        }
        out["operations"] = json!(ops);
        Ok(())
    }

    // verus-boundary 2053a7914117d2ea96e9693c0b93240fac78c699f41ea98dee4bb3f40cec5f8e Projects the gathered JSON and archive observations through from_gather and observe_original, keeping the aggregate verdict separate.
    fn locate(
        request: &Request,
        read: &mut ReadGh<'_>,
        project: &mut Process<'_>,
        output: &mut Value,
    ) -> Result<()> {
        let (repo, run, attempt) = (&request.repository, request.run_id, request.attempt);
        let name = format!("chrono-collection-{run}-{attempt}");
        let listing = api(
            read,
            repo,
            &format!("runs/{run}/artifacts?per_page=100"),
            true,
        )?;
        let mut artifacts = vec![];
        for page in listing
            .as_array()
            .ok_or_else(|| conflict("artifact pages"))?
        {
            artifacts.extend(
                page["artifacts"]
                    .as_array()
                    .ok_or_else(|| conflict("artifact list"))?
                    .iter(),
            );
        }
        if !artifacts.iter().any(|a| a["name"] == name) {
            return single(request, read, project, &artifacts, output);
        }
        let source = artifact(&artifacts, &name, run)?;
        output["collection"] = json!({"artifact":name,"id":source["id"],"digest":source["digest"],"gather":"gather.json","check":"check.json"});
        let temp = download(read, repo, run, &name)?;
        let root = temp.path();

        let (gather, gather_sha) = document(root, "gather.json")?;
        let result = &gather["result"];
        if gather["schema"] != "chrono-ci-gather/v1"
            || gather["repository"] != *repo
            || result.get("run_attempt").is_some_and(|v| v != attempt)
        {
            return Err(conflict("gather identity"));
        }
        output["collection"]["gather_sha256"] = json!(gather_sha);
        output["collection"]["status"] = result["status"].clone();
        if !gather["error"].is_null() {
            output["collection"]["error"] = gather["error"].clone();
            if let Some(unit) = gather["error"]
                .as_str()
                .and_then(|s| s.strip_prefix("unit "))
                .and_then(|s| s.split_once(':'))
                .map(|(unit, _)| unit)
                .filter(|u| units::valid_id(u) && request.unit.as_ref().is_none_or(|v| v == u))
            {
                let name = format!("chrono-unit-{unit}-{run}-{attempt}");
                let original = artifact(&artifacts, &name, run)?;
                let dir = download(read, repo, run, &name)?;
                let mut ops = vec![];
                let prep = files::no_symlink_parents(dir.path(), "preparation")
                    .map_err(|e| conflict(&e))?;
                for entry in fs::read_dir(prep).map_err(|_| missing("unit preparation"))? {
                    let entry = entry.map_err(|e| ("transport", e.to_string()))?;
                    let file = entry.file_name().to_string_lossy().into_owned();
                    if !file.starts_with("acquisition-") || !file.ends_with(".json") {
                        continue;
                    }
                    let path = format!("preparation/{file}");
                    let (obs, sha) = document(dir.path(), &path)?;
                    if file != format!("acquisition-{sha}.json") {
                        return Err(conflict("acquisition digest"));
                    }
                    let op = &obs["action"]["operation"];
                    if obs["process"]["exit_code"] == 0
                        || request
                            .failure_id
                            .as_ref()
                            .is_some_and(|id| op != id.as_str())
                    {
                        continue;
                    }
                    let process = project(&obs["process"])
                        .unwrap_or_else(|gap| json!({"state":"unknown","gap":gap}));
                    ops.push(json!({"operation":op,"status":"failed","exit_code":obs["process"]["exit_code"],"process":process,"source":path}));
                }
                output["units"] = json!([{"unit":unit,"artifact":name,"artifact_id":original["id"],"attempt":attempt,"operations":ops}]);
            }
            return Err(missing("gather.json#/result"));
        }
        let manifest_path = result["manifest_path"]
            .as_str()
            .ok_or_else(|| missing("manifest_path"))?;
        let (prefix, leaf) = manifest_path
            .rsplit_once('/')
            .ok_or_else(|| conflict("manifest_path"))?;
        let (manifest, digest) = document(root, leaf)?;
        if result["manifest_sha256"] != digest {
            return Err(conflict("manifest digest"));
        }
        output["manifest"] = json!({"path":manifest_path,"sha256":digest});
        let (check, sha) = document(root, "check.json")?;
        if check["execution_scope"]["kind"] != "collect"
            || check["execution_scope"]["manifest"] != manifest_path
            || check["candidate"].as_str().is_none_or(str::is_empty)
            || check["candidate"] != result["candidate"]
            || check["base"] != result["base"]
        {
            return Err(conflict("check identity"));
        }
        let status = check["status"]
            .as_str()
            .ok_or_else(|| missing("check.json#/status"))?;
        let mut judgments = vec![];
        let mut completion = &Value::Null;
        let mut completion_index = 0;
        for (index, judge) in check["judges"].as_array().into_iter().flatten().enumerate() {
            let response = &judge["response"];
            if !response["outputs"]["collected_completion"].is_null() {
                completion = &response["outputs"]["collected_completion"];
                completion_index = index;
            }
            judgments.push(json!({"judge":judge["id"],"status":response["status"],"source":format!("check.json#/judges/{index}/response"),"error":judge["error"]}));
        }
        if completion
            .get("source_sha256")
            .is_some_and(|v| *v != digest)
        {
            return Err(conflict("judgment manifest digest"));
        }
        output["judgment"] = json!({"status":status,"sha256":sha,"candidate":check["candidate"],"base":check["base"],"judges":judgments,"completion":completion["status"],"findings":check["findings"],"unresolved":check["unresolved"],"unit_evidence":check["unit_evidence"]});
        let mut matched = request.failure_id.as_ref().is_none_or(|key| {
            check["findings"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|r| r["code"] == *key || r["id"] == *key)
        });
        let reports = manifest["reports"]
            .as_array()
            .ok_or_else(|| missing("manifest reports"))?;
        let identities = result["units"]
            .as_array()
            .ok_or_else(|| missing("gather units"))?;
        if identities.len() != reports.len() {
            return Err(conflict("manifest unit count"));
        }
        let mut seen = BTreeSet::new();
        for (index, identity) in identities.iter().enumerate() {
            let unit = identity["unit"]
                .as_str()
                .filter(|s| units::valid_id(s))
                .ok_or_else(|| conflict("unit identity"))?;
            if !seen.insert(unit) || identity["run"] != run {
                return Err(conflict("duplicate unit or run mismatch"));
            }
            let job = identity["job_id"]
                .as_u64()
                .filter(|&id| id > 0)
                .ok_or_else(|| missing("job_id"))?;
            if !super::requested(
                request.unit.as_ref().is_none_or(|s| s == unit),
                request.job_id,
                job,
            ) {
                continue;
            }
            let producer = identity["attempt"]
                .as_u64()
                .ok_or_else(|| missing("producer attempt"))?;
            let latest = if let Some(value) = identity.get("latest_job_attempt") {
                value
                    .as_u64()
                    .ok_or_else(|| conflict("latest_job_attempt"))?
            } else {
                let observed = api(read, repo, &format!("jobs/{job}"), false)?;
                if observed["id"] != job
                    || observed["run_id"] != run
                    || observed["conclusion"] != identity["conclusion"]
                {
                    return Err(conflict("latest job identity"));
                }
                observed["run_attempt"]
                    .as_u64()
                    .ok_or_else(|| missing("latest job attempt"))?
            };
            if !ordered(producer, latest, attempt) {
                return Err(conflict("attempt order"));
            }
            let original = format!("chrono-unit-{unit}-{run}-{producer}");
            if identity.get("artifact").is_some_and(|s| *s != original) {
                return Err(conflict("unit artifact"));
            }
            let artifact = artifact(&artifacts, &original, run);
            let mut rows = reports
                .iter()
                .enumerate()
                .filter(|(_, r)| r["unit"] == unit);
            let (report_index, row) = rows.next().ok_or_else(|| missing(unit))?;
            if rows.next().is_some() {
                return Err(conflict("duplicate report"));
            }
            let path = row["path"]
                .as_str()
                .and_then(|p| p.strip_prefix(&format!("{prefix}/")))
                .ok_or_else(|| conflict("report path"))?;
            let (report, hash) = document(root, path)?;
            if !super::bound_report(
                row["sha256"] == hash,
                identity.get("report_sha256").is_none_or(|v| *v == hash),
                report["execution_scope"]["kind"] == "unit",
                report["execution_scope"]["unit"] == unit,
                report["candidate"] == check["candidate"],
                report["base"] == check["base"],
            ) {
                return Err(conflict(&format!("{unit} report identity or digest")));
            }
            let mut operations = vec![];
            for (i, op) in report["tests"]["executed"]
                .as_array()
                .into_iter()
                .flatten()
                .enumerate()
            {
                if request
                    .failure_id
                    .as_ref()
                    .is_some_and(|k| op["operation"] == *k && op["status"] != "passed")
                {
                    matched = true
                }
                let process = if op["receipt"]["process"].is_null() {
                    json!({"state":"unknown","gap":"missing"})
                } else {
                    project(&op["receipt"]["process"])
                        .unwrap_or_else(|e| json!({"state":"unknown","gap":e}))
                };
                operations.push(json!({"operation":op["operation"],"status":op["status"],"error":op["error"],"receipt":op["receipt"]["digest"],"plan":op["receipt"]["plan"],"process":process,"source":format!("{path}#/tests/executed/{i}")}));
            }
            let mut admission = Value::Null;
            if let Some(used) = completion["reports"].as_array() {
                let mut accepted = used
                    .iter()
                    .enumerate()
                    .filter(|(_, item)| item["unit"] == unit);
                if let Some((i, admitted)) = accepted.next() {
                    if accepted.next().is_some()
                        || admitted["path"] != row["path"]
                        || admitted["sha256"] != hash
                    {
                        return Err(conflict("judge report binding"));
                    }
                    admission = json!({"status":admitted["status"],"source":format!("check.json#/judges/{completion_index}/response/outputs/collected_completion/reports/{i}")});
                }
            }
            let observed =
                super::observe_original(artifact, request.verify_originals, &hash, || {
                    producer_digest(read, repo, run, &original)
                });
            let mut item = identity.clone();
            item.as_object_mut()
                .ok_or_else(|| conflict("unit identity"))?
                .retain(|key, _| super::from_gather(key));
            item["attempt"] = json!(producer);
            item["latest_job_attempt"] = json!(latest);
            item["artifact"] = json!(original);
            if let Some(artifact) = observed.archive {
                item["artifact_id"] = artifact["id"].clone();
            }
            if let Some((actual, same)) = observed.comparison {
                item["original_report_sha256"] = Value::String(actual);
                item["report_bytes_equal"] = Value::Bool(same);
            }
            if let Some(gap) = observed.gap {
                let (status, detail) = match gap {
                    super::Gap::Unavailable(reason) => reason,
                    super::Gap::Mismatch => conflict("producer check.json digest"),
                };
                let diagnostic =
                    json!({"kind":status,"detail":detail,"unit":unit,"artifact":original});
                item["original_gap"] = diagnostic.clone();
                output["diagnostics"]
                    .as_array_mut()
                    .unwrap()
                    .push(diagnostic);
                if super::replace_status(output["status"] == "resolved", status == "conflict") {
                    output["status"] = json!(status);
                }
            }
            item["report_sha256"] = json!(hash);
            item["report"] = json!(path);
            item["gather"] = json!(format!("gather.json#/result/units/{index}"));
            item["manifest"] = json!(format!("{leaf}#/reports/{report_index}"));
            item["status"] = report["status"].clone();
            item["inputs"] = json!({"identity":report["effective_inputs"]["identity"],"request_digest":report["request_digest"],"source":format!("{path}#/effective_inputs")});
            item["operations"] = json!(operations);
            item["admission"] = admission;
            output["units"].as_array_mut().unwrap().push(item);
        }
        if (request.job_id.is_some() || request.unit.is_some())
            && output["units"].as_array().unwrap().is_empty()
        {
            return Err(missing("requested unit or job"));
        }
        if !matched {
            return Err(missing("failure_id"));
        }
        Ok(())
    }

    // verus-boundary 59f012bd189142c5c3f8279d54a95c471bd93a5436d928d3db58f0ef0243469c Decodes trace request identifiers and serializes evidence and diagnostics from locate.
    pub fn query(
        input: &str,
        mut read: impl FnMut(&[String]) -> std::result::Result<Vec<u8>, String>,
        mut project: impl FnMut(&Value) -> std::result::Result<Value, String>,
    ) -> std::result::Result<Value, String> {
        let req: Request = serde_json::from_str(input).map_err(|e| e.to_string())?;
        let segment = |s: &str| units::valid_id(s) && !matches!(s, "." | "..");
        if !req
            .repository
            .split_once('/')
            .is_some_and(|(a, b)| segment(a) && segment(b))
            || req.run_id == 0
            || req.attempt == 0
            || req.job_id == Some(0)
            || req.unit.as_deref().is_some_and(|u| !segment(u))
            || req.failure_id.as_deref() == Some("")
        {
            return Err("invalid run identity".into());
        }
        let mut out = json!({"schema":"chrono-ci-trace/v1","repository":req.repository,"run_id":req.run_id,"attempt":req.attempt,"status":"resolved","collection":null,"manifest":null,"units":[],"judgment":null,"diagnostics":[]});
        if let Err((status, detail)) = locate(&req, &mut read, &mut project, &mut out) {
            out["status"] = json!(status);
            out["diagnostics"]
                .as_array_mut()
                .unwrap()
                .push(json!({"kind":status,"detail":detail}));
        }
        Ok(out)
    }

    // verus-boundary facc9cc7d5b055be7c7f46051946b735e3c4857aeb1ca443255913c04a35d53a Requests process evidence from the installed runner and propagates capture or exit failures.
    fn process_trace(process: &Value) -> std::result::Result<Value, String> {
        let root = Path::new(".");
        let runner = observed::installed(root)?;
        let executable = files::resolve_program(root, "chrono-harness", None)?;
        let (digest, _) = files::file_identity(&executable)?;
        let mut input = serde_json::to_vec(&json!({"operation":"process-trace","process":process}))
            .map_err(|e| e.to_string())?;
        input.push(b'\n');
        let spec = observed::CommandSpec {
            program: executable
                .to_str()
                .ok_or("non-UTF8 runner path")?
                .to_owned(),
            args: vec!["judge-evidence-v1".into()],
            env: std::env::vars().collect(),
            timeout_seconds: 60,
            output_limit_bytes: 65536,
        };
        let result = observed::run(
            root,
            &runner,
            &spec,
            &input,
            &digest,
            Duration::from_secs(60),
        )?;
        if let Some(reason) = result.capture_error() {
            return Err(reason.into());
        }
        if result.exit_code != 0 {
            return Err(format!("judge-evidence-v1 exited {}", result.exit_code));
        }
        let value: Value =
            serde_json::from_slice(&result.stdout_bytes).map_err(|e| e.to_string())?;
        value
            .get("Ok")
            .filter(|v| v.is_object())
            .cloned()
            .ok_or_else(|| "runner rejected process-trace".to_owned())
    }

    // verus-boundary ae72dc7085f5a9b4013c6b7cad8f57748b1fcdf75ac0999d8032f4dff06d4cd1 Bounds stdin and runs the injected trace query with observed gh and runner processes.
    pub(crate) fn dispatch() -> std::result::Result<String, String> {
        let mut input = String::new();
        std::io::stdin()
            .take(65537)
            .read_to_string(&mut input)
            .map_err(|e| e.to_string())?;
        if input.len() > 65536 {
            return Err("trace request exceeds 64 KiB".into());
        }
        let root = Path::new(".");
        let mut program = None;
        query(
            &input,
            |args| {
                if program.is_none() {
                    let executable = files::resolve_program(root, "gh", None)?;
                    let (digest, _) = files::file_identity(&executable)?;
                    program = Some((executable, digest, observed::installed(root)?));
                }
                let (exe, digest, runner) = program.as_ref().unwrap();
                let spec = observed::CommandSpec {
                    program: exe.to_str().ok_or("non-UTF8 gh path")?.to_string(),
                    args: args.to_vec(),
                    env: std::env::vars().collect(),
                    timeout_seconds: 300,
                    output_limit_bytes: 16 * 1024 * 1024,
                };
                let result =
                    observed::run(root, runner, &spec, &[], digest, Duration::from_secs(300))?;
                if let Some(reason) = result.capture_error() {
                    return Err(reason.into());
                }
                if result.exit_code != 0 {
                    return Err(format!(
                        "gh exited {}: {}",
                        result.exit_code,
                        String::from_utf8_lossy(&result.stderr_bytes)
                    ));
                }
                Ok(result.stdout_bytes)
            },
            process_trace,
        )
        .map(|v| v.to_string())
    }
}
