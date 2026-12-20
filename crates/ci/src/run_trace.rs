//! Resolve retained collection evidence without dispatching or replaying work.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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

    fn document(root: &Path, name: &str) -> Result<(Value, String)> {
        let path = files::no_symlink_parents(root, name).map_err(|e| conflict(&e))?;
        if !path.is_file() {
            return Err(missing(name));
        }
        let bytes = fs::read(path).map_err(|e| ("transport", format!("{name}: {e}")))?;
        let value = crate::codec::json(&bytes).map_err(|e| conflict(&format!("{name}: {e}")))?;
        Ok((value, files::sha256(&bytes)))
    }

    fn artifact<'a>(artifacts: &[&'a Value], name: &str, run: u64) -> Result<&'a Value> {
        let mut matching = artifacts.iter().copied().filter(|r| r["name"] == name);
        let row = matching.next().ok_or_else(|| missing(name))?;
        if matching.next().is_some()
            || row["workflow_run"]["id"] != run
            || row["id"].as_u64().unwrap_or(0) == 0
        {
            return Err(conflict(name));
        }
        if row["expired"] != false {
            return Err(missing(name));
        }
        Ok(row)
    }

    fn api(read: &mut ReadGh<'_>, repo: &str, path: &str, paginate: bool) -> Result<Value> {
        let mut args = vec!["api".into(), format!("repos/{repo}/actions/{path}")];
        if paginate {
            args.extend(["--paginate".into(), "--slurp".into()]);
        }
        let bytes = read(&args).map_err(|e| ("transport", format!("{path}: {e}")))?;
        crate::codec::json(&bytes).map_err(|e| conflict(&format!("{path}: {e}")))
    }

    type Process<'a> = dyn FnMut(&Value) -> std::result::Result<Value, String> + 'a;

    fn producer_digest(read: &mut ReadGh<'_>, repo: &str, run: u64, name: &str) -> Result<String> {
        let dir = tempfile::tempdir().map_err(|e| ("transport", e.to_string()))?;
        read(&[
            "run".into(),
            "download".into(),
            run.to_string(),
            "--repo".into(),
            repo.into(),
            "--name".into(),
            name.into(),
            "--dir".into(),
            dir.path()
                .to_str()
                .ok_or_else(|| conflict("non-UTF8 temporary directory"))?
                .into(),
        ])
        .map_err(|e| ("transport", e))?;
        let path = files::no_symlink_parents(dir.path(), "check.json").map_err(|e| conflict(&e))?;
        if !path.is_file() {
            return Err(missing("producer check.json"));
        }
        files::file_identity(&path)
            .map(|(sha, _)| sha)
            .map_err(|e| ("transport", e))
    }

    fn download(
        read: &mut ReadGh<'_>,
        repo: &str,
        run: u64,
        name: &str,
    ) -> Result<tempfile::TempDir> {
        let temp = tempfile::tempdir().map_err(|e| ("transport", e.to_string()))?;
        read(&[
            "run".into(),
            "download".into(),
            run.to_string(),
            "--repo".into(),
            repo.into(),
            "--name".into(),
            name.into(),
            "--dir".into(),
            temp.path()
                .to_str()
                .ok_or_else(|| conflict("non-UTF8 temporary directory"))?
                .into(),
        ])
        .map_err(|e| ("transport", e))?;
        Ok(temp)
    }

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
        if doc["schema"] != "chrono-check-report/v1"
            || req["request_id"].as_str().is_none()
            || req["request_id"] != response["request_id"]
            || req["candidate"].as_str().is_none()
            || req["candidate"] != evidence["candidate"]
            || req["base"] != evidence["base"]
        {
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
        let temp = tempfile::tempdir().map_err(|e| ("transport", e.to_string()))?;
        let root = temp.path();
        read(&[
            "run".into(),
            "download".into(),
            run.to_string(),
            "--repo".into(),
            repo.clone(),
            "--name".into(),
            name,
            "--dir".into(),
            root.to_str()
                .ok_or_else(|| conflict("non-UTF8 temporary directory"))?
                .into(),
        ])
        .map_err(|e| ("transport", e))?;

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
            if request.unit.as_ref().is_some_and(|s| s != unit)
                || request.job_id.is_some_and(|id| id != job)
            {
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
            if row["sha256"] != hash
                || identity.get("report_sha256").is_some_and(|v| *v != hash)
                || report["candidate"] != check["candidate"]
                || report["base"] != check["base"]
                || report["execution_scope"]["kind"] != "unit"
                || report["execution_scope"]["unit"] != unit
            {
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
            let mut item = identity.clone();
            item["attempt"] = json!(producer);
            item["latest_job_attempt"] = json!(latest);
            item["artifact"] = json!(original);
            if let Ok(artifact) = &artifact {
                item["artifact_id"] = artifact["id"].clone();
            }
            let original_result = artifact.and_then(|_| {
                if request.verify_originals {
                    producer_digest(read, repo, run, &original).map(Some)
                } else {
                    Ok(None)
                }
            });
            let issue = match original_result {
                Ok(Some(actual)) => {
                    item["original_report_sha256"] = json!(actual);
                    item["report_bytes_equal"] = json!(actual == hash);
                    (actual != hash).then(|| conflict("producer check.json digest"))
                }
                Ok(None) => None,
                Err(reason) => Some(reason),
            };
            if let Some((status, detail)) = issue {
                let diagnostic =
                    json!({"kind":status,"detail":detail,"unit":unit,"artifact":original});
                item["original_gap"] = diagnostic.clone();
                output["diagnostics"]
                    .as_array_mut()
                    .unwrap()
                    .push(diagnostic);
                if output["status"] == "resolved" || status == "conflict" {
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
