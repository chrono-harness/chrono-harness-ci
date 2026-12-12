use super::policy::run_trace::ordered;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg(verus_keep_ghost)]
fn attempts(producer:u64, latest:u64, collection:u64) {
    let ok = ordered(producer, latest, collection);
    if producer == 0 || producer > latest || latest > collection { assert(!ok); }
    else { assert(ok); }
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::ordered;
    use chrono_ci::run_trace::query;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{fs, path::Path};

    fn write(root: &Path, path: &str, v: Value) -> String {
        let bytes = serde_json::to_vec(&v).unwrap();
        fs::write(root.join(path), &bytes).unwrap();
        Sha256::digest(bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    fn request() -> Value {
        json!({"repository":"org/host","run_id":92,"attempt":3})
    }
    fn answer(filter: Value, change: &str) -> Value {
        let mut request = request();
        request
            .as_object_mut()
            .unwrap()
            .extend(filter.as_object().unwrap().clone());
        query(&request.to_string(), |args|{
 match args[0].as_str() {
 "api" if args[1].ends_with("/jobs/231")=> Ok(json!({"id":231,"run_id":92,"run_attempt":2,"conclusion":"success"}).to_string().into_bytes()),
 "api" => {
    if change=="transport" {return Err("connection closed".into())}
    Ok(json!([{"artifacts":[{"name":"chrono-collection-92-3","id":11,"expired":false,"workflow_run":{"id":92}},{"name":"chrono-unit-ui-92-1","id":12,"expired":false,"workflow_run":{"id":92}},{"name":"chrono-unit-db-92-3","id":13,"expired":false,"workflow_run":{"id":92}}]}]).to_string().into_bytes())
 },
 "run" => {
    assert_eq!(args[1],"download");
    let root=Path::new(args.last().unwrap());
    if args[6].starts_with("chrono-unit-") {
        if change=="unavailable" && args[6].contains("-ui-") {return Err("offline".into());}
        if change!="absent" {write(root,"check.json",json!({"changed":true}));}
        return Ok(vec![]);
    }
    let head="c".repeat(40);
    let mut reports=Vec::new();
    for unit in ["ui","db"] {
       let path=format!("{unit}.json");
       let digest=write(root,&path,json!({"candidate":head,"status":"pass","execution_scope":{"kind":"unit","unit":unit},"tests":{"executed":[{"operation":"compile","status":"passed","receipt":{"digest":"d"}}]}}));
       reports.push(json!({"unit":unit,"path":format!("state/{path}"),"sha256":digest}));
    }
    let digest=write(root,"manifest.json",json!({"reports":reports}));
    write(root,"gather.json",json!({"schema":"chrono-ci-gather/v1","repository":"org/host","result":{"status":"gathered-unjudged","candidate":head,"manifest_path":"state/manifest.json","manifest_sha256":digest,"units":[{"unit":"ui","run":92,"attempt":1,"job_id":231,"conclusion":"success"},{"unit":"db","run":92,"attempt":3,"latest_job_attempt":3,"job_id":232,"conclusion":"success"}]}}));
    if change!="missing" {
      write(root,"check.json",json!({"base":null,"candidate":head,"execution_scope":{"kind":"collect","manifest":"state/manifest.json"},"status":"fail","judges":[{"id":"ci","response":{"status":"fail"}}],"findings":[{"level":"error","code":"E_RECEIPT","message":"wrong receipt"}]}));
    }
    if change=="conflict" { write(root,"ui.json",json!({})); }
    Ok(vec![])
 },
 _=>panic!("unexpected command")
 }
 }, |_|Ok(json!({"state":"observed"}))).unwrap()
    }

    #[test]
    fn directory_upload_retains_a_judge_failure_without_creating_an_execution() {
        let mut req = request();
        req["failure_id"] = json!("ci.inventory");
        for action in [
            "chrono-check-${{ github.run_id }}-${{ github.run_attempt }}",
            "chrono-check-${{ unknown }}",
        ] {
            let head = "a".repeat(40);
            let answer=query(&req.to_string(), |args|{
                let endpoint=&args[1];
                let reply=if endpoint.contains("/artifacts?") {
                    json!([{"artifacts":[{"name":"chrono-check-92-3","id":1,"expired":false,"created_at":"03","workflow_run":{"id":92,"head_sha":head}}]}])
                }else if endpoint.contains("/contents/"){
                    json!({"jobs":{"check":{"steps":[{"uses":"actions/upload-artifact@abc","name":"Preserve","with":{"name":action,"path":".chrono-harness/state/collection/"}}]}}})
                }else if endpoint.contains("/jobs?"){
                    json!([{"jobs":[{"id":98,"run_id":92,"run_attempt":3,"name":"check","head_sha":head,"completed_at":"04","steps":[{"name":"Preserve","conclusion":"success","started_at":"02"}]}]}])
                }else if endpoint=="download" {
                    assert_eq!(args[6],"chrono-check-92-3");
                    write(Path::new(args.last().unwrap()),"check.json",json!({"schema":"chrono-check-report/v1","judge":{"exit_code":1},"request":{"request_id":"r","candidate":head},"response":{"request_id":"r","status":"failed","results":[{"id":"ci.inventory","status":"failed","exit_code":null,"cause":"removed path"}],"evidence":{"candidate":head,"executed":[]}}}));
                    return Ok(vec![]);
                }else{
                    json!({"id":92,"run_attempt":3,"repository":{"full_name":"org/host"},"head_sha":head,"path":".github/workflows/check.yml"})
                };
                Ok(reply.to_string().into_bytes())
            },|_|panic!("no process should be requested")).unwrap();
            if action.contains("unknown") {
                assert_eq!(answer["status"], "missing");
                continue;
            }
            assert_eq!(answer["status"], "resolved", "{answer}");
            assert_eq!(answer["judgment"]["exit_code"], 1);
            assert_eq!(
                answer["judgment"]["failure"]["result"]["cause"],
                "removed path"
            );
            assert!(answer["judgment"]["failure"]["result"]["exit_code"].is_null());
            assert_eq!(answer["operations"], json!([]));
        }
    }

    #[test]
    fn standalone_requires_the_actual_workflow_and_attempt() {
        for attempt in [2, 3] {
            let sha = "b".repeat(40);
            let response=query(&request().to_string(),|args|{
            let endpoint=&args[1];
            let v=if endpoint.contains("/artifacts?"){
                json!([{"artifacts":[{"name":"report","id":1,"expired":false,"created_at":"04","workflow_run":{"id":92,"head_sha":sha}}]}])
            }else if endpoint.contains("/contents/"){
                assert!(endpoint.contains(&sha));
                json!({"jobs":{"check":{"steps":[{"uses":"actions/upload-artifact@abc","with":{"name":"report","path":".chrono-harness/state/check.json"}}]}}})
            }else if endpoint.contains("/jobs?"){
                json!([{"jobs":[{"id":77,"run_id":92,"run_attempt":attempt,"name":"check","head_sha":sha,"completed_at":"05","steps":[{"name":"Run actions/upload-artifact@abc","conclusion":"success","started_at":"02","completed_at":"03"}]}]}])
            }else if endpoint=="download"{
                write(Path::new(args.last().unwrap()),"check.json",json!({"schema":"chrono-check-report/v1","request":{"request_id":"r","candidate":sha},"response":{"request_id":"r","status":"failed","results":[{"id":"x","status":"failed","exit_code":2}],"evidence":{"candidate":sha,"executed":[{"operation":"x","receipt":{"operation":"x","process":{"exit_code":2}}}]}}}));
                return Ok(vec![])
            }else{
                json!({"id":92,"run_attempt":3,"repository":{"full_name":"org/host"},"head_sha":sha,"path":".github/workflows/check.yml"})
            };
            Ok(v.to_string().into_bytes())
        },|proc|Ok(proc.clone())).unwrap();
            if attempt == 3 {
                assert_eq!(
                    response["operations"][0]["process"]["exit_code"], 2,
                    "{response}"
                );
                assert!(response["collection"].is_null());
            } else {
                assert_eq!(response["status"], "missing");
            }
        }
    }

    #[test]
    fn separates_attempts_and_preserves_rejections() {
        assert!(ordered(1, 2, 3));
        assert!(!ordered(2, 1, 3));
        let result = answer(json!({}), "");
        assert_eq!(result["status"], "resolved", "{result}");
        assert_eq!(result["units"].as_array().unwrap().len(), 2);
        assert_eq!(result["judgment"]["status"], "fail");
        let filtered = answer(json!({"job_id":231,"failure_id":"E_RECEIPT"}), "");
        assert_eq!(filtered["units"][0]["attempt"], 1);
        assert_eq!(filtered["units"][0]["latest_job_attempt"], 2);
        assert_eq!(
            filtered["units"][0]["operations"][0]["operation"],
            "compile"
        );
        assert_eq!(filtered["units"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn preserves_which_original_failed() {
        for issue in ["missing", "transport", "conflict"] {
            let result = answer(json!({}), issue);
            assert_eq!(result["status"], issue, "{result}");
            assert!(!result["diagnostics"].as_array().unwrap().is_empty());
        }
        assert_eq!(answer(json!({"unit":"absent"}), "")["status"], "missing");
        assert_eq!(
            answer(json!({"failure_id":"absent"}), "")["status"],
            "missing"
        );
        assert!(
            query(
                "{}",
                |_| panic!("invalid requests must not read GitHub"),
                |_| panic!()
            )
            .is_err()
        );
        let mismatch = answer(json!({"verify_originals":true}), "unavailable");
        assert_eq!(mismatch["units"][0]["original_gap"]["kind"], "transport");
        assert_eq!(mismatch["units"][1]["report_bytes_equal"], false);
        assert_eq!(mismatch["units"][0]["latest_job_attempt"], 2);
        let missing = answer(json!({"verify_originals":true}), "absent");
        assert_eq!(missing["status"], "missing");
        assert!(missing["units"][0].get("report_bytes_equal").is_none());
    }
}
