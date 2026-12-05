#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

#[cfg(verus_keep_ghost)]
fn required_unit_lock_source(path: Option<&str>, checkout: &str, upload: &str) {
    let source = super::policy::units::lock_selected(path, checkout, upload);
    assert((source == Ok::<bool, &str>(false)) == path.is_none());
    if path.is_some() {
        assert((source == Ok::<bool, &str>(true)) == (path.unwrap()@ == ".github/workflows/actions.lock"@ && checkout@.len() == 0 && upload@.len() == 0));
    }
}
#[cfg(verus_keep_ghost)]
fn required_migration_preserves_local_work(actual: &[u8], expected: &[u8]) {
    let matched = super::policy::migrate::previous_bytes_match(actual, expected);
    assert(matched == (actual@ == expected@));
}
#[cfg(verus_keep_ghost)]
fn required_workflow_action_owners(owner: u64, repository: u64) {
    let checkout = super::policy::actions_lock::repository_identity(true, owner, repository);
    let upload = super::policy::actions_lock::repository_identity(false, owner, repository);
    assert(checkout == (repository == 197814629 && owner == 44036562));
    assert(upload == (repository == 192625955 && owner == 44036562));
    assert(!(checkout && upload));
}

}

#[cfg(not(verus_keep_ghost))]
mod projection {
    use chrono_ci::units::{Config, render, render_from};

    const V1_UNITS: &str = include_str!("fixtures/github-units-v1.json");
    const SOURCE: &str = ".chrono-harness/ci/units.json";
    const WORKFLOW: &str = ".github/workflows/check.yml";
    const LOCK_PATH: &str = ".github/workflows/actions.lock";
    const LOCK: &str = include_str!("fixtures/github-actions.lock");
    const CHECKOUT: &str = "actions/checkout@11d5960a326750d5838078e36cf38b85af677262";
    const UPLOAD: &str = "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02";

    fn host(locked: bool) -> Config {
        let mut config: Config = serde_json::from_str(V1_UNITS).unwrap();
        config.collection.workflow_path = WORKFLOW.into();
        config.actions_lock = locked.then(|| LOCK_PATH.into());
        config.collection.checkout_action = if locked { "" } else { CHECKOUT }.into();
        config.collection.upload_artifact_action = if locked { "" } else { UPLOAD }.into();
        config
    }

    #[test]
    fn branch_creation_and_dispatch_keep_a_bare_check_separate_from_delta_units() {
        let mut config = host(false);
        let ordinary = render(&config, SOURCE).unwrap();
        assert!(!ordinary[WORKFLOW].contains("workflow_dispatch:"));
        config.standalone_profile = Some(".chrono-harness/ci/check.json".into());
        assert!(render(&config, SOURCE).is_err());
        config.schema = "chrono-github-units/v2".into();
        config.collection.check_config = ".chrono-harness/config.json".into();
        config.full_contexts = Some(chrono_ci::units::FullContexts {
            collection: ".chrono-harness/state/collection/full.json".into(),
            units: config
                .units
                .iter()
                .map(|(id, unit)| (id.clone(), format!("{}full.json", unit.artifact_directory)))
                .collect(),
            worktree_origin: None,
        });
        let rendered = render(&config, SOURCE).unwrap();
        let (header, standalone) = rendered[WORKFLOW].split_once("  standalone:\n").unwrap();
        assert!(standalone.contains("Install registered Chrono components"));
        let mut direct = config.clone();
        direct.job_gating.component_actions.remove("aggregate");
        let direct = render(&direct, SOURCE).unwrap();
        let standalone_direct = direct[WORKFLOW].split_once("  standalone:\n").unwrap().1;
        assert!(!standalone_direct.contains("Install registered Chrono components"));
        for field in ["base", "candidate", "initial"] {
            assert!(header.contains(&format!("      {field}:\n")));
        }
        let event = "github.event_name == 'workflow_dispatch' || (github.event_name == 'push' && github.event.created == true)";
        assert!(header.contains(&format!("&& !({event})")));
        assert!(header.contains("always() && needs.detect.result != 'skipped'"));
        assert!(standalone.contains(&format!("&& ({event})")));
        assert!(standalone.contains("ref: ${{ inputs.candidate || github.sha }}"));
        assert!(standalone.contains("'.chrono-harness/bin/chrono-harness' 'check'\n"));
        let mut reusable = config.clone();
        reusable.collection.workflow_call_only = true;
        reusable.reusable_caller = Some(chrono_ci::units::ReusableCaller {
            workflow: ".github/workflows/verify-files.yml".into(),
            job: "files".into(),
        });
        let called = render(&reusable, SOURCE).unwrap();
        let (automatic, called_standalone) =
            called[WORKFLOW].split_once("  standalone:\n").unwrap();
        let manual_candidate =
            "github.event_name == 'workflow_dispatch' && github.event.inputs.candidate";
        assert!(called_standalone.contains(manual_candidate));
        assert!(!automatic.contains(manual_candidate));
        config.full_contexts.as_mut().unwrap().worktree_origin =
            Some(chrono_ci::units::NativeOriginInputs {
                source: None,
                baseline_tool_recipe: None,
                retained_inputs: ".chrono-harness/state/inputs/retained.json".into(),
                integration_evidence: None,
                promotions: Default::default(),
            });
        config.job_gating.detector.evidence_directory =
            Some(".chrono-harness/state/detection/".into());
        config.collection.include_hidden_files = true;
        config.collection.push_baselines = vec![chrono_ci::PushBaseline {
            ref_prefix: "refs/heads/integration/".into(),
            base_ref: "refs/heads/dev".into(),
        }];
        let generated = render(&config, SOURCE).unwrap();
        let (header, standalone) = generated[WORKFLOW].split_once("  standalone:\n").unwrap();
        let branch = " || (github.event_name == 'push' && (startsWith(github.ref, 'refs/heads/integration/')))";
        assert!(header.contains(&format!("&& !({event}{branch})")));
        assert!(standalone.contains(&format!("&& ({event}{branch})")));
        config.collection.push_branches = vec!["dev".into(), "main".into()];
        config.collection.pull_request_branches = vec!["dev".into(), "main".into()];
        let promotions = &mut config
            .full_contexts
            .as_mut()
            .unwrap()
            .worktree_origin
            .as_mut()
            .unwrap()
            .promotions;
        promotions.insert("main".into(), "dev".into());
        config.collection.retention_delivery = true;
        let generated = render(&config, SOURCE).unwrap();
        let (gated, standalone) = generated[WORKFLOW].split_once("  standalone:\n").unwrap();
        assert!(gated.contains("promotion: ${{ steps.detect.outputs.promotion }}"));
        let aggregate = gated.split_once("  aggregate:\n").unwrap().1;
        assert!(aggregate.contains("always() && needs.detect.result != 'skipped' }}"));
        assert!(
            aggregate.contains(
                "'check' ${{ needs.detect.outputs.promotion == '' && '--collect' || '' }}"
            )
        );
        assert!(aggregate.contains("CHRONO_CI_DETECTION: ${{ needs.detect.outputs.promotion || needs.detect.outputs.detection }}"));
        assert!(
            aggregate.contains("--delivered-check '.chrono-harness/ci/check.json' --scope 'all'")
        );
        assert!(
            aggregate.contains("--delivered-check '.chrono-harness/config.json' --scope 'collect'")
        );
        assert!(!standalone.contains("needs.detect.outputs.promotion"));
        assert!(standalone.contains("Install registered Chrono components"));
        assert!(!standalone.contains("GH_TOKEN:"));
        config
            .full_contexts
            .as_mut()
            .unwrap()
            .worktree_origin
            .as_mut()
            .unwrap()
            .promotions
            .insert("dev".into(), "dev".into());
        assert!(render(&config, SOURCE).is_err());
    }

    #[test]
    fn promotion_checks_complete_ranges_and_keeps_regular_delivery_receipts() {
        use serde_json::{Value, json};
        let repo = "example/host";
        let base = "a".repeat(40);
        let dev_head = "b".repeat(40);
        let after = "c".repeat(40);
        let parent = "d".repeat(40);
        let branch = |name: &str| json!({"repo":{"full_name":repo},"ref":name});
        let mut config = host(false);
        config.full_contexts = Some(chrono_ci::units::FullContexts {
            collection: ".chrono-harness/state/collection/full.json".into(),
            units: Default::default(),
            worktree_origin: Some(chrono_ci::units::NativeOriginInputs {
                source: None,
                baseline_tool_recipe: None,
                retained_inputs: ".chrono-harness/state/inputs/retained.json".into(),
                integration_evidence: None,
                promotions: [("main".into(), "dev".into())].into(),
            }),
        });
        let push = json!({"repository":{"full_name":repo},"ref":"refs/heads/main","created":false,"deleted":false});
        let mut pr = json!({"head":branch("dev"),"base":branch("main"),"number":8});
        pr["head"]["sha"] = json!(dev_head);
        let event = |pull: &Value| json!({"repository":{"full_name":repo},"pull_request":pull});
        let runs = |head: &str| {
            format!(
                "repos/{repo}/actions/workflows/check.yml/runs?branch=dev&event=push&head_sha={head}&status=success&per_page=1"
            )
        };
        let jobs = format!("repos/{repo}/actions/runs/38/jobs?filter=all&per_page=100");
        let pulls = format!("repos/{repo}/commits/{after}/pulls?per_page=100");
        let successful_run = |head: &str| {
            json!({"id":38,"run_attempt":1,"repository":{"full_name":repo},"head_repository":{"full_name":repo},
            "head_sha":head,"head_branch":"dev","path":WORKFLOW,"event":"push","status":"completed","conclusion":"success"})
        };
        let success_job = |head: &str| json!({"id":302,"name":config.collection.name,"run_id":38,"run_attempt":1,"head_sha":head,"status":"completed","conclusion":"success"});
        let empty = json!({"total_count":0,"workflow_runs":[]});
        let page = |run: Value| json!({"total_count":1,"workflow_runs":[run]});
        let job_page = |row: Value| json!([{"jobs":[row]}]);
        let decide = |event: &str,
                      payload: &Value,
                      parents: &[String],
                      answers: Vec<(String, bool, Value)>| {
            let mut answers = answers.into_iter();
            let result = config.promotion_source(
                event,
                payload,
                repo,
                &base,
                &after,
                parents,
                |endpoint, paginate| {
                    let (expected, pages, response) =
                        answers.next().expect("unexpected GitHub request");
                    assert_eq!((endpoint, paginate), (expected.as_str(), pages));
                    Ok(response)
                },
            );
            assert!(answers.next().is_none());
            result
        };
        let accepted = |head: &str| {
            vec![
                (runs(head), false, page(successful_run(head))),
                (jobs.clone(), true, job_page(success_job(head))),
            ]
        };
        let parents = [base.clone(), dev_head.clone()];
        let different_parents = [parent.clone(), dev_head.clone()];
        let range = decide("push", &push, &different_parents, accepted(&after))
            .unwrap()
            .unwrap();
        assert_eq!(range["kind"], "fast_forward");
        assert_eq!(range["development"]["head"], after);
        assert_eq!(range["development"]["aggregate_job"], 302);
        let pull = decide("pull_request", &event(&pr), &parents, accepted(&dev_head))
            .unwrap()
            .unwrap();
        assert_eq!(pull["kind"], "pull_request");
        assert!(decide("pull_request", &event(&pr), &different_parents, vec![]).is_err());
        assert!(
            decide(
                "push",
                &push,
                &different_parents,
                vec![(runs(&after), false, empty.clone())]
            )
            .is_err()
        );
        let mut merged = pr.clone();
        merged["merged_at"] = json!("2026-12-03T01:00:00Z");
        merged["merge_commit_sha"] = json!(after);
        let merge_query = |pull: &Value| {
            vec![
                (runs(&after), false, empty.clone()),
                (pulls.clone(), true, json!([[], [pull]])),
            ]
        };
        let mut merge = merge_query(&merged);
        merge.extend(accepted(&dev_head));
        assert_eq!(
            decide("push", &push, &parents, merge).unwrap().unwrap()["kind"],
            "delivery_merge"
        );
        merged["head"]["ref"] = json!("delivery/8");
        assert_eq!(
            decide("push", &push, &parents, merge_query(&merged)).unwrap(),
            None
        );
        let mut foreign = pr.clone();
        foreign["head"]["repo"]["full_name"] = json!("another/host");
        assert!(decide("pull_request", &event(&foreign), &parents, vec![]).is_err());
        let mut forged = successful_run(&after);
        forged["head_repository"]["full_name"] = json!("another/host");
        assert!(
            decide(
                "push",
                &push,
                &parents,
                vec![(runs(&after), false, page(forged))]
            )
            .is_err()
        );
        let mut skipped = success_job(&after);
        skipped["conclusion"] = json!("skipped");
        assert!(
            decide(
                "push",
                &push,
                &parents,
                vec![
                    (runs(&after), false, page(successful_run(&after))),
                    (jobs, true, job_page(skipped))
                ]
            )
            .is_err()
        );
    }

    #[test]
    fn reusable_check_runs_once_under_its_caller_and_keeps_the_same_job() {
        let config = host(false);
        let ordinary = chrono_ci::render(&config.collection, SOURCE).unwrap();
        let mut json = serde_json::to_value(config).unwrap();
        json["collection"]["workflow_call_only"] = true.into();
        let reusable: Config = serde_json::from_value(json.clone()).unwrap();
        let rendered = chrono_ci::render(&reusable.collection, SOURCE).unwrap();
        let (header, jobs) = rendered.split_once("jobs:\n").unwrap();
        assert!(header.contains("on:\n  workflow_call:\npermissions:\n  contents: read\n"));
        assert!(!header.contains("  push:") && !header.contains("  pull_request:"));
        assert!(!header.contains("workflow_dispatch:"));
        assert_eq!(
            jobs,
            ordinary.split_once("jobs:\n").unwrap().1.replace(
                "inputs.candidate || github.sha",
                "github.event_name == 'workflow_dispatch' && github.event.inputs.candidate || github.sha"
            )
        );
        assert!(
            render(&reusable, SOURCE)
                .unwrap_err()
                .contains("workflow_call_only")
        );
        json["reusable_caller"] = serde_json::json!({
            "workflow": ".github/workflows/verify-files.yml", "job": "files"
        });
        let caller: Config = serde_json::from_value(json.clone()).unwrap();
        assert_eq!(caller.run_workflow(), ".github/workflows/verify-files.yml");
        assert_eq!(
            caller.run_job_name("Detect registered DELTA"),
            "files / Detect registered DELTA"
        );
        assert_eq!(host(false).run_job_name("Copier"), "Copier");
        let nested = render(&caller, SOURCE).unwrap();
        let direct = render(&host(false), SOURCE).unwrap();
        let (header, jobs) = nested[WORKFLOW].split_once("jobs:\n").unwrap();
        assert!(
            header.contains(
                "on:\n  workflow_call:\npermissions:\n  contents: read\n  actions: read\n"
            )
        );
        assert!(!header.contains("  push:") && !header.contains("  pull_request:"));
        assert_eq!(jobs, direct[WORKFLOW].split_once("jobs:\n").unwrap().1);
        json["collection"]["workflow_call_only"] = false.into();
        let direct_with_caller: Config = serde_json::from_value(json).unwrap();
        assert!(render(&direct_with_caller, SOURCE).is_err());
    }

    #[test]
    fn official_lock_changes_only_action_references_and_requires_its_single_source() {
        let pins = render_from(&host(false), SOURCE, |_| panic!("direct SHA read a lock")).unwrap();
        let config = host(true);
        let output = render_from(&config, SOURCE, |path| {
            assert_eq!(path, LOCK_PATH);
            Ok(LOCK.as_bytes().to_vec())
        })
        .unwrap();
        assert_eq!(
            output[WORKFLOW],
            pins[WORKFLOW]
                .replace(CHECKOUT, "actions/checkout@v4.4.0")
                .replace(UPLOAD, "actions/upload-artifact@v4.6.2")
        );
        assert!(render(&config, SOURCE).is_err());
        assert!(
            render_from(&config, SOURCE, |_| Err("missing fixed blob".into()))
                .unwrap_err()
                .contains("missing fixed blob")
        );
        let mut mixed = config;
        mixed.collection.checkout_action = CHECKOUT.into();
        assert!(render_from(&mixed, SOURCE, |_| panic!("duplicate authority")).is_err());
        mixed.collection.checkout_action.clear();
        mixed.actions_lock = Some(".github/other.lock".into());
        assert!(render_from(&mixed, SOURCE, |_| panic!("wrong lock source")).is_err());
    }

    #[test]
    fn missing_ambiguous_or_substituted_workflow_dependencies_fail() {
        let config = host(true);
        let malformed = [
            LOCK.replace("v0.0.3", "v0.0.4"),
            LOCK.replace(WORKFLOW, ".github/workflows/other.yml"),
            LOCK.replace("        - 'actions/checkout@v4.4.0'\n", ""),
            LOCK.replace(
                "        - 'actions/checkout@v4.4.0'",
                "        - 'actions/checkout@v4.4.0'\n        - 'actions/checkout@v5'",
            ),
            LOCK.replace("actions/checkout@", "my-org/checkout@"),
            LOCK.replace(
                "    'actions/checkout@v4.4.0':",
                "    'actions/checkout@v5.0.0':",
            ),
            LOCK.replace("ref: 'v4.4.0'", "ref: 'v4.3.0'"),
            LOCK.replace(
                "ref: 'v4.4.0'",
                "ref: 'v4.4.0'\n        hostname: 'outside.ghe.com'",
            ),
            LOCK.replace("sha1-11d5960a326750d5838078e36cf38b85af677262", "sha1-abc"),
            LOCK.replace("44036562", "1"),
            LOCK.replace("197814629", "192625955"),
            LOCK.replace(
                "repo_id: 197814629",
                "repo_id: 197814629\n        repo_id: 197814629",
            ),
            LOCK.replace("v4.4.0", "v4 # comment"),
        ];
        for invalid in malformed {
            assert_ne!(invalid, LOCK);
            assert!(
                render_from(&config, SOURCE, |_| Ok(invalid.as_bytes().to_vec())).is_err(),
                "{invalid}"
            );
        }
    }
}
