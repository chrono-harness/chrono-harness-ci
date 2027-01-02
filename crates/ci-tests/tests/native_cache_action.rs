#[cfg(verus_keep_ghost)]
use super::policy::cache_projection::{
    RestoreFields, check_selected_restores, restore_step, restore_trace,
};
#[cfg(verus_keep_ghost)]
use super::policy::single_projection as output_policy;
#[cfg(not(verus_keep_ghost))]
use chrono_ci as output_policy;
use output_policy::{
    OutputChange, OutputError, loaded_output, output_change, workflow_size_allowed,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
fn expect_output(actual: bool)
    requires actual,
{
    if !actual {
        panic!();
    }
}

#[cfg(verus_keep_ghost)]
proof fn selected_restore_step_at<'a, N: Fn(bool) -> (bool, Option<&'a str>),
    R: Fn(&'a str) -> RestoreFields<'a>>(
    path: Seq<bool>, index: int, next: N, read: R, out: Result<bool, Option<&'a str>>,
)
    requires restore_trace(path, false, 2, next, read, true, true, out), 0 <= index < path.len()-1,
    ensures restore_step(path[index], next, read, true, true, Ok(path[index+1])),
{}

#[cfg(verus_keep_ghost)]
fn selected_restore_uses_the_second_key_and_reports_its_failure() {
    let next = |cursor: bool| -> (out: (bool, Option<&'static str>))
        ensures out == (true, Some(if cursor { "b" } else { "a" })),
    {
        (true, Some(if cursor { "b" } else { "a" }))
    };
    let read = |id: &'static str| -> (row: RestoreFields<'static>)
        ensures row.verified, !row.refresh,
            row.mode == Some(if id@ == "a"@ { "exact" } else { "compatible" }),
    {
        RestoreFields {
            mode: Some(if str::eq(id, "a") { "exact" } else { "compatible" }),
            verified: true,
            refresh: false,
        }
    };
    let out = check_selected_restores(false, 2, next, read, true, true);
    proof {
        assert forall|cursor: bool, result: Result<bool, Option<&'static str>>|
            #[trigger] restore_step(cursor, next, read, true, true, result) implies
            result == if cursor { Err(Some("b")) } else { Ok(true) } by {
            let key = if cursor { "b" } else { "a" };
            let row = choose|row: RestoreFields<'static>| #[trigger] read.ensures((key,), row)
                && result == if super::policy::cache_projection::restore_allowed(row.mode, row.verified, true, true, row.refresh) {
                    Ok(true)
                } else {
                    Err(Some(key))
                };
            assert(read.ensures((key,), row));
        }
        let path = choose|path: Seq<bool>| #[trigger] restore_trace(path, false, 2, next, read, true, true, out);
        if path.len() == 1 {
            assert(restore_step(false, next, read, true, true, out));
            assert(out is Err);
        }
        selected_restore_step_at(path, 0, next, read, out);
        assert(path[1]);
        if path.len() == 3 {
            selected_restore_step_at(path, 1, next, read, out);
            assert(false);
        }
        assert(restore_step(true, next, read, true, true, out));
    }
    assert(out == Err::<bool, _>(Some("b")));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn workflow_output_error_priority_and_size_boundary() {
    let directory = ".github/workflows/";
    expect_output(workflow_size_allowed(directory, 500_000));
    expect_output(!workflow_size_allowed(directory, 500_001));
    expect_output(matches!(loaded_output(Err(()), "", "marker"), Err(OutputError::InvalidUtf8)));
    expect_output(matches!(loaded_output(Ok(None), "", "marker"), Ok(false)));
    expect_output(matches!(loaded_output(Ok(Some("marker")), "marker", "marker"), Ok(true)));
}

#[cfg(verus_keep_ghost)]
fn ownership_precedes_equality(text: &str, expected: &str, marker: &str)
    requires text.spec_bytes().len() < marker.spec_bytes().len(),
{
    let collision = loaded_output(Ok(Some(text)), text, marker);
    let different = loaded_output(Ok(Some(text)), expected, marker);
    expect_output(matches!(collision, Err(OutputError::Collision)));
    expect_output(matches!(different, Err(OutputError::Collision)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn workflow_output_modes_apply_only_to_missing_or_drifted_outputs() {
    expect_output(matches!(output_change(true, false), OutputChange::Keep));
    expect_output(matches!(output_change(true, true), OutputChange::Keep));
    expect_output(matches!(output_change(false, true), OutputChange::Drift));
    expect_output(matches!(output_change(false, false), OutputChange::Write));
}
}

#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};
#[cfg(not(verus_keep_ghost))]
use tempfile::tempdir;

#[cfg(not(verus_keep_ghost))]
const CONFIG: &str = ".chrono-harness/ci/check.json";
#[cfg(not(verus_keep_ghost))]
const REGISTRY: &str = ".chrono-harness/cache.json";

#[cfg(not(verus_keep_ghost))]
fn configured_jobs(native_jobs: &[&str], cache_jobs: &[&str]) -> String {
    let mut native = Vec::new();
    let mut selected = Vec::new();
    for job in native_jobs {
        native.push(format!(r#""{job}":{{"action_path":".github/actions/{job}/action.yml","command":["./native.sh","two words"]}}"#));
    }
    for job in cache_jobs {
        selected.push(format!(r#""{job}":{{"need":"check","output_use":"compile","consumer":"build","prepare":["./prepare"],"caches":["cargo"]}}"#));
    }
    let pin = "1".repeat(40);
    format!(
        r#"{{"schema":"chrono-github-cache-actions/v1","jobs":{{{}}},"persistent_cache":{{"schema":"chrono-github-cache/v1","program":".chrono-harness/bin/cache","config":"{REGISTRY}","restore_action":"actions/cache/restore@{pin}","save_action":"actions/cache/save@{pin}","save_on_push_only":true,"jobs":{{{}}}}}}}"#,
        native.join(","),
        selected.join(",")
    )
}

#[cfg(not(verus_keep_ghost))]
fn source(jobs: &[&str]) -> String {
    configured_jobs(jobs, jobs)
}

#[cfg(not(verus_keep_ghost))]
fn write(root: &Path, path: &str, text: &str) {
    let target = root.join(path);
    fs::create_dir_all(target.parent().unwrap()).unwrap();
    fs::write(target, text).unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn single_check() -> serde_json::Value {
    use serde_json::json;
    let pin = "1".repeat(40);
    let cache: serde_json::Value = serde_json::from_str(&source(&["check"])).unwrap();
    let mut config = json!({
        "schema": "chrono-github-ci/v4",
        "workflow_call_only": true,
        "workflow_path": ".github/workflows/file-checks.yml",
        "name": "File checks",
        "runs_on": "ubuntu-24.04",
        "push_branches": ["dev"],
        "pull_request_branches": ["dev"],
        "branch_creation_base_ref": "refs/heads/dev",
        "timeout_minutes": 15,
        "bootstrap": ["./bootstrap"],
        "runner": ".chrono-harness/bin/chrono-harness",
        "generator": ".chrono-harness/bin/chrono-ci",
        "check_config": ".chrono-harness/ci/check-profile.json",
        "context_path": ".chrono-harness/state/checks/event.json",
        "artifact_directory": ".chrono-harness/state/checks/",
        "facts_config": ".chrono-harness/config.json",
        "checkout_action": format!("actions/checkout@{pin}"),
        "upload_artifact_action": format!("actions/upload-artifact@{pin}"),
        "include_hidden_files": true,
        "persistent_cache": cache["persistent_cache"]
    });
    config["persistent_cache"]["protected_save"] = json!({"repository_id":123,"branch":"dev"});
    config["persistent_cache"]["jobs"]["check"]["save_after_bootstrap"] = json!(["cargo"]);
    config
}

#[cfg(not(verus_keep_ghost))]
fn exact_registry() -> serde_json::Value {
    serde_json::json!({
        "schema": "chrono-cache/v2",
        "require_primary_checkout": true,
        "recover_failed_restores": true,
        "recover_unconfirmed_restores": true,
        "caches": {"cargo": {"consumers":["build"], "restore":"exact", "verify_contents":true}}
    })
}

#[cfg(not(verus_keep_ghost))]
const SINGLE_WORKFLOW: &str = ".github/workflows/file-checks.yml";

#[cfg(not(verus_keep_ghost))]
fn download_check() -> serde_json::Value {
    use serde_json::json;

    let mut config = single_check();
    let cache = config["persistent_cache"].as_object_mut().unwrap();
    cache.remove("program");
    cache.remove("config");
    cache.insert("jobs".into(), json!({}));
    cache.insert("save_on_push_only".into(), json!(false));
    cache.insert(
        "downloads".into(),
        json!({
            "schema": "chrono-github-downloads/v1",
            "namespace": "fixture",
            "artifact_registry": ".chrono-harness/artifacts.json",
            "environment": {},
            "entries": {
                "archive": {
                    "owner": "installer",
                    "need": "Reuse pinned downloads",
                    "output_use": "Verify and install the archived component",
                    "paths": ["out/downloads"],
                    "compatibility_files": ["pins"],
                    "source_files": ["pins"],
                    "consumers": ["check"],
                    "save_job": "check"
                }
            }
        }),
    );
    config
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn download_bindings_precede_compatibility_and_source_reads() {
    use serde_json::json;

    for direct in [true, false] {
        let root = tempdir().unwrap();
        let dir = root.path();
        let mut config = download_check();
        let registry = ".chrono-harness/artifacts.json";
        if !direct {
            let mut downloads = config["persistent_cache"]["downloads"].take();
            downloads
                .as_object_mut()
                .unwrap()
                .remove("artifact_registry");
            config = single_check();
            config["persistent_cache"]["downloads"] = downloads;
            let mut planner = exact_registry();
            planner["artifact_registry"] = json!(registry);
            write(dir, REGISTRY, &planner.to_string());
        }
        let entry = &mut config["persistent_cache"]["downloads"]["entries"]["archive"];
        entry["paths"] = json!(["out/one", "out/two"]);
        entry["compatibility_files"] = json!(["pins", "abi"]);
        entry["source_files"] = json!(["source"]);
        let first =
            json!({"path":"out/one","owner":"installer","tracked":false,"kind":"download-output"});
        let mut second = first.clone();
        second["path"] = json!("out/two");
        let mut evidence = second.clone();
        evidence["kind"] = json!("execution-evidence");
        let mut other = second.clone();
        other["owner"] = json!("other");
        let mut rows = vec![first, evidence, other];
        let register = |rows: &[serde_json::Value]| {
            write(dir, registry, &json!({"artifacts":rows}).to_string());
        };
        write(dir, "pins", "available");
        write(dir, CONFIG, &config.to_string());
        let output = dir.join(SINGLE_WORKFLOW);
        let reject = |expected: &str| {
            for verify in [false, true] {
                let error = chrono_ci::generate(dir, CONFIG, verify).unwrap_err();
                assert_eq!(error, expected, "direct={direct}, verify={verify}");
                assert!(!output.exists());
            }
        };
        let binding = "download cache archive needs one registered non-evidence artifact: out/two";
        register(&rows);
        reject(binding);
        rows.extend([second.clone(), second]);
        register(&rows);
        reject(binding);
        rows.pop();
        register(&rows);
        for input in ["abi", "source"] {
            let error = fs::read(dir.join(input)).unwrap_err();
            reject(&format!("download cache archive input {input}: {error}"));
            write(dir, input, "available");
        }
        assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
        assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
        let before = fs::read(&output).unwrap();
        for (field, expected) in [
            ("paths", "invalid literal download cache path: out/*"),
            (
                "compatibility_files",
                "invalid literal download cache path: abi/*",
            ),
            ("source_files", "invalid literal download cache path: src/*"),
        ] {
            let mut invalid = config.clone();
            let entry = &mut invalid["persistent_cache"]["downloads"]["entries"]["archive"];
            entry["source_files"] = json!(["src/*"]);
            if field != "source_files" {
                entry["compatibility_files"] = json!(["pins", "abi/*"]);
            }
            if field == "paths" {
                entry["paths"] = json!(["out/one", "out/*"]);
            }
            write(dir, CONFIG, &invalid.to_string());
            for verify in [false, true] {
                assert_eq!(
                    chrono_ci::generate(dir, CONFIG, verify).unwrap_err(),
                    expected
                );
                assert_eq!(fs::read(&output).unwrap(), before);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn downloads_apply_the_registered_protected_writer() {
    use serde_json::json;

    let root = tempdir().unwrap();
    let dir = root.path();
    let mut config = download_check();
    write(dir, "pins", "pinned component");
    write(
        dir,
        ".chrono-harness/artifacts.json",
        r#"{"artifacts":[{"path":"out/downloads","owner":"installer","tracked":false,"kind":"download-output"}]}"#,
    );
    let render = |config: &serde_json::Value| {
        write(dir, CONFIG, &config.to_string());
        assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
        assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
        fs::read_to_string(dir.join(SINGLE_WORKFLOW)).unwrap()
    };
    let protected = render(&config);
    let workflow: serde_yaml_ng::Value = serde_yaml_ng::from_str(&protected).unwrap();
    let steps = workflow["jobs"]["check"]["steps"].as_sequence().unwrap();
    assert_eq!(
        steps[1]["name"].as_str(),
        Some("Restore download cache archive")
    );
    assert_eq!(
        steps[2]["name"].as_str(),
        Some("Bootstrap registered tools")
    );
    let gate = &steps[steps.len() - 2];
    let save = &steps[steps.len() - 1];
    let scope = "github.event_name == 'push' && github.ref_protected == true && github.repository_id == '123' && github.ref == 'refs/heads/dev'";
    assert_eq!(gate["id"].as_str(), Some("chrono_download_writer"));
    assert_eq!(
        gate["if"].as_str(),
        Some(format!("${{{{ {scope} && success() }}}}").as_str())
    );
    assert_eq!(
        gate["run"].as_str(),
        Some(
            "if [ \"$GITHUB_REF\" = 'refs/heads/dev' ]; then\n  printf 'allowed=true\\n' >> \"$GITHUB_OUTPUT\"\nfi\n"
        )
    );
    assert_eq!(
        save["if"].as_str(),
        Some(format!("${{{{ {scope} && steps.chrono_download_writer.outputs.allowed == 'true' && success() && !cancelled() && steps.chrono_download_0.outcome == 'success' && steps.chrono_download_0.outputs.cache-hit != 'true' }}}}").as_str())
    );

    // The original single-file fixture cannot distinguish the two hash inputs.
    let mut keyed = config.clone();
    write(dir, "source", "installer source");
    write(dir, "abi", "compatible layout");
    let entries = &mut keyed["persistent_cache"]["downloads"]["entries"];
    entries["archive"]["compatibility_files"] = json!(["pins", "abi"]);
    entries["archive"]["source_files"] = json!(["source"]);
    entries["previous"] = entries["archive"].clone();
    entries["previous"]
        .as_object_mut()
        .unwrap()
        .remove("save_job");
    entries["archive"]["restore_from"] = json!("previous");
    let workflow: serde_yaml_ng::Value = serde_yaml_ng::from_str(&render(&keyed)).unwrap();
    let steps = workflow["jobs"]["check"]["steps"].as_sequence().unwrap();
    let restore = &steps[1]["with"];
    let key = "chrono-download-v1-fixture-archive-${{ runner.os }}-${{ runner.arch }}-${{ hashFiles('pins', 'abi') }}-${{ hashFiles('source') }}";
    assert_eq!(restore["key"].as_str(), Some(key));
    assert_eq!(steps.last().unwrap()["with"]["key"].as_str(), Some(key));
    assert_eq!(
        restore["restore-keys"].as_str(),
        Some(concat!(
            "chrono-download-v1-fixture-archive-${{ runner.os }}-${{ runner.arch }}-${{ hashFiles('pins', 'abi') }}-\n",
            "chrono-download-v1-fixture-previous-${{ runner.os }}-${{ runner.arch }}-${{ hashFiles('pins', 'abi') }}-\n"
        ))
    );

    let mut layout = config.clone();
    let archive = &mut layout["persistent_cache"]["downloads"]["entries"]["archive"];
    archive["release_install_layout"] = json!(true);
    archive["source_files"] = json!(["source"]);
    let workflow: serde_yaml_ng::Value = serde_yaml_ng::from_str(&render(&layout)).unwrap();
    let steps = workflow["jobs"]["check"]["steps"].as_sequence().unwrap();
    let key = "chrono-download-v1-fixture-archive-${{ runner.os }}-${{ runner.arch }}-layout-v1-${{ steps.chrono_layout_0.outputs.digest }}-${{ hashFiles('pins') }}-${{ hashFiles('source') }}";
    assert_eq!(steps[2]["with"]["key"].as_str(), Some(key));
    assert_eq!(steps.last().unwrap()["with"]["key"].as_str(), Some(key));
    assert_eq!(
        steps[2]["with"]["restore-keys"].as_str(),
        Some(
            "chrono-download-v1-fixture-archive-${{ runner.os }}-${{ runner.arch }}-layout-v1-${{ steps.chrono_layout_0.outputs.digest }}-\n"
        )
    );

    let prior = fs::read(dir.join(SINGLE_WORKFLOW)).unwrap();
    for (value, expected) in [
        ("../*/", "invalid relative path: \"../*\""),
        ("src/*/", "invalid literal download cache path: src/*/"),
    ] {
        let mut invalid = config.clone();
        invalid["persistent_cache"]["downloads"]["entries"]["archive"]["source_files"] =
            json!([value]);
        write(dir, CONFIG, &invalid.to_string());
        assert_eq!(
            chrono_ci::generate(dir, CONFIG, false).unwrap_err(),
            expected
        );
        assert_eq!(fs::read(dir.join(SINGLE_WORKFLOW)).unwrap(), prior);
    }
    for (field, values) in [
        ("source_files", json!([])),
        ("compatibility_files", json!([])),
        ("paths", json!(["out/downloads", "out/downloads"])),
        ("compatibility_files", json!(["pins", "abi", "pins"])),
        ("source_files", json!(["source", "source"])),
        ("consumers", json!(["check", "check"])),
    ] {
        let mut invalid = config.clone();
        invalid["persistent_cache"]["downloads"]["entries"]["archive"][field] = values;
        write(dir, CONFIG, &invalid.to_string());
        assert_eq!(
            chrono_ci::generate(dir, CONFIG, false).unwrap_err(),
            "invalid download cache contract: archive",
            "{field}"
        );
        assert_eq!(fs::read(dir.join(SINGLE_WORKFLOW)).unwrap(), prior);
    }
    let entry = &mut config["persistent_cache"]["downloads"]["entries"]["archive"];
    entry.as_object_mut().unwrap().remove("save_job");
    let read_only = render(&config);
    assert!(!read_only.contains("chrono_download_writer"));
    assert!(!read_only.contains("Save download cache archive"));
    config["persistent_cache"]["downloads"]["entries"]["archive"]["save_job"] = json!("check");
    config["persistent_cache"]
        .as_object_mut()
        .unwrap()
        .remove("protected_save");
    let legacy = render(&config);
    assert!(!legacy.contains("chrono_download_writer"));
    assert!(legacy.contains("always() && !cancelled() && steps.chrono_download_0.outcome"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn single_reusable_check_uses_the_cache_pipeline_and_keeps_its_contract() {
    let root = tempdir().unwrap();
    let dir = root.path();
    let mut config = single_check();
    write(dir, REGISTRY, &exact_registry().to_string());
    let cache = config
        .as_object_mut()
        .unwrap()
        .remove("persistent_cache")
        .unwrap();
    write(dir, CONFIG, &config.to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    let original: serde_yaml_ng::Value =
        serde_yaml_ng::from_str(&fs::read_to_string(dir.join(SINGLE_WORKFLOW)).unwrap()).unwrap();

    config["persistent_cache"] = cache;
    write(dir, CONFIG, &config.to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
    let generated: serde_yaml_ng::Value =
        serde_yaml_ng::from_str(&fs::read_to_string(dir.join(SINGLE_WORKFLOW)).unwrap()).unwrap();
    assert_eq!(original["on"], generated["on"]);
    assert_eq!(generated["jobs"].as_mapping().unwrap().len(), 1);
    let steps = generated["jobs"]["check"]["steps"].as_sequence().unwrap();
    let original_steps = original["jobs"]["check"]["steps"].as_sequence().unwrap();
    let names: Vec<_> = steps
        .iter()
        .map(|step| step["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "Check out exact candidate",
            "Prepare registered caches",
            "Plan registered caches",
            "Restore registered cache cargo",
            "Recover failed cache restores",
            "Bootstrap registered tools",
            "Canonical harness check",
            "Seal producer cache contents",
            "Save registered cache cargo",
            "Preserve actual check evidence",
        ]
    );
    assert_eq!(steps[0], original_steps[0]);
    assert_eq!(steps[1]["id"].as_str(), Some("chrono_cache_prepare"));
    assert_eq!(steps[1]["run"].as_str(), Some("'./prepare'\n"));
    assert_eq!(steps[2]["id"].as_str(), Some("chrono_cache_plan"));
    assert_eq!(
        steps[2]["run"].as_str(),
        Some(
            "'.chrono-harness/bin/cache' plan --host-root . --config '.chrono-harness/cache.json' --consumer 'build' --plan-output '.chrono-harness/state/cache/build/plan.json' --github-output \"$GITHUB_OUTPUT\"\n"
        )
    );
    assert!(steps[2]["if"].is_null());
    assert!(steps[1]["continue-on-error"].is_null());
    assert_eq!(steps[5]["run"], original_steps[1]["run"]);
    assert_eq!(steps[6]["run"], original_steps[2]["run"]);
    assert_eq!(steps[6]["env"], original_steps[2]["env"]);
    assert_eq!(steps[9], original_steps[3]);
    let guard = "github.event_name == 'push' && github.ref_protected == true && github.repository_id == '123' && github.ref == 'refs/heads/dev' && ";
    assert_eq!(
        steps[7]["if"].as_str().unwrap(),
        format!(
            "${{{{ {guard}always() && !cancelled() && steps.chrono_cache_plan.outputs.cache_content_verification == 'producer-manifest/v1' }}}}"
        ),
    );
    let seal = steps[7]["run"].as_str().unwrap();
    assert!(seal.starts_with("if [ \"$GITHUB_REF\" != 'refs/heads/dev' ]; then exit 0; fi\n"));
    assert!(seal.contains(
        "--work 'chrono_cache_work' --bootstrap chrono_cache_bootstrap --save-after-bootstrap"
    ));
    assert_eq!(
        steps[8]["if"].as_str().unwrap(),
        format!(
            "${{{{ {guard}always() && !cancelled() && steps.chrono_cache_plan.outcome == 'success' && steps.chrono_cache_bootstrap.outcome == 'success' && steps.cache_0_restore.outputs.cache-matched-key != steps.chrono_cache_plan.outputs.cache_0_key && steps.chrono_cache_seal.outcome == 'success' && steps.chrono_cache_seal.outputs.cache_0_sealed == 'true' }}}}"
        ),
    );

    let cache = &mut config["persistent_cache"];
    cache.as_object_mut().unwrap().remove("protected_save");
    cache["jobs"]["check"]["save_caches"] = serde_json::json!([]);
    cache["jobs"]["check"]
        .as_object_mut()
        .unwrap()
        .remove("save_after_bootstrap");
    write(dir, CONFIG, &config.to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    let read_only = fs::read_to_string(dir.join(SINGLE_WORKFLOW)).unwrap();
    assert!(read_only.contains("Restore registered cache cargo"));
    assert!(!read_only.contains("actions/cache/save@"));

    let mut compatible = exact_registry();
    compatible["caches"]["cargo"]["restore"] = serde_json::json!("compatible");
    compatible["caches"]["cargo"]["refresh_sources"] = serde_json::json!(true);
    write(dir, REGISTRY, &compatible.to_string());
    assert!(!chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
    assert_eq!(
        fs::read_to_string(dir.join(SINGLE_WORKFLOW)).unwrap(),
        read_only
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn single_check_rejects_unguarded_writes_and_unverified_restores_before_publication() {
    use serde_json::json;
    let root = tempdir().unwrap();
    let dir = root.path();
    let normal = single_check();
    let registry = exact_registry();
    let mut no_writer = normal.clone();
    no_writer["persistent_cache"]
        .as_object_mut()
        .unwrap()
        .remove("protected_save");
    let mut wrong_repo = normal.clone();
    wrong_repo["persistent_cache"]["protected_save"]["repository_id"] = json!(0);
    let mut wrong_branch = normal.clone();
    wrong_branch["persistent_cache"]["protected_save"]["branch"] = json!("dev' || true");
    let mut wrong_job = normal.clone();
    let jobs = wrong_job["persistent_cache"]["jobs"]
        .as_object_mut()
        .unwrap();
    let job = jobs.remove("check").unwrap();
    jobs.insert("other".into(), job);
    let mut compatible = registry.clone();
    compatible["caches"]["cargo"]["restore"] = json!("compatible");
    let mut unverified = registry.clone();
    unverified["caches"]["cargo"]["verify_contents"] = json!(false);
    let mut no_recovery = registry.clone();
    no_recovery["recover_unconfirmed_restores"] = json!(false);
    for (config, plan, error) in [
        (&no_writer, &registry, "writers require protected_save"),
        (
            &wrong_repo,
            &registry,
            "requires a repository ID and literal branch",
        ),
        (
            &wrong_branch,
            &registry,
            "requires a repository ID and literal branch",
        ),
        (
            &wrong_job,
            &registry,
            "invalid persistent cache consumer for job other",
        ),
        (
            &normal,
            &compatible,
            "source refresh for compatible restores",
        ),
        (&normal, &unverified, "requires verified restores"),
        (&normal, &no_recovery, "requires verified restores"),
    ] {
        write(dir, CONFIG, &config.to_string());
        write(dir, REGISTRY, &plan.to_string());
        for verify in [false, true] {
            let actual = chrono_ci::generate(dir, CONFIG, verify).unwrap_err();
            assert!(actual.contains(error), "{actual}");
        }
        let actual = chrono_ci::init(dir, &dir.join(CONFIG)).unwrap_err();
        assert!(actual.contains(error), "{actual}");
        assert!(!dir.join(".chrono-harness/ci/github.json").exists());
        assert!(!dir.join(SINGLE_WORKFLOW).exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn single_check_preserves_policy_error_before_cache_rejection() {
    let root = tempdir().unwrap();
    let dir = root.path();
    let mut config = single_check();
    config["persistent_cache"]
        .as_object_mut()
        .unwrap()
        .remove("protected_save");
    config["bootstrap"] = serde_json::json!(["line\nbreak"]);
    write(dir, CONFIG, &config.to_string());
    let generate = || chrono_ci::generate(dir, CONFIG, false).unwrap_err();
    assert_eq!(generate(), "missing/invalid CI settings");
    config["bootstrap"] = serde_json::json!(["./bootstrap"]);
    write(dir, CONFIG, &config.to_string());
    assert_eq!(
        generate(),
        "single-check cache writers require protected_save"
    );
    assert!(!dir.join(SINGLE_WORKFLOW).exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cache_configuration_rejects_schema_then_relative_path_then_host_path() {
    use serde_json::json;
    let root = tempdir().unwrap();
    let dir = root.path();
    let mut config = single_check();
    config["persistent_cache"]["schema"] = json!("chrono-github-cache/v2");
    config["persistent_cache"]["program"] = json!("../${{");
    write(dir, CONFIG, &config.to_string());
    assert_eq!(
        chrono_ci::generate(dir, CONFIG, false).unwrap_err(),
        "persistent cache requires nonempty chrono-github-cache/v1",
    );

    config["persistent_cache"]["schema"] = json!("chrono-github-cache/v1");
    for (path, error) in [
        ("../${{", "invalid relative path: \"../${{\""),
        (
            "tool/bin",
            "persistent cache paths must belong to host .chrono-harness",
        ),
        (
            ".chrono-harness/工具${{",
            "persistent cache paths must belong to host .chrono-harness",
        ),
    ] {
        config["persistent_cache"]["program"] = json!(path);
        write(dir, CONFIG, &config.to_string());
        assert_eq!(chrono_ci::generate(dir, CONFIG, false).unwrap_err(), error);
        assert!(!dir.join(SINGLE_WORKFLOW).exists());
    }

    config["persistent_cache"]["program"] = json!(".chrono-harness/工具${");
    write(dir, CONFIG, &config.to_string());
    write(dir, REGISTRY, &exact_registry().to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());

    config["persistent_cache"]["jobs"] = json!({});
    write(dir, CONFIG, &config.to_string());
    assert_eq!(
        chrono_ci::generate(dir, CONFIG, false).unwrap_err(),
        "persistent cache requires nonempty chrono-github-cache/v1",
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn planner_registry_errors_follow_validation_and_consumer_order() {
    use serde_json::json;
    let root = tempdir().unwrap();
    let dir = root.path();
    let config = single_check();
    write(dir, CONFIG, &config.to_string());
    let mut registry = exact_registry();
    write(dir, REGISTRY, &registry.to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    let original = fs::read(dir.join(SINGLE_WORKFLOW)).unwrap();
    let reject = |expected| {
        for verify in [false, true] {
            assert_eq!(
                chrono_ci::generate(dir, CONFIG, verify).unwrap_err(),
                expected
            );
        }
        assert_eq!(
            chrono_ci::init(dir, &dir.join(CONFIG)).unwrap_err(),
            expected
        );
        assert_eq!(fs::read(dir.join(SINGLE_WORKFLOW)).unwrap(), original);
        assert!(!dir.join(".chrono-harness/ci/github.json").exists());
    };

    registry["require_primary_checkout"] = json!("true");
    registry["caches"] = json!([]);
    write(dir, REGISTRY, &registry.to_string());
    reject("native persistent cache needs the planner schema and explicit primary-checkout guard");

    registry["require_primary_checkout"] = json!(true);
    write(dir, REGISTRY, &registry.to_string());
    reject("persistent cache registry needs caches");

    registry["caches"] = exact_registry()["caches"].clone();
    registry["caches"]["cargo"]["consumers"] = json!([null, 7, {"name": "build"}, "BUILD"]);
    registry["recover_failed_restores"] = json!(false);
    write(dir, REGISTRY, &registry.to_string());
    reject("persistent cache references differ from consumer build");

    registry["caches"]["cargo"]["consumers"]
        .as_array_mut()
        .unwrap()
        .push(json!("build"));
    write(dir, REGISTRY, &registry.to_string());
    reject(
        "single-check cache cargo requires verified restores with failed and unconfirmed recovery, and source refresh for compatible restores",
    );

    registry["recover_failed_restores"] = json!(true);
    write(dir, REGISTRY, &registry.to_string());
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn single_check_validates_each_selected_restore_before_publication() {
    use serde_json::json;

    const ADOPTED: &str = ".chrono-harness/ci/github.json";
    let root = tempdir().unwrap();
    let dir = root.path();
    let mut config = single_check();
    let mut registry = exact_registry();
    write(dir, CONFIG, &config.to_string());
    write(dir, REGISTRY, &registry.to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    let workflow = dir.join(SINGLE_WORKFLOW);
    let original = fs::read(&workflow).unwrap();

    let job = &mut config["persistent_cache"]["jobs"]["check"];
    job["caches"] = json!(["a"]);
    job["save_after_bootstrap"] = json!(["a"]);
    write(dir, CONFIG, &config.to_string());

    let assert_unpublished = || {
        assert_eq!(fs::read(&workflow).unwrap(), original);
        assert!(!dir.join(ADOPTED).exists());
    };
    let reject = |expected| {
        for verify in [false, true] {
            assert_eq!(
                chrono_ci::generate(dir, CONFIG, verify).unwrap_err(),
                expected
            );
            assert_unpublished();
        }
        assert_eq!(
            chrono_ci::init(dir, &dir.join(CONFIG)).unwrap_err(),
            expected
        );
        assert_unpublished();
    };

    registry["caches"] = json!({
        "a": {"consumers":["build"], "restore":"exact", "verify_contents":true},
        "a-extra": {"consumers":["other"], "restore":"compatible", "verify_contents":true},
        "b": {"consumers":["build"], "restore":"compatible", "verify_contents":true},
    });
    write(dir, REGISTRY, &registry.to_string());
    reject("persistent cache references differ from consumer build");

    config["persistent_cache"]["jobs"]["check"]["caches"] = json!(["a", "b"]);
    write(dir, CONFIG, &config.to_string());
    reject(
        "single-check cache b requires verified restores with failed and unconfirmed recovery, and source refresh for compatible restores",
    );

    registry["caches"]["b"]["refresh_sources"] = json!(true);
    write(dir, REGISTRY, &registry.to_string());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    let generated = fs::read_to_string(&workflow).unwrap();
    assert!(generated.contains("Restore registered cache a\n"));
    assert!(generated.contains("Restore registered cache b\n"));
    assert!(!generated.contains("Restore registered cache a-extra\n"));
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
    assert!(chrono_ci::init(dir, &dir.join(CONFIG)).unwrap());
    assert!(!chrono_ci::generate(dir, ADOPTED, true).unwrap());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_host_command_has_one_writer_and_verify_preserves_drift() {
    let root = tempdir().unwrap();
    let dir = root.path();
    write(
        dir,
        REGISTRY,
        r#"{"schema":"chrono-cache/v2","require_primary_checkout":true,"caches":{"cargo":{"consumers":["build"]}}}"#,
    );
    write(dir, CONFIG, &source(&["build", "again"]));
    let error = chrono_ci::generate(dir, CONFIG, false).unwrap_err();
    assert!(error.contains("E_CACHE_SAVE_OWNERSHIP"), "{error}");
    assert!(!dir.join(".github").exists());
    write(dir, CONFIG, &source(&["build"]));
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
    let output = ".github/actions/build/action.yml";
    let text = fs::read_to_string(dir.join(output)).unwrap();
    let sequence = [
        "actions/cache/restore@",
        "Recover failed cache restores",
        "'./native.sh' 'two words'",
        "Seal producer cache contents",
        "actions/cache/save@",
    ];
    let positions = sequence.map(|needle| text.find(needle).unwrap());
    assert!(positions.windows(2).all(|pair| pair[0] < pair[1]));
    assert_eq!(text.matches("'./native.sh' 'two words'").count(), 1);
    for (bad_bytes, error) in [
        (b"\xff# host edit\n".as_slice(), "owned output is not UTF-8"),
        (
            b"# host edit\n".as_slice(),
            "unowned workflow collision: .github/actions/build/action.yml",
        ),
    ] {
        fs::write(dir.join(output), bad_bytes).unwrap();
        for verify in [true, false] {
            assert_eq!(chrono_ci::generate(dir, CONFIG, verify).unwrap_err(), error);
            assert_eq!(fs::read(dir.join(output)).unwrap(), bad_bytes);
        }
    }
    let drift = format!("{text}# host edit\n");
    write(dir, output, &drift);
    assert!(
        chrono_ci::generate(dir, CONFIG, true)
            .unwrap_err()
            .contains("drift")
    );
    assert_eq!(fs::read_to_string(dir.join(output)).unwrap(), drift);
    fs::remove_file(dir.join(output)).unwrap();
    assert_eq!(
        chrono_ci::generate(dir, CONFIG, true).unwrap_err(),
        "generated native cache action drift: .github/actions/build/action.yml",
    );
    assert!(!dir.join(output).exists());
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert_eq!(fs::read_to_string(dir.join(output)).unwrap(), text);
    for _ in 0..2 {
        assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn both_public_modes_reject_unregistered_combinations_and_leave_outputs_alone() {
    let root = tempdir().unwrap();
    let dir = root.path();
    write(
        dir,
        REGISTRY,
        r#"{"schema":"chrono-cache/v2","require_primary_checkout":true,"caches":{"cargo":{"consumers":["build"]}}}"#,
    );
    let normal = source(&["build"]);
    let downloads = normal.replace(r#""jobs":{"build":{"need""#,r#""downloads":{"schema":"chrono-github-downloads/v1","namespace":"host","environment":{},"entries":{}},"jobs":{"build":{"need""#);
    assert_ne!(downloads, normal);
    for (path, config, error) in [
        (
            "policy/actions.json",
            normal.clone(),
            "host CI registration",
        ),
        (
            CONFIG,
            configured_jobs(&[], &[]),
            "requires its registered job",
        ),
        (
            CONFIG,
            configured_jobs(&["build"], &[]),
            "requires its registered job",
        ),
        (
            CONFIG,
            configured_jobs(&["build"], &["build", "extra"]),
            "requires its registered job",
        ),
        (
            CONFIG,
            configured_jobs(&["other"], &["build"]),
            "requires its registered job",
        ),
        (CONFIG, downloads, "register native download directories"),
        (
            CONFIG,
            normal.replace(
                ".github/actions/build/action.yml",
                "actions/build/action.yml",
            ),
            "distinct .github/actions",
        ),
    ] {
        write(dir, path, &config);
        for verify in [false, true] {
            let found = chrono_ci::generate(dir, path, verify).unwrap_err();
            assert!(found.contains(error), "{found}");
            assert!(!dir.join(".github").exists());
        }
    }

    let two = source(&["a", "b"]).replace(
        r#""caches":["cargo"]"#,
        r#""save_caches":[],"caches":["cargo"]"#,
    );
    let shared = two.replace(
        ".github/actions/b/action.yml",
        ".github/actions/a/action.yml",
    );
    write(dir, CONFIG, &shared);
    let error = chrono_ci::generate(dir, CONFIG, false).unwrap_err();
    assert!(error.contains("distinct .github/actions"), "{error}");
    assert!(!dir.join(".github").exists());

    write(dir, CONFIG, &two);
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
    let output = dir.join(".github/actions/b/action.yml");
    let before = fs::read(&output).unwrap();
    write(dir, CONFIG, &shared);
    let error = chrono_ci::generate(dir, CONFIG, true).unwrap_err();
    assert!(error.contains("distinct .github/actions"), "{error}");
    assert_eq!(fs::read(&output).unwrap(), before);

    write(dir, CONFIG, &two);
    let first = dir.join(".github/actions/a/action.yml");
    let first_original = fs::read_to_string(&first).unwrap();
    let first_drift = format!("{first_original}# local drift\n");
    let second_unowned = b"# host-owned action\n";
    fs::write(&first, &first_drift).unwrap();
    fs::write(&output, second_unowned).unwrap();

    assert_eq!(
        chrono_ci::generate(dir, CONFIG, false).unwrap_err(),
        "unowned workflow collision: .github/actions/b/action.yml"
    );
    assert_eq!(fs::read(&first).unwrap(), first_drift.as_bytes());
    assert_eq!(fs::read(&output).unwrap(), second_unowned);
    assert_eq!(
        chrono_ci::generate(dir, CONFIG, true).unwrap_err(),
        "generated native cache action drift: .github/actions/a/action.yml"
    );
    assert_eq!(fs::read(&first).unwrap(), first_drift.as_bytes());
    assert_eq!(fs::read(&output).unwrap(), second_unowned);

    fs::write(&output, &before).unwrap();
    assert!(chrono_ci::generate(dir, CONFIG, false).unwrap());
    assert_eq!(fs::read(&first).unwrap(), first_original.as_bytes());
    assert_eq!(fs::read(&output).unwrap(), before);
    assert!(!chrono_ci::generate(dir, CONFIG, true).unwrap());
}
