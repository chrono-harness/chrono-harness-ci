#[cfg(unix)]
#[test]
fn installed_runner_can_link_to_its_release_outside_the_checkout() {
    use chrono_ci::units::installed_runner_sha256;
    use std::{fs, os::unix::fs::symlink};

    let root = tempfile::tempdir().unwrap();
    let releases = tempfile::tempdir().unwrap();
    let exe = releases.path().join("chrono-harness");
    fs::write(&exe, b"abc").unwrap();
    let bin = root.path().join("bin");
    fs::create_dir(&bin).unwrap();
    symlink(&exe, bin.join("runner")).unwrap();
    let digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    assert_eq!(
        installed_runner_sha256(root.path(), "bin/runner").unwrap(),
        digest
    );
    fs::write(root.path().join("runner"), b"abc").unwrap();
    assert_eq!(
        installed_runner_sha256(root.path(), "runner").unwrap(),
        digest
    );
    symlink(releases.path(), root.path().join("other")).unwrap();
    assert!(installed_runner_sha256(root.path(), "other/chrono-harness").is_err());
    assert!(installed_runner_sha256(root.path(), "../runner").is_err());
    fs::remove_file(exe).unwrap();
    assert!(installed_runner_sha256(root.path(), "bin/runner").is_err());
}

#[test]
fn offline_initial_inventory_rejects_invalid_scope_and_dependency_graph() {
    use chrono_ci::initial::{Binding, Profile};
    let binding = |id: &str, after: &[&str]| Binding {
        id: id.into(),
        executable: format!("bin/{id}"),
        version: "1".into(),
        sha256: Some("e".repeat(64)),
        argv: vec![],
        selector: "every-initial".into(),
        after: after.iter().map(|id| id.to_string()).collect(),
        modes: vec!["inventory".into()],
    };
    let mut profile = Profile {
        schema: "chrono-initial-check/v1".into(),
        host_config: ".chrono-harness/config.json".into(),
        judges: vec![binding("last", &["first"]), binding("first", &[])],
        timeout_seconds: 1,
        stdout_limit_bytes: 64 * 1024 * 1024,
    };
    assert!(profile.validate().is_ok());
    for edges in [
        vec!["missing".into()],
        vec!["last".into()],
        vec!["first".into(), "first".into()],
    ] {
        profile.judges[0].after = edges;
        assert!(profile.validate().is_err());
    }
    profile.judges[0].after = vec!["first".into()];
    profile.judges[0].modes = vec!["evaluate".into()];
    assert!(profile.validate().is_err());
    profile.judges[0].modes = vec!["inventory".into()];
    profile.judges[0].sha256 = Some("A".repeat(64));
    assert!(profile.validate().is_err());
}
#[test]
fn repeated_nested_members_are_rejected_before_projection() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("ci.json");
    std::fs::write(
        &path,
        br#"{"settings":[{"name":"original","name":"changed"}]}"#,
    )
    .unwrap();
    let error = chrono_ci::load(&path).unwrap_err();
    assert!(error.contains("duplicate JSON member name"), "{error}");
}

#[test]
fn pull_request_selection_uses_the_observed_first_parent() {
    use chrono_ci::verified_literals::pull_request_base;

    for width in [40, 64] {
        let base = "a".repeat(width);
        let head = "b".repeat(width);
        let parents = vec![base.clone(), head.clone()];
        assert_eq!(pull_request_base(&parents, &head), Some(base.as_str()));
        for rejected in [
            vec![],
            vec![base.clone()],
            vec![base.clone(), head.clone(), base.clone()],
            vec![head.clone(), base.clone()],
            vec!["0".repeat(width), head.clone()],
            vec!["A".repeat(width), head.clone()],
        ] {
            assert_eq!(pull_request_base(&rejected, &head), None);
        }
        for malformed in ["a".repeat(39), "0".repeat(width), "G".repeat(width)] {
            let parents = vec![base.clone(), malformed.clone()];
            assert_eq!(pull_request_base(&parents, &malformed), None);
        }
    }
}

#[test]
fn native_check_inputs_admits_paired_workflow_arguments_and_bounded_requests() {
    use std::io::{Seek, Write};
    use std::os::unix::fs::symlink;
    use std::process::{Command, Stdio};

    let root = tempfile::tempdir().unwrap();
    let host = root.path().join("host");
    let alias = root.path().join("alias");
    std::fs::create_dir_all(host.join(".chrono-harness/ci")).unwrap();
    symlink(&host, &alias).unwrap();
    std::fs::write(host.join(".chrono-harness/ci/units.json"), b"?").unwrap();
    let args = [
        "--config",
        ".chrono-harness/ci/units.json",
        "--event-env",
        "GITHUB_EVENT_NAME",
        "--payload-env",
        "GITHUB_EVENT_PATH",
        "--revision-env",
        "CHRONO_WORKFLOW_REVISION",
        "--repository-env",
        "GITHUB_REPOSITORY",
    ];
    let check = |flags: &[&str], request: &[u8], diagnostic: &str| {
        let mut stdin = tempfile::tempfile().unwrap();
        stdin.write_all(request).unwrap();
        stdin.rewind().unwrap();
        let output = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(&host)
            .arg("check-inputs")
            .args(flags)
            .env_clear()
            .stdin(Stdio::from(stdin))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        let message = std::str::from_utf8(&output.stderr).unwrap();
        assert!(
            message.starts_with("E_CI: ") && message.contains(diagnostic),
            "{flags:?}: {message}"
        );
    };
    check(&[], b"", "check-inputs requires declared paired arguments");
    check(
        &["--config"],
        b"",
        "check-inputs requires declared paired arguments",
    );
    check(
        &["--other", "x"],
        b"",
        "unknown/duplicate input producer argument",
    );
    for pair in args.chunks_exact(2) {
        let mut duplicate = args.to_vec();
        duplicate.extend(pair);
        check(&duplicate, b"", "unknown/duplicate input producer argument");
    }
    check(&args[2..], b"", "input producer --config missing");
    let original = include_str!("fixtures/native-check-input.json");
    let recorded_root = "/home/runner/work/chrono-harness-example/chrono-harness-example";
    let relative = original.replace(recorded_root, ".");
    let root_error = "invalid check input request/source/root";
    check(&args, relative.as_bytes(), root_error);
    check(
        &args,
        original
            .replace(recorded_root, root.path().to_str().unwrap())
            .as_bytes(),
        root_error,
    );
    // A canonical alias reaches config decoding after the root check.
    check(
        &args,
        original
            .replace(recorded_root, alias.to_str().unwrap())
            .as_bytes(),
        "expected value",
    );
    let limit = 64 * 1024 * 1024;
    let mut padded = relative.into_bytes();
    padded.resize(limit - 1, b' ');
    check(&args, &padded, root_error);
    padded.push(b' ');
    check(&args, &padded, root_error);
    padded.push(b' ');
    check(&args, &padded, "check input request exceeds bound");
}

#[test]
fn protected_artifacts_bind_the_job_attempt_digest_and_protected_branch() {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        fs,
        os::unix::fs::PermissionsExt,
        process::{Command, Stdio},
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let program = std::env::var_os("CHRONO_TEST_CI").unwrap();
    let data = b"published archive";
    let sha = "a".repeat(40);
    let source =
        json!({"id":7,"repository_id":4,"head_repository_id":4,"head_branch":"dev","head_sha":sha});
    let artifact = json!({"id":12,"name":"results","expired":false,"workflow_run":source,
        "digest":format!("sha256:{}", Sha256::digest(data).iter().map(|b| format!("{b:02x}")).collect::<String>()), "size_in_bytes":data.len()});
    let run = json!({"id":7,"repository":{"id":4},"head_repository":{"id":4},"head_branch":"dev",
        "head_sha":sha,"event":"push","path":".github/workflows/build.yml","status":"completed",
        "conclusion":"success","run_attempt":2});
    let job = json!({"run_id":7,"run_attempt":2,"head_sha":sha,"name":"publish","status":"completed",
        "conclusion":"success","steps":[{"name":"Upload outputs","conclusion":"success"}]});
    let req = json!({"repository":"example/project","repository_id":4,"artifact":"results",
        "branches":["dev"],"workflow":".github/workflows/build.yml","job":"publish","step":"Upload outputs",
        "timeout_ms":20000,"request_timeout_ms":5000,"metadata_bytes":2048,"archive_bytes":64,
        "total_bytes":64,"max_candidates":2});
    let gh = root.join("gh");
    fs::write(
        &gh,
        r#"#!/bin/sh
case "$2" in
  repos/example/project/actions/artifacts\?name=results\&per_page=100) cat list ;;
  repos/example/project/branches/dev) cat branch ;;
  repos/example/project/actions/runs/7) cat run ;;
  repos/example/project/compare/*) cat history ;;
  repos/example/project/actions/runs/7/attempts/2/jobs\?per_page=100) cat jobs ;;
  repos/example/project/actions/artifacts/12/zip) cat archive ;;
  *) exit 2 ;;
esac
"#,
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(root.join("archive"), data).unwrap();
    fs::write(root.join("run"), run.to_string()).unwrap();
    let out = root.join("stage");
    fs::create_dir(&out).unwrap();
    let mut paths = vec![root.to_path_buf()];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    let path = std::env::join_paths(paths).unwrap();
    let check = |protected: bool, comparison: &str, job: Value, item: Value| {
        fs::write(root.join("list"), json!({"artifacts":[item]}).to_string()).unwrap();
        fs::write(
            root.join("branch"),
            json!({"name":"dev","protected":protected,
            "commit":{"sha":"b".repeat(40)}})
            .to_string(),
        )
        .unwrap();
        fs::write(
            root.join("history"),
            json!({"status":comparison}).to_string(),
        )
        .unwrap();
        fs::write(root.join("jobs"), json!({"jobs":[job]}).to_string()).unwrap();
        let mut child = Command::new(&program)
            .current_dir(root)
            .env("PATH", &path)
            .arg("protected-artifacts")
            .arg("--stage-parent")
            .arg(&out)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), &req).unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let receipt: Value = serde_json::from_slice(&result.stdout).unwrap();
        let staged = std::path::Path::new(receipt["path"].as_str().unwrap());
        let archives = receipt["archives"].as_array().unwrap();
        if let Some(entry) = archives.first() {
            assert_eq!(
                entry["producer"],
                json!({"repository_id":4,"run_id":7,"attempt":2,"sha":sha,"branch":"dev"})
            );
            assert_eq!(
                fs::read(staged.join(entry["name"].as_str().unwrap())).unwrap(),
                data
            );
        }
        fs::remove_dir_all(staged).unwrap();
        (archives.len(), receipt["transferred"].as_u64().unwrap())
    };
    assert_eq!(
        check(true, "ahead", job.clone(), artifact.clone()),
        (1, data.len() as u64)
    );
    assert_eq!(check(false, "ahead", job.clone(), artifact.clone()), (0, 0));
    assert_eq!(
        check(true, "diverged", job.clone(), artifact.clone()),
        (0, 0)
    );
    let mut stale = job.clone();
    stale["run_attempt"] = json!(1);
    assert_eq!(check(true, "ahead", stale, artifact.clone()), (0, 0));
    let mut bad = artifact;
    bad["digest"] = json!(format!("sha256:{}", "0".repeat(64)));
    assert_eq!(check(true, "ahead", job, bad), (0, data.len() as u64));
}
