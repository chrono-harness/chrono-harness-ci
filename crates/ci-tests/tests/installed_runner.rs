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
        argv: vec![],
        selector: "every-initial".into(),
        after: after.iter().map(|id| id.to_string()).collect(),
        modes: vec!["inventory".into()],
    };
    let mut profile = Profile {
        schema: "chrono-initial-check/v2".into(),
        host_config: ".chrono-harness/config.json".into(),
        judges: vec![binding("last", &["first"]), binding("first", &[])],
        timeout_seconds: 1,
        stdout_limit_bytes: 64 * 1024 * 1024,
    };
    assert!(initial_result(true, profile.validate().is_ok()));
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
    for key in ["sha256", "version"] {
        for removed in [serde_json::Value::Null, serde_json::json!("old")] {
            let mut value = serde_json::to_value(&profile).unwrap();
            value["judges"][0][key] = removed;
            assert!(serde_json::from_value::<Profile>(value).is_err());
        }
    }
    profile.schema = "chrono-initial-check/v1".into();
    assert!(initial_result(false, profile.validate().is_ok()));
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn initial_result(current: bool, admitted: bool) -> (valid: bool)
    ensures valid == (if current { admitted } else { !admitted }),
{
    current == admitted
}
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
fn initial_inventory_keeps_registration_error_order_and_checks_all_edges() {
    use chrono_ci::initial::{Binding, Profile};
    let judge = |id: &str, after: &[&str]| Binding {
        id: id.into(),
        executable: format!("bin/{id}"),
        argv: vec!["--offline".into()],
        selector: "every-initial".into(),
        after: after.iter().map(|s| s.to_string()).collect(),
        modes: vec!["inventory".into()],
    };
    let mut cfg = Profile {
        schema: "chrono-initial-check/v2".into(),
        host_config: ".chrono-harness/host.json".into(),
        judges: vec![],
        timeout_seconds: 1,
        stdout_limit_bytes: 1,
    };
    let error = |p: &Profile| p.validate().unwrap_err();
    assert_eq!(error(&cfg), "no configured judges");
    cfg.judges = vec![
        judge("z", &["waiting", "first"]),
        judge("a", &["second"]),
        judge("waiting", &[]),
    ];
    assert_eq!(error(&cfg), "missing predecessor first");
    cfg.judges[1].modes.push("inventory".into());
    assert_eq!(error(&cfg), "unsupported judge transport selection/mode");
    cfg.judges[1].id = "z".into();
    assert_eq!(error(&cfg), "duplicate/empty judge ID");
    cfg.judges[1].executable = "../bin".into();
    assert_eq!(error(&cfg), "invalid relative path: \"../bin\"");
    cfg.judges = vec![judge("a", &["b", "c", "b"])];
    assert_eq!(error(&cfg), "duplicate predecessor");
    cfg.judges = vec![judge("z", &["a", "b"]), judge("b", &["z"]), judge("a", &[])];
    assert_eq!(error(&cfg), "judge dependency cycle");
    cfg.judges[1].after = vec!["a".into()];
    assert_eq!(cfg.validate(), Ok(()));
    cfg.host_config = ".chrono-harness-other/x".into();
    assert_eq!(error(&cfg), "invalid initial profile/config/limits");
    cfg.timeout_seconds = 0;
    cfg.host_config = "../host".into();
    assert_eq!(error(&cfg), "invalid relative path: \"../host\"");
}

#[test]
fn initial_inventory_cli_opts_in_and_preserves_an_adoption_conflict() {
    use serde_json::json;
    use std::{fs, process::Command};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let inventory = ".chrono-harness/ci/initial.json";
    let config = ".chrono-harness/ci/github.json";
    let workflow = ".github/workflows/check.yml";
    let mut input = json!({
        "schema":"chrono-github-ci/v4", "workflow_path":workflow,"name":"check",
        "runs_on":"macos-15","push_branches":["dev"],"pull_request_branches":["dev"],
        "branch_creation_base_ref":"refs/heads/dev","timeout_minutes":1,
        "checkout_action":format!("actions/checkout@{}", "1".repeat(40)),
        "upload_artifact_action":format!("actions/upload-artifact@{}", "2".repeat(40)),
        "bootstrap":["offline"],"runner":"bin/runner","generator":"bin/ci",
        "check_config":".chrono-harness/ci/check.json","facts_config":".chrono-harness/config.json",
        "context_path":".chrono-harness/state/evidence/context.json",
        "artifact_directory":".chrono-harness/state/evidence/"
    });
    let run = |op: &str, path: &str| {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root)
            .env_clear()
            .args([op, "--host-root", ".", "--config", path])
            .output()
            .unwrap()
    };
    let expect = |op: &str, path: &str, code: i32, stdout: &str, stderr: &str| {
        let out = run(op, path);
        assert_eq!(out.status.code(), Some(code), "{op} {out:?}");
        assert_eq!(out.stdout, stdout.as_bytes());
        assert_eq!(out.stderr, stderr.as_bytes());
    };
    let store =
        |value: &serde_json::Value| fs::write(root.join("source.json"), value.to_string()).unwrap();
    let absent = input.clone();
    input["initial_inventory"] = serde_json::Value::Null;
    store(&input);
    let null = run("init", "source.json");
    assert_eq!(null.status.code(), Some(1));
    assert!(null.stdout.is_empty());
    assert!(
        String::from_utf8(null.stderr)
            .unwrap()
            .contains("invalid type: null")
    );
    let row = |id: &str, after: &[&str]| {
        json!({
            "id":id,"executable":format!("bin/{id}"),"argv":["-v"],"selector":"every-initial",
            "after":after,"modes":["inventory"]
        })
    };
    let mut profile = json!({
        "schema":"chrono-initial-check/v2","host_config":".chrono-harness/config.json",
        "judges":[row("last",&["first","missing"]),row("first",&[])],
        "timeout_seconds":30,"stdout_limit_bytes":1024
    });
    input["initial_inventory"] = json!({"path":inventory,"profile":profile});
    store(&input);
    expect(
        "init",
        "source.json",
        1,
        "",
        "E_CI: missing predecessor missing\n",
    );
    assert!(!root.join(inventory).exists());
    profile["judges"][0]["after"] = json!(["first"]);
    input["initial_inventory"]["profile"] = profile.clone();
    store(&input);
    fs::create_dir_all(root.join(".chrono-harness/ci")).unwrap();
    fs::write(root.join(inventory), b"mine\n").unwrap();
    expect(
        "init",
        "source.json",
        1,
        "",
        "E_CI: initial inventory adoption collision: .chrono-harness/ci/initial.json\n",
    );
    assert_eq!(fs::read(root.join(inventory)).unwrap(), b"mine\n");
    assert!(!root.join(workflow).exists() && !root.join(config).exists());
    fs::remove_file(root.join(inventory)).unwrap();
    expect("init", "source.json", 0, "initialized; changed=true\n", "");
    let bytes = fs::read(root.join(inventory)).unwrap();
    assert!(bytes.ends_with(b"}\n"));
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&bytes).unwrap(),
        profile
    );
    expect("verify", config, 0, "verify; changed=false\n", "");
    let previous = ".chrono-harness/ci/previous.json";
    fs::copy(root.join(config), root.join(previous)).unwrap();
    let migrate = || {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root)
            .env_clear()
            .args([
                "migrate",
                "--host-root",
                ".",
                "--config",
                config,
                "--from",
                previous,
                "--previous-config",
                config,
            ])
            .output()
            .unwrap()
    };
    let migrated = migrate();
    assert_eq!(migrated.status.code(), Some(0), "{migrated:?}");
    assert!(migrated.stderr.is_empty());
    let report: serde_json::Value = serde_json::from_slice(&migrated.stdout).unwrap();
    assert_eq!(report["status"], "migrated");
    assert_eq!(report["written_workflows"], json!([]));
    assert_eq!(report["retired_workflows"], json!([]));
    assert_eq!(fs::read(root.join(inventory)).unwrap(), bytes);
    input["initial_inventory"]["profile"]["timeout_seconds"] = json!(31);
    fs::write(root.join(previous), input.to_string()).unwrap();
    let conflict = migrate();
    assert_eq!(conflict.status.code(), Some(1));
    assert!(conflict.stdout.is_empty());
    assert_eq!(
        conflict.stderr,
        b"E_CI: standalone short migration must preserve the exact initial inventory declaration\n"
    );
    assert_eq!(fs::read(root.join(inventory)).unwrap(), bytes);
    fs::write(root.join(inventory), &bytes[..bytes.len() - 1]).unwrap();
    let generated = fs::read(root.join(workflow)).unwrap();
    let drifted = &generated[..generated.len() - 1];
    fs::write(root.join(workflow), drifted).unwrap();
    expect(
        "verify",
        config,
        1,
        "",
        "E_CI: generated workflow drift: .github/workflows/check.yml\n",
    );
    assert_eq!(fs::read(root.join(workflow)).unwrap(), drifted);
    assert_eq!(
        fs::read(root.join(inventory)).unwrap(),
        &bytes[..bytes.len() - 1]
    );
    // An inventory read refusal precedes even a known workflow drift.
    #[cfg(unix)]
    {
        let file = root.join(inventory);
        fs::remove_file(&file).unwrap();
        std::os::unix::fs::symlink(root.join(previous), &file).unwrap();
        assert_eq!(
            chrono_ci::generate(root, config, true).unwrap_err(),
            format!("symlink path is not allowed: {}", file.display())
        );
        fs::remove_file(&file).unwrap();
        fs::write(&file, &bytes[..bytes.len() - 1]).unwrap();
    }
    // Use this process's staging name to fail the actual writer at each destination.
    let stage = format!(".chrono-ci-{}.tmp", std::process::id());
    let busy = root.join(inventory).with_file_name(&stage);
    fs::write(&busy, b"busy").unwrap();
    assert!(chrono_ci::generate(root, config, false).is_err());
    assert_eq!(fs::read(root.join(workflow)).unwrap(), drifted);
    assert_eq!(
        fs::read(root.join(inventory)).unwrap(),
        &bytes[..bytes.len() - 1]
    );
    let second = root.join(workflow).with_file_name(&stage);
    fs::rename(&busy, &second).unwrap();
    assert!(chrono_ci::generate(root, config, false).is_err());
    assert_eq!(fs::read(root.join(inventory)).unwrap(), bytes);
    assert_eq!(fs::read(root.join(workflow)).unwrap(), drifted);
    assert_eq!(fs::read(&second).unwrap(), b"busy");
    fs::remove_file(second).unwrap();
    assert_eq!(chrono_ci::generate(root, config, false), Ok(true));
    assert_eq!(fs::read(root.join(workflow)).unwrap(), generated);
    fs::write(root.join(inventory), &bytes[..bytes.len() - 1]).unwrap();
    expect(
        "verify",
        config,
        1,
        "",
        "E_CI: generated initial inventory drift: .chrono-harness/ci/initial.json\n",
    );
    assert_eq!(
        fs::read(root.join(inventory)).unwrap(),
        &bytes[..bytes.len() - 1]
    );
    expect("generate", config, 0, "generate; changed=true\n", "");
    assert_eq!(fs::read(root.join(inventory)).unwrap(), bytes);
    fs::remove_file(root.join(inventory)).unwrap();
    fs::write(root.join(config), absent.to_string()).unwrap();
    expect("generate", config, 0, "generate; changed=false\n", "");
    assert!(!root.join(inventory).exists());
}

#[cfg(verus_keep_ghost)]
verus! {
fn preflight_before_drift(first:String,second:String) {
    use super::policy::single_projection::generation_inputs;
    let stopped = generation_inputs(Err::<bool,_>(first),
        |_:&bool| -> Result<bool,String> requires false, { Ok(false) });
    assert(stopped == Err::<(bool,bool),String>(first));
    let later = generation_inputs(Ok(false),
        |same:&bool| -> (r:Result<bool,String>) requires !*same,
            ensures r == Err::<bool,String>(second), { Err(second) });
    assert(later == Err::<(bool,bool),String>(second));
    let pair = generation_inputs(Ok(false),
        |same:&bool| -> (r:Result<bool,String>) requires !*same,
            ensures r == Ok::<bool,String>(true), { Ok(true) });
    assert(pair == Ok::<_,String>((false,true)));
}

fn inventory_priority(path:&str,workflow:&str,data:&[u8]) {
    use super::policy::single_projection::{Generation,publish_generation};
    let no_write = |_:&str,_:&[u8]| -> Result<(),String> requires false, { Ok(()) };
    let both = publish_generation(Generation::Check(Some((path,data,false))),
        true,workflow,data,false,no_write);
    assert(both matches Err(e) && e@ == "generated workflow drift: "@ + workflow@);
    let one = publish_generation(Generation::Check(Some((path,data,false))),
        true,workflow,data,true,no_write);
    assert(one matches Err(e) && e@ == "generated initial inventory drift: "@ + path@);
    let kept = publish_generation(Generation::Check(Some((path,data,true))),
        false,workflow,data,true,no_write);
    assert(kept == Ok::<bool,String>(false));
}

fn write_prefix(path:&str,workflow:&str,inventory:&[u8],yaml:&[u8],error:String)
    requires path@ != workflow@,
{
    use super::policy::single_projection::{Generation,publish_generation};
    let blocked = publish_generation(Generation::Check(Some((path,inventory,false))),
        false,workflow,yaml,false,|p:&str,b:&[u8]| -> (r:Result<(),String>)
            requires p == path && b == inventory,
            ensures r == Err::<(),String>(error), { Err(error.clone()) });
    assert(blocked == Err::<bool,String>(error));
    let later = publish_generation(Generation::Check(Some((path,inventory,false))),
        false,workflow,yaml,false,|p:&str,b:&[u8]| -> (r:Result<(),String>)
            requires (p == path && b == inventory) || (p == workflow && b == yaml),
            ensures if p@ == path@ { r is Ok } else { r == Err::<(),String>(error) },
            { if str::eq(p,path) { Ok(()) } else { Err(error.clone()) } });
    assert(later == Err::<bool,String>(error));
    let only = publish_generation(Generation::Check(Some((path,inventory,true))),
        false,workflow,yaml,false,|p:&str,b:&[u8]| -> (r:Result<(),String>)
            requires p == workflow && b == yaml, ensures r is Ok, { Ok(()) });
    assert(only == Ok::<bool,String>(true));
}

fn opt_out_skips_encoding_and_read() {
    use super::policy::{initial_profile::Profile,single_projection::*};
    let item = inventory_bytes(None, |_:&Profile| -> Result<Vec<u8>,String> requires false, { Err(String::new()) });
    assert(item matches Ok(None));
    let same = inventory_status(None,InventoryUse::Generate,
        |_:&str| -> Result<Option<Vec<u8>>,String> requires false, { Ok(None) });
    assert(same == Ok::<bool,String>(true));
}

fn selected_inventory_keeps_path_and_final_byte(item:&super::policy::single_projection::InitialInventory,
    bytes:Vec<u8>) {
    use super::policy::{initial_profile::Profile,single_projection::inventory_bytes};
    let ghost raw = bytes;
    let result = inventory_bytes(Some(item),
        |p:&Profile| -> (out:Result<Vec<u8>,String>) requires p == &item.profile,
            ensures out == Ok::<_,String>(raw), { Ok(bytes) });
    assert(result matches Ok(Some((path,b))) && path@ == item.path@ && b@ == raw@.push(10u8));
}

fn conflict_only_on_first_adoption(path:&str, bytes:Vec<u8>, other:Vec<u8>, existing:bool)
    requires bytes@ != other@,
{
    use super::policy::single_projection::{inventory_status,InventoryUse};
    let item = (path,bytes);
    let ghost raw = other;
    let result = inventory_status(Some(&item),InventoryUse::Init { existing },
        |name:&str| -> (out:Result<Option<Vec<u8>>,String>) requires name == path,
            ensures out == Ok::<_,String>(Some(raw)), { Ok(Some(other)) });
    if existing { assert(result == Ok::<bool,String>(false)); }
    else { assert(result matches Err(e) && e@ == "initial inventory adoption collision: "@ + path@); }
}
}

#[test]
fn migration_checks_exact_old_files_before_installing_and_retiring() {
    use serde_json::{Value, json};
    use std::{fs, process::Command};

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let old_source = ".chrono-harness/ci/github.json";
    let snapshot = ".chrono-harness/ci/snapshot.json";
    let next_source = ".chrono-harness/ci/next.json";
    let old_workflow = ".github/workflows/check.yml";
    let next_workflow = ".github/workflows/next.yml";
    let inventory = ".chrono-harness/ci/initial.json";
    let old = json!({
        "schema":"chrono-github-ci/v4", "workflow_path":old_workflow,"name":"old check",
        "runs_on":"macos-15","push_branches":["dev"],"pull_request_branches":["dev"],
        "branch_creation_base_ref":"refs/heads/dev","timeout_minutes":1,
        "checkout_action":format!("actions/checkout@{}", "1".repeat(40)),
        "upload_artifact_action":format!("actions/upload-artifact@{}", "2".repeat(40)),
        "bootstrap":["offline"],"runner":"bin/runner","generator":"bin/ci",
        "check_config":".chrono-harness/ci/check.json","facts_config":".chrono-harness/config.json",
        "context_path":".chrono-harness/state/evidence/context.json",
        "artifact_directory":".chrono-harness/state/evidence/",
        "initial_inventory":{"path":inventory,"profile":{
            "schema":"chrono-initial-check/v2","host_config":".chrono-harness/config.json",
            "judges":[{"id":"inventory","executable":"bin/inventory","argv":[],
                "selector":"every-initial","after":[],"modes":["inventory"]}],
            "timeout_seconds":30,"stdout_limit_bytes":1024
        }}
    });
    let source = root.join("seed.json");
    fs::write(&source, old.to_string()).unwrap();
    assert_eq!(chrono_ci::init(root, &source), Ok(true));
    let old_bytes = fs::read(root.join(old_source)).unwrap();
    let old_yaml = fs::read(root.join(old_workflow)).unwrap();
    let inventory_bytes = fs::read(root.join(inventory)).unwrap();
    fs::write(root.join(snapshot), &old_bytes).unwrap();
    let mut next = old;
    next["workflow_path"] = json!(next_workflow);
    next["name"] = json!("next check");
    let next_bytes = next.to_string().into_bytes();
    fs::write(root.join(next_source), &next_bytes).unwrap();

    let run = |from: &str, previous: Option<&str>| {
        let mut command = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
        command.current_dir(root).env_clear().args([
            "migrate",
            "--host-root",
            ".",
            "--config",
            next_source,
            "--from",
            from,
        ]);
        if let Some(path) = previous {
            command.args(["--previous-config", path]);
        }
        command.output().unwrap()
    };
    let refuses = |out: std::process::Output, message: String| {
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, format!("E_CI: {message}\n").as_bytes());
        assert_eq!(fs::read(root.join(old_source)).unwrap(), old_bytes);
        assert_eq!(fs::read(root.join(snapshot)).unwrap(), old_bytes);
        assert_eq!(fs::read(root.join(next_source)).unwrap(), next_bytes);
        assert_eq!(fs::read(root.join(inventory)).unwrap(), inventory_bytes);
    };
    refuses(
        run(snapshot, Some(".chrono-harness/ci-other/old.json")),
        "CI source must be an explicit host CI path".into(),
    );
    assert_eq!(fs::read(root.join(old_workflow)).unwrap(), old_yaml);
    let mut drifted = old_yaml.clone();
    drifted.extend_from_slice(b"# keep local edit\n");
    fs::write(root.join(old_workflow), &drifted).unwrap();
    fs::write(root.join(next_workflow), b"# unowned\n").unwrap();
    refuses(
        run(snapshot, Some(old_source)),
        format!("previous projection differs; preserve host edits: {old_workflow}"),
    );
    assert_eq!(fs::read(root.join(old_workflow)).unwrap(), drifted);
    assert_eq!(fs::read(root.join(next_workflow)).unwrap(), b"# unowned\n");
    fs::write(root.join(old_workflow), &old_yaml).unwrap();
    refuses(
        run(snapshot, Some(old_source)),
        format!("new workflow collision; preserve host file: {next_workflow}"),
    );
    assert_eq!(fs::read(root.join(next_workflow)).unwrap(), b"# unowned\n");
    fs::remove_file(root.join(next_workflow)).unwrap();

    // Fail the real installation after preflight and verify that retirement stops.
    let stage = root
        .join(next_workflow)
        .with_file_name(format!(".chrono-ci-{}.tmp", std::process::id()));
    fs::write(&stage, b"busy").unwrap();
    let args = [
        "migrate",
        "--host-root",
        root.to_str().unwrap(),
        "--config",
        next_source,
        "--from",
        snapshot,
        "--previous-config",
        old_source,
    ]
    .map(str::to_owned);
    let error = chrono_ci::dispatch(&args).unwrap_err();
    let busy = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&stage)
        .unwrap_err();
    assert_eq!(
        error,
        format!("migration stopped after writing [] and retiring []: {busy}")
    );
    assert_eq!(fs::read(&stage).unwrap(), b"busy");
    assert_eq!(fs::read(root.join(old_workflow)).unwrap(), old_yaml);
    assert_eq!(fs::read(root.join(old_source)).unwrap(), old_bytes);
    assert!(!root.join(next_workflow).exists());
    fs::remove_file(stage).unwrap();

    let output = run(snapshot, Some(old_source));
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty());
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["previous_input"], json!(snapshot));
    assert_eq!(report["previous_config"], json!(old_source));
    assert_eq!(report["written_workflows"], json!([next_workflow]));
    assert_eq!(report["retired_workflows"], json!([old_workflow]));
    assert_eq!(report["retired_source"], json!(old_source));
    assert!(!root.join(old_workflow).exists() && !root.join(old_source).exists());
    assert_eq!(fs::read(root.join(snapshot)).unwrap(), old_bytes);
    assert_eq!(fs::read(root.join(next_source)).unwrap(), next_bytes);
    assert_eq!(fs::read(root.join(inventory)).unwrap(), inventory_bytes);
    let workflow: serde_yaml_ng::Value =
        serde_yaml_ng::from_slice(&fs::read(root.join(next_workflow)).unwrap()).unwrap();
    assert_eq!(workflow["name"].as_str(), Some("next check"));
    let output = run(next_source, None);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty());
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["previous_config"], json!(next_source));
    assert_eq!(report["retired_source"], Value::Null);
    assert_eq!(report["written_workflows"], json!([]));
    assert_eq!(report["retired_workflows"], json!([]));
    assert_eq!(fs::read(root.join(next_source)).unwrap(), next_bytes);
}

#[cfg(verus_keep_ghost)]
verus! {
fn staged_output_keeps_the_first_write_or_sync_error(bytes:&[u8], error:String) {
    use super::policy::single_projection::staged_output;
    let no_sync = |_:&u8| -> Result<(),String> requires false, { Ok(()) };
    let no_publish = || -> Result<(),String> requires false, { Ok(()) };
    let write_error = staged_output(13u8,bytes,
        |f:&u8,b:&[u8]| -> (r:Result<(),String>) requires *f == 13 && b == bytes,
            ensures r == Err::<(),String>(error), { Err(error.clone()) },
        no_sync,no_publish);
    assert(write_error == Err::<(),String>(error));
    let synced_error = staged_output(13u8,bytes,
        |f:&u8,b:&[u8]| -> (r:Result<(),String>) requires *f == 13 && b == bytes, ensures r is Ok,
            { Ok(()) },
        |f:&u8| -> (r:Result<(),String>) requires *f == 13, ensures r == Err::<(),String>(error),
            { Err(error.clone()) },
        no_publish);
    assert(synced_error == Err::<(),String>(error));
}

fn migration_stops_at_the_original_error(error:String) {
    use super::policy::migrate::migration_apply;
    let no_retire = |s:u8| -> (r:(u8,Result<(),String>)) ensures r.0 == s && r.1 is Ok,
        { (s,Ok(())) };
    let first = migration_apply(5u8,
        |s:u8| -> (r:(u8,Result<(),String>)) requires s == 5,
            ensures r == (7u8,Err::<(),String>(error)), { (7,Err(error.clone())) },
        no_retire, || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(first == (7u8,Err::<(),String>(error)));
    let retired = migration_apply(5u8,
        |s:u8| -> (r:(u8,Result<(),String>)) requires s == 5, ensures r == (7u8,Ok::<(),String>(())),
            { (7,Ok(())) },
        |s:u8| -> (r:(u8,Result<(),String>)) ensures if s == 7 { r == (9u8,Err::<(),String>(error)) }
            else { r.1 is Ok }, { if s == 7 { (9,Err(error.clone())) } else { (s,Ok(())) } },
        || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(retired == (9u8,Err::<(),String>(error)));
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn initialization_runs_inventory_then_config_then_workflow(
    path:&str, workflow:&str, inventory:&[u8], yaml:&[u8], first:String, second:String,
)
    requires path@ != workflow@, first != second,
{
    use super::policy::single_projection::initialize_output;
    let rejected = initialize_output(Some((path,inventory)),true,(workflow,yaml,false),
        || -> (r:Result<(),String>) ensures r == Err::<(),String>(second), { Err(second.clone()) },
        |p:&str,b:&[u8]| -> (r:Result<(),String>)
            requires (p == path && b == inventory) || (p == workflow && b == yaml),
            ensures if p@ == path@ { r == Err::<(),String>(first) } else { r is Ok },
            { if str::eq(p,path) { Err(first.clone()) } else { Ok(()) } });
    assert(rejected == Err::<bool,String>(first));
    let configured = initialize_output(None,true,(workflow,yaml,false),
        || -> (r:Result<(),String>) ensures r == Err::<(),String>(second), { Err(second.clone()) },
        |p:&str,b:&[u8]| -> (r:Result<(),String>) requires p == workflow && b == yaml,
            ensures r == Err::<(),String>(first), { Err(first.clone()) });
    assert(configured == Err::<bool,String>(second));
}

fn action_lock_precedes_upload(first:String,other:String)
    requires first != other,
{
    use super::policy::actions_lock::locked_pair;
    let resolved = locked_pair(|repo:&str,checkout:bool| -> (r:Result<u8,String>)
        requires (repo@ == "actions/checkout"@ && checkout)
            || (repo@ == "actions/upload-artifact"@ && !checkout),
        ensures if checkout { r == Err::<u8,String>(first) } else { r == Err::<u8,String>(other) },
        { if checkout { Err(first.clone()) } else { Err(other.clone()) } });
    assert(resolved == Err::<(u8,u8),String>(first));
}

fn help_requires_exact_arity(locale:&str) {
    use super::policy::cli_completion::{HelpLanguage,help_language};
    let default = help_language(1,true,None);
    assert(default == Some(HelpLanguage::English));
    let extra = help_language(3,true,Some(locale));
    assert(extra == None::<HelpLanguage>);
    let other = help_language(2,false,Some(locale));
    assert(other == None::<HelpLanguage>);
}

fn retire_refuses_original_path_and_bytes(path:&str, bytes:&[u8], message:String) {
    use super::policy::migrate::retire_exact;
    let result = retire_exact(path,bytes,
        |p:&str,b:&[u8]| -> (r:Result<(),String>) requires p == path && b == bytes,
            ensures r == Err::<(),String>(message), { Err(message.clone()) },
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(result == Err::<(),String>(message));
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn collection_checks_only_the_configured_manifest(manifest:String, error:String) {
    use super::policy::{full_profile::check_scope_manifest,units::Scope};
    let collect = Some(Scope::Collect{manifest:manifest.clone()});
    let read = check_scope_manifest(&collect,
        |p:&String| -> (r:Result<(),String>) requires p == &manifest,
            ensures r == Err::<(),String>(error), { Err(error.clone()) });
    assert(read == Err::<(),String>(error));
    let never = |_:&String| -> Result<(),String> requires false, { Ok(()) };
    let all = check_scope_manifest(&None,never);
    assert(all == Ok::<(),String>(()));
}

fn full_runner_argv_keeps_the_program_and_omits_the_manifest(runner:&str, manifest:String) {
    use super::policy::units::Scope;
    let arguments = Scope::runner_argv(runner,&Some(Scope::Collect{manifest}));
    assert(arguments@.len() == 3 && arguments@[0]@ == runner@
        && arguments@[1]@ == "check"@ && arguments@[2]@ == "--collect"@);
}

fn byte_quoting_preserves_the_multibyte_prefix() {
    use super::policy::single_projection::{quoted_bytes,shell_bytes};
    let original = [195u8,169u8,39u8];
    let out = shell_bytes(&original);
    reveal_with_fuel(quoted_bytes,5);
    assert(out@ == seq![39u8,195u8,169u8,39u8,34u8,39u8,34u8,39u8,39u8]);
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn previous_migration_data_requires_the_complete_original(path:&str, old:&[u8], observed:&[u8])
    requires observed@ != old@,
{
    use super::policy::migrate::require_previous_bytes;
    let refused = require_previous_bytes(path,observed,old);
    assert(refused matches Err(e) && e@ == "previous projection differs; preserve host edits: "@ + path@);
    let same = require_previous_bytes(path,old,old);
    assert(same is Ok);
}
}
