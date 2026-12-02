#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

fn native_retained_inputs_scope() {
    let registered = super::policy::native_inputs::baseline_capture_scope("setup", true);
    let migration = super::policy::native_inputs::baseline_capture_scope("setup", false);
    assert(registered.is_some() && migration.is_none());
    let missing = super::policy::native_inputs::native_collection_has_sources(0);
    let ready = super::policy::native_inputs::native_collection_has_sources(1);
    assert(!missing && ready);
}

}

#[cfg(not(verus_keep_ghost))]
fn main() {
    native::run();
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use chrono_ci::native_inputs::{capture_unit, compose_collection, composition_source};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        env, fs,
        io::{BufRead, Write},
        os::unix::fs::symlink,
        path::Path,
        process::Command,
    };

    const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const CANDIDATE: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const PAIR: &str = ".chrono-harness/state/inputs/pair.json";
    const UNIT_OUT: &str = ".chrono-harness/state/ci/preparation";
    const AGGREGATE_OUT: &str = ".chrono-harness/state/collection/preparation";

    fn digest(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn publish(path: &Path, bytes: &[u8]) {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    fn frame(kind: u8, bytes: &[u8]) {
        let mut out = std::io::stdout().lock();
        out.write_all(&[kind]).unwrap();
        out.write_all(&(bytes.len() as u64).to_be_bytes()).unwrap();
        out.write_all(bytes).unwrap();
    }

    fn mock_observed() {
        let line = std::io::stdin().lock().lines().next().unwrap().unwrap();
        let request: Value = serde_json::from_str(&line).unwrap();
        let command = &request["command"];
        let args: Vec<String> = serde_json::from_value(command["args"].clone()).unwrap();
        let env = command["env"].as_object().unwrap();
        for name in ["GH_TOKEN", "GITHUB_TOKEN", "OTHER_SECRET"] {
            assert!(!env.contains_key(name), "{name}");
        }
        let get = |key: &str| {
            let i = args.iter().position(|arg| arg == key).unwrap();
            args[i + 1].as_str()
        };
        let script = env["MOCK_CASE"].as_str().unwrap();
        let (mut exit, mut stdout, mut stderr) =
            (0, b"process-output\n".as_slice(), b"".as_slice());
        match args[0].as_str() {
            "capture" => {
                let scoped = args.iter().any(|arg| arg == "--unit");
                let commit = get("--commit");
                assert!(matches!(commit, BASE | CANDIDATE));
                assert_eq!(scoped, commit == CANDIDATE || script == "ordinary");
                if scoped {
                    assert_eq!(get("--unit"), "ci");
                }
                if script == "capture-failure" {
                    assert_eq!(commit, CANDIDATE);
                    (exit, stdout, stderr) =
                        (2, b"original output\n", b"missing registered input\n");
                } else {
                    publish(Path::new(get("--output")), commit.as_bytes());
                }
            }
            "-c" => {
                assert_eq!(
                    &args[..5],
                    [
                        "-c",
                        "core.hooksPath=/dev/null",
                        "worktree",
                        "add",
                        "--detach"
                    ]
                );
                assert_eq!(args[6], BASE);
                fs::create_dir(&args[5]).unwrap();
            }
            "pair" => {
                let base = Path::new(get("--base-root")).join(get("--base-snapshot"));
                assert_eq!(fs::read_to_string(base).unwrap(), BASE);
                assert_eq!(
                    fs::read_to_string(get("--candidate-snapshot")).unwrap(),
                    CANDIDATE
                );
                publish(Path::new(get("--output")), b"unit pair");
            }
            "worktree" => {
                assert_eq!(&args[..3], ["worktree", "remove", "--force"]);
                fs::remove_dir_all(&args[3]).unwrap();
            }
            "compose" => {
                assert_eq!(get("--base"), BASE);
                assert_eq!(get("--candidate"), CANDIDATE);
                let manifest: Value =
                    serde_json::from_slice(&fs::read(get("--manifest")).unwrap()).unwrap();
                assert_eq!(manifest["schema"], "chrono-input-composition/v1");
                assert_eq!(manifest["sources"][0]["pair"]["path"], PAIR);
                assert_eq!(
                    manifest["sources"][0]["transport"]["directory"],
                    ".chrono-harness/state/collection/downloads/ci/41/2/"
                );
                assert_eq!(
                    manifest["sources"][0]["artifacts"][PAIR]["sha256"],
                    digest(b"unit pair")
                );
                if script == "compose-failure" {
                    (exit, stdout, stderr) =
                        (2, b"", b"E_COMPOSE_ORIGINAL: missing original blob\n");
                } else {
                    publish(Path::new(get("--output")), b"composed pair");
                    publish(Path::new(get("--receipt")), &serde_json::to_vec(&json!({
                    "schema":"chrono-input-composition-result/v1","base":BASE,"candidate":CANDIDATE,
                    "output":{"path":get("--output"),"sha256":digest(b"composed pair")}
                })).unwrap());
                }
            }
            other => panic!("unexpected mock command {other}"),
        }
        frame(b'O', stdout);
        frame(b'E', stderr);
        frame(
            b'T',
            &serde_json::to_vec(&json!({
                "argv":args, "cwd":env::current_dir().unwrap(), "executable":command["program"],
                "sha256":request["expected_sha256"],"environment_digest":"unused",
                "launcher_pid":std::process::id(),"child_pid":1,"exit_code":exit,"failure":null,
                "stdout_complete":true,"stderr_complete":true,
                "stdout_size":stdout.len(),"stderr_size":stderr.len(),
                "stdout_sha256":digest(stdout),"stderr_sha256":digest(stderr)
            }))
            .unwrap(),
        );
    }

    fn selected_config() {
        let path: String = serde_json::from_reader(std::io::stdin()).unwrap();
        assert_eq!(path, ".chrono-harness/ci/check.json");
        let mut cfg = json!({"schema_version":4,"facts_git":{"tool":"git"},"tools":[{"id":"git","program":"git"}]});
        if !env::current_dir().unwrap().ends_with("checkout")
            || env::var("MOCK_CASE").unwrap() == "ordinary"
        {
            cfg["execution_units"] = json!({"units":{"ci":{}}});
        }
        println!("{cfg}");
    }

    fn run_case(case: &str) {
        let root = env::current_dir().unwrap();
        let mut config: Value =
            serde_json::from_str(include_str!("../../../.chrono-harness/ci/units.json")).unwrap();
        config["full_contexts"] = json!({"worktree_origin":{"retained_inputs":PAIR},
        "collection":".chrono-harness/state/collection/full.json","units":{"ci":".chrono-harness/state/ci/full.json"}});
        let config = serde_json::from_value(config).unwrap();
        let context = json!({"base": BASE, "candidate": CANDIDATE});
        let path = root.join(PAIR);
        if matches!(case, "migration" | "ordinary" | "capture-failure") {
            let result = capture_unit(&root, &config, "ci", &context);
            if case == "capture-failure" {
                let error = result.unwrap_err();
                assert!(error.contains("exited 2: missing registered input"));
                assert_eq!(
                    fs::read(root.join(UNIT_OUT).join("capture-candidate-inputs.stdout")).unwrap(),
                    b"original output\n"
                );
                assert!(!path.exists());
            } else {
                result.unwrap();
                assert_eq!(fs::read(&path).unwrap(), b"unit pair");
            }
            return;
        }
        let transport = json!({"source_directory":".chrono-harness/state/ci/","directory":".chrono-harness/state/collection/downloads/ci/41/2/"});
        for invalid in [json!({}), json!({"artifacts":{PAIR:{"sha256":"wrong"}}})] {
            assert!(composition_source(PAIR, &invalid, &transport).is_err());
        }
        let report = json!({"artifacts":{PAIR:{"sha256":digest(b"unit pair")}}});
        let source = composition_source(PAIR, &report, &transport).unwrap();
        assert!(
            compose_collection(&root, &config, &context, vec![])
                .unwrap_err()
                .contains("no selected unit")
        );
        let result = compose_collection(&root, &config, &context, vec![source]);
        if case == "compose-failure" {
            assert!(
                result
                    .unwrap_err()
                    .contains("exited 2: E_COMPOSE_ORIGINAL: missing original blob")
            );
            assert_eq!(
                fs::read(
                    root.join(AGGREGATE_OUT)
                        .join("compose-native-inputs.stderr")
                )
                .unwrap(),
                b"E_COMPOSE_ORIGINAL: missing original blob\n"
            );
            assert!(!path.exists());
        } else {
            result.unwrap();
            assert_eq!(fs::read(path).unwrap(), b"composed pair");
        }
    }

    pub fn run() {
        let args: Vec<String> = env::args().skip(1).collect();
        match args.first().map(String::as_str) {
            Some("exec-with-descriptors-v1") => match args[2].as_str() {
                "selected-host-config-v1" => selected_config(),
                "judge-evidence-v1" => {
                    let request = std::io::stdin().lock().lines().next().unwrap().unwrap();
                    assert_eq!(
                        serde_json::from_str::<Value>(&request).unwrap()["operation"],
                        "credential-environment"
                    );
                    println!(r#"{{"Ok":["OTHER_SECRET"]}}"#);
                }
                "observed-command-v1" => mock_observed(),
                other => panic!("unexpected runner operation {other}"),
            },
            Some("case") => run_case(&args[1]),
            None => {
                let executable = env::current_exe().unwrap();
                for case in [
                    "migration",
                    "ordinary",
                    "capture-failure",
                    "compose",
                    "compose-failure",
                ] {
                    let root = tempfile::tempdir().unwrap();
                    let path = root.path().join(".chrono-harness/bin");
                    fs::create_dir_all(&path).unwrap();
                    symlink(&executable, path.join("chrono-harness")).unwrap();
                    for tool in ["git", "chrono-inputs"] {
                        fs::write(path.join(tool), b"only observed by the mock runner").unwrap();
                    }
                    let status = Command::new(&executable)
                        .current_dir(&root)
                        .env_clear()
                        .env("PATH", &path)
                        .env("MOCK_CASE", case)
                        .env("GH_TOKEN", "do-not-capture")
                        .env("GITHUB_TOKEN", "do-not-capture")
                        .env("OTHER_SECRET", "do-not-capture")
                        .args(["case", case])
                        .status()
                        .unwrap();
                    assert!(status.success(), "{case}");
                }
            }
            Some(other) => panic!("unexpected fixture mode {other}"),
        }
    }
}
