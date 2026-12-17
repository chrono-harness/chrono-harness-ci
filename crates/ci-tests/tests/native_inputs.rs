#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

fn release_member_length_contract(declared: u64, actual: u64) {
    use super::policy::release_inputs::release_member_length_matches;
    let unspecified = release_member_length_matches(None, actual);
    let equal = release_member_length_matches(Some(actual), actual);
    let checked = release_member_length_matches(Some(declared), actual);
    assert(unspecified && equal && (checked == (declared == actual)));
}

fn native_retained_inputs_scope() {
    let registered = super::policy::native_inputs::baseline_capture_scope("setup", true);
    let migration = super::policy::native_inputs::baseline_capture_scope("setup", false);
    assert(registered.is_some() && migration.is_none());
    let missing = super::policy::native_inputs::native_collection_has_sources(0);
    let ready = super::policy::native_inputs::native_collection_has_sources(1);
    assert(!missing && ready);
    let detector = super::policy::native_inputs::detector_captures_inputs(true, 0);
    let units = super::policy::native_inputs::detector_captures_inputs(true, 1);
    let unregistered = super::policy::native_inputs::detector_captures_inputs(false, 0);
    assert(detector && !units && !unregistered);
}

}

#[cfg(not(verus_keep_ghost))]
fn main() {
    native::run();
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use chrono_ci::native_inputs::{
        capture_collection, capture_detector, capture_detector_unit, capture_unit,
        compose_collection, composition_source, detector_composition_source,
    };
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
    const DETECTOR: &str = ".chrono-harness/state/detector/";
    const BASE_TOOL: &[u8] = b"old registered binary";
    const NEW_TOOL: &[u8] = b"new registered binary";
    const CARGO: &str = ".chrono-harness/bin/cargo";
    const RUSTC: &str = ".chrono-harness/bin/rustc";
    const TOOL: &str = ".chrono-harness/bin/judge";
    const RECIPE: &str = ".config/fixed-tools.toml";
    const URL: &str = "https://example.invalid/releases/old/judge";

    const BLOB: &[u8] = b"same installed judge at both endpoints";

    fn snapshot(commit: &str) -> Value {
        let sha = digest(BLOB);
        json!({"commit":commit,"files":{
            "judge":{"blob":format!(".chrono-harness/state/inputs/blobs/{sha}"),"sha256":sha,"length":BLOB.len()},
            "optional":{"absent":true}
        }})
    }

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

    const VERUS_URL: &str =
        "https://github.com/verus-lang/verus/releases/download/fixture/verus.zip";
    const MANIFEST_URL: &str = "https://static.rust-lang.org/dist/channel-rust-1.95.0.toml";
    const RUST_URL: &str = "https://static.rust-lang.org/dist/fixture/rustc.tar.gz";
    const CARGO_URL: &str = "https://static.rust-lang.org/dist/fixture/cargo.tar.gz";

    fn release_target() -> &'static str {
        if cfg!(target_os = "macos") {
            "aarch64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        }
    }

    fn release_zip() -> Vec<u8> {
        let mut writer = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
        let options = zip::write::SimpleFileOptions::default()
            .compression_method(zip::CompressionMethod::Stored);
        writer.start_file("verus-release/verus", options).unwrap();
        writer.write_all(BASE_TOOL).unwrap();
        writer.finish().unwrap().into_inner()
    }

    fn release_tar(path: &str, bytes: &[u8]) -> Vec<u8> {
        let out = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
        let mut tar = tar::Builder::new(out);
        let mut header = tar::Header::new_gnu();
        header.set_mode(0o644);
        header.set_size(bytes.len() as u64);
        header.set_cksum();
        tar.append_data(&mut header, format!("rust-distribution/{path}"), bytes)
            .unwrap();
        tar.into_inner().unwrap().finish().unwrap()
    }

    fn release_manifest(case: &str) -> String {
        let target = release_target();
        if case.starts_with("release-direct-") {
            let mut manifest = format!(
                "[pkg.cargo.target.{target}]\nurl = \"{CARGO_URL}\"\nhash = \"{}\"\n",
                digest(&release_tar("cargo/bin/cargo", BASE_TOOL))
            );
            if case == "release-direct-both" {
                manifest.push_str(&format!(
                    "[pkg.rustc.target.{target}]\nurl = \"{RUST_URL}\"\nhash = \"{}\"\n",
                    digest(&release_tar("rustc/bin/rustc", BLOB))
                ));
            }
            return manifest;
        }
        format!(
            "[pkg.rustc.target.{target}]\nurl = \"{RUST_URL}\"\nhash = \"{}\"\n",
            digest(&release_tar("rustc/lib/proof.rlib", BLOB))
        )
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
                assert!(
                    !script.starts_with("detector") || script == "detector-shared",
                    "detector must use DELTA capture"
                );
                let scoped = args.iter().any(|arg| arg == "--unit");
                let commit = get("--commit");
                assert!(matches!(commit, BASE | CANDIDATE));
                assert_eq!(
                    scoped,
                    commit == CANDIDATE
                        || script == "ordinary"
                        || script.starts_with("native-cargo-")
                        || script.starts_with("release-")
                );
                if script.starts_with("archive-") {
                    assert_eq!(commit, CANDIDATE, "archived compiler must remain data");
                }
                if scoped {
                    assert_eq!(get("--unit"), "ci");
                }
                if script.starts_with("archive-") {
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(&json!({"commit":CANDIDATE,
                        "selection":{"platform":"macos-aarch64"}}))
                        .unwrap(),
                    );
                } else if script.starts_with("release-direct-") {
                    assert!(!args.iter().any(|arg| arg == "--release-toolchains"));
                    let old = commit == BASE;
                    assert_eq!(
                        fs::read(CARGO).unwrap(),
                        if old { BASE_TOOL } else { NEW_TOOL }
                    );
                    if script == "release-direct-both" {
                        assert_eq!(fs::read(RUSTC).unwrap(), if old { BLOB } else { NEW_TOOL });
                    }
                    publish(Path::new(get("--output")), commit.as_bytes());
                } else if script.starts_with("release-data-") {
                    if commit == BASE {
                        assert_eq!(get("--base"), BASE);
                        assert_eq!(get("--candidate"), CANDIDATE);
                        let data = Path::new(get("--release-toolchains"));
                        assert_eq!(
                            fs::read(
                                data.join(format!("1.95.0-{}/lib/proof.rlib", release_target()))
                            )
                            .unwrap(),
                            BLOB
                        );
                        assert_eq!(fs::read(".chrono-harness/bin/verus").unwrap(), BASE_TOOL);
                    } else {
                        assert!(!args.iter().any(|arg| arg == "--release-toolchains"));
                    }
                    publish(Path::new(get("--output")), commit.as_bytes());
                } else if script.starts_with("native-cargo-") {
                    assert!(!Path::new(CARGO).exists());
                    if commit == BASE && script == "native-cargo-required" {
                        (exit, stdout, stderr) = (2, b"", b"missing selected archive-cargo");
                    } else {
                        publish(Path::new(get("--output")), commit.as_bytes());
                    }
                } else if script.starts_with("tool-") {
                    let installed = fs::read(TOOL).unwrap();
                    let expected = if commit == BASE && script != "tool-unchanged" {
                        BASE_TOOL
                    } else {
                        NEW_TOOL
                    };
                    if installed != expected {
                        (exit, stdout, stderr) = (2, b"", b"installed tool input digest differs");
                    } else {
                        publish(Path::new(get("--output")), commit.as_bytes());
                    }
                } else if script == "detector-shared" {
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(&snapshot(commit)).unwrap(),
                    );
                } else if script == "capture-failure" {
                    assert_eq!(commit, CANDIDATE);
                    (exit, stdout, stderr) =
                        (2, b"original output\n", b"missing registered input\n");
                } else {
                    publish(Path::new(get("--output")), commit.as_bytes());
                }
            }
            "capture-delta" => {
                assert!(script.starts_with("detector") || script == "collection");
                if script == "collection" {
                    assert_eq!(get("--scope"), "collection");
                }
                assert!(env.get("BASE_SECRET").is_none());
                assert_eq!(get("--base"), BASE);
                assert_eq!(get("--candidate"), CANDIDATE);
                assert_eq!(get("--config"), ".chrono-harness/ci/check.json");
                assert_eq!(get("--host-root"), ".");
                assert!(args.iter().all(|arg| arg != "--unit"));
                let commit = get("--commit");
                assert_eq!(
                    commit,
                    if std::env::current_dir().unwrap().ends_with("checkout") {
                        BASE
                    } else {
                        CANDIDATE
                    }
                );
                if script == "detector-install-mismatch" && commit == BASE {
                    (exit, stdout, stderr) =
                        (2, b"base original output\n", b"installed digest differs\n");
                } else {
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(&snapshot(commit)).unwrap(),
                    );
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
                if script.starts_with("release-data-") {
                    let hash = digest(&release_zip());
                    let recipe = format!(
                        "[tools.\"http:verus\"]\nstrip_components = 1\nbin_path = \".\"\n[tools.\"http:verus\".platforms]\nlinux-x64 = {{ url = \"{VERUS_URL}\", checksum = \"sha256:{hash}\" }}\nmacos-arm64 = {{ url = \"{VERUS_URL}\", checksum = \"sha256:{hash}\" }}\n"
                    );
                    publish(&Path::new(&args[5]).join(RECIPE), recipe.as_bytes());
                }
                if script == "release-direct-floating" {
                    publish(
                        &Path::new(&args[5]).join(RECIPE),
                        b"[tools.rust]\nversion = \"stable\"\n",
                    );
                } else if script.starts_with("native-cargo-")
                    || script.starts_with("release-direct-")
                {
                    publish(
                        &Path::new(&args[5]).join(RECIPE),
                        b"[tools.rust]\nversion = \"1.95.0\"\n",
                    );
                }
                if script.starts_with("tool-") && script != "tool-missing" {
                    let hash = digest(if script == "tool-wrong-recipe" {
                        NEW_TOOL
                    } else {
                        BASE_TOOL
                    });
                    let recipe = format!(
                        "[tools.\"http:judge\"]\nbin = \"judge\"\n[tools.\"http:judge\".platforms]\nlinux-x64 = {{ url = \"{URL}\", checksum = \"sha256:{hash}\" }}\nmacos-arm64 = {{ url = \"{URL}\", checksum = \"sha256:{hash}\" }}\n"
                    );
                    publish(&Path::new(&args[5]).join(RECIPE), recipe.as_bytes());
                }
            }
            "--disable" if script.starts_with("release-") => {
                assert!(command["program"].as_str().unwrap().ends_with("/curl"));
                assert!(!env.contains_key("BASE_SECRET"));
                assert_eq!(get("--proto"), "=https");
                assert_eq!(get("--proto-redir"), "=https");
                let url = args.last().unwrap().as_str();
                let manifest = release_manifest(script);
                let bytes = if url == format!("{MANIFEST_URL}.sha256") {
                    format!(
                        "{}  channel-rust-1.95.0.toml\n",
                        digest(manifest.as_bytes())
                    )
                    .into_bytes()
                } else if url == MANIFEST_URL {
                    manifest.into_bytes()
                } else if url == VERUS_URL {
                    release_zip()
                } else if url == CARGO_URL {
                    if script == "release-direct-corrupt" {
                        b"corrupt archive".to_vec()
                    } else {
                        release_tar("cargo/bin/cargo", BASE_TOOL)
                    }
                } else {
                    assert_eq!(url, RUST_URL);
                    if script == "release-direct-both" {
                        release_tar("rustc/bin/rustc", BLOB)
                    } else {
                        release_tar("rustc/lib/proof.rlib", BLOB)
                    }
                };
                publish(Path::new(get("--output")), &bytes);
            }
            "--disable" => {
                assert!(matches!(script, "tool-upgrade" | "tool-corrupt"));
                assert_eq!(args.last().unwrap(), URL);
                assert!(command["program"].as_str().unwrap().ends_with("/curl"));
                assert!(!env.contains_key("BASE_SECRET"));
                publish(
                    Path::new(get("--output")),
                    if script == "tool-corrupt" {
                        NEW_TOOL
                    } else {
                        BASE_TOOL
                    },
                );
            }
            "pair" => {
                let base = Path::new(get("--base-root")).join(get("--base-snapshot"));
                if script.starts_with("detector") || script == "collection" {
                    for (path, commit) in [
                        (base, BASE),
                        (Path::new(get("--candidate-snapshot")).into(), CANDIDATE),
                    ] {
                        assert_eq!(
                            serde_json::from_slice::<Value>(&fs::read(path).unwrap()).unwrap(),
                            snapshot(commit)
                        );
                    }
                    let path = snapshot(BASE)["files"]["judge"]["blob"]
                        .as_str()
                        .unwrap()
                        .to_owned();
                    publish(
                        Path::new(&path),
                        if script == "detector-corrupt" {
                            b"wrong bytes"
                        } else {
                            BLOB
                        },
                    );
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(
                            &json!({"base":snapshot(BASE),"candidate":snapshot(CANDIDATE)}),
                        )
                        .unwrap(),
                    );
                } else {
                    if script.starts_with("archive-") {
                        let snapshot: Value =
                            serde_json::from_slice(&fs::read(base).unwrap()).unwrap();
                        assert_eq!(snapshot["commit"], BASE);
                        let blob = snapshot["files"]["judge"]["blob"].as_str().unwrap();
                        assert_eq!(
                            fs::read(Path::new(get("--base-root")).join(blob)).unwrap(),
                            BLOB
                        );
                    } else {
                        assert_eq!(fs::read_to_string(base).unwrap(), BASE);
                    }
                    if script.starts_with("archive-") {
                        let value: Value =
                            serde_json::from_slice(&fs::read(get("--candidate-snapshot")).unwrap())
                                .unwrap();
                        assert_eq!(value["commit"], CANDIDATE);
                    } else {
                        assert_eq!(
                            fs::read_to_string(get("--candidate-snapshot")).unwrap(),
                            CANDIDATE
                        );
                    }
                    publish(Path::new(get("--output")), b"unit pair");
                }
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
                if script == "compose-jobs" {
                    assert_eq!(manifest["collection_job"], "aggregate");
                    assert_eq!(
                        manifest["sources"][0]["unit_job"],
                        json!({"unit":"ci","job":"unit_ci"})
                    );
                    assert_eq!(
                        manifest["sources"][1]["unit_job"],
                        json!({"unit":"consumer","job":"unit_consumer"})
                    );
                } else {
                    assert!(manifest.get("collection_job").is_none());
                }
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

    fn archived_profile() -> Value {
        json!({"schema_version":4,"facts_git":{"tool":"git"},"tools":[{"id":"git","program":"git"}],
            "execution_units":{"units":{"ci":{"report_path":".chrono-harness/state/ci/check.json"}}}})
    }

    fn archived_case(root: &Path, case: &str, config: &mut Value) {
        let directory = root.join("chrono-baseline-9");
        let repository = "example/project";
        config["full_contexts"]["worktree_origin"]["baseline_unit_originals"] = json!({
            "ci":{"commit":BASE,"branch":"dev","run":4,"attempt":1,"artifact_id":9,
            "archive_sha256":digest(b"archive"),"download_action":format!("actions/download-artifact@{BASE}")}
        });
        let blob = digest(BLOB);
        let mut original = snapshot(BASE);
        original["selection"] =
            json!({"platform":if case=="archive-platform" {"linux-x86_64"} else {"macos-aarch64"}});
        original["config_path"] = json!(".chrono-harness/ci/check.json");
        original["config_digest"] =
            json!(digest(&serde_json::to_vec(&archived_profile()).unwrap()));
        if case == "archive-profile" {
            original["config_digest"] = json!(digest(b"other platform"));
        }
        let pair = serde_json::to_vec(&json!({"base":{},"candidate":original})).unwrap();
        let pair_digest = digest(&pair);
        let record = |sha: &str, len: usize| {
            json!({"schema":"chrono-retained-blob/v1","length":len,"sha256":sha,
            "storage":format!(".chrono-harness/state/ci/blobs/{sha}")})
        };
        let logical = original["files"]["judge"]["blob"].as_str().unwrap();
        let report = json!({"candidate":BASE,"status":"warn","artifacts":{
            (logical):record(&blob,BLOB.len()),(PAIR):record(&pair_digest,pair.len())}});
        let mut event = json!({"source":"push-before-after","candidate":BASE,"workflow_source_revision":BASE,
            "scope":{"kind":"unit","unit":"ci"},"native_run":{"repository":repository,"run_id":4,"run_attempt":
                if case == "archive-attempt" {2} else {1},"job":"unit_ci"}});
        let shared = case.starts_with("archive-shared");
        if shared {
            config["full_contexts"]["worktree_origin"]["baseline_unit_originals"]["ci"]["detector_artifact"] =
                json!({"artifact_id":10,"archive_sha256":digest(b"detector zip")});
            let dir = root.join("chrono-baseline-10/native-inputs");
            let manifest = serde_json::to_vec(&json!({"pair":PAIR,"artifacts":{
                (PAIR):record(&pair_digest,pair.len()),
                (logical):{"schema":"chrono-retained-blob/v1","length":BLOB.len(),"sha256":blob,
                  "storage":format!("{DETECTOR}native-inputs/blobs/{blob}")}
            }}))
            .unwrap();
            event["detection"] = json!({"repository":repository, "run_id":4,"run_attempt":1,
                "candidate":BASE,"event":"push","event_head":BASE,
                "input_original":{"path":format!("{DETECTOR}native-inputs/manifest.json"),"sha256":digest(&manifest)},
                "shared_blobs":{(blob.clone()):BLOB.len()}});
            if case == "archive-shared-run" {
                event["detection"]["run_id"] = json!(5);
            }
            if case == "archive-shared-manifest" {
                event["detection"]["input_original"]["sha256"] = json!(digest(b"other manifest"));
            }
            publish(&dir.join("manifest.json"), &manifest);
            if case != "archive-shared-missing" {
                publish(
                    &dir.join("blobs").join(&blob),
                    if case == "archive-shared-corrupt" {
                        b"corrupt"
                    } else {
                        BLOB
                    },
                );
            }
        }
        for (name, data) in [
            ("event.json", event),
            ("check.json", report),
            ("preparation/native-candidate-inputs.json", original),
        ] {
            publish(&directory.join(name), &serde_json::to_vec(&data).unwrap());
        }
        publish(&directory.join(format!("blobs/{pair_digest}")), &pair);
        if !shared {
            publish(
                &directory.join(format!("blobs/{blob}")),
                if case == "archive-corrupt" {
                    b"corrupt"
                } else {
                    BLOB
                },
            );
        }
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
        let case = env::var("MOCK_CASE").unwrap();
        if case.starts_with("release-data-") {
            let base = env::current_dir().unwrap().ends_with("checkout");
            let version = if base { "1.95.0" } else { "1.99.1" };
            let verus = digest(if base { BASE_TOOL } else { NEW_TOOL });
            let rust = digest(if base && case == "release-data-mismatch" {
                NEW_TOOL
            } else {
                BLOB
            });
            cfg["execution_units"] = json!({"units":{"ci":{}}});
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"verus","program":".chrono-harness/bin/verus"}));
            cfg["environment"] = json!({"inputs":[
                {"id":"verus","relative_to_tool":"verus","location":"verus","presence":"present","sha256":verus},
                {"id":"verus-launcher","location":".chrono-harness/bin/verus","presence":"present","sha256":verus},
                {"id":"std","location":"lib/proof.rlib","presence":"present","sha256":rust,"length":BLOB.len(),"relative_to_sysroot":{"tool":"verus","toolchain":format!("{version}-{}",release_target()),"target":release_target()}}
            ]});
        }
        if case.starts_with("release-direct-") {
            let base = env::current_dir().unwrap().ends_with("checkout");
            let mut cargo = json!({"id":"cargo","location":CARGO,"presence":"present",
                "sha256":digest(if base { BASE_TOOL } else { NEW_TOOL })});
            if base && case == "release-direct-mismatch" {
                cargo["sha256"] = json!(digest(BLOB));
            }
            cfg["execution_units"] = json!({"units":{"ci":{}}});
            cfg["environment"] = json!({"inputs":[cargo]});
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"cargo","program":CARGO}));
            if case == "release-direct-both" {
                cfg["tools"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"id":"rustc","program":RUSTC}));
                cfg["environment"]["inputs"].as_array_mut().unwrap().push(
                    json!({"id":"rustc","location":RUSTC,"presence":"present","sha256":digest(if base { BLOB } else { NEW_TOOL })})
                );
            }
        }
        if case.starts_with("native-cargo-") {
            cfg["execution_units"] = json!({"units":{"ci":{}}});
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"cargo","program":CARGO}));
            cfg["environment"] = json!({"inputs":[{"id":"archive-cargo","location":CARGO,"presence":"present","sha256":digest(NEW_TOOL)}]});
        }
        if case.starts_with("tool-") {
            let baseline = env::current_dir().unwrap().ends_with("checkout");
            let sha = digest(if baseline && case != "tool-unchanged" {
                BASE_TOOL
            } else {
                NEW_TOOL
            });
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"registered-judge","program":TOOL}));
            cfg["environment"] = json!({"inputs":[{"id":"judge-bytes","location":TOOL,"presence":"present","sha256":sha}]});
        }
        if case.starts_with("archive-") {
            cfg = archived_profile();
        }
        println!("{cfg}");
    }

    fn run_case(case: &str) {
        let root = env::current_dir().unwrap();
        let mut config: Value =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        config["full_contexts"] = json!({"worktree_origin":{"retained_inputs":PAIR},
        "collection":".chrono-harness/state/collection/full.json","units":{"ci":".chrono-harness/state/ci/full.json"}});
        config["job_gating"]["detector"]["evidence_directory"] = json!(DETECTOR);
        if case.starts_with("release-data-") {
            config["full_contexts"]["worktree_origin"]["baseline_tool_recipe"] = json!(RECIPE);
            publish(Path::new(".chrono-harness/bin/verus"), NEW_TOOL);
        }
        if case.starts_with("release-direct-") {
            config["full_contexts"]["worktree_origin"]["baseline_tool_recipe"] = json!(RECIPE);
            publish(Path::new(CARGO), NEW_TOOL);
            if case == "release-direct-both" {
                publish(Path::new(RUSTC), NEW_TOOL);
            }
        }
        if case.starts_with("native-cargo-") {
            config["full_contexts"]["worktree_origin"]["baseline_tool_recipe"] = json!(RECIPE);
        }
        if case.starts_with("tool-") {
            config["full_contexts"]["worktree_origin"]["baseline_tool_recipe"] = json!(RECIPE);
            publish(Path::new(TOOL), NEW_TOOL);
        }
        if case.starts_with("archive-") {
            archived_case(&root, case, &mut config);
        }
        let config = serde_json::from_value(config).unwrap();
        let context = json!({"base": BASE, "candidate": CANDIDATE, "native_run": {"repository":"example/project","job":"aggregate"}});
        let path = root.join(PAIR);
        if case == "collection" {
            let original = capture_collection(&root, &config, &context).unwrap();
            let pair = fs::read(path).unwrap();
            assert_eq!(original.sha256, digest(&pair));
            assert!(
                root.join(&original.path)
                    .starts_with(root.join(AGGREGATE_OUT))
            );
            assert_eq!(fs::read(root.join(original.path)).unwrap(), pair);
            return;
        }
        if case.starts_with("detector") {
            let original = if case == "detector-shared" {
                let (original, blobs) =
                    capture_detector_unit(Path::new("."), &config, &context, Some("ci")).unwrap();
                assert_eq!(
                    blobs.into_iter().collect::<Vec<_>>(),
                    vec![(digest(BLOB), BLOB.len() as u64)]
                );
                Ok(original)
            } else {
                capture_detector(Path::new("."), &config, &context)
            };
            let manifest_path = root.join(DETECTOR).join("native-inputs/manifest.json");
            if !matches!(case, "detector" | "detector-shared") {
                let error = original.unwrap_err();
                assert!(!manifest_path.exists());
                if case == "detector-install-mismatch" {
                    assert!(error.contains("exited 2: installed digest differs"));
                    assert_eq!(
                        fs::read(
                            root.join(DETECTOR)
                                .join("preparation/capture-base-inputs.stdout")
                        )
                        .unwrap(),
                        b"base original output\n"
                    );
                } else {
                    assert!(error.contains("detector blob differs from pair"));
                }
                return;
            }
            let original = original.unwrap();
            let manifest = fs::read_to_string(manifest_path).unwrap();
            let transport = json!({"source_directory":DETECTOR,"directory":".chrono-harness/state/collection/downloads/detect/41/2/"});
            assert!(detector_composition_source(&original, "", &transport).is_err());
            let source = detector_composition_source(&original, &manifest, &transport).unwrap();
            let artifacts = source["artifacts"].as_object().unwrap();
            assert_eq!(artifacts.len(), 2);
            assert_eq!(
                source["pair"]["path"],
                format!("{DETECTOR}native-inputs/pair.json")
            );
            assert_eq!(source["transport"], transport);
            let blob_path = format!("{DETECTOR}native-inputs/blobs/{}", digest(BLOB));
            assert_eq!(fs::read(root.join(&blob_path)).unwrap(), BLOB);
            assert_eq!(
                artifacts
                    .values()
                    .filter(|value| value["storage"] == blob_path)
                    .count(),
                1
            );
            if case == "detector-shared" {
                use chrono_ci::native_inputs::{restore_shared_files, shared_detector_files};
                let sha = digest(BLOB);
                let expected = std::collections::BTreeMap::from([(sha.clone(), BLOB.len() as u64)]);
                let downloaded =
                    ".chrono-harness/state/collection/downloads/detect/41/2/native-inputs/blobs";
                let source_file = root.join(downloaded).join(&sha);
                publish(&source_file, BLOB);
                let files = shared_detector_files(&root, &expected, &source).unwrap();
                let projection = json!({"shared_blobs":[sha]});
                let directory = ".chrono-harness/state/collection/downloads/ci/41/2";
                restore_shared_files(&root, directory, &projection, &files).unwrap();
                assert_eq!(
                    fs::read(root.join(directory).join("blobs").join(&sha)).unwrap(),
                    BLOB
                );
                assert!(restore_shared_files(&root, directory, &projection, &files).is_err());
                assert!(
                    restore_shared_files(
                        &root,
                        directory,
                        &json!({"shared_blobs":["unknown"]}),
                        &files
                    )
                    .is_err()
                );
                publish(&source_file, b"changed");
                assert!(shared_detector_files(&root, &expected, &source).is_err());
                fs::remove_file(source_file).unwrap();
                assert!(shared_detector_files(&root, &expected, &source).is_err());
            }
            assert!(!path.exists());
            return;
        }
        if case.starts_with("archive-") {
            let result = capture_unit(&root, &config, "ci", &context);
            match case {
                "archive-good" | "archive-shared-good" => {
                    result.unwrap();
                    assert_eq!(fs::read(path).unwrap(), b"unit pair");
                }
                "archive-shared-corrupt" => assert!(
                    result
                        .unwrap_err()
                        .contains("shared detector original differs")
                ),
                "archive-shared-missing" => assert!(result.is_err()),
                "archive-shared-manifest" => {
                    assert!(result.unwrap_err().contains("detector manifest differs"))
                }
                "archive-shared-run" => assert!(
                    result
                        .unwrap_err()
                        .contains("detector run identity differs")
                ),
                "archive-attempt" => assert!(result.unwrap_err().contains("event or unit differs")),
                "archive-profile" | "archive-platform" => {
                    assert!(result.unwrap_err().contains("effective profile differs"))
                }
                "archive-corrupt" => assert!(result.unwrap_err().contains("baseline blob differs")),
                _ => unreachable!(),
            }
            return;
        }
        if case.starts_with("release-") {
            let result = capture_unit(&root, &config, "ci", &context);
            let expected_error = match case {
                "release-direct-floating" => Some("unsupported baseline Rust release"),
                "release-direct-corrupt" => Some("downloaded bytes differ"),
                "release-direct-mismatch" | "release-data-mismatch" => {
                    Some("release member digest or length differs")
                }
                _ => None,
            };
            if let Some(expected) = expected_error {
                let error = result.unwrap_err();
                assert!(error.contains(expected), "{error}");
                assert!(!path.exists());
            } else {
                result.unwrap();
                assert_eq!(fs::read(path).unwrap(), b"unit pair");
            }
            return;
        }
        if case.starts_with("native-cargo-") {
            let result = capture_unit(&root, &config, "ci", &context);
            if case == "native-cargo-required" {
                assert!(
                    result
                        .unwrap_err()
                        .contains("exited 2: missing selected archive-cargo")
                );
                assert!(!path.exists());
            } else {
                result.unwrap();
                assert_eq!(fs::read(path).unwrap(), b"unit pair");
            }
            return;
        }
        if case.starts_with("tool-") {
            let result = capture_unit(&root, &config, "ci", &context);
            match case {
                "tool-upgrade" | "tool-unchanged" => {
                    result.unwrap();
                    assert_eq!(fs::read(path).unwrap(), b"unit pair");
                }
                _ => {
                    let err = result.unwrap_err();
                    assert!(
                        err.contains("baseline tool") && err.contains("judge"),
                        "{err}"
                    );
                    assert!(!path.exists());
                }
            }
            assert_eq!(fs::read(TOOL).unwrap(), NEW_TOOL);
            return;
        }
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
                .contains("no original sources")
        );
        let sources = if matches!(case, "compose-jobs" | "compose-missing-job") {
            let mut first = source.clone();
            first["unit_job"] = json!({"unit":"ci","job":"unit_ci"});
            let mut second = source;
            if case == "compose-jobs" {
                second["unit_job"] = json!({"unit":"consumer","job":"unit_consumer"});
            }
            vec![first, second]
        } else {
            vec![source]
        };
        let result = compose_collection(&root, &config, &context, sources);
        if case == "compose-missing-job" {
            assert!(result.unwrap_err().contains("requires all source jobs"));
            return;
        }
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

    fn cross_platform_judges() {
        use chrono_ci::full::verify_unit_judges;
        const ROOT: &str = ".chrono-harness/config.json";
        const CONFIG: &str = ".chrono-harness/linux.json";
        const JUDGES: &str = ".chrono-harness/linux-judges.json";
        let ids = [
            "registration",
            "filemap",
            "routes",
            "projects",
            "cost",
            "mixed",
            "workflow",
        ];
        let pins =
            |platform: &str| {
                json!(ids.map(
                    |id| json!({"id":id,"sha256":digest(format!("{platform}/{id}").as_bytes())})
                ))
            };
        let linux = pins("linux");
        let mac = pins("mac");
        let git = digest(b"linux-git");
        let selector = json!({"schema":"chrono-git-configs/v2","platforms":{
            "linux-x86_64":{"program":"/usr/bin/git","configurations":[{"sha256":git,"path":CONFIG}]}
        }});
        let cfg = json!({"registries":{"judges":JUDGES}});
        let bytes = |v: &Value| serde_json::to_vec(v).unwrap();
        let ctx = json!({"git_facts":{"selection":{"schema":"chrono-git-config-selection/v1",
            "platform":"linux-x86_64","path":ROOT,"sha256":digest(&bytes(&selector)),"config_path":CONFIG},
            "binding":{"program":"/usr/bin/git","sha256":git},"config_path":CONFIG,"config_sha256":digest(&bytes(&cfg))},
            "executables":{"judges":linux,"judge_sha256":digest(&bytes(&linux))}});
        let check = |context: &Value, collection: &Value, config_path: &str, registry: &Value| {
            verify_unit_judges(config_path, ROOT, context, collection, |path| match path {
                ROOT => Ok(bytes(&selector)),
                CONFIG => Ok(bytes(&cfg)),
                JUDGES => Ok(bytes(&json!({"judges":registry}))),
                _ => Err(format!("unregistered candidate blob {path}")),
            })
        };
        check(&ctx, &mac, CONFIG, &linux).unwrap();
        assert!(check(&ctx, &mac, ".chrono-harness/workstation.json", &linux).is_err());
        assert!(check(&ctx, &mac, CONFIG, &mac).is_err());
        for (pointer, replacement) in [
            ("/git_facts/selection/platform", json!("macos-aarch64")),
            ("/git_facts/selection/sha256", json!(git)),
            ("/git_facts/binding/sha256", json!(digest(b"wrong git"))),
            ("/git_facts/binding/program", json!("/other/git")),
            ("/git_facts/config_sha256", json!(git)),
            ("/executables/judges/0/sha256", mac[0]["sha256"].clone()),
            ("/executables/judge_sha256", json!(git)),
        ] {
            let mut bad = ctx.clone();
            *bad.pointer_mut(pointer).unwrap() = replacement;
            assert!(check(&bad, &mac, CONFIG, &linux).is_err(), "{pointer}");
        }
        let old = json!({"schema_version":3});
        let expected = json!({"schema":"chrono-registry-selection/v1","path":ROOT,"platform":"linux-x86_64","config_path":CONFIG});
        let pair = json!({"base":{"commit":BASE,"config_path":ROOT,"config_digest":digest(&bytes(&old))},
            "candidate":{"commit":CANDIDATE,"config_path":ROOT,"effective_config_path":CONFIG,"selection":expected,"config_digest":digest(&bytes(&cfg))}});
        let validate = |pair: &Value| {
            chrono_ci::full::verify_native_pair(
                pair,
                ROOT,
                &ctx["git_facts"],
                BASE,
                CANDIDATE,
                |oid, path| match (oid, path) {
                    (BASE, ROOT) => Ok(bytes(&old)),
                    (CANDIDATE, ROOT) => Ok(bytes(&selector)),
                    (CANDIDATE, CONFIG) => Ok(bytes(&cfg)),
                    _ => Err("unregistered endpoint path".into()),
                },
            )
        };
        validate(&pair).unwrap();
        for (field, incorrect) in [
            ("commit", json!(BASE)),
            ("config_digest", json!(git)),
            ("effective_config_path", json!(ROOT)),
            ("selection", json!({"platform":"macos-aarch64"})),
        ] {
            let mut changed = pair.clone();
            changed["candidate"][field] = incorrect;
            assert!(validate(&changed).is_err(), "{field}");
        }
        let mut duplicate = linux.clone();
        duplicate.as_array_mut().unwrap().push(linux[0].clone());
        assert!(check(&ctx, &duplicate, CONFIG, &linux).is_err());
        assert!(check(&ctx, &json!([]), CONFIG, &linux).is_err());
        assert!(check(&ctx, &mac, CONFIG, &duplicate).is_err());

        let platform =
            json!({"schema":"chrono-git-configs/v1","platforms":{"linux-x86_64":CONFIG}});
        let mut observed = ctx.clone();
        observed["git_facts"]["selection"]["sha256"] = json!(digest(&bytes(&platform)));
        observed["git_facts"]["binding"] = json!({"program":"git","sha256":digest(b"other build")});
        let verify = |context: &Value| {
            verify_unit_judges(CONFIG, ROOT, context, &mac, |path| match path {
                ROOT => Ok(bytes(&platform)),
                CONFIG => Ok(bytes(&cfg)),
                JUDGES => Ok(bytes(&json!({"judges":linux}))),
                _ => Err(format!("unregistered candidate blob {path}")),
            })
        };
        verify(&observed).unwrap();
        for (pointer, replacement) in [
            ("/git_facts/selection/platform", json!("macos-aarch64")),
            ("/git_facts/selection/config_path", json!(ROOT)),
            ("/git_facts/binding/sha256", Value::Null),
            ("/git_facts/binding/program", Value::Null),
            ("/executables/judge_sha256", json!(git)),
        ] {
            let mut bad = observed.clone();
            *bad.pointer_mut(pointer).unwrap() = replacement;
            assert!(verify(&bad).is_err(), "{pointer}");
        }
        let mut migrated = pair.clone();
        migrated["base"] = migrated["candidate"].clone();
        migrated["base"]["commit"] = json!(BASE);
        for baseline in [&selector, &platform] {
            let validate = |inputs: &Value| {
                chrono_ci::full::verify_native_pair(
                    inputs,
                    ROOT,
                    &observed["git_facts"],
                    BASE,
                    CANDIDATE,
                    |oid, path| match (oid, path) {
                        (BASE, ROOT) => Ok(bytes(baseline)),
                        (CANDIDATE, ROOT) => Ok(bytes(&platform)),
                        (_, CONFIG) => Ok(bytes(&cfg)),
                        _ => Err("unregistered endpoint path".into()),
                    },
                )
            };
            validate(&migrated).unwrap();
            for role in ["base", "candidate"] {
                let mut bad = migrated.clone();
                bad[role]["selection"]["platform"] = json!("macos-aarch64");
                assert!(validate(&bad).is_err());
            }
        }
    }

    // Exercise the public reader and its subprocess protocol with this Rust test
    // executable acting as the exact runner deployed below the host root.
    fn traced_report_runner() {
        let raw = std::io::stdin().lock().lines().next().unwrap().unwrap();
        let retained = Path::new("ordered-reference").is_file();
        match serde_json::from_str::<Value>(&raw).unwrap()["operation"].as_str() {
            Some("scoped-check-profile") => {
                if Path::new("invalid-slot").is_file() {
                    println!(
                        "{}",
                        json!({"Ok":{"report_path":".chrono-harness/state/../bad"}})
                    );
                    return;
                }
                assert_eq!(
                    raw,
                    r#"{"operation": "scoped-check-profile", "path": "profile\u00e9.json"}"#
                );
                println!(
                    "{}",
                    json!({"Ok":{"report_path":".chrono-harness/state/check.json","retained_reference":retained},
                        "Err":"Ok must win, even when Err is present"})
                );
            }
            Some("read-bounded-text") => {
                assert_eq!(
                    raw,
                    r#"{"operation": "read-bounded-text", "path": ".chrono-harness/state/check.json", "limit": 67108864}"#
                );
                if let Ok(mode) = fs::read_to_string("runner-reply") {
                    match mode.as_str() {
                        "exit" => {
                            println!("not json");
                            std::process::exit(7)
                        }
                        "missing" => println!("{{}}"),
                        "nested" => println!("{}", json!({"Err":{"key":[null,true,"x",{},[]]}})),
                        "ok-null" => println!(r#"{{"Ok":null,"Err":"ignored"}}"#),
                        _ => panic!("unexpected reply fixture"),
                    }
                } else if retained {
                    let doc = r#"{"schema":"chrono-check-reference/v1","original":{"sha256":"abcd","path":".chrono-harness/state/original"}}"#;
                    println!("{}", json!({"Ok":doc}));
                } else if let Ok(inline) = fs::read_to_string("verdict-report.json") {
                    println!("{}", json!({"Ok":inline}));
                } else {
                    println!("{}", json!({"Err":"runner rejected report"}));
                }
            }
            Some("read-original") if retained => {
                assert_eq!(
                    raw,
                    r#"{"operation": "read-original", "original": {"sha256": "abcd", "path": ".chrono-harness/state/original"}}"#
                );
                println!("{}", json!({"Err":"observed ordered reference"}));
            }
            other => panic!("unexpected report operation {other:?}"),
        }
    }

    fn check_missing_verdict_tracebacks(root: &Path) {
        // These stdout/stderr expectations come from each original workflow
        // script. Normalize only the absolute directory containing that script.
        let directory = root.canonicalize().unwrap();
        let script = directory.join("reader.py");
        let output_path = root.join("verdict-output");
        let report_path = root.join("verdict-report.json");
        for (origin, version, color, section, key, expected) in [
            (
                "copier",
                "3.14.3",
                "color",
                "request",
                "request_id",
                "db3478fa3a558fdbe3d0200684e7cf450e510cd4f8b689c0db80795dfc95319e",
            ),
            (
                "registration",
                "3.12.16",
                "plain",
                "response",
                "status",
                "b5f025ebb11f0882833ec657da73bceae796bb02522b0f5d001aff192aa5a05e",
            ),
            (
                "copier",
                "3.9.6",
                "plain",
                "response",
                "status",
                "911b5aeb35af6cdcd54be8c4946388943ec7d3f90a681978ae48c2e6577acea9",
            ),
        ] {
            let mut report = json!({"schema":"chrono-check-report/v1",
                "request":{"base":"base","candidate":"candidate","request_id":"id"},
                "judge":{"exit_code":0,"failure":null,"owned_work_joined":true},
                "publication":{"exit_code":0}, "response":{"request_id":"id","status":"passed"}});
            report[section].as_object_mut().unwrap().remove(key);
            fs::write(&report_path, report.to_string()).unwrap();
            fs::write(&output_path, "").unwrap();
            let output = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", &output_path)
                .args([
                    "landed-report-python-trace",
                    origin,
                    script.to_str().unwrap(),
                    "/unused/pathlib.py",
                    version,
                    "1/4300/1000",
                    "/unused/os.py",
                    color,
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            let trace = String::from_utf8(output.stderr)
                .unwrap()
                .replace(directory.to_str().unwrap(), "/workflow");
            assert_eq!(
                digest(trace.as_bytes()),
                expected,
                "{origin} {version}: {trace}"
            );
            assert_eq!(
                fs::read(&output_path).unwrap(),
                b"paths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
            );
        }
        fs::remove_file(report_path).unwrap();
    }

    fn check_traced_report_boundary() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let bin = root.join(".chrono-harness/bin");
        fs::create_dir_all(&bin).unwrap();
        symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
        fs::write(
            root.join(".chrono-harness/config.json"),
            r#"{"canonical_check":{"profile":"profileé.json"}}"#,
        )
        .unwrap();
        fs::write(root.join("profileé.json"), r#"{"policy":{}}"#).unwrap();
        let run = |target: &Path| {
            Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", target)
                .args([
                    "landed-report-python-trace",
                    "registration",
                    "/fixed/reader.py",
                    "/unused/pathlib.py",
                    "3.9.6",
                    "0",
                    "/unused/os.py",
                    "plain",
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap()
        };
        check_missing_verdict_tracebacks(root);
        let output = run(root);
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        let expected = format!(
            "Traceback (most recent call last):\n  File \"/fixed/reader.py\", line 95, in <module>\n    landed_report(*sys.argv[1:], paths=paths)\n  File \"/fixed/reader.py\", line 38, in landed_report\n    check = json.loads(read({{\"operation\": \"read-bounded-text\", \"path\": str(slot), \"limit\": limit}}))\n  File \"/fixed/reader.py\", line 17, in runner_read\n    raise ValueError(reply[\"Err\"])\nValueError: runner rejected report\n\nDuring handling of the above exception, another exception occurred:\n\nTraceback (most recent call last):\n  File \"/fixed/reader.py\", line 98, in <module>\n    with open(os.environ[\"GITHUB_OUTPUT\"], \"a\") as output:\nIsADirectoryError: [Errno 21] Is a directory: '{}'\n",
            root.display()
        );
        assert_eq!(String::from_utf8(output.stderr).unwrap(), expected);
        for (mode, error) in [
            ("exit", "non-zero exit status 7"),
            ("missing", "KeyError: 'Err'"),
            ("nested", "ValueError: {'key': [None, True, 'x', {}, []]}"),
            ("ok-null", "expected a JSON string"),
        ] {
            fs::write(root.join("runner-reply"), mode).unwrap();
            let output = root.join("runner-output");
            fs::write(&output, "").unwrap();
            let reply = run(&output);
            assert_eq!(reply.status.code(), Some(1));
            let diagnostic = String::from_utf8(reply.stderr).unwrap();
            assert!(diagnostic.contains(error), "{mode}: {diagnostic}");
            assert_eq!(
                fs::read(output).unwrap(),
                b"paths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
            );
        }
        fs::remove_file(root.join("runner-reply")).unwrap();
        fs::write(root.join("invalid-slot"), b"").unwrap();
        let absent = root.join("absent");
        for (origin, start, slot, path) in [("registration", 95, 34, 26), ("copier", 113, 40, 32)] {
            let invalid = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", &absent)
                .args([
                    "landed-report-python-trace",
                    origin,
                    "/fixed/reader.py",
                    "/unused/pathlib.py",
                    "3.9.6",
                    "0",
                    "/unused/os.py",
                    "plain",
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap();
            assert_eq!(invalid.status.code(), Some(1));
            assert!(invalid.stdout.is_empty());
            assert_eq!(
                String::from_utf8(invalid.stderr).unwrap(),
                format!(
                    "Traceback (most recent call last):\n  File \"/fixed/reader.py\", line {start}, in <module>\n    landed_report(*sys.argv[1:], paths=paths)\n  File \"/fixed/reader.py\", line {slot}, in landed_report\n    slot = artifact_path(profile[\"report_path\"])\n  File \"/fixed/reader.py\", line {path}, in artifact_path\n    raise ValueError(f\"invalid landed check artifact path: {{name}}\")\nValueError: invalid landed check artifact path: .chrono-harness/state/../bad\n"
                )
            );
            assert!(!absent.exists());
        }
        fs::remove_file(root.join("invalid-slot")).unwrap();
        fs::write(root.join("ordered-reference"), b"").unwrap();
        fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
        fs::write(root.join(".chrono-harness/state/original"), b"").unwrap();
        let target = root.join("output");
        fs::write(&target, b"previous=value\n").unwrap();
        let ordered = run(&target);
        assert_eq!(ordered.status.code(), Some(1));
        let diagnostic = String::from_utf8(ordered.stderr).unwrap();
        assert!(
            diagnostic.contains("ValueError: observed ordered reference"),
            "{diagnostic}"
        );
        let expected = b"previous=value\npaths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nhost/.chrono-harness/state/original\nLANDED_CHECK_PATHS\n";
        assert_eq!(fs::read(&target).unwrap(), expected);
        fs::write(root.join(".chrono-harness/config.json"), b"{}").unwrap();
        let missing = run(&target);
        assert_eq!(missing.status.code(), Some(1));
        assert!(
            String::from_utf8(missing.stderr)
                .unwrap()
                .contains("KeyError: 'canonical_check'")
        );
        assert_eq!(fs::read(&target).unwrap(), expected);
    }

    fn protected_registration_qualifies_only_its_declared_default_baseline() {
        use chrono_ci::units::{BaselineUnitOriginal, ProtectedBaselineRegistration};
        let source: BaselineUnitOriginal = serde_json::from_value(json!({
            "commit": BASE, "branch": "main", "run": 17, "attempt": 1, "artifact_id": 18,
            "archive_sha256": digest(b"archive"),
            "download_action": format!("actions/download-artifact@{BASE}")
        }))
        .unwrap();
        let registration = ProtectedBaselineRegistration {
            branch: "dev".into(),
            commit: CANDIDATE.into(),
            path: ".chrono-harness/ci/main-baseline.json".into(),
        };
        let repository = "org/project";
        let workflow = ".github/workflows/check.yml";
        let declaration = json!({
            "schema":"chrono-ci-default-branch-baseline/v1","repository":repository,
            "workflow":workflow,"unit":"ci","branch":"main","commit":BASE,"run":17,
            "attempt":1,"artifact_id":18,"archive_sha256":digest(b"archive")
        });
        for case in [
            "accepted",
            "wrong-default",
            "foreign-repository",
            "unprotected",
            "detached",
            "wrong-unit",
            "wrong-digest",
            "missing",
        ] {
            let mut requests = Vec::new();
            let outcome = registration.qualify(|args| {
                requests.push(args.to_vec());
                let response = match args[1].as_str() {
                    "repos/org/project" => json!({
                        "id": if case == "foreign-repository" { 88 } else { 77 },
                        "default_branch": if case == "wrong-default" { "other" } else { "main" },
                    }),
                    "repos/org/project/branches/dev" => json!({
                        "name":"dev", "protected":case != "unprotected", "commit":{"sha":BASE},
                    }),
                    path if path.starts_with("repos/org/project/compare/") => {
                        assert_eq!(path, format!("repos/org/project/compare/{CANDIDATE}...{BASE}?per_page=1"));
                        if case == "detached" {
                            json!({"base":CANDIDATE,"merge_base":BASE,"status":"diverged"})
                        } else {
                            json!({"base":CANDIDATE,"merge_base":CANDIDATE,"status":"ahead"})
                        }
                    }
                    "-H" => {
                        assert_eq!(args[2], "Accept: application/vnd.github.raw+json");
                        assert_eq!(args[3], format!("repos/org/project/contents/.chrono-harness/ci/main-baseline.json?ref={CANDIDATE}"));
                        if case == "missing" { return Err("file absent".into()); }
                        let mut value = declaration.clone();
                        if case == "wrong-unit" { value["unit"] = json!("other"); }
                        if case == "wrong-digest" { value["archive_sha256"] = json!(digest(b"other")); }
                        value
                    }
                    _ => panic!("unexpected transport request: {args:?}"),
                };
                Ok(serde_json::to_vec(&response).unwrap())
            }, repository, 77, workflow, "ci", &source);
            assert_eq!(outcome.is_ok(), case == "accepted", "{case}: {outcome:?}");
            let read_file = requests.iter().any(|args| args[1] == "-H");
            assert_eq!(
                read_file,
                matches!(case, "accepted" | "wrong-unit" | "wrong-digest" | "missing")
            );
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
                    if env::current_dir().unwrap().ends_with("checkout") {
                        println!(r#"{{"Ok":["OTHER_SECRET","BASE_SECRET"]}}"#);
                    } else {
                        println!(r#"{{"Ok":["OTHER_SECRET"]}}"#);
                    }
                }
                "retained-artifacts-v1" => {
                    for line in std::io::stdin().lock().lines() {
                        let q: Value = serde_json::from_str(&line.unwrap()).unwrap();
                        assert_eq!(q["operation"], "retain-original-text");
                        let bytes = q["text"].as_str().unwrap().as_bytes();
                        let sha = digest(bytes);
                        let path = format!(
                            "{}{}-{sha}.json",
                            q["directory"].as_str().unwrap(),
                            q["prefix"].as_str().unwrap()
                        );
                        publish(Path::new(&path), bytes);
                        println!("{}", json!({"Ok":{"path":path,"sha256":sha}}));
                    }
                }
                "observed-command-v1" => mock_observed(),
                other => panic!("unexpected runner operation {other}"),
            },
            Some("retained-artifacts-v1") if args.len() == 1 => traced_report_runner(),
            Some("case") => run_case(&args[1]),
            None => {
                protected_registration_qualifies_only_its_declared_default_baseline();
                check_traced_report_boundary();
                cross_platform_judges();
                let executable = env::current_exe().unwrap();
                for case in [
                    "archive-good",
                    "archive-shared-good",
                    "archive-shared-corrupt",
                    "archive-shared-missing",
                    "archive-shared-manifest",
                    "archive-shared-run",
                    "archive-attempt",
                    "archive-profile",
                    "archive-platform",
                    "archive-corrupt",
                    "release-data-valid",
                    "release-data-mismatch",
                    "release-direct-both",
                    "release-direct-cargo",
                    "release-direct-floating",
                    "release-direct-corrupt",
                    "release-direct-mismatch",
                    "native-cargo-unselected",
                    "native-cargo-required",
                    "tool-upgrade",
                    "tool-unchanged",
                    "tool-missing",
                    "tool-corrupt",
                    "tool-wrong-recipe",
                    "migration",
                    "ordinary",
                    "capture-failure",
                    "detector",
                    "detector-shared",
                    "detector-corrupt",
                    "detector-install-mismatch",
                    "collection",
                    "compose",
                    "compose-failure",
                    "compose-jobs",
                    "compose-missing-job",
                ] {
                    let root = tempfile::tempdir().unwrap();
                    let path = root.path().join(".chrono-harness/bin");
                    fs::create_dir_all(&path).unwrap();
                    symlink(&executable, path.join("chrono-harness")).unwrap();
                    for tool in ["git", "chrono-inputs", "curl"] {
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
                        .env("BASE_SECRET", "do-not-capture")
                        .env("RUNNER_TEMP", root.path())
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
