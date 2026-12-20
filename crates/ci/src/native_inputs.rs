//! Produce fixed endpoint originals in native jobs and compose them in collection.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn inherit(name:&str, credential:bool, transport:bool) -> (keep:bool)
    ensures keep == (!credential && !transport && name@ != "GH_TOKEN"@ && name@ != "GITHUB_TOKEN"@),
{
    !credential && !transport && !str::eq(name,"GH_TOKEN") && !str::eq(name,"GITHUB_TOKEN")
}

pub fn needs_tool<E,F:FnOnce()->Result<bool,E>>(present:bool, changed:bool, different:F)
        -> (out:Result<bool,E>)
    requires present && changed ==> different.requires(()),
    ensures !present ==> out == Ok::<bool,E>(true),
        present && !changed ==> out == Ok::<bool,E>(false),
        present && changed ==> different.ensures((),out),
{
    if !present { Ok(true) } else if changed { different() } else { Ok(false) }
}

pub fn stage_blob(existing:Option<bool>) -> (stage:Result<bool,()>)
    ensures stage == match existing { None => Ok(true), Some(true) => Ok(false), Some(false) => Err(()) },
{
    match existing { None => Ok(true), Some(true) => Ok(false), Some(false) => Err(()) }
}

pub fn successful_baseline(candidate:bool, status:Option<&str>) -> (valid:bool)
    ensures valid == (candidate && match status {
        Some(s) => s@ == "pass"@ || s@ == "warn"@, None => false }),
{
    candidate && match status { Some(s) => str::eq(s,"pass") || str::eq(s,"warn"), None => false }
}

pub fn composition_receipt(schema:bool, base:bool, candidate:bool, output:bool, digest:bool)
    -> (valid:bool)
    ensures valid == (schema && base && candidate && output && digest),
{
    schema && base && candidate && output && digest
}

pub enum Receipt<E> { Saved, NotSaved(E), Failed(E), Both(E,E) }
pub fn receipt<E>(command:Result<(),E>, retained:Result<(),E>) -> (state:Receipt<E>)
    ensures state == match (command,retained) {
        (Ok(()),Ok(())) => Receipt::Saved, (Ok(()),Err(b)) => Receipt::NotSaved(b),
        (Err(a),Ok(())) => Receipt::Failed(a), (Err(a),Err(b)) => Receipt::Both(a,b),
    },
{
    match (command,retained) {
        (Ok(()),Ok(())) => Receipt::Saved, (Ok(()),Err(b)) => Receipt::NotSaved(b),
        (Err(a),Ok(())) => Receipt::Failed(a), (Err(a),Err(b)) => Receipt::Both(a,b),
    }
}


pub fn native_collection_has_sources(selected: usize) -> (available: bool)
    ensures available == (selected > 0),
{
    selected > 0
}

pub fn detector_captures_inputs(registered: bool, selected: usize) -> (capture: bool)
    ensures capture == (registered && selected == 0),
{
    registered && selected == 0
}

pub fn baseline_capture_scope(unit: &str, registered: bool) -> (scope: Option<&str>)
    ensures scope == if registered { Some(unit) } else { None },
{
    if registered { Some(unit) } else { None }
}

}

#[cfg(not(verus_keep_ghost))]
pub use native::{
    capture_collection, capture_detector, capture_detector_unit, capture_unit, compose_collection,
    composition_source, detector_composition_source, restore_shared_files, shared_detector_files,
};
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{detector_manifest_path, registered_output};
#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        Value, decode,
        files::{file_identity, resolve_program},
        json, no_symlink_parents,
        observed::{self, CommandSpec},
        preparation::Original,
        runtime_session::Session,
        units::{self, Config},
        write_file,
    };
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs,
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };

    const SNAPSHOT: &str = ".chrono-harness/state/ci-base-inputs.json";

    // verus-boundary 9641eb4632bcd0f164f943c0041a460417c91554bfeb5be61bbe4f1b5bc69754 Formats the native input manifest path for the detector.
    pub(crate) fn detector_manifest_path(directory: &str) -> String {
        format!("{directory}native-inputs/manifest.json")
    }

    // verus-boundary 16aac15d1ea096a39147137ed7f7c79ff5bb326208e9d233d4602db358f20b93 Reads the optional retained input path from the registered worktree origin.
    pub(crate) fn registered_output(c: &Config) -> Option<&str> {
        Some(
            &c.full_contexts
                .as_ref()?
                .worktree_origin
                .as_ref()?
                .retained_inputs,
        )
    }

    struct Commands<'a> {
        root: &'a Path,
        runner: PathBuf,
        evidence: String,
        env: BTreeMap<String, String>,
        deadline: Instant,
        timeout: Duration,
        limit: usize,
    }

    impl<'a> Commands<'a> {
        // verus-boundary d440b2a52009581ac64e254b1ba81726e6d4415406f2ab5e5dc37721a540ef30 Resolves the installed runner and deadline, filtering OS environment entries through inherit.
        fn new(
            root: &'a Path,
            c: &Config,
            cfg: &Value,
            timeout_minutes: u32,
            evidence: String,
        ) -> Result<Self, String> {
            let runner = units::installed_runner_path(root, &c.collection.runner)?;
            let credentials = credentials(root, &runner, cfg)?;
            let env = std::env::vars()
                .filter(|(name, _)| {
                    super::inherit(
                        name,
                        credentials.contains(name),
                        c.gather.credential_environment.contains(name),
                    )
                })
                .collect();
            let timeout = Duration::from_secs(u64::from(timeout_minutes) * 60);
            Ok(Self {
                root,
                runner,
                evidence,
                env,
                deadline: Instant::now()
                    .checked_add(timeout)
                    .ok_or("invalid input acquisition deadline")?,
                timeout,
                limit: c.gather.output_limit_bytes,
            })
        }

        // verus-boundary 490a1601c6a2d719b62467cb32a0f8836b2b3c36a716ad2403d911faec1f4c9b Resolves the executable using the declared PATH from the native environment.
        fn program(&self, name: &str) -> Result<PathBuf, String> {
            resolve_program(
                self.root,
                name,
                Some(self.env.get("PATH").ok_or("native input PATH missing")?),
            )
        }

        // verus-boundary a79364fb613a071ad99409f9e2141e7f001add2392392bd5623b877f069dcaca Runs the observed command and persists original streams, combining query_reply and retention via receipt.
        fn run(
            &self,
            cwd: &Path,
            program: &Path,
            args: &[&str],
            label: &str,
        ) -> Result<(), String> {
            let remaining = self.deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(format!(
                    "E_NATIVE_INPUTS: {label} acquisition deadline exhausted"
                ));
            }
            let command = CommandSpec {
                program: program
                    .to_str()
                    .ok_or("native input executable path must be UTF-8")?
                    .into(),
                args: args.iter().map(|arg| (*arg).into()).collect(),
                env: self.env.clone(),
                timeout_seconds: self.timeout.as_secs(),
                output_limit_bytes: self.limit,
            };
            let report = format!("{}{label}.json", self.evidence);
            let observed = observed::run(
                cwd,
                &self.runner,
                &command,
                &[],
                &file_identity(program)?.0,
                remaining,
            );
            let observed = match observed {
                Ok(process) => process,
                Err(error) => {
                    write_file(
                        self.root,
                        &report,
                        &serde_json::to_vec(
                            &json!({"argv":command.args,"observation_error":error}),
                        )
                        .map_err(|e| e.to_string())?,
                    )
                    .map_err(|retention| format!("{error}; {label} receipt: {retention}"))?;
                    return Err(format!(
                        "E_NATIVE_INPUTS: {label}: {error}; receipt {report}"
                    ));
                }
            };
            let result = match crate::requirements::query_reply(
                observed.capture_error(),
                observed.exit_code,
                &observed.stdout_bytes,
                &observed.stderr_bytes,
            ) {
                crate::requirements::Reply::Failed(error) => Err(error.to_owned()),
                crate::requirements::Reply::Exited(code, stderr) => Err(format!(
                    "exited {code}: {}",
                    String::from_utf8_lossy(stderr).trim_end()
                )),
                crate::requirements::Reply::Output(_) => Ok(()),
            };
            let retain = || -> Result<(), String> {
                let stdout = format!("{}{label}.stdout", self.evidence);
                let stderr = format!("{}{label}.stderr", self.evidence);
                write_file(self.root, &stdout, &observed.stdout_bytes)?;
                write_file(self.root, &stderr, &observed.stderr_bytes)?;
                write_file(self.root, &report, &serde_json::to_vec(&json!({
                "argv": observed.argv, "cwd": observed.cwd, "executable": observed.executable,
                "sha256": observed.sha256, "exit_code": observed.exit_code, "exit_signal": observed.exit_signal, "failure": observed.failure,
                "stdout": {"path":stdout,"sha256":observed.stdout_sha256,"complete":observed.stdout_complete},
                "stderr": {"path":stderr,"sha256":observed.stderr_sha256,"complete":observed.stderr_complete}
            })).map_err(|e| e.to_string())?)
            };
            match super::receipt(result, retain()) {
                super::Receipt::Saved => Ok(()),
                super::Receipt::NotSaved(error) => Err(error),
                super::Receipt::Failed(error) => Err(format!(
                    "E_NATIVE_INPUTS: {label}: {error}; receipt {report}"
                )),
                super::Receipt::Both(error, retention) => Err(format!(
                    "E_NATIVE_INPUTS: {label}: {error}; receipt: {retention}"
                )),
            }
        }
    }

    // verus-boundary 03fbe36973b9ea4b02f034be018ce1becdd6096a1625b88dc52a09359ad481ac Queries the selected schema's evidence service for registered credential names.
    fn credentials(root: &Path, runner: &Path, cfg: &Value) -> Result<BTreeSet<String>, String> {
        if matches!(cfg["schema_version"].as_u64(), Some(4 | 5)) {
            let mut session = Session::open(root, runner, "judge-evidence-v1")?;
            let keys = session.call(json!({"operation":"credential-environment","config":cfg}))?;
            session.close()?;
            Ok(keys)
        } else {
            Ok(BTreeSet::new())
        }
    }

    // verus-boundary f45ea1e619e958c583df3f3441c320033bfec846fe0ac4a5759fed98c4245f92 Reads fixed base and candidate from JSON, checking both via full_oid.
    fn endpoints(context: &Value) -> Result<(&str, &str), String> {
        let endpoint = |key: &str| {
            context[key]
                .as_str()
                .filter(|oid| crate::full_oid(oid))
                .ok_or_else(|| format!("E_NATIVE_INPUTS: fixed {key} missing"))
        };
        Ok((endpoint("base")?, endpoint("candidate")?))
    }

    // verus-boundary f3578e037bbd76f43a1db52d5fe4ca22693ed2407e4ab0c224d73d6cf5012bd8 Creates the native output directory after no_symlink_parents.
    fn output_parent(root: &Path, path: &str) -> Result<(), String> {
        let path = no_symlink_parents(root, path)?;
        fs::create_dir_all(path.parent().ok_or("native input output parent missing")?)
            .map_err(|e| e.to_string())
    }

    #[derive(Clone, Copy)]
    enum Capture<'a> {
        Unit(Option<&'a str>),
        Delta {
            base: &'a str,
            candidate: &'a str,
            collection: bool,
        },
    }

    // verus-boundary 24d16e80570b51ae479670175239982ff593bbb4416247d33968592406b596a4 Encodes the selected capture scope and fixed endpoints as chrono-inputs CLI arguments.
    fn capture_args<'a>(
        config: &'a str,
        endpoint: &'a str,
        output: &'a str,
        scope: Capture<'a>,
    ) -> Vec<&'a str> {
        let mut args = vec![
            "capture",
            "--host-root",
            ".",
            "--config",
            config,
            "--commit",
            endpoint,
            "--output",
            output,
        ];
        match scope {
            Capture::Unit(Some(unit)) => args.extend(["--unit", unit]),
            Capture::Unit(None) => {}
            Capture::Delta {
                base,
                candidate,
                collection,
            } => {
                args[0] = "capture-delta";
                args.extend(["--base", base, "--candidate", candidate]);
                if collection {
                    args.extend(["--scope", "collection"]);
                }
            }
        }
        args
    }

    // verus-boundary 6cf98c5e2c4d89ef6c9bc93bb20dab64cc4e9ddbe018ca77dbfc26fa9c2e7ac8 Extracts the present installed program and digest from the environment declaration.
    fn installed_input<'a>(cfg: &'a Value, program: &str) -> Option<(&'a Value, &'a str)> {
        let row = cfg["environment"]["inputs"]
            .as_array()?
            .iter()
            .find(|input| input["location"] == program && input["presence"] == "present")?;
        Some((row, row["sha256"].as_str()?))
    }

    // verus-boundary 5bac993ad7c20401b014e5ee6232e6d427c36de2c695c8baf3850e6ad1d9963d Maps build target OS and architecture to supported mise manifest keys.
    fn mise_platform() -> Result<&'static str, String> {
        Ok(match (std::env::consts::OS, std::env::consts::ARCH) {
            ("linux", "x86_64") => "linux-x64",
            ("linux", "aarch64") => "linux-arm64",
            ("macos", "aarch64") => "macos-arm64",
            (os, arch) => return Err(format!("unsupported mise platform {os}/{arch}")),
        })
    }

    // The host recipe is data: none of its tasks, plugins or historical tools execute.
    // verus-boundary 2fffc0e2a20a58733229011f4e6c08063ca2d5449cc5c2312da707168b181b7e Reads the fixed baseline recipe and parses its TOML text.
    fn baseline_recipe(base: &Path, recipe: &str) -> Result<toml::Table, String> {
        let recipe = no_symlink_parents(base, recipe)?;
        let text = fs::read_to_string(&recipe).map_err(|e| format!("{}: {e}", recipe.display()))?;
        toml::from_str(&text).map_err(|e| e.to_string())
    }

    // verus-boundary c02d6b17b362feb85095a839611c087ce0fe62154184d6b5270edc2c8150f9e9 Reads the TOML HTTP URL and binds the recipe digest to the registered pin.
    fn baseline_asset(
        recipe: &toml::Table,
        name: &str,
        digest: &str,
    ) -> Result<Option<String>, String> {
        let platform = mise_platform()?;
        let Some(tool) = recipe
            .get("tools")
            .and_then(|tools| tools.get(format!("http:{name}")))
            .filter(|tool| tool.get("bin").and_then(toml::Value::as_str) == Some(name))
        else {
            return Ok(None);
        };
        let asset = tool
            .get("platforms")
            .and_then(|v| v.get(platform))
            .ok_or_else(|| format!("missing {platform} recipe"))?;
        let pin = asset
            .get("checksum")
            .and_then(toml::Value::as_str)
            .and_then(|v| v.strip_prefix("sha256:"));
        if !crate::codec::is_digest(digest) || pin != Some(digest) {
            return Err(format!(
                "recipe checksum differs from registered input {digest}"
            ));
        }
        asset
            .get("url")
            .and_then(toml::Value::as_str)
            .filter(|v| v.starts_with("https://") && !v.chars().any(char::is_control))
            .map(|url| Some(url.to_owned()))
            .ok_or_else(|| "missing HTTPS asset URL".into())
    }

    // verus-boundary 3f15d486dd7d7f942c64df5d21b93801af45857cd2f0da2ccfc4e3c492a25438 Downloads into a digest-addressed path and compares file_identity against the pin.
    fn download_baseline_tool(
        commands: &Commands<'_>,
        url: &str,
        directory: &Path,
        digest: &str,
    ) -> Result<PathBuf, String> {
        let asset = directory.join(digest);
        // Only files verified during this capture can already occupy this private directory.
        if !asset.exists() {
            let output = asset.to_str().ok_or("non-UTF8 baseline tool path")?;
            commands.run(
                commands.root,
                &commands.program("curl")?,
                &[
                    "--disable",
                    "--globoff",
                    "--fail",
                    "--silent",
                    "--show-error",
                    "--location",
                    "--proto",
                    "=https",
                    "--proto-redir",
                    "=https",
                    "--output",
                    output,
                    "--",
                    url,
                ],
                &format!("fetch-base-tool-{digest}"),
            )?;
        }
        if file_identity(&asset)?.0 != digest {
            return Err(format!("downloaded bytes differ from {digest}"));
        }
        Ok(asset)
    }

    // verus-boundary 70a9867f64ca03df86096781f74740e973537c8bc8f83dcac31fb078d7560f42 Reads the Rust distribution metadata and decodes the pinned channel manifest.
    fn rust_manifest(
        commands: &Commands<'_>,
        directory: &Path,
        release: &str,
    ) -> Result<toml::Table, String> {
        let url = format!("https://static.rust-lang.org/dist/channel-rust-{release}.toml");
        let pin_path = directory.join(format!("rust-{release}.sha256"));
        commands.run(
            commands.root,
            &commands.program("curl")?,
            &[
                "--disable",
                "--globoff",
                "--fail",
                "--silent",
                "--show-error",
                "--location",
                "--proto",
                "=https",
                "--proto-redir",
                "=https",
                "--max-filesize",
                "1024",
                "--output",
                pin_path.to_str().ok_or("Rust checksum path is not UTF-8")?,
                "--",
                &format!("{url}.sha256"),
            ],
            &format!("fetch-rust-manifest-checksum-{release}"),
        )?;
        let pin = fs::read_to_string(pin_path).map_err(|e| e.to_string())?;
        let digest = pin
            .split_ascii_whitespace()
            .next()
            .filter(|v| crate::codec::is_digest(v))
            .ok_or("invalid official Rust release checksum")?;
        let path = download_baseline_tool(commands, &url, directory, digest)?;
        let data = fs::read_to_string(path).map_err(|e| e.to_string())?;
        toml::from_str(&data).map_err(|e| format!("official Rust release manifest: {e}"))
    }

    // Only the isolated base checkout receives these files. A declared protected
    // unit original is restored by the caller before this acquisition is considered.
    // verus-boundary 45121e0bc0e29288427308b7ed15e73a77c28ef4a9eeafd7d99d59172f386bea Resolves release recipe, sysroot and archive inputs for baseline tool links.
    fn release_baseline_links(
        commands: &Commands<'_>,
        base: &Path,
        baseline: &Value,
        candidate: &Value,
        recipe: Option<&str>,
        downloads: &Path,
    ) -> Result<(BTreeMap<String, PathBuf>, Option<PathBuf>), String> {
        let Some(recipe) = recipe else {
            return Ok((BTreeMap::new(), None));
        };
        let rows = baseline["environment"]["inputs"]
            .as_array()
            .ok_or("missing baseline inputs")?;
        let next = candidate["environment"]["inputs"]
            .as_array()
            .ok_or("missing candidate inputs")?;
        let differs = |row: &Value| !next.iter().any(|new| new == row);
        let tools = baseline["tools"]
            .as_array()
            .ok_or("missing baseline tools")?;
        let verus = tools
            .iter()
            .find(|t| t["program"] == ".chrono-harness/bin/verus");
        let needs_zip = verus.is_some_and(|tool| {
            rows.iter().any(|row| {
                (row["relative_to_tool"] == tool["id"] || row["location"] == tool["program"])
                    && differs(row)
            })
        });
        let needs_sysroot = rows.iter().any(|row| {
            row.get("relative_to_sysroot").is_some()
                && (differs(row)
                    || needs_zip
                    || tools.iter().any(|t| {
                        t["id"] == row["relative_to_sysroot"]["tool"]
                            && !candidate["tools"]
                                .as_array()
                                .is_some_and(|current| current.contains(t))
                    }))
        });
        let mut links = BTreeMap::new();
        let directory = downloads.join("toolchains");
        if needs_sysroot {
            fs::create_dir(&directory).map_err(|e| e.to_string())?;
            links = crate::release_inputs::rust(
                baseline,
                &directory,
                |version| rust_manifest(commands, downloads, version),
                |url, hash| download_baseline_tool(commands, url, downloads, hash),
            )?;
        }
        if needs_zip {
            let table = baseline_recipe(base, recipe)?;
            let installed = crate::release_inputs::verus(
                &table,
                mise_platform()?,
                rows,
                verus
                    .and_then(|t| t["id"].as_str())
                    .ok_or("missing Verus ID")?,
                ".chrono-harness/bin/verus",
                &downloads.join("verus"),
                |url, hash| download_baseline_tool(commands, url, downloads, hash),
            )?;
            links.insert("verus".into(), installed);
        }
        Ok((links, needs_sysroot.then_some(directory)))
    }

    // verus-boundary 4acc991b2ecac35802ba0a1885c3aa879e030eccac7eeddb489451348c024d2e Uses needs_tool with observed file identity and candidate pins before binding installed or fetched tools.
    fn install_baseline_links(
        commands: &Commands<'_>,
        base: &Path,
        baseline: &Value,
        candidate: &Value,
        recipe: Option<&str>,
        downloads: &Path,
    ) -> Result<Option<PathBuf>, String> {
        // Only an immutable legacy declaration has release members to restore.
        let recipe = recipe.filter(|_| baseline["schema_version"] != 5);
        let (mut links, release) =
            release_baseline_links(commands, base, baseline, candidate, recipe, downloads)?;
        let rust_catalog = std::cell::OnceCell::new();
        for tool in baseline["tools"]
            .as_array()
            .ok_or("native input tools missing")?
        {
            let program = tool["program"]
                .as_str()
                .ok_or("native input tool program missing")?;
            let Some(name) = program.strip_prefix(".chrono-harness/bin/") else {
                continue;
            };
            if let Some(path) = links.remove(name) {
                output_parent(base, program)?;
                std::os::unix::fs::symlink(path, base.join(program)).map_err(|e| e.to_string())?;
                continue;
            }
            let mut installed = units::installed_runner_path(commands.root, program)?;
            let present = installed.is_file();
            if let (Some(recipe), Some((row, pin))) = (recipe, installed_input(baseline, program)) {
                let pin_changed =
                    Some(pin) != installed_input(candidate, program).map(|(_, digest)| digest);
                if super::needs_tool(present, pin_changed, || {
                    Ok::<_, String>(file_identity(&installed)?.0 != pin)
                })? {
                    let tool_error = |error: String| {
                        format!("E_NATIVE_INPUTS: baseline tool {program}: {error}")
                    };
                    let table = baseline_recipe(base, recipe).map_err(tool_error)?;
                    installed = match baseline_asset(&table, name, pin).map_err(tool_error)? {
                        Some(url) => download_baseline_tool(commands, &url, downloads, pin),
                        // Scoped Inputs capture decides whether an absent unchanged tool is needed.
                        None if !pin_changed => continue,
                        None if matches!(name, "cargo" | "rustc") => {
                            let catalog = rust_catalog
                                .get_or_init(|| {
                                    let version = crate::release_inputs::recipe_version(&table)?;
                                    rust_manifest(commands, downloads, version)
                                })
                                .as_ref()
                                .map_err(|e| tool_error(e.clone()))?;
                            crate::release_inputs::rust_launcher(
                                catalog,
                                name,
                                row,
                                &downloads.join("rust-launchers"),
                                |url, hash| download_baseline_tool(commands, url, downloads, hash),
                            )
                        }
                        None => Err(format!("missing raw HTTP recipe for {name}")),
                    }
                    .map_err(tool_error)?;
                }
            }
            if installed.is_file() {
                output_parent(base, program)?;
                std::os::unix::fs::symlink(installed, base.join(program))
                    .map_err(|e| format!("bind baseline input {program}: {e}"))?;
            }
        }
        Ok(release)
    }

    // verus-boundary c5631e891ab5c867b6456a13cfa25f883bc6545970c93a22b97e2acb4cafb9e3 Adapts an optional registered output to a pair capture for the requested unit.
    pub fn capture_unit(
        root: &Path,
        c: &Config,
        unit: &str,
        context: &Value,
    ) -> Result<(), String> {
        let Some(output) = registered_output(c) else {
            return Ok(());
        };
        capture_pair(root, c, Producer::Unit(unit), context, output)
    }

    // verus-boundary 24283dbc02c11ae3cbf8e2814120fc752cf059035e87720c2402071142386f0f Delegates detector capture and returns the retained original.
    pub fn capture_detector(root: &Path, c: &Config, context: &Value) -> Result<Original, String> {
        capture_detector_unit(root, c, context, None).map(|(original, _)| original)
    }

    // verus-boundary f8da74587c96c6350eb82319a0628b81f7f6015a4cbe8c496cc5a7e405f32c93 Stages the two snapshot file lists using stage_blob to reject conflicting descriptors and file_identity to bind bytes.
    pub fn capture_detector_unit(
        root: &Path,
        c: &Config,
        context: &Value,
        unit: Option<&str>,
    ) -> Result<(Original, BTreeMap<String, u64>), String> {
        let directory = detector_directory(c)?;
        let output = format!("{directory}native-inputs/pair.json");
        capture_pair(root, c, Producer::Detector(unit), context, &output)?;
        let mut shared = BTreeMap::new();
        let (base, candidate) = endpoints(context)?;
        let pair_bytes = fs::read(no_symlink_parents(root, &output)?).map_err(|e| e.to_string())?;
        let pair: Value = decode(&pair_bytes)?;
        let mut artifacts = BTreeMap::new();
        for (key, commit) in [("base", base), ("candidate", candidate)] {
            let snapshot = &pair[key];
            if snapshot["commit"] != commit {
                return Err(format!(
                    "E_NATIVE_INPUTS: detector pair has a different {key}"
                ));
            }
            for input in snapshot["files"]
                .as_object()
                .ok_or("E_NATIVE_INPUTS: detector pair files missing")?
                .values()
            {
                if input["absent"] == true {
                    continue;
                }
                let digest = input["sha256"]
                    .as_str()
                    .filter(|digest| crate::codec::is_digest(digest))
                    .ok_or("E_NATIVE_INPUTS: invalid detector blob digest")?;
                let blob = input["blob"]
                    .as_str()
                    .ok_or("E_NATIVE_INPUTS: detector blob missing")?;
                let length = input["length"]
                    .as_u64()
                    .ok_or("E_NATIVE_INPUTS: invalid detector blob length")?;
                units::artifact_path(blob)?;
                let storage = format!("{directory}native-inputs/blobs/{digest}");
                let fact = retained_blob(&storage, digest, length);
                if !super::stage_blob(artifacts.get(blob).map(|prior| prior == &fact))
                    .map_err(|()| format!("E_NATIVE_INPUTS: conflicting detector blob {blob}"))?
                {
                    continue;
                }
                let source = no_symlink_parents(root, blob)?;
                if file_identity(&source)? != (digest.into(), length) {
                    return Err(format!(
                        "E_NATIVE_INPUTS: detector blob differs from pair: {blob}"
                    ));
                }
                output_parent(root, &storage)?;
                let dest = no_symlink_parents(root, &storage)?;
                if let Err(e) = fs::hard_link(source, &dest) {
                    if e.kind() != std::io::ErrorKind::AlreadyExists
                        || file_identity(&dest)? != (digest.into(), length)
                    {
                        return Err(format!("E_NATIVE_INPUTS: stage detector blob {blob}: {e}"));
                    }
                }
                shared.insert(digest.to_owned(), length);
                artifacts.insert(blob.to_owned(), fact);
            }
        }
        let digest = crate::files::sha256(&pair_bytes);
        artifacts.insert(
            output.clone(),
            retained_blob(&output, &digest, pair_bytes.len() as u64),
        );
        let path = detector_manifest_path(directory);
        let bytes = serde_json::to_vec(&json!({"pair":output,"artifacts":artifacts}))
            .map_err(|e| e.to_string())?;
        write_file(root, &path, &bytes)?;
        Ok((
            Original {
                path,
                sha256: crate::files::sha256(&bytes),
            },
            shared,
        ))
    }

    // verus-boundary 109faf46c1255b2e5539fdbef65ceb22375cc14fa3927405f68dfaa1850f80f8 Reads detector storage descriptors and verifies each expected physical file identity and completeness.
    pub fn shared_detector_files(
        root: &Path,
        expected: &BTreeMap<String, u64>,
        source: &Value,
    ) -> Result<BTreeMap<String, std::path::PathBuf>, String> {
        if expected.is_empty() {
            return Ok(BTreeMap::new());
        }
        let transport = &source["transport"];
        let directory = transport["directory"]
            .as_str()
            .ok_or("missing detector download directory")?;
        let prefix = transport["source_directory"]
            .as_str()
            .ok_or("missing detector upload directory")?;
        let artifacts = source["artifacts"]
            .as_object()
            .ok_or("missing detector artifacts")?;
        let mut files = BTreeMap::new();
        for entry in artifacts.values() {
            let digest = entry["sha256"].as_str().ok_or("missing detector digest")?;
            let Some(length) = expected.get(digest) else {
                continue;
            };
            let member = format!("native-inputs/blobs/{digest}");
            if entry["storage"] != format!("{prefix}{member}") {
                continue;
            }
            if entry["schema"] != "chrono-retained-blob/v1"
                || entry["length"].as_u64() != Some(*length)
            {
                return Err(format!("detector descriptor differs for {digest}"));
            }
            let physical = no_symlink_parents(root, &format!("{directory}{member}"))?;
            if file_identity(&physical)? != (digest.to_owned(), *length) {
                return Err(format!("shared detector original differs for {digest}"));
            }
            files.insert(digest.to_owned(), physical);
        }
        if files.len() != expected.len() {
            return Err("shared detector manifest is incomplete".into());
        }
        Ok(files)
    }

    // verus-boundary a27850bf25c31412b69ee3a66a6c0407bc75c5d2094976f9b68de1f114ca14eb Restores requested shared digests into registered paths from the retained file map.
    pub fn restore_shared_files(
        root: &Path,
        destination: &str,
        production: &Value,
        files: &BTreeMap<String, std::path::PathBuf>,
    ) -> Result<(), String> {
        let Some(requested) = production.get("shared_blobs") else {
            return Ok(());
        };
        for digest in requested
            .as_array()
            .ok_or("invalid shared blob projection")?
        {
            let digest = digest.as_str().ok_or("invalid shared blob digest")?;
            let original = files
                .get(digest)
                .ok_or_else(|| format!("unit depends on missing detector original {digest}"))?;
            let directory = no_symlink_parents(root, &format!("{destination}/blobs"))?;
            fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
            let output = no_symlink_parents(root, &format!("{destination}/blobs/{digest}"))?;
            // Both archives are in the same acquisition directory. Never replace an unexpected entry.
            fs::hard_link(original, output)
                .map_err(|e| format!("restore shared original {digest}: {e}"))?;
        }
        Ok(())
    }

    // verus-boundary c6f7a154d8f42b2cba524cdaa99cbbe1e91ed5764d3a724e4d952c93a14467be Borrows the evidence directory from deserialized job settings.
    fn detector_directory(c: &Config) -> Result<&str, String> {
        c.job_gating
            .detector
            .evidence_directory
            .as_deref()
            .ok_or_else(|| "E_NATIVE_INPUTS: detector evidence directory missing".into())
    }

    // verus-boundary 673b771d795d6081bfcbd439068a8e8f0ee71253b5a65c70a4277d49efd54868 Encodes the storage identity, digest and length for the retained blob wire format.
    fn retained_blob(storage: &str, digest: &str, length: u64) -> Value {
        json!({"schema":"chrono-retained-blob/v1","storage":storage,"sha256":digest,"length":length})
    }

    #[derive(Clone, Copy)]
    enum Producer<'a> {
        Unit(&'a str),
        Detector(Option<&'a str>),
        Collection,
    }

    /// Capture this job's endpoint identities when transported unit pairs use another platform.
    // verus-boundary 0943ddd1a6dd7def7931973af2e29ddf9f65bd96c6e81b42f04837142a069604 Invokes capture_pair with collection context and its registered output.
    pub fn capture_collection(
        root: &Path,
        c: &Config,
        context: &Value,
    ) -> Result<Original, String> {
        let output = registered_output(c).ok_or("native inputs not registered")?;
        capture_pair(root, c, Producer::Collection, context, output)?;
        let pair =
            fs::read(no_symlink_parents(root, output)?).map_err(|error| error.to_string())?;
        let mut originals = crate::preparation::Originals::open(root, &c.collection.runner)?;
        let retained = originals.retain(
            &format!("{}preparation/", c.collection.artifact_directory),
            "native-collection-inputs",
            &pair,
        )?;
        originals.close()?;
        Ok(retained)
    }

    // verus-boundary 8f9a7c93a7dad427ead73379d19fdc621c9aec45aa47ee8eaacb124bc811ab9f Checks original detector push metadata with require_all and resolves the retained manifest and its files.
    fn baseline_detector_files(
        temp: &Path,
        event: &Value,
        report: &Value,
        source: &units::BaselineUnitOriginal,
    ) -> Result<BTreeMap<String, PathBuf>, String> {
        let Some(detector) = &source.detector_artifact else {
            return Ok(BTreeMap::new());
        };
        let observed = &event["detection"];
        crate::verified_literals::require_all(
            &[
                observed["run_id"] == source.run,
                observed["run_attempt"] == source.attempt,
                observed["repository"] == event["native_run"]["repository"],
                observed["event"] == "push",
                observed["event_head"] == source.commit,
                observed["candidate"] == source.commit,
            ],
            "protected baseline detector run identity differs",
        )?;
        let original: Original = serde_json::from_value(observed["input_original"].clone())
            .map_err(|error| format!("protected baseline detector manifest: {error}"))?;
        units::artifact_path(&original.path)?;
        let member = "native-inputs/manifest.json";
        let prefix = original
            .path
            .strip_suffix(member)
            .filter(|directory| directory.ends_with('/'))
            .ok_or("unexpected protected baseline detector manifest path")?;
        let directory = format!("chrono-baseline-{}/", detector.artifact_id);
        let path = no_symlink_parents(temp, &format!("{directory}{member}"))?;
        let manifest =
            fs::read_to_string(path).map_err(|e| format!("baseline detector manifest: {e}"))?;
        let composition = detector_composition_source(
            &original,
            &manifest,
            &json!({"source_directory":prefix,"directory":directory}),
        )?;
        let mut shared: BTreeMap<String, u64> =
            serde_json::from_value(observed["shared_blobs"].clone())
                .map_err(|e| format!("protected baseline detector blob declarations: {e}"))?;
        let unit_blobs = report["artifacts"]
            .as_object()
            .ok_or("protected baseline unit artifacts missing")?
            .values()
            .filter_map(|value| value["sha256"].as_str())
            .collect::<BTreeSet<_>>();
        shared.retain(|digest, _| unit_blobs.contains(digest.as_str()));
        shared_detector_files(temp, &shared, &composition)
    }

    // verus-boundary 8c8a8494b23175f457c07f62da43d1c2fd65833dd3f67b7218842036a6adb442 Reads original unit artifacts through require_all and successful_baseline, checking snapshot and blob identities before copying.
    fn restore_baseline_unit(
        base_root: &Path,
        baseline: &Value,
        c: &Config,
        context: &Value,
        unit: &str,
        source: &units::BaselineUnitOriginal,
        profile: &str,
        current_snapshot: &Value,
    ) -> Result<(), String> {
        let temp = PathBuf::from(
            std::env::var_os("RUNNER_TEMP").ok_or("missing runner artifact directory")?,
        );
        let archive =
            no_symlink_parents(&temp, &format!("chrono-baseline-{}", source.artifact_id))?;
        let workflow = c.workflow(Some(unit))?;
        let read = |member: &str| -> Result<Value, String> {
            let path = no_symlink_parents(&archive, member)?;
            decode(&fs::read(path).map_err(|e| format!("baseline artifact {member}: {e}"))?)
        };
        let event_member = workflow
            .context_path
            .strip_prefix(&workflow.artifact_directory)
            .ok_or("baseline unit event outside artifact directory")?;
        let event = read(event_member)?;
        let previous_run = json!({"repository":context["native_run"]["repository"],
            "run_id":source.run,"run_attempt":source.attempt,"job":crate::gating::job_id(unit)});
        crate::verified_literals::require_all(
            &[
                event["source"] == "push-before-after",
                event["candidate"] == source.commit,
                event["workflow_source_revision"] == source.commit,
                event["native_run"] == previous_run,
                event["scope"] == json!({"kind":"unit","unit":unit}),
            ],
            "protected baseline artifact event or unit differs",
        )?;
        let report_path = baseline["execution_units"]["units"][unit]["report_path"]
            .as_str()
            .and_then(|path| path.strip_prefix(&workflow.artifact_directory))
            .ok_or("baseline unit report outside registered artifact")?;
        let report = read(report_path)?;
        if !super::successful_baseline(
            report["candidate"] == source.commit,
            report["status"].as_str(),
        ) {
            return Err("protected baseline unit report lacks a successful candidate".into());
        }
        let origin = c
            .full_contexts
            .as_ref()
            .and_then(|contexts| contexts.worktree_origin.as_ref())
            .ok_or("missing baseline input registration")?;
        let shared = baseline_detector_files(&temp, &event, &report, source)?;
        let artifact = |logical: &str| -> Result<(PathBuf, String, u64), String> {
            let item = &report["artifacts"][logical];
            let digest = item["sha256"]
                .as_str()
                .filter(|digest| crate::codec::is_digest(digest))
                .ok_or("invalid protected baseline member digest")?;
            let length = item["length"]
                .as_u64()
                .ok_or("invalid protected baseline member length")?;
            let member = format!("blobs/{digest}");
            if item["schema"] != "chrono-retained-blob/v1"
                || item["storage"] != format!("{}{member}", workflow.artifact_directory)
            {
                return Err(format!("protected baseline storage differs for {logical}"));
            }
            let path = match shared.get(digest) {
                Some(file) => file.clone(),
                None => no_symlink_parents(&archive, &member)?,
            };
            if file_identity(&path)? != (digest.to_string(), length) {
                return Err(format!("protected baseline blob differs: {logical}"));
            }
            Ok((path, digest.into(), length))
        };
        let (pair_path, _, _) = artifact(&origin.retained_inputs)?;
        let pair: Value = decode(&fs::read(pair_path).map_err(|e| e.to_string())?)?;
        let snapshot = &pair["candidate"];
        let platform = current_snapshot["selection"]["platform"]
            .as_str()
            .filter(|value| !value.is_empty())
            .ok_or("current unit platform selection missing")?;
        if snapshot["commit"] != source.commit
            || snapshot["selection"]["platform"] != platform
            || snapshot["config_path"] != profile
            || snapshot["config_digest"] != crate::codec::digest(baseline)?
        {
            return Err("protected baseline snapshot commit or effective profile differs".into());
        }
        let original = read("preparation/native-candidate-inputs.json")?;
        if &original != snapshot {
            return Err("protected unit pair differs from its original candidate capture".into());
        }
        let mut copied = BTreeSet::new();
        for file in snapshot["files"]
            .as_object()
            .ok_or("missing protected baseline files")?
            .values()
        {
            if file["absent"] == true {
                continue;
            }
            let logical = file["blob"]
                .as_str()
                .ok_or("missing protected baseline blob")?;
            let sha = file["sha256"]
                .as_str()
                .filter(|s| crate::codec::is_digest(s))
                .ok_or("invalid protected baseline file digest")?;
            if logical != format!(".chrono-harness/state/inputs/blobs/{sha}")
                || file["length"].as_u64().is_none()
                || report["artifacts"][logical]["length"] != file["length"]
                || report["artifacts"][logical]["sha256"] != sha
            {
                return Err(
                    "protected baseline input reference differs from the unit report".into(),
                );
            }
            if copied.insert(logical) {
                let (from, _, _) = artifact(logical)?;
                output_parent(base_root, logical)?;
                let to = no_symlink_parents(base_root, logical)?;
                fs::hard_link(&from, &to)
                    .or_else(|error| {
                        if error.kind() == std::io::ErrorKind::CrossesDevices {
                            fs::copy(from, to).map(|_| ())
                        } else {
                            Err(error)
                        }
                    })
                    .map_err(|e| format!("retain protected baseline blob {logical}: {e}"))?;
            }
        }
        output_parent(base_root, SNAPSHOT)?;
        write_file(
            base_root,
            SNAPSHOT,
            &serde_json::to_vec(snapshot).map_err(|e| e.to_string())?,
        )
    }

    // verus-boundary c3e3ff4008d27b5b3463921de2666b3ad55067dec0eec6a0adabcd42fff0dbad Acquires fixed endpoint inputs through runner and Git worktree IO using baseline_capture_scope for unit registration.
    fn capture_pair(
        root: &Path,
        c: &Config,
        producer: Producer<'_>,
        context: &Value,
        output: &str,
    ) -> Result<(), String> {
        let root = &fs::canonicalize(root).map_err(|e| e.to_string())?;
        let (base, candidate) = endpoints(context)?;
        let profile = &c.collection.check_config;
        let runner = &c.collection.runner;
        let cfg = Session::selected_config(root, runner, profile)?;
        let (timeout, directory) = match producer {
            Producer::Unit(unit) => {
                let workflow = c.workflow(Some(unit))?;
                (workflow.timeout_minutes, workflow.artifact_directory)
            }
            Producer::Detector(_) => (
                c.job_gating.detector.timeout_minutes,
                detector_directory(c)?.to_owned(),
            ),
            Producer::Collection => (
                c.collection.timeout_minutes,
                c.collection.artifact_directory.clone(),
            ),
        };
        let evidence = format!("{directory}preparation/");
        let unit = match producer {
            Producer::Unit(unit) => Some(unit),
            Producer::Detector(unit) => unit,
            Producer::Collection => None,
        };
        let mut commands = Commands::new(root, c, &cfg, timeout, evidence)?;
        let inputs = commands.program("chrono-inputs")?;
        let git_id = cfg["facts_git"]["tool"]
            .as_str()
            .ok_or("native input Git tool not registered")?;
        let git_program = cfg["tools"]
            .as_array()
            .ok_or("native input tools missing")?
            .iter()
            .find(|tool| tool["id"] == git_id)
            .and_then(|tool| tool["program"].as_str())
            .ok_or("native input Git program not registered")?;
        let git = commands.program(git_program)?;
        output_parent(root, output)?;
        let candidate_snapshot = format!("{}native-candidate-inputs.json", commands.evidence);
        output_parent(root, &candidate_snapshot)?;
        if let Some(unit) = unit {
            commands.run(
                root,
                &inputs,
                &capture_args(
                    profile,
                    candidate,
                    &candidate_snapshot,
                    Capture::Unit(Some(unit)),
                ),
                "capture-candidate-inputs",
            )?;
        }

        let scratch = tempfile::Builder::new()
            .prefix("ci-base-")
            .tempdir_in(no_symlink_parents(root, ".chrono-harness/state")?)
            .map_err(|e| e.to_string())?
            .keep();
        let base_root = scratch.join("checkout");
        let checkout = base_root
            .to_str()
            .ok_or("UTF-8 baseline checkout path required")?;
        commands.run(
            root,
            &git,
            &[
                "-c",
                "core.hooksPath=/dev/null",
                "worktree",
                "add",
                "--detach",
                checkout,
                base,
            ],
            "checkout-base-inputs",
        )?;
        let mut facts = Session::open(root, &commands.runner, "git-facts-v1")?;
        let header: Value = facts
            .call(json!({"mode":"config","config":profile,"base":base,"candidate":candidate}))?;
        if header["bound"] != true {
            return Err("unbound native Git configuration".into());
        }
        let snapshot: Value = facts.call(json!({"op":"registry-snapshot","endpoint":"base"}))?;
        facts.close()?;
        let path = snapshot["effective_path"]
            .as_str()
            .ok_or("missing baseline path")?;
        let baseline = snapshot["values"]
            .get(path)
            .ok_or("missing baseline declaration")?;
        for key in credentials(&base_root, &commands.runner, baseline)? {
            commands.env.remove(&key);
        }
        let recipe = c
            .full_contexts
            .as_ref()
            .and_then(|full| full.worktree_origin.as_ref())
            .and_then(|origin| origin.baseline_tool_recipe.as_deref());
        let downloads = scratch.join("tool-inputs");
        fs::create_dir(&downloads).map_err(|e| e.to_string())?;
        let base_scope = if let Some(unit) = unit {
            Capture::Unit(super::baseline_capture_scope(
                unit,
                baseline["execution_units"]["units"].get(unit).is_some(),
            ))
        } else {
            let scope = Capture::Delta {
                base,
                candidate,
                collection: matches!(producer, Producer::Collection),
            };
            commands.run(
                root,
                &inputs,
                &capture_args(profile, candidate, &candidate_snapshot, scope),
                "capture-candidate-inputs",
            )?;
            scope
        };
        let archived = unit.and_then(|unit| {
            c.baseline_unit_original(unit, Some(base))
                .map(|source| (unit, source))
        });
        if let Some((unit, source)) = archived {
            let current = decode(
                &fs::read(no_symlink_parents(root, &candidate_snapshot)?)
                    .map_err(|e| e.to_string())?,
            )?;
            restore_baseline_unit(
                &base_root, baseline, c, context, unit, source, profile, &current,
            )?;
        } else {
            let release =
                install_baseline_links(&commands, &base_root, baseline, &cfg, recipe, &downloads)?;
            let mut args = capture_args(profile, base, SNAPSHOT, base_scope);
            if let Some(directory) = release.as_ref() {
                if matches!(base_scope, Capture::Unit(_)) {
                    args.extend(["--base", base, "--candidate", candidate]);
                }
                args.extend([
                    "--release-toolchains",
                    directory
                        .to_str()
                        .ok_or("baseline release path is not UTF-8")?,
                ]);
            }
            commands.run(&base_root, &inputs, &args, "capture-base-inputs")?;
        }
        let base_snapshot =
            fs::read(no_symlink_parents(&base_root, SNAPSHOT)?).map_err(|e| e.to_string())?;
        write_file(
            root,
            &format!("{}native-base-inputs.json", commands.evidence),
            &base_snapshot,
        )?;
        commands.run(
            root,
            &inputs,
            &[
                "pair",
                "--host-root",
                ".",
                "--base-root",
                checkout,
                "--base-snapshot",
                SNAPSHOT,
                "--candidate-snapshot",
                &candidate_snapshot,
                "--output",
                output,
            ],
            "pair-native-inputs",
        )?;
        commands.run(
            root,
            &git,
            &["worktree", "remove", "--force", checkout],
            "release-base-checkout",
        )?;
        fs::remove_dir_all(downloads).map_err(|e| e.to_string())?;
        fs::remove_dir(scratch).map_err(|e| e.to_string())?;
        file_identity(&no_symlink_parents(root, output)?)?;
        Ok(())
    }

    // verus-boundary 358eb838ef09a567489cd239a4e0b221bfdc35eed53d2da0806cda10f25d1c2f Calls the native composer with registered sources, checking native_collection_has_sources and composition_receipt before returning the retained original.
    pub fn compose_collection(
        root: &Path,
        c: &Config,
        context: &Value,
        sources: Vec<Value>,
    ) -> Result<Original, String> {
        let output = registered_output(c).ok_or("native inputs not registered")?;
        if !super::native_collection_has_sources(sources.len()) {
            return Err("E_NATIVE_INPUTS: no original sources for collection".into());
        }
        let (base, candidate) = endpoints(context)?;
        let profile = &c.collection.check_config;
        let cfg = Session::selected_config(root, &c.collection.runner, profile)?;
        let commands = Commands::new(
            root,
            c,
            &cfg,
            c.collection.timeout_minutes,
            format!("{}preparation/", c.collection.artifact_directory),
        )?;
        let inputs = commands.program("chrono-inputs")?;
        let manifest = format!("{}native-input-sources.json", commands.evidence);
        let receipt = format!("{}native-input-composition.json", commands.evidence);
        let mut document = json!({"schema":"chrono-input-composition/v1","sources":sources});
        if sources.len() > 1 {
            let job = context["native_run"]["job"]
                .as_str()
                .filter(|job| !job.is_empty())
                .ok_or("E_NATIVE_INPUTS: collection job identity missing")?;
            if sources
                .iter()
                .any(|source| source.get("unit_job").is_none())
            {
                return Err(
                    "E_NATIVE_INPUTS: multi-unit composition requires all source jobs".into(),
                );
            }
            document["collection_job"] = json!(job);
        } else if let Some(source) = document["sources"][0].as_object_mut() {
            // A sole unit or detector already supplies an unambiguous endpoint environment.
            source.remove("unit_job");
        }
        write_file(
            root,
            &manifest,
            &serde_json::to_vec(&document).map_err(|e| e.to_string())?,
        )?;
        output_parent(root, output)?;
        commands.run(
            root,
            &inputs,
            &[
                "compose",
                "--host-root",
                ".",
                "--config",
                profile,
                "--base",
                base,
                "--candidate",
                candidate,
                "--manifest",
                &manifest,
                "--output",
                output,
                "--receipt",
                &receipt,
            ],
            "compose-native-inputs",
        )?;
        let raw = fs::read(no_symlink_parents(root, &receipt)?).map_err(|e| e.to_string())?;
        let proof: Value = decode(&raw)?;
        let actual = file_identity(&no_symlink_parents(root, output)?)?.0;
        if !super::composition_receipt(
            proof["schema"] == "chrono-input-composition-result/v1",
            proof["base"] == base,
            proof["candidate"] == candidate,
            proof["output"]["path"] == output,
            proof["output"]["sha256"] == actual,
        ) {
            return Err(
                "E_NATIVE_INPUTS: composition receipt does not identify the fixed output".into(),
            );
        }
        Ok(Original {
            path: receipt,
            sha256: crate::files::sha256(&raw),
        })
    }

    // verus-boundary 1feb078ff2d7c3dab0e879258c110e1f6f336e3ebfe14adf175b4d4af058b30d Serializes the unit producer and original input paths into a composition source.
    pub fn composition_source(
        path: &str,
        report: &Value,
        transport: &Value,
    ) -> Result<Value, String> {
        let artifacts = &report["artifacts"];
        let digest = artifacts[path]["sha256"]
            .as_str()
            .filter(|value| crate::codec::is_digest(value))
            .ok_or_else(|| format!("E_NATIVE_INPUTS: missing or invalid unit original {path}"))?;
        Ok(
            json!({"pair":{"path": path, "sha256": digest}, "transport": transport, "artifacts": artifacts}),
        )
    }

    // verus-boundary 7b8c226349c0b6860e515033a0fd2d5e719d3a2f46e1d6ef3f41df418196681c Compares manifest bytes with the detector original before serializing the composition source.
    pub fn detector_composition_source(
        original: &Original,
        manifest: &str,
        transport: &Value,
    ) -> Result<Value, String> {
        if crate::files::sha256(manifest.as_bytes()) != original.sha256 {
            return Err("E_NATIVE_INPUTS: detector manifest differs from original output".into());
        }
        let report: Value = decode(manifest.as_bytes())?;
        let path = report["pair"]
            .as_str()
            .ok_or("E_NATIVE_INPUTS: detector pair reference missing")?;
        composition_source(path, &report, transport)
    }
}
