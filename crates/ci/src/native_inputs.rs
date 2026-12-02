//! Produce native inputs in a unit and compose the original unit inputs in collection.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn native_collection_has_sources(selected: usize) -> (available: bool)
    ensures available == (selected > 0),
{
    selected > 0
}

pub fn baseline_capture_scope(unit: &str, registered: bool) -> (scope: Option<&str>)
    ensures scope == if registered { Some(unit) } else { None },
{
    if registered { Some(unit) } else { None }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::registered_output;
#[cfg(not(verus_keep_ghost))]
pub use native::{capture_unit, compose_collection, composition_source};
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
        fn new(
            root: &'a Path,
            c: &Config,
            unit: Option<&str>,
            cfg: &Value,
        ) -> Result<Self, String> {
            let workflow = c.workflow(unit)?;
            let runner = units::installed_runner_path(root, &workflow.runner)?;
            let credentials = credentials(root, &runner, cfg)?;
            let env = std::env::vars()
                .filter(|(name, _)| {
                    !credentials.contains(name)
                        && !c.gather.credential_environment.contains(name)
                        && !matches!(name.as_str(), "GH_TOKEN" | "GITHUB_TOKEN")
                })
                .collect();
            let timeout = Duration::from_secs(u64::from(workflow.timeout_minutes) * 60);
            let evidence = format!("{}preparation/", workflow.artifact_directory);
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

        fn program(&self, name: &str) -> Result<PathBuf, String> {
            resolve_program(
                self.root,
                name,
                Some(self.env.get("PATH").ok_or("native input PATH missing")?),
            )
        }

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
            match (result, retain()) {
                (Ok(()), retained) => retained,
                (Err(error), Ok(())) => Err(format!(
                    "E_NATIVE_INPUTS: {label}: {error}; receipt {report}"
                )),
                (Err(error), Err(retention)) => Err(format!(
                    "E_NATIVE_INPUTS: {label}: {error}; receipt: {retention}"
                )),
            }
        }
    }

    fn credentials(root: &Path, runner: &Path, cfg: &Value) -> Result<BTreeSet<String>, String> {
        if cfg["schema_version"] == 4 {
            let mut session = Session::open(root, runner, "judge-evidence-v1")?;
            let keys = session.call(json!({"operation":"credential-environment","config":cfg}))?;
            session.close()?;
            Ok(keys)
        } else {
            Ok(BTreeSet::new())
        }
    }

    fn endpoints(context: &Value) -> Result<(&str, &str), String> {
        let endpoint = |key: &str| {
            context[key]
                .as_str()
                .filter(|oid| crate::full_oid(oid))
                .ok_or_else(|| format!("E_NATIVE_INPUTS: fixed {key} missing"))
        };
        Ok((endpoint("base")?, endpoint("candidate")?))
    }

    fn output_parent(root: &Path, path: &str) -> Result<(), String> {
        let path = no_symlink_parents(root, path)?;
        fs::create_dir_all(path.parent().ok_or("native input output parent missing")?)
            .map_err(|e| e.to_string())
    }

    fn capture_args<'a>(
        config: &'a str,
        endpoint: &'a str,
        output: &'a str,
        unit: Option<&'a str>,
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
        if let Some(unit) = unit {
            args.extend(["--unit", unit]);
        }
        args
    }

    // In the writable baseline checkout reuse the current bootstrap's explicit
    // installed entry points. The capture owner checks if these bytes satisfy the
    // fixed historical declarations and rejects missing or changed inputs.
    fn install_current_links(root: &Path, base: &Path, cfg: &Value) -> Result<(), String> {
        for tool in cfg["tools"]
            .as_array()
            .ok_or("native input tools missing")?
        {
            let program = tool["program"]
                .as_str()
                .ok_or("native input tool program missing")?;
            if program.starts_with(".chrono-harness/bin/") {
                let installed = units::installed_runner_path(root, program)?;
                if installed.is_file() {
                    output_parent(base, program)?;
                    std::os::unix::fs::symlink(installed, base.join(program))
                        .map_err(|e| format!("bind current installation {program}: {e}"))?;
                }
            }
        }
        Ok(())
    }

    pub fn capture_unit(
        root: &Path,
        c: &Config,
        unit: &str,
        context: &Value,
    ) -> Result<(), String> {
        let Some(output) = registered_output(c) else {
            return Ok(());
        };
        let (base, candidate) = endpoints(context)?;
        let profile = &c.collection.check_config;
        let runner = &c.collection.runner;
        let cfg = Session::selected_config(root, runner, profile)?;
        let mut commands = Commands::new(root, c, Some(unit), &cfg)?;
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
        commands.run(
            root,
            &inputs,
            &capture_args(profile, candidate, &candidate_snapshot, Some(unit)),
            "capture-candidate-inputs",
        )?;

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
        install_current_links(root, &base_root, &cfg)?;
        let baseline = Session::selected_config_at(&base_root, &commands.runner, profile)?;
        for key in credentials(&base_root, &commands.runner, &baseline)? {
            commands.env.remove(&key);
        }
        let base_unit = super::baseline_capture_scope(
            unit,
            baseline["execution_units"]["units"].get(unit).is_some(),
        );
        commands.run(
            &base_root,
            &inputs,
            &capture_args(profile, base, SNAPSHOT, base_unit),
            "capture-base-inputs",
        )?;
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
        fs::remove_dir(scratch).map_err(|e| e.to_string())?;
        file_identity(&no_symlink_parents(root, output)?)?;
        Ok(())
    }

    pub fn compose_collection(
        root: &Path,
        c: &Config,
        context: &Value,
        sources: Vec<Value>,
    ) -> Result<Original, String> {
        let output = registered_output(c).ok_or("native inputs not registered")?;
        if !super::native_collection_has_sources(sources.len()) {
            return Err(
                "E_NATIVE_INPUTS: no selected unit produced originals for collection".into(),
            );
        }
        let (base, candidate) = endpoints(context)?;
        let profile = &c.collection.check_config;
        let cfg = Session::selected_config(root, &c.collection.runner, profile)?;
        let commands = Commands::new(root, c, None, &cfg)?;
        let inputs = commands.program("chrono-inputs")?;
        let manifest = format!("{}native-input-sources.json", commands.evidence);
        let receipt = format!("{}native-input-composition.json", commands.evidence);
        write_file(
            root,
            &manifest,
            &serde_json::to_vec(&json!({"schema":"chrono-input-composition/v1","sources":sources}))
                .map_err(|e| e.to_string())?,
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
        if proof["schema"] != "chrono-input-composition-result/v1"
            || proof["base"] != base
            || proof["candidate"] != candidate
            || proof["output"]["path"] != output
            || proof["output"]["sha256"] != actual
        {
            return Err(
                "E_NATIVE_INPUTS: composition receipt does not identify the fixed output".into(),
            );
        }
        Ok(Original {
            path: receipt,
            sha256: crate::files::sha256(&raw),
        })
    }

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
}
