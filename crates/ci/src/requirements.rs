//! Obtain DELTA and retained-original decisions from the installed adjudicator.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum Source { Explicit, Scoped, Default }

pub fn adjudicator(explicit:bool, scoped:bool) -> (source:Source)
    ensures source == if explicit { Source::Explicit } else if scoped { Source::Scoped } else { Source::Default },
{
    if explicit { Source::Explicit } else if scoped { Source::Scoped } else { Source::Default }
}


pub enum Reply<'a> {
    Failed(&'a str),
    Exited(i32, &'a [u8]),
    Output(&'a [u8]),
}

pub fn query_reply<'a>(error: Option<&'a str>, exit: i32, stdout: &'a [u8], stderr: &'a [u8])
    -> (reply: Reply<'a>)
    ensures reply == match error {
        Some(original) => Reply::Failed(original),
        None => if exit == 0 { Reply::Output(stdout) } else { Reply::Exited(exit, stderr) },
    },
{
    match error {
        Some(original) => Reply::Failed(original),
        None if exit == 0 => Reply::Output(stdout),
        None => Reply::Exited(exit, stderr),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    files::{file_identity, resolve_program},
    observed::CommandSpec,
};
#[cfg(not(verus_keep_ghost))]
use std::time::Duration;

#[cfg(not(verus_keep_ghost))]
// verus-boundary a776f436b179d8bf30d388b8bdf16998f1366c382e49868152ec46feb00a59f3 Bind the exact serialized offer to the observed child environment and decode only verified query_reply output.
pub(crate) fn request(
    root: &Path,
    config: &units::Config,
    mut query: Value,
    remaining: Option<Duration>,
) -> Result<Value, String> {
    let installed;
    let (program, path) = match adjudicator(
        config.requirements_program.is_some(),
        config.schema == units::SCHEMA,
    ) {
        Source::Explicit => (
            config
                .requirements_program
                .as_deref()
                .ok_or("missing requirements program")?,
            None,
        ),
        Source::Scoped => {
            installed = units::scoped_profile(root, config)?.judge;
            (
                installed.program.as_str(),
                installed.env.get("PATH").map(String::as_str),
            )
        }
        Source::Default => ("chrono-judge-ci", None),
    };
    let executable = resolve_program(root, program, path)?;
    let timeout = Duration::from_secs(u64::from(config.collection.timeout_minutes) * 60);
    let command = CommandSpec {
        program: executable
            .to_str()
            .ok_or("requirements executable path is not UTF-8")?
            .into(),
        args: vec!["requirements-v1".into()],
        // Git and full profiles observe the caller's environment. Transport
        // credentials belong to the download command alone.
        env: std::env::vars()
            .filter(|(key, _)| !config.gather.credential_environment.contains(key))
            .collect(),
        timeout_seconds: timeout.as_secs(),
        output_limit_bytes: config.gather.output_limit_bytes,
    };
    query["profile"] = json!(config.collection.check_config);
    run_query(root, &config.collection.runner, command, query, remaining)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3cf453ca3e6f4c39efb59f3247019f32c70d204b193936e64df8cc5eda872f50 Prepare the existing bulk envelope, invoke the observed process and decode its checked response.
pub(crate) fn run_query(
    root: &Path,
    runner: &str,
    mut command: CommandSpec,
    query: Value,
    remaining: Option<Duration>,
) -> Result<Value, String> {
    let timeout = Duration::from_secs(command.timeout_seconds);
    let executable = Path::new(&command.program);
    let digest = file_identity(executable)?.0;
    let input = serde_json::to_vec(&query).map_err(|e| e.to_string())?;
    let exchange = chrono_bulk::Exchange::new(
        "requirements-v1",
        &input,
        1_048_576,
        command.output_limit_bytes as u64,
        1_048_576,
        chrono_bulk::MAX_BYTES,
    )?;
    exchange.configure(&mut command.env);
    // A nested Runner service must recognize this offer as the judge's.
    command.env.insert(
        "CHRONO_BULK_DATA_SHA256".into(),
        crate::files::sha256(command.env[chrono_bulk::ENV].as_bytes()),
    );
    let result = crate::observed::run(
        root,
        &root.join(runner),
        &command,
        exchange.input(&input),
        &digest,
        remaining.unwrap_or(timeout).min(timeout),
    )?;
    match query_reply(
        result.capture_error(),
        result.exit_code,
        &result.stdout_bytes,
        &result.stderr_bytes,
    ) {
        Reply::Failed(error) => Err(error.into()),
        Reply::Exited(code, diagnostic) => Err(format!(
            "requirements-v1 exited {code}: {}",
            String::from_utf8_lossy(diagnostic).trim_end()
        )),
        Reply::Output(_) => decode(&exchange.finish(result.stdout_bytes)?),
    }
}
