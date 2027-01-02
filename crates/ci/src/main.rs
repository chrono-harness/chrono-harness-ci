#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsString,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e7feebaa8dc573a9963ef9ae1ba116e8887f2593ea1931886e03b24a7499946 Supplies the OS argument count, flag and locale to help_language and selects the embedded text.
pub fn help(args: &[std::ffi::OsString]) -> Option<&'static str> {
    let flag = args.first().and_then(|arg| arg.to_str()) == Some("--help");
    let locale = args.get(1).and_then(|arg| arg.to_str());
    match help_language(args.len(), flag, locale)? {
        HelpLanguage::English => Some(include_str!("help.txt")),
        HelpLanguage::Chinese => Some(include_str!("help.zh-CN.txt")),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 92ebfa85032f701d01cbf0087be0b90bf62e709487fc3f26a8dcead8e6628580 Adapts OS arguments, stdout and diagnostic events to registered commands and failure_code.
fn work(
    arguments: &[OsString],
    mut event: impl FnMut(Value) -> Result<(), String>,
) -> Result<u8, String> {
    if let Some(text) = help(arguments.get(1..).unwrap_or_default()) {
        let mut stdout = io::stdout().lock();
        stdout
            .write_all(text.as_bytes())
            .and_then(|()| stdout.flush())
            .map_err(|error| format!("write stdout: {error}"))?;
        return Ok(0);
    }
    if arguments.get(1).is_some_and(|arg| arg == "run-budget") {
        return match chrono_ci::run_budget(&arguments[2..]) {
            Ok(code) => Ok(code),
            Err(error) => {
                let message = format!("CI_COMPUTE_ERROR {error}");
                eprintln!("{message}");
                event(json!({"diagnostic":message}))?;
                Ok(2)
            }
        };
    }
    let mut decoded = Vec::new();
    for (index, raw) in arguments.iter().enumerate() {
        let Some(value) = raw.to_str() else {
            event(json!({"invalid_argument":{"argv_index":index,"bytes":raw.as_encoded_bytes()}}))?;
            return Ok(2);
        };
        decoded.push(value.to_string());
    }
    if decoded.get(1).is_some_and(|op| op == "check-selected-jobs") {
        return match chrono_ci::selected_jobs::check(&decoded[2..]) {
            Ok((code, output)) => {
                let mut stdout = io::stdout().lock();
                stdout
                    .write_all(output.as_bytes())
                    .and_then(|()| stdout.flush())
                    .map_err(|e| e.to_string())?;
                Ok(code)
            }
            Err(error) => {
                let message = format!("CI_REQUIRED_ERROR {error}");
                eprintln!("{message}");
                event(json!({"diagnostic":message}))?;
                Ok(2)
            }
        };
    }
    if decoded.get(1).is_some_and(|op| {
        matches!(
            op.as_str(),
            "landed-report-python" | "landed-report-python-trace"
        )
    }) {
        let command = if decoded[1] == "landed-report-python-trace" {
            chrono_ci::landed_report::traced_python_command
        } else {
            chrono_ci::landed_report::python_command
        };
        return match command(
            &std::env::current_dir().map_err(|e| e.to_string())?,
            &decoded[2..],
        ) {
            Ok(()) => Ok(0),
            Err(exception) => {
                eprintln!("{exception}");
                event(json!({"diagnostic":exception}))?;
                Ok(1)
            }
        };
    }
    let result = chrono_ci::dispatch(decoded.get(1..).unwrap_or_default()).and_then(|output| {
        let mut stdout = io::stdout().lock();
        stdout
            .write_all(output.as_bytes())
            .and_then(|()| stdout.flush())
            .map_err(|error| format!("write stdout: {error}"))
    });
    match result {
        Ok(()) => Ok(0),
        Err(error) => {
            let message = format!("E_CI: {error}");
            eprintln!("{message}");
            event(json!({"diagnostic":message}))?;
            let scope_error = arguments.get(1).is_some_and(|arg| {
                matches!(
                    arg.to_str(),
                    Some(
                        "sibling-files"
                            | "source-tool-route"
                            | "worktree-paths"
                            | "worktree-tree"
                            | "worktree-inventory"
                            | "isolate-required-job"
                            | "isolate-detected-job"
                            | "isolate-selected-job"
                            | "isolate-optional-job"
                            | "verify-active-publisher"
                    )
                )
            });
            Ok(failure_code(scope_error))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b503b581e34ce686d499c2ee54e84ef595e7e784760fea33edf93d92f563ae8c Opens the optional diagnostics subprocess through needs_log and checks its handshake and exit via complete_line and diagnostic_exit.
fn logged(root: &Path, arguments: &[OsString]) -> Result<u8, String> {
    let operation = arguments.get(1).and_then(|a| a.to_str()).unwrap_or("");
    let invalid = arguments.iter().any(|a| a.to_str().is_none());
    match root.join(".chrono-harness/logging.json").symlink_metadata() {
        Err(error)
            if error.kind() == io::ErrorKind::NotFound
                && !needs_log(operation == "run-budget", invalid, false) =>
        {
            return work(arguments, |_| Ok(()));
        }
        Err(error) if error.kind() != io::ErrorKind::NotFound => return Err(error.to_string()),
        _ => {}
    }
    let local = root.join(".chrono-harness/bin/chrono-diagnostics");
    let diagnostics = if local.is_file() {
        local.as_path()
    } else {
        Path::new("chrono-diagnostics")
    };
    let mut child = Command::new(diagnostics)
        .env_remove(chrono_bulk::ENV)
        .arg("cli-events-v1")
        .arg(root)
        .args(["chrono-ci", operation])
        .arg(std::process::id().to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("chrono-diagnostics cli-events-v1: {e}"))?;
    let mut writer = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());
    let result: Result<u8, String> = (|| {
        let mut reply = String::new();
        reader.read_line(&mut reply).map_err(|e| e.to_string())?;
        if !chrono_ci::verified_literals::complete_line(reply.as_bytes())
            || serde_json::from_str::<Value>(&reply).ok() != Some(json!({"ready":true}))
        {
            return Err("chrono-diagnostics did not open the CLI log".into());
        }
        let mut send = |value: Value| -> Result<(), String> {
            serde_json::to_writer(&mut writer, &value).map_err(|e| e.to_string())?;
            writer
                .write_all(b"\n")
                .and_then(|()| writer.flush())
                .map_err(|e| e.to_string())
        };
        let status = work(arguments, &mut send)?;
        send(json!({"exit_code":status}))?;
        Ok(status)
    })();
    drop(writer);
    let status = child.wait().map_err(|e| e.to_string())?;
    let result = result?;
    if !diagnostic_exit(result, status.code()) {
        return Err(format!(
            "chrono-diagnostics cli-events-v1 exited {status} after {result}"
        ));
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e910df52d6f6146ade610d5dae8e0b49b147cfa9afae7c8d9c26593545b767e Resolves the requested host root and converts logged command results or runtime errors to OS exit codes.
fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().collect();
    let options = if arguments.get(1).is_some_and(|arg| arg == "run-budget") {
        &[][..]
    } else {
        arguments.get(1..).unwrap_or_default()
    };
    let root = options
        .windows(2)
        .find(|p| p[0] == "--host-root")
        .map(|pair| Ok(PathBuf::from(&pair[1])))
        .unwrap_or_else(std::env::current_dir);
    match root
        .map_err(|e| e.to_string())
        .and_then(|root| logged(&root, &arguments))
    {
        Ok(status) => ExitCode::from(status),
        Err(error) => {
            eprintln!("E_RUNTIME_LOG: {error}");
            ExitCode::from(2)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub(crate) enum HelpLanguage { English, Chinese }

pub(crate) fn help_language(count: usize, flag: bool, locale: Option<&str>)
    -> (out: Option<HelpLanguage>)
    ensures out == if !flag { None } else if count == 1 {
        Some(HelpLanguage::English)
    } else if count == 2 {
        match locale {
            Some(name) if name@ == "en"@ => Some(HelpLanguage::English),
            Some(name) if name@ == "zh-CN"@ => Some(HelpLanguage::Chinese),
            _ => None,
        }
    } else { None },
{
    if !flag { return None; }
    if count == 1 { return Some(HelpLanguage::English); }
    if count != 2 { return None; }
    match locale {
        Some(name) if name == "en" => Some(HelpLanguage::English),
        Some(name) if name == "zh-CN" => Some(HelpLanguage::Chinese),
        _ => None,
    }
}

pub fn failure_code(scope:bool) -> (code:u8)
    ensures code == if scope { 2u8 } else { 1u8 },
{ if scope { 2 } else { 1 } }

pub fn needs_log(budget:bool, invalid_utf8:bool, registered:bool) -> (log:bool)
    ensures log == (registered || (!budget && invalid_utf8)),
{ registered || (!budget && invalid_utf8) }

pub fn diagnostic_exit(work: u8, observed: Option<i32>) -> (agrees: bool)
    ensures agrees == (observed == Some(work as i32)),
{
    observed == Some(work as i32)
}
}
