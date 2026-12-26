//! The provider retains bounded bytes and its own business receipt from the installed process owner.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn valid_command(program: &str, args: bool, env: bool, seconds: u64, limit: usize)
    -> (result: Result<(), String>)
    ensures
        (result is Ok) == (program.spec_bytes().len() > 0
            && (forall|i:int| 0 <= i < program.spec_bytes().len() ==> #[trigger] program.spec_bytes()[i] != 0)
            && args && env && seconds > 0 && 0 < limit <= 67108864),
        result is Err ==> result->Err_0@ == "invalid command/bounds"@,
{
    let bytes = program.as_bytes();
    let error = "invalid command/bounds";
    if bytes.is_empty() || !args || !env || seconds == 0 || limit == 0 || limit > 67108864 {
        return Err(error.to_string());
    }
    let mut i = 0;
    while i < bytes.len()
        invariant
            bytes@ == program.spec_bytes(),
            error@ == "invalid command/bounds"@,
            i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] bytes@[j] != 0,
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 { return Err(error.to_string()); }
        i += 1;
    }
    Ok(())
}

pub enum Frame { Stdout(usize), Stderr(usize), Terminal }

pub fn frame(tag:u8, size:usize, out:usize, err:usize, limit:usize)
    -> (plan:Result<Frame,&'static str>)
    ensures
        (plan is Ok) == ((tag == 79 && out + size <= limit)
            || (tag == 69 && err + size <= limit) || (tag == 84 && size <= 2097152)),
        plan is Ok ==> match plan.unwrap() {
            Frame::Stdout(n) => tag == 79 && n == out + size,
            Frame::Stderr(n) => tag == 69 && n == err + size,
            Frame::Terminal => tag == 84,
        },
        plan is Err ==> (plan->Err_0)@ == (if tag == 84 { "oversize observed terminal record"@ }
            else if tag == 79 || tag == 69 { "observed output exceeds command bound"@ }
            else { "unknown observed command frame"@ }),
{
    if tag == 84 {
        if size > 2097152 { return Err("oversize observed terminal record"); }
        return Ok(Frame::Terminal);
    }
    let used = if tag == 79 { out } else if tag == 69 { err } else {
        return Err("unknown observed command frame");
    };
    if used > limit || size > limit - used { return Err("observed output exceeds command bound"); }
    if tag == 79 { Ok(Frame::Stdout(used + size)) } else { Ok(Frame::Stderr(used + size)) }
}

pub fn streams_match(extra:usize, lengths:(usize,usize), actual:(usize,usize),
    stdout:bool,stderr:bool) -> (ok:bool)
    ensures ok == (extra == 0 && lengths == actual && stdout && stderr),
{
    extra == 0 && lengths.0 == actual.0 && lengths.1 == actual.1 && stdout && stderr
}

pub fn process_matches(expected:u32,launcher:Option<u32>,child:Option<u32>,digest:&str,actual:&str)
    -> (ok:bool)
    ensures ok == (launcher == Some(expected) && child is Some && child.unwrap() > 0 && digest@ == actual@),
{
    match (launcher,child) {
        (Some(owner),Some(pid)) => owner == expected && pid != 0 && digest == actual,
        _ => false,
    }
}

pub fn completed<T,E,F:FnOnce()->E>(success:bool, diagnostic:F, sent:Result<(),E>, reply:Result<T,E>)
    -> (out:Result<T,E>)
    requires !success ==> diagnostic.requires(()),
    ensures !success ==> out is Err && diagnostic.ensures((),out->Err_0),
        success ==> out == match sent { Ok(()) => reply, Err(e) => Err(e) },
{
    if !success { return Err(diagnostic()); }
    match sent { Ok(()) => reply, Err(e) => Err(e) }
}


/// A capture error from the owner takes precedence over incomplete streams.
pub fn capture_error<'a>(failure: Option<&'a str>, stdout_complete: bool, stderr_complete: bool)
    -> (error: Option<&'a str>)
    ensures match failure {
        Some(original) => error == Some(original),
        None => if stdout_complete && stderr_complete { error is None } else {
            error is Some && error.unwrap()@ == "incomplete observed command streams"@
        },
    },
{
    match failure {
        Some(error) => Some(error),
        None if stdout_complete && stderr_complete => None,
        None => Some("incomplete observed command streams"),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::sha256;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};

#[cfg(not(verus_keep_ghost))]
use std::{
    io::{Read, Write},
    path::{Path, PathBuf},
    process::Stdio,
    time::Duration,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CommandSpec {
    pub program: String,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: std::collections::BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
impl CommandSpec {
    // verus-boundary be8a94b15f5daab5983324b33b3283f1b986785ca86d7857586a265309ef9430 Projects native argv and environment iterators, passing the program and bounds directly to valid_command.
    pub fn validate(&self) -> Result<(), String> {
        valid_command(
            &self.program,
            self.args.iter().all(|a| !a.contains('\0')),
            self.env
                .iter()
                .all(|(k, v)| !k.is_empty() && !k.contains(['=', '\0']) && !v.contains('\0')),
            self.timeout_seconds,
            self.output_limit_bytes,
        )
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub(crate) struct Observation {
    pub argv: Vec<String>,
    pub cwd: PathBuf,
    pub executable: PathBuf,
    pub sha256: String,
    pub environment_digest: String,
    pub exit_code: i32,
    pub exit_signal: Option<i32>,
    pub failure: Option<String>,
    pub stdout_complete: bool,
    pub stderr_complete: bool,
    launcher_pid: Option<u32>,
    child_pid: Option<u32>,
    stdout_size: usize,
    stderr_size: usize,
    pub stdout_sha256: String,
    pub stderr_sha256: String,
    #[serde(skip)]
    pub stdout_bytes: Vec<u8>,
    #[serde(skip)]
    pub stderr_bytes: Vec<u8>,
}

#[cfg(not(verus_keep_ghost))]
impl Observation {
    // verus-boundary 09fa73edda7009a8f99a7df1a62f3efe661d7d3242c5c6df88d12b5a434dfe14 Borrows the serde receipt fields for the verified capture_error priority.
    pub fn capture_error(&self) -> Option<&str> {
        capture_error(
            self.failure.as_deref(),
            self.stdout_complete,
            self.stderr_complete,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 892f9576e59ba20ae5f71a359f65cb54c3b7a0619252137d6c418904010fba93 Reads finite frames from an OS stream using frame for allocation bounds and streams_match for terminal admission.
fn receive(mut input: impl Read, limit: usize) -> Result<Observation, String> {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    loop {
        let mut header = [0u8; 9];
        input
            .read_exact(&mut header)
            .map_err(|e| format!("incomplete observed command: {e}"))?;
        let size = usize::try_from(u64::from_be_bytes(header[1..].try_into().unwrap()))
            .map_err(|_| "observed length overflow")?;
        let (stream, end) = match frame(header[0], size, stdout.len(), stderr.len(), limit)? {
            Frame::Stdout(end) => (&mut stdout, end),
            Frame::Stderr(end) => (&mut stderr, end),
            Frame::Terminal => {
                let mut bytes = vec![0u8; size];
                input.read_exact(&mut bytes).map_err(|e| e.to_string())?;
                let mut p: Observation = crate::decode(&bytes)?;
                if !streams_match(
                    input.read(&mut [0]).map_err(|e| e.to_string())?,
                    (p.stdout_size, p.stderr_size),
                    (stdout.len(), stderr.len()),
                    p.stdout_sha256 == sha256(&stdout),
                    p.stderr_sha256 == sha256(&stderr),
                ) {
                    return Err("observed command stream identity differs".into());
                }
                p.stdout_bytes = stdout;
                p.stderr_bytes = stderr;
                return Ok(p);
            }
        };
        let offset = stream.len();
        stream.resize(end, 0);
        input
            .read_exact(&mut stream[offset..])
            .map_err(|e| e.to_string())?;
    }
}

/// Use the registered program with the source process's input, deadline and ownership descriptors.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3178f75d15203e62a287800e04033f61b89a0404bd6830c35b09141a30b8aa08 Spawns and joins native IO workers and binds their results to completed and process_matches.
pub(crate) fn run(
    root: &Path,
    runner: &Path,
    spec: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
) -> Result<Observation, String> {
    let mut child = crate::storage::command(runner)?
        .arg("observed-command-v1")
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let launcher = child.id();
    let mut dest = child.stdin.take().unwrap();
    let output = child.stdout.take().unwrap();
    let mut errors = child.stderr.take().unwrap();
    let (received, sent, diagnostics) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || -> Result<(), String> {
            serde_json::to_writer(
                &mut dest,
                &serde_json::json!({"command":spec,"expected_sha256":digest,"timeout":timeout}),
            )
            .map_err(|e| e.to_string())?;
            dest.write_all(b"\n")
                .and_then(|_| dest.write_all(input))
                .map_err(|e| e.to_string())
        });
        let diagnostic = scope.spawn(move || -> std::io::Result<Vec<u8>> {
            let mut data = Vec::new();
            errors.read_to_end(&mut data)?;
            Ok(data)
        });
        let received = receive(output, spec.output_limit_bytes);
        (received, writer.join(), diagnostic.join())
    });
    let status = child.wait().map_err(|e| e.to_string())?;
    let diagnostics = diagnostics
        .map_err(|_| "observed diagnostic reader panicked")?
        .map_err(|e| e.to_string())?;
    let p = completed(
        status.success(),
        || String::from_utf8_lossy(&diagnostics).trim_end().into(),
        sent.unwrap_or_else(|_| Err("observed input writer panicked".into())),
        received,
    )?;
    process_matches(launcher, p.launcher_pid, p.child_pid, digest, &p.sha256)
        .then_some(p)
        .ok_or_else(|| "observed process identity differs".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 53f40c8b2cfd010014d93c73658fd221503ceba1ab57cab45b8777de8acf3945 Resolves the installed binary from regular files in the host and process PATH.
pub(crate) fn installed(root: &Path) -> Result<PathBuf, String> {
    let local = root.join(".chrono-harness/bin/chrono-harness");
    if local.is_file() {
        return Ok(local);
    }
    crate::files::resolve_program(root, "chrono-harness", None)
}
