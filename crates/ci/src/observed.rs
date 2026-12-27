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


/// Probe the host path once. Preserve the first PATH result, including its error, only on a miss.
pub(crate) fn installed_runner<P,L:FnOnce(&str)->P,I:FnOnce(&P)->bool,S:FnOnce(&str)->Result<P,String>>(
    local:L, is_file:I, search:S,
) -> (out:Result<P,String>)
    requires local.requires((".chrono-harness/bin/chrono-harness",)),
        forall|p:P| local.ensures((".chrono-harness/bin/chrono-harness",),p) ==> #[trigger] is_file.requires((&p,)),
        forall|p:P| local.ensures((".chrono-harness/bin/chrono-harness",),p)
            && #[trigger] is_file.ensures((&p,),false) ==> search.requires(("chrono-harness",)),
    ensures exists|p:P, regular:bool|
        #[trigger] local.ensures((".chrono-harness/bin/chrono-harness",),p)
        && #[trigger] is_file.ensures((&p,),regular)
        && (if regular { out == Ok::<P,String>(p) } else { search.ensures(("chrono-harness",),out) }),
{
    let p = local(".chrono-harness/bin/chrono-harness");
    assert(local.ensures((".chrono-harness/bin/chrono-harness",),p));
    let regular = is_file(&p);
    assert(is_file.ensures((&p,),regular));
    if regular { return Ok(p); }
    search("chrono-harness")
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
verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
pub(crate) struct CommandObservation<P> {
    pub argv: Vec<String>,
    pub cwd: P,
    pub executable: P,
    pub sha256: String,
    pub environment_digest: String,
    pub exit_code: i32,
    pub exit_signal: Option<i32>,
    pub failure: Option<String>,
    pub stdout_complete: bool,
    pub stderr_complete: bool,
    pub(crate) launcher_pid: Option<u32>,
    pub(crate) child_pid: Option<u32>,
    pub(crate) stdout_size: usize,
    pub(crate) stderr_size: usize,
    pub stdout_sha256: String,
    pub stderr_sha256: String,
    #[cfg_attr(not(verus_keep_ghost), serde(skip))]
    pub stdout_bytes: Vec<u8>,
    #[cfg_attr(not(verus_keep_ghost), serde(skip))]
    pub stderr_bytes: Vec<u8>,
}

/// Validate an optional export only on complete success. Always return the wire
/// originals for retention, including on capture, exit or exchange failure.
pub(crate) fn command_streams<'a,P,X,D,F>(
    p:&'a CommandObservation<P>, transfer:Option<X>, diagnostic:D, finish:F,
) -> (r:(Result<(),String>, &'a [u8], &'a [u8]))
    where D:FnOnce(i32,&'a [u8])->String, F:FnOnce(X,&'a [u8])->Result<(),String>,
    requires
        forall|s:&'a [u8]| p.failure is None && p.stdout_complete && p.stderr_complete
            && p.exit_code != 0 && s@ == p.stderr_bytes@ ==> #[trigger] diagnostic.requires((p.exit_code,s)),
        forall|s:&'a [u8],x:X| p.failure is None && p.stdout_complete && p.stderr_complete
            && p.exit_code == 0 && transfer == Some(x) && s@ == p.stdout_bytes@
            ==> #[trigger] finish.requires((x,s)),
    ensures r.1@ == p.stdout_bytes@, r.2@ == p.stderr_bytes@,
        if p.failure is Some {
            r.0 matches Err(e) && e@ == p.failure.unwrap()@
        } else if !p.stdout_complete || !p.stderr_complete {
            r.0 matches Err(e) && e@ == "incomplete observed command streams"@
        } else if p.exit_code != 0 {
            r.0 matches Err(e) && diagnostic.ensures((p.exit_code,r.2),e)
        } else {
            match transfer { None => r.0 is Ok, Some(x) => finish.ensures((x,r.1),r.0) }
        },
{
    use super::requirements::{Reply,query_reply};
    let stdout = p.stdout_bytes.as_slice();
    let stderr = p.stderr_bytes.as_slice();
    let failure = match &p.failure { Some(e) => Some(e.as_str()), None => None };
    let error = capture_error(failure,p.stdout_complete,p.stderr_complete);
    let result = match query_reply(error,p.exit_code,stdout,stderr) {
        Reply::Failed(e) => Err(e.to_owned()),
        Reply::Exited(code,bytes) => Err(diagnostic(code,bytes)),
        Reply::Output(bytes) => match transfer {
            Some(x) => finish(x,bytes),
            None => Ok(()),
        },
    };
    (result,stdout,stderr)
}

/// Compare the terminal record with both original streams before attaching either.
pub(crate) fn admit_streams<P,H:Fn(&Vec<u8>)->String>(
    p:CommandObservation<P>, stdout:Vec<u8>, stderr:Vec<u8>, tail:Result<usize,String>, hash:H,
) -> (out:Result<CommandObservation<P>,String>)
    requires hash.requires((&stdout,)), hash.requires((&stderr,)),
    ensures match tail {
        Err(error) => out == Err::<CommandObservation<P>,String>(error),
        Ok(n) => exists|a:String,b:String|
            #[trigger] hash.ensures((&stdout,),a) && #[trigger] hash.ensures((&stderr,),b) &&
            (if n == 0 && p.stdout_size == stdout@.len() && p.stderr_size == stderr@.len()
                && p.stdout_sha256@ == a@ && p.stderr_sha256@ == b@ {
                out is Ok && out.unwrap() == (CommandObservation {
                    stdout_bytes:stdout, stderr_bytes:stderr, ..p
                })
            } else {
                out is Err && out->Err_0@ == "observed command stream identity differs"@
            }),
    },
{
    let n = match tail { Err(e) => return Err(e), Ok(count) => count };
    let a = hash(&stdout);
    let b = hash(&stderr);
    assert(hash.ensures((&stdout,),a) && hash.ensures((&stderr,),b));
    if !streams_match(n, (p.stdout_size,p.stderr_size), (stdout.len(),stderr.len()),
        p.stdout_sha256 == a, p.stderr_sha256 == b) {
        return Err("observed command stream identity differs".to_string());
    }
    Ok(CommandObservation { stdout_bytes:stdout, stderr_bytes:stderr, ..p })
}

/// Wait and reader errors take priority. Only the launcher status controls transport success.
pub(crate) fn finish<P,F:FnOnce()->String>(
    launcher:u32, digest:&str, waited:Result<bool,String>, diagnostics:Result<F,String>,
    sent:Result<(),String>, received:Result<CommandObservation<P>,String>,
) -> (out:Result<CommandObservation<P>,String>)
    requires waited == Ok::<bool,String>(false) && diagnostics is Ok ==> diagnostics.unwrap().requires(()),
    ensures match (waited,diagnostics,sent,received) {
        (Err(e),_,_,_) | (_,Err(e),_,_) => out is Err && out->Err_0 == e,
        (Ok(false),Ok(format),_,_) => out is Err && format.ensures((),out->Err_0),
        (_,_,Err(e),_) | (_,_,_,Err(e)) => out is Err && out->Err_0 == e,
        (_,_,_,Ok(p)) => if p.launcher_pid == Some(launcher) && p.child_pid is Some
            && p.child_pid.unwrap() > 0 && p.sha256@ == digest@ {
            out is Ok && out.unwrap() == p
        } else {
            out is Err && out->Err_0@ == "observed process identity differs"@
        },
    },
{
    let success = match waited { Err(e) => return Err(e), Ok(ok) => ok };
    let format = match diagnostics { Err(e) => return Err(e), Ok(f) => f };
    let p = match completed(success,format,sent,received) {
        Err(e) => return Err(e), Ok(p) => p,
    };
    if process_matches(launcher,p.launcher_pid,p.child_pid,digest,&p.sha256) {
        Ok(p)
    } else {
        Err("observed process identity differs".to_string())
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) type Observation = CommandObservation<PathBuf>;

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
// verus-boundary 9cd5ed37675dab1ad0fb3c9baa8bf427c4f51973d360a86e12e0b1ac7612d0a9 Reads bounded frames into the selected buffers, decodes the terminal and passes both streams, tail read and SHA-256 to admit_streams.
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
                let p: Observation = crate::decode(&bytes)?;
                let tail = input.read(&mut [0]).map_err(|e| e.to_string());
                return admit_streams(p, stdout, stderr, tail, |bytes| sha256(bytes));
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
// verus-boundary d4caa17ebd1746f158341cc937ec4976c82010126124f4656c43409283bb4707 Spawns and joins native IO workers, passing wait, diagnostics, writer and receipt results with the real launcher ID and expected digest to finish.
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
    let waited = child.wait().map(|s| s.success()).map_err(|e| e.to_string());
    let diagnostics = diagnostics
        .map_err(|_| "observed diagnostic reader panicked".to_string())
        .and_then(|read| read.map_err(|e| e.to_string()))
        .map(|data| move || String::from_utf8_lossy(&data).trim_end().into());
    finish(
        launcher,
        digest,
        waited,
        diagnostics,
        sent.unwrap_or_else(|_| Err("observed input writer panicked".into())),
        received,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3d7752bceffa4ecbd9caf3c8319a4af96b0f9e5e19f44a8800657d130afc3d68 Supplies the host path join, filesystem observation and process PATH resolver to installed_runner.
pub(crate) fn installed(root: &Path) -> Result<PathBuf, String> {
    installed_runner(
        |name| root.join(name),
        |path| path.is_file(),
        |name| crate::files::resolve_program(root, name, None),
    )
}
