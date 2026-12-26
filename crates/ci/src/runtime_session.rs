//! Blocking JSON lines connection to a single native runner capability.
#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{BufRead, BufReader, Write},
    os::{fd::OwnedFd, unix::net::UnixStream},
    path::Path,
    process::{Child, ChildStdout, Stdio},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Session {
    child: Child,
    pub(crate) socket: Option<UnixStream>,
    output: BufReader<ChildStdout>,
    name: &'static str,
}
#[cfg(not(verus_keep_ghost))]
impl Session {
    // verus-boundary f1434f67ce6e4ed526169522a40e2b2bdfc067378ccaf7c7b7cd1677a1745252 Unix socket pair, process spawn and pipe ownership use native descriptors.
    pub fn open(root: &Path, program: &Path, name: &'static str) -> Result<Self, String> {
        let (socket, input) = UnixStream::pair().map_err(|e| e.to_string())?;
        let mut command = crate::storage::command(program)?;
        command
            .arg(name)
            .current_dir(root)
            .stdin(Stdio::from(OwnedFd::from(input)))
            .stdout(Stdio::piped());
        let mut child = command
            .spawn()
            .map_err(|e| format!("{} {name}: {e}", program.display()))?;
        let output = BufReader::new(child.stdout.take().expect("piped stdout"));
        Ok(Self {
            child,
            socket: Some(socket),
            output,
            name,
        })
    }
    // verus-boundary ee70c223873e47b18f37c934418c266db6462365ccfd382a6878a86b73051174 Supplies the resolved executable and native session operations to query_once.
    pub(crate) fn query<T: DeserializeOwned>(
        root: &Path,
        runner: &str,
        capability: &'static str,
        input: Value,
    ) -> Result<T, String> {
        let runner = crate::units::installed_runner_path(root, runner)?;
        query_once(
            Self::open(root, &runner, capability),
            input,
            |mut session, request| {
                let result = session.call(request);
                (session, result)
            },
            Self::close,
        )
    }

    // verus-boundary 4852af2fd8430903c4da3e08556db289645ebbbe6947b54c952122d7b4b886ef Delegates installed path lookup and wire exchange on the requested host.
    pub(crate) fn selected_config(root: &Path, runner: &str, path: &str) -> Result<Value, String> {
        let program = crate::units::installed_runner_path(root, runner)?;
        Self::selected_config_at(root, &program, path)
    }

    // verus-boundary ae47b3dadbe692a21b0d01158b3b3aa0c93a99df33070b4c2bc24487a0c72862 Supplies the native configuration write, wait, stderr formatter and JSON decoder to command_reply.
    pub(crate) fn selected_config_at(
        root: &Path,
        program: &Path,
        path: &str,
    ) -> Result<Value, String> {
        let mut child = crate::storage::command(program)?
            .arg("selected-host-config-v1")
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        let stdin = child.stdin.take().unwrap();
        let sent = serde_json::to_writer(stdin, path);
        let waited = child
            .wait_with_output()
            .map(|output| {
                (output.status.success(), output.stdout, move || {
                    String::from_utf8_lossy(&output.stderr).trim_end().into()
                })
            })
            .map_err(|e| e.to_string());
        command_reply(waited, sent.map_err(|e| e.to_string()), |bytes| {
            crate::decode(&bytes)
        })
    }

    // verus-boundary 07e3b0d1fa584bb825ed28c00252b7f0ced16539e50f5e5f990911fa4fb811e0 Supplies the socket write and flush result, buffered reader and JSON decoder to read_reply.
    pub fn call<T: DeserializeOwned>(&mut self, command: Value) -> Result<T, String> {
        let stdin = self.socket.as_mut().unwrap();
        let sent = serde_json::to_writer(&mut *stdin, &command)
            .map_err(|e| e.to_string())
            .and_then(|()| {
                stdin
                    .write_all(b"\n")
                    .and_then(|_| stdin.flush())
                    .map_err(|e| e.to_string())
            });
        read_reply(
            sent,
            |delimiter| {
                let mut line = Vec::new();
                self.output
                    .read_until(delimiter, &mut line)
                    .map_err(|e| e.to_string())?;
                Ok(line)
            },
            |line| serde_json::from_slice::<Result<T, String>>(&line).map_err(|e| e.to_string()),
        )
    }
    // verus-boundary b2d213f09bc33f8dc7411327778183d0acea94409b7406f41f0488db15021c34 Shuts down the socket and supplies the native wait result and exit diagnostic to close_result.
    pub fn close(mut self) -> Result<(), String> {
        if let Some(socket) = self.socket.take() {
            let _ = socket.shutdown(std::net::Shutdown::Write);
        }
        let name = self.name;
        close_result(
            self.child
                .wait()
                .map(|status| (status.success(), move || format!("{name} exited {status}")))
                .map_err(|e| e.to_string()),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Session {
    // verus-boundary eeed926b38b5c23ff1de4706841173c144fb481b83566bd1e40a177faa07cb39 RAII teardown releases the writer and reaps the child even on early IO errors.
    fn drop(&mut self) {
        if let Some(socket) = self.socket.take() {
            let _ = socket.shutdown(std::net::Shutdown::Write);
        }
        let _ = self.child.wait();
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Process diagnostics take priority over a broken input pipe.
pub fn submitted<E,F:FnOnce()->E>(success:bool, sent:Result<(),E>, failure:F) -> (out:Result<(),E>)
    requires !success ==> failure.requires(()),
    ensures success ==> out == sent,
        !success ==> out is Err && failure.ensures((),out.unwrap_err()),
{
    if success { sent } else { Err(failure()) }
}

/// A failed wait or command takes priority over a broken input pipe.
/// Only a successful exchange hands the original stdout to the decoder.
pub(crate) fn command_reply<T,F:FnOnce()->String,D:FnOnce(Vec<u8>)->Result<T,String>>(
    waited:Result<(bool,Vec<u8>,F),String>, sent:Result<(),String>, decode:D,
) -> (out:Result<T,String>)
    requires match waited {
        Err(_) => true,
        Ok((success,bytes,failure)) => if !success { failure.requires(()) }
            else { sent is Ok ==> decode.requires((bytes,)) },
    },
    ensures match waited {
        Err(e) => out == Err::<T,String>(e),
        Ok((success,bytes,failure)) => if !success {
            out is Err && failure.ensures((),out->Err_0)
        } else {
            match sent {
                Err(e) => out == Err::<T,String>(e),
                Ok(()) => decode.ensures((bytes,),out),
            }
        },
    },
{
    let (success,bytes,failure) = waited?;
    submitted(success,sent,failure)?;
    decode(bytes)
}

/// A reply can leave a one-shot session only after that same session closes.
pub(crate) fn query_once<S,I,T,Call,Close>(
    opened:Result<S,String>, input:I, call:Call, close:Close,
) -> (out:Result<T,String>)
    where Call:FnOnce(S,I)->(S,Result<T,String>), Close:FnOnce(S)->Result<(),String>,
    requires
        forall|s:S| opened == Ok::<S,String>(s) ==> #[trigger] call.requires((s,input)),
        forall|s:S,next:S,r:Result<T,String>| opened == Ok::<S,String>(s) && r is Ok
            && #[trigger] call.ensures((s,input),(next,r)) ==> close.requires((next,)),
    ensures match opened {
        Err(e) => out == Err::<T,String>(e),
        Ok(s) => exists|next:S,r:Result<T,String>|
            #[trigger] call.ensures((s,input),(next,r)) && match r {
                Err(_) => out == r,
                Ok(_) => exists|end:Result<(),String>| #[trigger] close.ensures((next,),end)
                    && match end { Err(e) => out == Err::<T,String>(e), Ok(()) => out == r },
            },
    },
{
    let s = opened?;
    let (next,r) = call(s,input);
    assert(call.ensures((s,input),(next,r)));
    let reply = r?;
    let end = close(next);
    assert(close.ensures((next,),end));
    end?;
    Ok(reply)
}

/// Read only after a successful send. Even valid JSON needs the final newline.
pub(crate) fn read_reply<T,Read,Decode>(
    sent:Result<(),String>, read:Read, decode:Decode,
) -> (out:Result<T,String>)
    where Read:FnOnce(u8)->Result<Vec<u8>,String>,
        Decode:FnOnce(Vec<u8>)->Result<Result<T,String>,String>,
    requires
        sent is Ok ==> read.requires((10u8,)),
        forall|line:Vec<u8>| sent is Ok && #[trigger] read.ensures((10u8,),Ok::<Vec<u8>,String>(line))
            && line@.len() > 0 && line@.last() == 10u8 ==> decode.requires((line,)),
    ensures match sent {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => exists|received:Result<Vec<u8>,String>|
            #[trigger] read.ensures((10u8,),received) && match received {
                Err(e) => out == Err::<T,String>(e),
                Ok(line) => if line@.len() == 0 || line@.last() != 10u8 {
                    out matches Err(e) && e@ == "E_PROTOCOL: incomplete runner response"@
                } else {
                    exists|parsed:Result<Result<T,String>,String>|
                        #[trigger] decode.ensures((line,),parsed)
                        && match parsed {
                            Err(e) => out matches Err(msg) && msg@ == "E_PROTOCOL: "@ + e@,
                            Ok(r) => out == r,
                        }
                },
            },
    },
{
    sent?;
    let received = read(b'\n');
    assert(read.ensures((10u8,),received));
    let line = received?;
    if !complete_line(&line) {
        return Err("E_PROTOCOL: incomplete runner response".to_owned());
    }
    let parsed = decode(line);
    assert(decode.ensures((line,),parsed));
    match parsed {
        Ok(r) => r,
        Err(e) => {
            let mut message = "E_PROTOCOL: ".to_owned();
            message.push_str(&e);
            Err(message)
        },
    }
}

pub(crate) fn close_result<F:FnOnce()->String>(
    waited:Result<(bool,F),String>,
) -> (out:Result<(),String>)
    requires forall|f:F| waited == Ok::<(bool,F),String>((false,f)) ==> #[trigger] f.requires(()),
    ensures match waited {
        Err(e) => out == Err::<(),String>(e),
        Ok((success,f)) => if success { out == Ok::<(),String>(()) }
            else { out is Err && f.ensures((),out.unwrap_err()) },
    },
{
    let (success,failure) = waited?;
    submitted(success,Ok(()),failure)
}

pub fn complete_line(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && bytes@[bytes.len()-1] == 10u8),
{
    bytes.len() > 0 && bytes[bytes.len()-1] == 10u8
}
}
