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
    // verus-boundary fc920d6622aeb02c30bf5a2b47ae6d5b4486b526d734864bacd0f62450451b5c A single JSON exchange borrows the spawned runner and returns only after close.
    pub(crate) fn query<T: DeserializeOwned>(
        root: &Path,
        runner: &str,
        capability: &'static str,
        input: Value,
    ) -> Result<T, String> {
        let runner = crate::units::installed_runner_path(root, runner)?;
        let mut session = Self::open(root, &runner, capability)?;
        let response = session.call(input)?;
        session.close()?;
        Ok(response)
    }

    // verus-boundary 4852af2fd8430903c4da3e08556db289645ebbbe6947b54c952122d7b4b886ef Delegates installed path lookup and wire exchange on the requested host.
    pub(crate) fn selected_config(root: &Path, runner: &str, path: &str) -> Result<Value, String> {
        let program = crate::units::installed_runner_path(root, runner)?;
        Self::selected_config_at(root, &program, path)
    }

    // verus-boundary 362c8811c8edee13d6fcaf05d2ec677909b06f5287d97a3d290572f0638919bf Pipes the serialized path to the runner and decodes only after submitted accepts both IO outcomes.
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
        let output = child.wait_with_output().map_err(|e| e.to_string())?;
        submitted(
            output.status.success(),
            sent.map_err(|e| e.to_string()),
            || String::from_utf8_lossy(&output.stderr).trim_end().into(),
        )?;
        crate::decode(&output.stdout)
    }

    // verus-boundary bc0ebbc6599e6f191a5ecc418ff8c8237e51108da6ff9eb3239573d6bca305b9 Frames socket writes and serde reads using complete_line for protocol admission.
    pub fn call<T: DeserializeOwned>(&mut self, command: Value) -> Result<T, String> {
        let stdin = self.socket.as_mut().unwrap();
        serde_json::to_writer(&mut *stdin, &command).map_err(|e| e.to_string())?;
        stdin
            .write_all(b"\n")
            .and_then(|_| stdin.flush())
            .map_err(|e| e.to_string())?;
        let mut line = Vec::new();
        self.output
            .read_until(b'\n', &mut line)
            .map_err(|e| e.to_string())?;
        crate::verified_literals::require_all(
            &[complete_line(&line)],
            "E_PROTOCOL: incomplete runner response",
        )?;
        serde_json::from_slice::<Result<T, String>>(&line)
            .map_err(|e| format!("E_PROTOCOL: {e}"))?
    }
    // verus-boundary 57060e9d22f0b37d7df70344a24f432fd6f210da950b5d2466ffccbbb06defb6 Shuts down the OS socket and supplies the waited exit status to submitted.
    pub fn close(mut self) -> Result<(), String> {
        if let Some(socket) = self.socket.take() {
            let _ = socket.shutdown(std::net::Shutdown::Write);
        }
        let status = self.child.wait().map_err(|e| e.to_string())?;
        submitted(status.success(), Ok(()), || {
            format!("{} exited {status}", self.name)
        })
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


pub fn complete_line(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && bytes@[bytes.len()-1] == 10u8),
{
    bytes.len() > 0 && bytes[bytes.len()-1] == 10u8
}
}
