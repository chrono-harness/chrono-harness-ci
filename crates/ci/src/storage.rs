//! Live capability for the CI acquisition or inventory. Commands inherit the exact retained descriptors.
#[cfg(not(verus_keep_ghost))]
use crate::runtime_session::Session;
#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    collections::BTreeMap,
    io::Write,
    os::fd::{AsFd, AsRawFd, OwnedFd},
    path::{Path, PathBuf},
    process::Command,
    rc::{Rc, Weak},
};
#[cfg(not(verus_keep_ghost))]
type Sessions = BTreeMap<(PathBuf, PathBuf), Weak<RefCell<Session>>>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary fe3ecdbfd5f9afb7b3a812123e2efd83ee3f585efdb83b09c41cfc5b06382bd5 Borrows the thread-local table of live native sessions.
fn active<T>(access: impl FnOnce(&RefCell<Sessions>) -> T) -> T {
    thread_local! { static ACTIVE: RefCell<Sessions> = RefCell::new(BTreeMap::new()); }
    ACTIVE.with(access)
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
pub(crate) struct Storage(Rc<RefCell<Session>>);
#[cfg(not(verus_keep_ghost))]
impl Storage {
    pub fn open(root: &Path, program: &Path) -> Result<Self, String> {
        let key = (root.to_owned(), program.to_owned());
        if let Some(session) = active(|all| all.borrow().get(&key).and_then(Weak::upgrade)) {
            return Ok(Self(session));
        }
        let session = Rc::new(RefCell::new(Session::open(
            root,
            program,
            "retained-artifacts-v1",
        )?));
        active(|all| {
            let mut all = all.borrow_mut();
            all.retain(|_, weak| weak.strong_count() > 0);
            all.insert(key, Rc::downgrade(&session));
        });
        Ok(Self(session))
    }
    // verus-boundary ac1c99a59393ab66401168b5c446412eefadb9b954ae0d34e100bc979c770757 Reaps the runner on release of the final shared handle.
    pub fn close(self) -> Result<(), String> {
        match Rc::try_unwrap(self.0) {
            Ok(session) => session.into_inner().close(),
            Err(_) => Ok(()),
        }
    }
    // verus-boundary a2e3f8b6728983c8a8c54195589509af5bd021c920aca805009285531587c649 Borrows the shared native session for a single operation.
    pub fn call<T: DeserializeOwned>(&self, op: Value) -> Result<T, String> {
        self.0.borrow_mut().call(op)
    }
    // verus-boundary a3c91a450e8fc8e0d1f7913de2316577dec01fa1fde82e321f1ae75ff11b0cfb Sends a JSON publication request to the installed storage owner.
    pub fn publication<T: DeserializeOwned>(&self, action: Value) -> Result<T, String> {
        self.call(json!({"operation":"publication","action":action}))
    }
    // verus-boundary f28cc10ac637ed765709234ec25ea6dca1ee2080052ae975f90e7b749361cef6 Reads the adoption fact returned by retained inventory.
    pub fn adopted(&self) -> Result<bool, String> {
        let value:Value=self.call(json!({"operation":"inventory","fact":{"action":"adoption","producers":["check-original"]}}))?;
        Ok(!value.is_null())
    }
    pub fn directory(
        &self,
        root: &Path,
        publication: Option<&str>,
        path: &str,
    ) -> Result<(), String> {
        let target = crate::files::no_symlink_parents(root, path)?;
        if let Some(directory) = publication {
            let member = Path::new(path)
                .strip_prefix(directory)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("invalid directory member")?;
            self.publication(json!({"kind":"create-member","path":directory,"name":member}))
        } else {
            std::fs::create_dir_all(target).map_err(|e| e.to_string())
        }
    }
    pub fn start(
        &self,
        parent: &str,
        prefix: &str,
        consumer: Option<&str>,
        outcome: Value,
    ) -> Result<(String, bool), String> {
        #[derive(serde::Deserialize)]
        struct Created {
            path: String,
            adopted: bool,
        }
        let created:Created=self.publication(json!({"kind":"create","parent":parent,"prefix":prefix,"producer":"check-original","consumer_prefix":consumer,"outcome":outcome}))?;
        Ok((created.path, created.adopted))
    }
    pub fn replace(&self, path: &str, member: &str, bytes: &[u8]) -> Result<(), String> {
        let path: PathBuf = self.publication(
            json!({"kind":"reserve-write","path":path,"name":member,"length":bytes.len()}),
        )?;
        use std::os::unix::fs::OpenOptionsExt;
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .custom_flags(rustix::fs::OFlags::NOFOLLOW.bits() as i32)
            .open(path)
            .map_err(|e| e.to_string())?;
        file.write_all(bytes)
            .and_then(|()| file.sync_all())
            .map_err(|e| e.to_string())
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn command(program: &Path) -> Result<Command, String> {
    let mut descriptors = Vec::new();
    active(|all| -> Result<(), String> {
        for session in all.borrow().values().filter_map(Weak::upgrade) {
            session.borrow_mut().append_descriptors(&mut descriptors)?;
        }
        Ok(())
    })?;
    let mut command = Command::new(program);
    command.arg("exec-with-descriptors-v1").arg(program);
    if !descriptors.is_empty() {
        use std::os::unix::process::CommandExt;
        let mut carrier = Vec::new();
        if let Some(inherited) = std::env::var_os("CHRONO_PROCESS_FDS") {
            carrier.push(
                inherited
                    .into_string()
                    .map_err(|_| "non-UTF8 ownership descriptors")?,
            );
        }
        carrier.extend(descriptors.iter().map(|fd| fd.as_raw_fd().to_string()));
        command.env("CHRONO_PROCESS_FDS", carrier.join(","));
        // The child duplicates the descriptors in its own exec wrapper. The parent keeps close-on-exec set.
        unsafe {
            command.pre_exec(move || {
                for fd in &descriptors {
                    rustix::io::fcntl_setfd(fd, rustix::io::FdFlags::empty())
                        .map_err(std::io::Error::from)?;
                }
                Ok(())
            });
        }
    }
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
impl Session {
    fn append_descriptors(&mut self, result: &mut Vec<OwnedFd>) -> Result<(), String> {
        use rustix::net::{
            RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, recvmsg,
        };
        use std::{io::IoSliceMut, mem::MaybeUninit};
        const BATCH: usize = 32;
        let mut offset = 0;
        loop {
            let n: usize = self.call(json!({"operation":"scoped-descriptors","offset":offset}))?;
            if n == 0 {
                return Ok(());
            }
            if n > BATCH {
                return Err("invalid retained descriptor count".into());
            }
            let mut marker = [0u8];
            let mut buffer = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(BATCH))];
            let mut controls = RecvAncillaryBuffer::new(&mut buffer);
            #[cfg(target_os = "linux")]
            let flags = RecvFlags::CMSG_CLOEXEC;
            #[cfg(not(target_os = "linux"))]
            let flags = RecvFlags::empty();
            let msg = recvmsg(
                self.socket.as_ref().ok_or("closed retained session")?,
                &mut [IoSliceMut::new(&mut marker)],
                &mut controls,
                flags,
            )
            .map_err(|e| e.to_string())?;
            if !transfer_marker(
                msg.bytes,
                marker[0],
                msg.flags.contains(ReturnFlags::CTRUNC),
            ) {
                return Err("invalid retained descriptor transfer".into());
            }
            let before = result.len();
            for control in controls.drain() {
                if let RecvAncillaryMessage::ScmRights(fds) = control {
                    for fd in fds {
                        rustix::io::fcntl_setfd(fd.as_fd(), rustix::io::FdFlags::CLOEXEC)
                            .map_err(|e| e.to_string())?;
                        result.push(fd);
                    }
                }
            }
            if result.len() - before != n {
                return Err("incomplete retained descriptor transfer".into());
            }
            if n < BATCH {
                return Ok(());
            }
            offset += n;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub fn transfer_marker(bytes: usize, marker: u8, truncated: bool) -> (valid: bool)
    ensures valid == (bytes == 1 && marker == 1u8 && !truncated),
{
    bytes == 1 && marker == 1u8 && !truncated
}
}
