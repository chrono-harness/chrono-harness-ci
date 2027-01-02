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
    // verus-boundary 5a0dbc1cc5bef1cec48b6bc671f04650f9873c36489494d40e1a056d87f557e3 Upgrades live native session handles or opens retained-artifacts-v1 with the same root and program.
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
    // verus-boundary 4cf5b6f74aee6ce0fe00057f8a4ba8448ba5a0a30d41bcfcafc7b26436dfc058 Creates directories through the owning publication channel or the native filesystem.
    pub fn directory(
        &self,
        root: &Path,
        publication: Option<&str>,
        path: &str,
    ) -> Result<(), String> {
        create_directory(
            publication,
            path,
            |path| crate::files::no_symlink_parents(root, path),
            |directory, path| {
                let member = Path::new(path)
                    .strip_prefix(directory)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or("invalid directory member")?;
                self.publication(json!({"kind":"create-member","path":directory,"name":member}))
            },
            |target| std::fs::create_dir_all(target).map_err(|e| e.to_string()),
        )
    }
    // verus-boundary c8471f6389222c57e121a1e46bf41a7f845303a6997db6dda654a0f6fba6023d Decodes the retained publication path and adoption flag from storage.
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
    // verus-boundary 329652fe3b720f6def88b4c14fd658bfe0d65c38def8263e8f7dbfb2956162fa Reserves a write with the storage owner, opens without following links and syncs bytes.
    pub fn replace(&self, path: &str, member: &str, bytes: &[u8]) -> Result<(), String> {
        use std::os::unix::fs::OpenOptionsExt;
        reserved_write(
            path,
            member,
            bytes,
            |path, member, length| {
                self.publication::<PathBuf>(
                    json!({"kind":"reserve-write","path":path,"name":member,"length":length}),
                )
            },
            |path| {
                std::fs::OpenOptions::new()
                    .write(true)
                    .create(true)
                    .truncate(true)
                    .custom_flags(rustix::fs::OFlags::NOFOLLOW.bits() as i32)
                    .open(path)
                    .map_err(|e| e.to_string())
            },
            |mut file, bytes| {
                file.write_all(bytes)
                    .and_then(|()| file.sync_all())
                    .map_err(|e| e.to_string())
            },
        )
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9dee6a69756c7f6330fe6ccc608907e6bf20341f036491e5339b3a0a21f8b069 Forwards OS ownership descriptors to the child exec wrapper with process-local close-on-exec semantics.
pub(crate) fn command(program: &Path) -> Result<Command, String> {
    let mut descriptors = Vec::new();
    active(|all| -> Result<(), String> {
        for session in all.borrow().values().filter_map(Weak::upgrade) {
            session.borrow_mut().append_descriptors(&mut descriptors)?;
        }
        Ok(())
    })?;
    let mut command = Command::new(program);
    command.env_remove(chrono_bulk::ENV);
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
    // verus-boundary b9d2db46c7e2ca8bb4b28e3632abc60aa0b45cbc3b588080b1c31e194ec00b63 Supplies recvmsg ancillary data to descriptor_batch, transfer_marker and transferred for each offset.
    fn append_descriptors(&mut self, result: &mut Vec<OwnedFd>) -> Result<(), String> {
        use rustix::net::{
            RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, recvmsg,
        };
        use std::{io::IoSliceMut, mem::MaybeUninit};
        const BATCH: usize = 32;
        let mut offset = 0;
        loop {
            let n: usize = self.call(json!({"operation":"scoped-descriptors","offset":offset}))?;
            if !descriptor_batch(n, BATCH)? {
                return Ok(());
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
            match transferred(offset, BATCH, n, result.len() - before)? {
                None => return Ok(()),
                Some(next) => offset = next,
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Check the requested path before making either directory change.
pub(crate) fn create_directory<'a, P, V, M, L>(
    owner: Option<&'a str>, path: &'a str, validate: V, managed: M, local: L,
) -> (out: Result<(),String>)
    where V: FnOnce(&'a str)->Result<P,String>,
        M: FnOnce(&'a str,&'a str)->Result<(),String>, L: FnOnce(P)->Result<(),String>,
    requires validate.requires((path,)),
        owner is Some ==> managed.requires((owner.unwrap(),path)),
        forall|target:P| local.requires((target,)),
    ensures exists|checked:Result<P,String>| #[trigger] validate.ensures((path,),checked) &&
        match checked {
            Err(e) => out == Err::<(),String>(e),
            Ok(target) => match owner {
                Some(directory) => managed.ensures((directory,path),out),
                None => local.ensures((target,),out),
            },
        },
{
    let checked = validate(path);
    assert(validate.ensures((path,),checked));
    let target = checked?;
    match owner {
        Some(directory) => managed(directory,path),
        None => local(target),
    }
}

/// The storage response supplies the actual destination. Preserve each first error.
#[verifier::prophetic]
pub(crate) open spec fn reserved_result<'a,P,F,O,W>(
    reservation: Result<P,String>, bytes: &'a [u8], open: O, write: W, out: Result<(),String>,
) -> bool
    where O: FnOnce(P)->Result<F,String>, W: FnOnce(F,&'a [u8])->Result<(),String>,
{
    match reservation {
        Err(e) => out == Err::<(),String>(e),
        Ok(p) => exists|opened:Result<F,String>| #[trigger] open.ensures((p,),opened) &&
            match opened {
                Err(e) => out == Err::<(),String>(e),
                Ok(f) => write.ensures((f,bytes),out),
            },
    }
}

pub(crate) fn reserved_write<'a,P,F,R,O,W>(
    path: &'a str, member: &'a str, bytes: &'a [u8], reserve: R, open: O, write: W,
) -> (out: Result<(),String>)
    where
        R: FnOnce(&'a str,&'a str,usize)->Result<P,String>,
        O: FnOnce(P)->Result<F,String>,
        W: FnOnce(F,&'a [u8])->Result<(),String>,
    requires
        reserve.requires((path,member,bytes@.len() as usize)),
        forall|p:P| #[trigger] reserve.ensures((path,member,bytes@.len() as usize),Ok(p)) ==> open.requires((p,)),
        forall|f:F| write.requires((f,bytes)),
    ensures exists|reservation:Result<P,String>|
        #[trigger] reserve.ensures((path,member,bytes@.len() as usize),reservation) &&
        reserved_result(reservation,bytes,open,write,out),
{
    let reservation = reserve(path,member,bytes.len());
    assert(reserve.ensures((path,member,bytes@.len() as usize),reservation));
    let target = reservation?;
    let opened = open(target);
    assert(open.ensures((target,),opened));
    write(opened?,bytes)
}

pub fn descriptor_batch(n:usize,capacity:usize) -> (read:Result<bool,&'static str>)
    ensures (read is Ok) == (n <= capacity), read is Ok ==> read.unwrap() == (n > 0),
        read is Err ==> read->Err_0@ == "invalid retained descriptor count"@,
{
    if n > capacity { Err("invalid retained descriptor count") } else { Ok(n != 0) }
}

pub fn transferred(offset:usize,capacity:usize,expected:usize,received:usize)
    -> (next:Result<Option<usize>,&'static str>)
    ensures (next is Ok) == (expected == received && (expected < capacity || offset+expected <= usize::MAX)),
        next is Ok ==> (next.unwrap() is Some) == (expected >= capacity),
        next is Ok && next.unwrap() is Some ==> next.unwrap().unwrap() == offset+expected,
{
    if received != expected { return Err("incomplete retained descriptor transfer"); }
    if expected < capacity { return Ok(None); }
    if expected > usize::MAX - offset { return Err("retained descriptor offset overflow"); }
    Ok(Some(offset + expected))
}

pub fn transfer_marker(bytes: usize, marker: u8, truncated: bool) -> (valid: bool)
    ensures valid == (bytes == 1 && marker == 1u8 && !truncated),
{
    bytes == 1 && marker == 1u8 && !truncated
}
}
