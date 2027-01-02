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
    // verus-boundary 5a5ed57dbb2536f107a976a551c6b336c7b466f2fb02430f4adef432b6257343 Upgrades live native session handles or opens retained-artifacts-v1 with the same root and program.
    pub fn open(root: &Path, program: &Path) -> Result<Self, String> {
        reuse_session(
            (root.to_owned(), program.to_owned()),
            |key| active(|all| all.borrow().get(key).and_then(Weak::upgrade)),
            |(root, program)| {
                Session::open(root, program, "retained-artifacts-v1")
                    .map(|session| Rc::new(RefCell::new(session)))
            },
            |key, session| {
                active(|all| {
                    let mut all = all.borrow_mut();
                    all.retain(|_, weak| weak.strong_count() > 0);
                    all.insert(key, Rc::downgrade(session));
                })
            },
        )
        .map(Self)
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
    // verus-boundary a1b3f7e121f7b0b236ce7319963d5909d8da9d99b7948a7a1ee73362b971da9d Reads the adoption fact returned by retained inventory.
    pub fn adoption(&self) -> Result<Option<Value>, String> {
        self.call(json!({"operation":"inventory","fact":{"action":"adoption","producers":["check-original"]}}))
    }
    // verus-boundary 82b67ae5e8ed298aa28376d6383ff396560c09789d3c3623a7395c8a9e00b875 Creates directories through the owning publication channel or the native filesystem.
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
                Path::new(path)
                    .strip_prefix(directory)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or_else(|| "invalid directory member".to_owned())
            },
            |directory, member| {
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
// verus-boundary e9348ad490a16a6e372f07d559ebfa6026c4ddc5a544c82b9d4b0916a8edcd54 Forwards OS ownership descriptors to the child exec wrapper with process-local close-on-exec semantics.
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
        let inherited = std::env::var_os("CHRONO_PROCESS_FDS")
            .map(|value| {
                value
                    .into_string()
                    .map_err(|_| "non-UTF8 ownership descriptors")
            })
            .transpose()?;
        let numbers: Vec<_> = descriptors
            .iter()
            .map(|fd| fd.as_raw_fd().to_string())
            .collect();
        command.env(
            "CHRONO_PROCESS_FDS",
            descriptor_carrier(inherited, &numbers),
        );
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
/// Look up and, on a miss, open and remember the same identity.
pub(crate) fn reuse_session<K, T, E, Get, Open, Remember>(
    key: K, get: Get, open: Open, remember: Remember,
) -> (out: Result<T,E>)
    where Get: FnOnce(&K)->Option<T>, Open: FnOnce(&K)->Result<T,E>,
        Remember: FnOnce(K,&T),
    requires forall|k:&K| *k == key ==> get.requires((k,)) && open.requires((k,)),
        forall|session:&T| remember.requires((key,session)),
    ensures exists|k:&K, found:Option<T>| *k == key
        && #[trigger] get.ensures((k,),found) && match found {
            Some(session) => out == Ok::<T,E>(session),
            None => exists|opened:Result<T,E>| #[trigger] open.ensures((k,),opened)
                && out == opened && match opened {
                    Err(_) => true,
                    Ok(session) => exists|r:&T| *r == session && #[trigger] remember.ensures((key,r),()),
                },
        },
{
    let found = get(&key);
    assert(get.ensures((&key,),found));
    if let Some(session) = found { return Ok(session); }
    let opened = open(&key);
    assert(open.ensures((&key,),opened));
    let session = opened?;
    remember(key,&session);
    assert(remember.ensures((key,&session),()));
    Ok(session)
}

pub(crate) open spec fn descriptor_prefix(prefix: Option<String>) -> Seq<char> {
    match prefix { Some(text) => text@, None => Seq::empty() }
}

pub(crate) open spec fn descriptor_text(prefix: Option<String>, names: Seq<String>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 || n > names.len() { descriptor_prefix(prefix) }
    else {
        descriptor_text(prefix,names,n-1)
            + (if n > 1 || prefix is Some { ","@ } else { Seq::empty() })
            + names[n-1]@
    }
}

pub(crate) fn descriptor_carrier(inherited: Option<String>, names: &[String]) -> (out:String)
    ensures out@ == descriptor_text(inherited,names@,names.len() as int),
{
    let has_prefix = inherited.is_some();
    let mut out = match inherited { Some(text) => text, None => String::new() };
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(), has_prefix == (inherited is Some),
            out@ == descriptor_text(inherited,names@,i as int),
        decreases names.len()-i,
    {
        if i != 0 || has_prefix { out.push_str(","); }
        out.push_str(names[i].as_str());
        assert(out@ =~= descriptor_text(inherited,names@,i+1)) by {
            reveal_with_fuel(descriptor_text,2);
        }
        i += 1;
    }
    out
}

/// Check the requested path before making either directory change.
pub(crate) fn create_directory<'a, P, V, S, M, L>(
    owner: Option<&'a str>, path: &'a str, validate: V, split: S, managed: M, local: L,
) -> (out: Result<(),String>)
    where V: FnOnce(&'a str)->Result<P,String>,
        S: FnOnce(&'a str,&'a str)->Result<&'a str,String>,
        M: FnOnce(&'a str,&'a str)->Result<(),String>, L: FnOnce(P)->Result<(),String>,
    requires validate.requires((path,)),
        owner is Some ==> split.requires((owner.unwrap(),path)),
        forall|member:&'a str| owner is Some && #[trigger] split.ensures((owner.unwrap(),path),Ok(member))
            ==> managed.requires((owner.unwrap(),member)),
        forall|target:P| local.requires((target,)),
    ensures exists|checked:Result<P,String>| #[trigger] validate.ensures((path,),checked) &&
        match checked {
            Err(e) => out == Err::<(),String>(e),
            Ok(target) => match owner {
                Some(directory) => exists|member:Result<&'a str,String>|
                    #[trigger] split.ensures((directory,path),member) && match member {
                        Err(e) => out == Err::<(),String>(e),
                        Ok(name) => managed.ensures((directory,name),out),
                    },
                None => local.ensures((target,),out),
            },
        },
{
    let checked = validate(path);
    assert(validate.ensures((path,),checked));
    let target = checked?;
    match owner {
        Some(directory) => {
            let member = split(directory,path);
            assert(split.ensures((directory,path),member));
            managed(directory,member?)
        }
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
