//! File and executable identities for the CI provider.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub open spec fn unsafe_position(b:Seq<u8>,i:int) -> bool {
    b[i] == 0 || b[i] == 10 || b[i] == 13 || b[i] == 92 ||
    (b[i] == 46 && (i == 0 || b[i-1] == 47) && i+1 < b.len() && b[i+1] == 46 &&
        (i+2 == b.len() || b[i+2] == 47))
}

pub open spec fn lexical_path_spec(b:Seq<u8>) -> bool {
    b.len() > 0 && b[0] != 47 && !(b[0] == 46 && (b.len() == 1 || b[1] == 47))
        && forall|i:int| 0 <= i < b.len() ==> !unsafe_position(b,i)
}

pub fn lexical_path(b:&[u8]) -> (ok:bool)
    ensures ok == lexical_path_spec(b@),
{
    if b.len() == 0 || b[0] == 47 || b[0] == 46 && (b.len() == 1 || b[1] == 47) {
        return false;
    }
    let mut i = 0;
    while i < b.len()
        invariant i <= b.len(), forall|j:int| 0 <= j < i ==> !unsafe_position(b@,j),
        decreases b.len()-i,
    {
        let n = b[i];
        if n == 0 || n == 10 || n == 13 || n == 92 ||
            (n == 46 && (i == 0 || b[i-1] == 47) && i+1 < b.len() && b[i+1] == 46 &&
                (i+2 == b.len() || b[i+2] == 47)) {
            assert(unsafe_position(b@,i as int));
            return false;
        }
        i += 1;
    }
    true
}

/// An explicit program path is resolved as supplied. Only a bare name
/// can consult the configured search path or the process PATH.
pub(crate) fn explicit_program_path(program: &[u8]) -> (explicit: bool)
    ensures explicit == program@.contains(b'/'),
{
    let mut i = 0;
    while i < program.len()
        invariant i <= program.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] program@[j] != b'/',
        decreases program.len() - i,
    {
        if program[i] == b'/' {
            assert(program@.contains(b'/'));
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn program_search_path<T, Inherit: FnOnce() -> Option<T>>(
    configured: Option<T>, inherited: Inherit,
) -> (out: Result<T, &'static str>)
    requires configured.is_none() ==> inherited.requires(()),
    ensures match configured {
        Some(path) => out == Ok::<_, &str>(path),
        None => (out matches Ok(path) && inherited.ensures((), Some(path))) ||
            (out == Err::<T, &str>("PATH is missing") && inherited.ensures((), None)),
    },
{
    if let Some(path) = configured {
        return Ok(path);
    }
    let result = inherited();
    assert(inherited.ensures((), result));
    match result {
        Some(path) => Ok(path),
        None => Err("PATH is missing"),
    }
}

pub fn stream_total(previous:u64, read:u64) -> (total:Option<u64>)
    ensures total is Some <==> previous + read <= u64::MAX,
        total is Some ==> total.unwrap() == previous + read,
{
    previous.checked_add(read)
}

pub fn parent_allowed(link:Option<bool>,missing:bool) -> (ok:bool)
    ensures ok == (link == Some(false) || link is None && missing),
{
    match link { Some(is_link) => !is_link, None => missing }
}

pub open spec fn hex_ascii(n: int) -> int { if n < 10 { 48 + n } else { 87 + n } }

pub(crate) fn hex_char(n: u8) -> (encoded: u8)
    requires n < 16,
    ensures encoded == hex_ascii(n as int), encoded < 128,
{
    if n < 10 { 48 + n } else { 97 + (n - 10) }
}

pub open spec fn encoded_at(digest: Seq<u8>, i: int) -> int {
    let byte = digest[i / 2] as int;
    hex_ascii(if i % 2 == 0 { byte / 16 } else { byte % 16 })
}

/// The file and JSON wire formats carry two lowercase ASCII digits per SHA-256 byte.
pub fn digest_ascii(digest: &[u8; 32]) -> (text: [u8; 64])
    ensures forall|j: int| 0 <= j < 64 ==> #[trigger] text@[j] == encoded_at(digest@, j),
{
    let mut text = [0u8; 64];
    let mut i = 0usize;
    while i < 64
        invariant i <= 64, forall|j: int| 0 <= j < i ==> #[trigger] text@[j] == encoded_at(digest@, j),
        decreases 64 - i,
    {
        let byte = digest[i / 2];
        text[i] = hex_char(if i % 2 == 0 { byte / 16 } else { byte % 16 });
        i += 1;
    }
    text
}

/// A zero-length read ends the stream. On each other read first write the
/// complete block, then hash that same slice and account for its bytes.
pub(crate) fn transfer_block<W:FnOnce(&[u8])->Result<(),String>,H:FnOnce(&[u8])>(
    total:u64, bytes:&[u8], write:W, update:H,
) -> (out:Result<Option<u64>,String>)
    requires bytes.len() != 0 ==> write.requires((bytes,)),
        bytes.len() != 0 && write.ensures((bytes,),Ok(())) ==> update.requires((bytes,)),
    ensures if bytes.len() == 0 { out == Ok::<_,String>(None) } else {
        (out matches Err(e) && write.ensures((bytes,),Err(e))) ||
        (write.ensures((bytes,),Ok(())) && update.ensures((bytes,),()) &&
            if total + bytes.len() > u64::MAX { out matches Err(e) && e@ == "stream size overflow"@ }
            else { out matches Ok(Some(n)) && n == total + bytes.len() })
    },
{
    if bytes.len() == 0 { return Ok(None); }
    write(bytes)?;
    update(bytes);
    match stream_total(total,bytes.len() as u64) {
        Some(n) => Ok(Some(n)),
        None => Err("stream size overflow".to_owned()),
    }
}

/// The unwritten tail still contains bytes from older reads. It must
/// never reach either consumer, especially on the final short block.
pub(crate) fn transfer_read<W:FnOnce(&[u8])->Result<(),String>,H:FnOnce(&[u8])>(
    total:u64, buffer:&[u8], n:usize, write:W, update:H,
) -> (out:Result<Option<u64>,String>)
    requires n <= buffer.len(),
        forall|b:&[u8]| n != 0 && b@ == buffer@.take(n as int) ==> #[trigger] write.requires((b,)),
        forall|b:&[u8]| n != 0 && b@ == buffer@.take(n as int)
            && #[trigger] write.ensures((b,),Ok(())) ==> update.requires((b,)),
    ensures if n == 0 { out == Ok::<_,String>(None) }
        else { exists|b:&[u8]| #[trigger] b@ == buffer@.take(n as int) && (
            (out matches Err(e) && write.ensures((b,),Err(e))) ||
            (write.ensures((b,),Ok(())) && update.ensures((b,),()) &&
                if total + n > u64::MAX { out matches Err(e) && e@ == "stream size overflow"@ }
                else { out matches Ok(Some(count)) && count == total + n })) },
        out matches Ok(Some(next)) ==> next > total,
{
    let bytes = buffer.split_at(n).0;
    assert(bytes@ =~= buffer@.take(n as int));
    transfer_block(total,bytes,write,update)
}

/// A successful nonempty transfer advances the running byte count. Each
/// read starts with the state returned by the immediately preceding block.
#[verifier::prophetic]
pub(crate) open spec fn transferred<S,F:Fn(S,u64)->Result<(S,Option<u64>),String>>(
    start:S, step:F, trace:Seq<(S,u64)>,
) -> bool {
    trace.len() > 0 && trace[0] == (start,0u64) &&
        forall|i:int| 0 <= i && i+1 < trace.len() ==>
            #[trigger] step.ensures(trace[i],Ok((trace[i+1].0,Some(trace[i+1].1)))) &&
            trace[i].1 < trace[i+1].1
}

/// The reader supplies a single transfer_block result per call, including
/// EOF. Keep the state from that last read, or return the first failure.
pub(crate) fn copy_stream<S,F:Fn(S,u64)->Result<(S,Option<u64>),String>>(start:S,step:F)
    -> (out:Result<(S,u64),String>)
    requires forall|s:S,n:u64| #[trigger] step.requires((s,n)),
        forall|s:S,n:u64,next:S,count:u64| #[trigger] step.ensures((s,n),Ok((next,Some(count))))
            ==> n < count,
    ensures exists|trace:Seq<(S,u64)>| #[trigger] transferred(start,step,trace) && match out {
        Err(e) => step.ensures(trace.last(),Err(e)),
        Ok((end,n)) => trace.last().1 == n && step.ensures(trace.last(),Ok((end,None))),
    },
{
    let mut state = start;
    let mut total = 0u64;
    let ghost mut trace = seq![(start,0u64)];
    loop
        invariant transferred(start,step,trace), trace.last() == (state,total),
            forall|s:S,n:u64| #[trigger] step.requires((s,n)),
            forall|s:S,n:u64,next:S,count:u64| #[trigger] step.ensures((s,n),Ok((next,Some(count))))
                ==> n < count,
        decreases u64::MAX - total,
    {
        let block = step(state,total);
        assert(step.ensures((state,total),block));
        match block {
            Err(e) => { assert(transferred(start,step,trace)); return Err(e); },
            Ok((end,None)) => { assert(transferred(start,step,trace)); return Ok((end,total)); },
            Ok((next,Some(count))) => {
                proof {
                    let after = trace.push((next,count));
                    assert forall|i:int| 0 <= i && i+1 < after.len() implies
                        #[trigger] step.ensures(after[i],Ok((after[i+1].0,Some(after[i+1].1)))) &&
                        after[i].1 < after[i+1].1 by {
                        if i+1 < trace.len() {
                            assert(step.ensures(trace[i],Ok((trace[i+1].0,Some(trace[i+1].1)))));
                        }
                    }
                    trace = after;
                }
                state = next;
                total = count;
            },
        }
    }
}

/// Check the path before open, then check the opened object and pass
/// that exact handle on. Format the path only for a non-regular input.
pub(crate) fn regular_input<T,U,O,I,F,D>(path:Result<bool,String>, open:O, inspect:I,
    forward:F, display:D) -> (out:Result<U,String>)
    where O:FnOnce()->Result<T,String>, I:FnOnce(&T)->Result<bool,String>,
        F:FnOnce(T)->Result<U,String>, D:FnOnce()->String,
    requires path == Ok::<_,String>(false) ==> display.requires(()),
        path == Ok::<_,String>(true) ==> open.requires(()),
        forall|file:T| path == Ok::<_,String>(true) && #[trigger] open.ensures((),Ok(file))
            ==> inspect.requires((&file,)) && (inspect.ensures((&file,),Ok(false)) ==> display.requires(()))
                && (inspect.ensures((&file,),Ok(true)) ==> forward.requires((file,))),
    ensures match path {
        Err(e) => out == Err::<U,String>(e),
        Ok(false) => exists|p:String| #[trigger] display.ensures((),p) &&
            (out matches Err(e) && e@ == "not a regular input file: "@ + p@),
        Ok(true) => (out matches Err(e) && open.ensures((),Err(e))) ||
            (exists|file:T| #[trigger] open.ensures((),Ok(file)) && (
                (out matches Err(e) && inspect.ensures((&file,),Err(e))) ||
                (inspect.ensures((&file,),Ok(false)) && exists|p:String| #[trigger] display.ensures((),p) &&
                    (out matches Err(e) && e@ == "not a regular input file: "@ + p@)) ||
                (inspect.ensures((&file,),Ok(true)) && forward.ensures((file,),out))
            )),
    },
{
    if !path? {
        return Err("not a regular input file: ".to_owned().concat(display().as_str()));
    }
    let opened = open();
    assert(open.ensures((),opened));
    let file = opened?;
    if !inspect(&file)? {
        return Err("not a regular input file: ".to_owned().concat(display().as_str()));
    }
    forward(file)
}
}

use vstd::string::StringExecFns;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 205a8e16fcf345685ae07af4e84914640abb0ae577812ff04faf1e735ffbfc64 Constructs the native UTF-8 string from digest_ascii bytes.
fn digest_text(digest: [u8; 32]) -> String {
    String::from_utf8(digest_ascii(&digest).to_vec()).expect("hexadecimal digits are ASCII")
}
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96916c8fe014f3194c007f586fc58c48837e889374f5b9ce0ffd5083a8aea69a Uses the sha2 implementation over the supplied input bytes.
pub fn sha256(data: &[u8]) -> String {
    digest_text(Sha256::digest(data).into())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e835689e0c6eaf4352358ea4cebb5cc4ff462b03d8e2cbbf1555ecf251e4fa85 Supplies copy_stream with one native read and transfer_block per step, then finalizes sha2 on EOF.
pub(crate) fn copy_hashed(
    mut input: impl Read,
    mut output: impl Write,
) -> Result<(String, u64), String> {
    let mut buffer = [0; 65536];
    let mut hash = Sha256::new();
    let (_, total) = copy_stream(
        (&mut input, &mut output, &mut hash, &mut buffer),
        |(input, output, hash, buffer), total| {
            let n = input.read(buffer).map_err(|e| e.to_string())?;
            let next = transfer_read(
                total,
                buffer,
                n,
                |bytes| output.write_all(bytes).map_err(|e| e.to_string()),
                |bytes| hash.update(bytes),
            )?;
            Ok(((input, output, hash, buffer), next))
        },
    )?;
    Ok((digest_text(hash.finalize().into()), total))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d433fe29703b94dbfe0c53aa22cf2e501cdcecfdab1256604cacd27c30f2684a Stream the regular file through read_hashed_file without retaining its bytes.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    read_hashed_file(path, std::io::sink())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 06f32935a1bc5878b45669f402d0eef63c0549cc3a96128799cd213f4671457e Check path and file descriptor metadata before forwarding the same input blocks to the writer and SHA-256.
pub(crate) fn read_hashed_file(path: &Path, output: impl Write) -> Result<(String, u64), String> {
    regular_input(
        fs::metadata(path)
            .map(|m| m.is_file())
            .map_err(|e| format!("{}: {e}", path.display())),
        || fs::File::open(path).map_err(|e| format!("{}: {e}", path.display())),
        |input| {
            input
                .metadata()
                .map(|m| m.is_file())
                .map_err(|e| e.to_string())
        },
        |input| copy_hashed(input, output),
        || path.display().to_string(),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary adeaf1e19d17fef3aa0d2141f996a9e07ee3b5a3c16ebded4326ec75d84cf580 Uses the explicit path or the first regular filesystem entry in the supplied or native PATH.
pub fn resolve_program(
    root: &Path,
    program: &str,
    search: Option<&str>,
) -> Result<PathBuf, String> {
    let root = std::path::absolute(root).map_err(|e| e.to_string())?;
    let error = || format!("executable not found: {program}");
    crate::verified_literals::branch(
        explicit_program_path(program.as_bytes()),
        || {
            let candidate = root.join(program);
            candidate.is_file().then_some(candidate).ok_or_else(error)
        },
        || {
            let path = program_search_path(search.map(std::ffi::OsString::from), || {
                std::env::var_os("PATH")
            })?;
            std::env::split_paths(&path)
                .map(|dir| root.join(dir).join(program))
                .find(|candidate| candidate.is_file())
                .ok_or_else(error)
        },
    )
}
/// Check the runner wire's lexical relative path before using native host filesystem APIs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 125cb915b84703b2c70a694e228ae7df882b65a7ef0c32c06a549bdb895ca2a5 Formats the lexical_path rejection with the original host path.
pub fn relative_path(relative: &str) -> Result<(), String> {
    lexical_path(relative.as_bytes())
        .then_some(())
        .ok_or_else(|| format!("invalid relative path: {relative:?}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c0849aae4245a433f855a001193f58405df1c1b6f520e2d3967c907e8174ae59 Visits native path components in order and supplies lstat observations to parent_allowed.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let parts = Path::new(relative).components();
    crate::verified_literals::visit(
        (root.to_owned(), parts.clone()),
        parts.count(),
        |(mut path, mut rest), _| {
            path.push(rest.next().ok_or("missing path component")?);
            let meta = fs::symlink_metadata(&path);
            if !parent_allowed(
                meta.as_ref().ok().map(|m| m.file_type().is_symlink()),
                meta.as_ref()
                    .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound),
            ) {
                return Err(match meta {
                    Ok(_) => format!("symlink path is not allowed: {}", path.display()),
                    Err(e) => e.to_string(),
                });
            }
            Ok((path, rest))
        },
    )
    .map(|(path, _)| path)
}
