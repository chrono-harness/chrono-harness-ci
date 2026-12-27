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

pub fn lexical_path(b:&[u8]) -> (ok:bool)
    ensures ok == (b.len() > 0 && b[0] != 47 && !(b[0] == 46 && (b.len() == 1 || b[1] == 47))
        && forall|i:int| 0 <= i < b.len() ==> !unsafe_position(b@,i)),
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
}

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
// verus-boundary df2cb319621bbe53e0274ed2866af44b1f71a85e105484ba66bda2d2e1df77b2 Streams native Read and Write into sha2 using stream_total for checked byte accounting.
pub(crate) fn copy_hashed(
    mut input: impl Read,
    mut output: impl Write,
) -> Result<(String, u64), String> {
    let mut buffer = [0; 65536];
    let mut hash = Sha256::new();
    let mut total = 0u64;
    loop {
        let n = input.read(&mut buffer).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        output.write_all(&buffer[..n]).map_err(|e| e.to_string())?;
        hash.update(&buffer[..n]);
        total = stream_total(total, n as u64).ok_or("stream size overflow")?;
    }
    Ok((digest_text(hash.finalize().into()), total))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d433fe29703b94dbfe0c53aa22cf2e501cdcecfdab1256604cacd27c30f2684a Stream the regular file through read_hashed_file without retaining its bytes.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    read_hashed_file(path, std::io::sink())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 990f5442ea0a2fbd970210781eb05022f3b9300ee7595a0c8034efc1723755d3 Check path and file descriptor metadata before forwarding the same input blocks to the writer and SHA-256.
pub(crate) fn read_hashed_file(path: &Path, output: impl Write) -> Result<(String, u64), String> {
    if !fs::metadata(path)
        .map_err(|e| format!("{}: {e}", path.display()))?
        .is_file()
    {
        return Err(format!("not a regular input file: {}", path.display()));
    }
    let input = fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !input.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err(format!("not a regular input file: {}", path.display()));
    }
    copy_hashed(input, output)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 85a2c1950337e52cb3b8b4e7d991b8500230e61b01464574b6036cfe9004d4c7 Uses the explicit path or the first regular filesystem entry in the supplied or native PATH.
pub fn resolve_program(
    root: &Path,
    program: &str,
    search: Option<&str>,
) -> Result<PathBuf, String> {
    let root = std::path::absolute(root).map_err(|e| e.to_string())?;
    let error = || format!("executable not found: {program}");
    crate::verified_literals::branch(
        program.contains('/'),
        || {
            let candidate = root.join(program);
            candidate.is_file().then_some(candidate).ok_or_else(error)
        },
        || {
            let path = search
                .map(std::ffi::OsString::from)
                .or_else(|| std::env::var_os("PATH"))
                .ok_or("PATH is missing")?;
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
