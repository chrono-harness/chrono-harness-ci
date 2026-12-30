//! Read local candidate facts and compare the worktree with a Git commit.
#[cfg(verus_keep_ghost)]
use super::path_units::changed_path;
use super::path_units::valid_changed_path;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn path_count(tag:Option<u8>) -> (count:usize)
    ensures count == if tag == Some(82u8) || tag == Some(67u8) { 2int } else { 1int },
{
    if matches!(tag,Some(82 | 67)) { 2 } else { 1 }
}

pub fn supported_tag(tag:&str) -> (ok:bool)
    ensures ok == (tag@ == "H"@ || tag@ == "M"@ || tag@ == "S"@),
{
    tag == "H" || tag == "M" || tag == "S"
}

pub enum Entry { Link, Regular, Unsupported }
pub fn entry_type(link:bool,file:bool) -> (entry:Entry)
    ensures entry == if link { Entry::Link } else if file { Entry::Regular } else { Entry::Unsupported },
{
    if link { Entry::Link } else if file { Entry::Regular } else { Entry::Unsupported }
}

pub fn object_format(format:&str) -> (width:Option<usize>)
    ensures width == if format@ == "sha1"@ { Some(40usize) } else if format@ == "sha256"@ { Some(64usize) } else { None },
{
    if format == "sha1" { Some(40) } else if format == "sha256" { Some(64) } else { None }
}

pub fn file_mode(symlink: bool, permissions: u32) -> (mode: u32)
    ensures mode == (if symlink { 0o120000u32 } else if permissions & 0o111u32 != 0 { 0o100755u32 } else { 0o100644u32 }),
{
    if symlink { 0o120000 } else if permissions & 0o111 != 0 { 0o100755 } else { 0o100644 }
}

/// Borrow leaf names from the listing. Only a directory needs a synthetic sort key.
pub(crate) enum TreeName<'a> { Leaf(&'a [u8], u32), Directory(Vec<u8>) }

fn append_bytes(out: &mut Vec<u8>, bytes: &[u8])
    ensures final(out)@ == old(out)@ + bytes@,
{
    out.extend_from_slice(bytes);
    assert(out@ =~= old(out)@ + bytes@);
}

pub(crate) fn tree_name<'a>(name: &'a str, mode: u32) -> (entry: TreeName<'a>)
    ensures match entry {
        TreeName::Leaf(raw,m) => mode != 0o40000 && m == mode && raw@ == name.spec_bytes(),
        TreeName::Directory(key) => mode == 0o40000 && key@ == name.spec_bytes().push(47u8),
    },
{
    let raw = name.as_bytes();
    if mode != 0o40000 { return TreeName::Leaf(raw,mode); }
    let mut key = Vec::with_capacity(raw.len().saturating_add(1));
    append_bytes(&mut key,raw);
    assert(key@ =~= raw@);
    key.push(47);
    TreeName::Directory(key)
}

pub(crate) fn sort_key<'a>(entry: &'a TreeName<'_>) -> (key: &'a [u8])
    ensures key@ == match *entry {
        TreeName::Leaf(raw,_) => raw@,
        TreeName::Directory(bytes) => bytes@,
    },
{
    match entry {
        TreeName::Leaf(raw,_) => *raw,
        TreeName::Directory(bytes) => bytes.as_slice(),
    }
}

/// Consume the sorted entry. The slash participates in comparison only.
pub(crate) fn append_tree_entry(out: &mut Vec<u8>, entry: TreeName<'_>, id: Vec<u8>)
    requires match entry {
        TreeName::Leaf(_,m) => m == 0o100644 || m == 0o100755 || m == 0o120000,
        TreeName::Directory(key) => key@.len() > 0 && key@.last() == 47u8,
    },
    ensures final(out)@ == (match entry {
        TreeName::Leaf(raw,m) => old(out)@ + (if m == 0o100644 { "100644 ".spec_bytes() }
            else if m == 0o100755 { "100755 ".spec_bytes() }
            else { "120000 ".spec_bytes() }) + raw@,
        TreeName::Directory(key) => old(out)@ + "40000 ".spec_bytes() + key@.drop_last(),
    }).push(0u8) + id@,
{
    match entry {
        TreeName::Leaf(raw,mode) => {
            let prefix = match mode {
                0o120000 => "120000 ",
                0o100755 => "100755 ",
                _ => "100644 ",
            };
            append_bytes(out,prefix.as_bytes());
            append_bytes(out,raw);
        },
        TreeName::Directory(mut key) => {
            append_bytes(out,"40000 ".as_bytes());
            let _ = key.pop();
            out.append(&mut key);
        },
    }
    out.push(0);
    let mut id = id;
    out.append(&mut id);
}

fn supported_index_entry(mode: &str, oid: &str, stage: &str) -> (supported: bool)
    ensures supported == (oid@ != ""@ && stage@ == "0"@ &&
        (mode@ == "100644"@ || mode@ == "100755"@ || mode@ == "120000"@)),
{
    !str::eq(oid, "") && str::eq(stage, "0")
        && (str::eq(mode, "100644") || str::eq(mode, "100755")
            || str::eq(mode, "120000"))
}

pub(crate) enum Parent { Cached, Directory, Link, Absent }

/// A cached directory skips only this lookup, never the remaining ancestors.
pub(crate) fn parent_step<F>(cached: bool, inspect: F) -> (out: Result<Parent, String>)
    where F: FnOnce() -> Result<Option<(bool, bool)>, String>,
    requires !cached ==> inspect.requires(()),
    ensures if cached { out == Ok::<_,String>(Parent::Cached) } else {
        exists|obs:Result<Option<(bool,bool)>,String>| #[trigger] inspect.ensures((),obs)
            && out == match obs {
                Err(e) => Err(e),
                Ok(Some((true,_))) => Ok(Parent::Directory),
                Ok(Some((false,true))) => Ok(Parent::Link),
                _ => Ok(Parent::Absent),
            }
    },
{
    if cached { return Ok(Parent::Cached); }
    let observed = inspect();
    assert(inspect.ensures((),observed));
    match observed {
        Err(e) => Err(e),
        Ok(Some((true,_))) => Ok(Parent::Directory),
        Ok(Some((false,true))) => Ok(Parent::Link),
        _ => Ok(Parent::Absent),
    }
}

pub(crate) enum Record { New, Invalid, Duplicate }

/// Insert only valid paths. A previous untracked entry has a key but no mode.
pub(crate) fn admit_record<'a,F>(path: &[u8], insert: F) -> (out: Record)
    where F: FnOnce() -> Option<Option<&'a str>>,
    requires changed_path(path@) ==> insert.requires(()),
    ensures if !changed_path(path@) { out == Record::Invalid } else {
        exists|old_mode:Option<Option<&'a str>>| #[trigger] insert.ensures((),old_mode)
            && out == if old_mode is Some { Record::Duplicate } else { Record::New }
    },
{
    if !valid_changed_path(path) { return Record::Invalid; }
    let prior = insert();
    assert(insert.ensures((),prior));
    if prior.is_some() { Record::Duplicate } else { Record::New }
}

pub fn entry_changed(base: Option<(u32, &str)>, candidate: Option<(u32, &str)>) -> (changed: bool)
    ensures changed == match (base, candidate) {
        (Some((bm, bi)), Some((cm, ci))) => bm != cm || bi@ != ci@,
        (None, None) => false,
        _ => true,
    },
{
    match (base, candidate) {
        (Some((bm, bi)), Some((cm, ci))) => bm != cm || !str::eq(bi, ci),
        (None, None) => false,
        _ => true,
    }
}

/// Look up the borrowed spelling and own a key only on its first occurrence.
fn first_path(seen: &mut vstd::hash_set::StringHashSet, path: &str) -> (fresh: bool)
    requires old(seen).well_formed(),
    ensures final(seen).well_formed(),
        final(seen)@ == old(seen)@.insert(path@),
        fresh == !old(seen)@.contains(path@),
{
    if seen.contains(path) {
        assert(seen@.insert(path@) =~= seen@);
        return false;
    }
    let key = path.to_owned();
    assert(key@ == path@);
    seen.insert(key)
}

/// One split_terminator field of nonempty input. A final undelimited field is legal.
pub(crate) open spec fn git_field(text: &str, field: &str, tail: &str) -> bool {
    &&& text.spec_bytes().len() > tail.spec_bytes().len()
    &&& !field.spec_bytes().contains(0u8)
    &&& (text.spec_bytes() == field.spec_bytes() && tail.spec_bytes().len() == 0
        || text.spec_bytes() == field.spec_bytes() + seq![0u8] + tail.spec_bytes())
}

// Unread suffix, outstanding endpoints, seen paths, ordered output. Erased in Rust.
#[cfg(verus_keep_ghost)]
pub(crate) type DiffState<'a> = (&'a str, usize, Set<Seq<char>>, Seq<String>);

pub(crate) open spec fn git_step(a: DiffState<'_>, b: DiffState<'_>, field: &str) -> bool {
    &&& git_field(a.0, field, b.0)
    &&& if a.1 == 0 {
        let tag = field.spec_bytes();
        b.1 == (if tag.len() > 0 && (tag[0] == 82 || tag[0] == 67) { 2int } else { 1int })
            && b.2 == a.2 && b.3 == a.3
    } else {
        b.1 + 1 == a.1 && b.2 == a.2.insert(field@)
            && (if a.2.contains(field@) { b.3 == a.3 } else {
                b.3.len() == a.3.len()+1 && b.3.drop_last() == a.3 && b.3.last()@ == field@
            })
    }
}

pub(crate) open spec fn git_advanced(a: DiffState<'_>, b: DiffState<'_>) -> bool {
    exists|s:&str| #[trigger] git_step(a,b,s)
}

pub(crate) open spec fn git_prefix(input: &str, trace: Seq<DiffState<'_>>) -> bool {
    &&& trace.len() > 0
    &&& trace[0] == (input, 0usize, Set::<Seq<char>>::empty(), Seq::<String>::empty())
    &&& forall|j:int| 0 <= j && j+1 < trace.len() ==>
        #[trigger] git_advanced(trace[j], trace[j+1])
}

pub(crate) open spec fn git_end(
    input: &str, trace: Seq<DiffState<'_>>, out: Result<Vec<String>, &'static str>,
) -> bool {
    &&& git_prefix(input, trace)
    &&& trace.last().0.spec_bytes().len() == 0
    &&& if trace.last().1 == 0 {
        out matches Ok(paths) && paths@ == trace.last().3
    } else {
        out matches Err(e) && e@ == "incomplete Git name-status record"@
    }
}

/// Consume a single field at a time. Even a repeated endpoint consumes its slot.
pub(crate) fn diff_paths<'a, F>(input: &'a str, split: F) -> (out: Result<Vec<String>, &'static str>)
    where F: Fn(&'a str) -> (&'a str, &'a str),
    requires
        forall|s:&'a str| s.spec_bytes().len() > 0 ==> #[trigger] split.requires((s,)),
        forall|s:&'a str, f:&'a str, tail:&'a str| s.spec_bytes().len() > 0
            && #[trigger] split.ensures((s,), (f,tail)) ==> git_field(s,f,tail),
    ensures exists|trace:Seq<DiffState<'a>>| #[trigger] git_end(input,trace,out),
{
    let mut rest = input;
    let mut need = 0usize;
    let mut seen = vstd::hash_set::StringHashSet::new();
    let mut paths = Vec::<String>::new();
    assert(seen@ == Set::<Seq<char>>::empty());
    let ghost mut trace = seq![(rest,need,seen@,paths@)];
    assert(git_prefix(input,trace));
    while rest.as_bytes().len() > 0
        invariant
            git_prefix(input,trace),
            trace.last() == (rest,need,seen@,paths@),
            seen.well_formed(),
            forall|s:&'a str| s.spec_bytes().len() > 0 ==> #[trigger] split.requires((s,)),
            forall|s:&'a str, f:&'a str, tail:&'a str| s.spec_bytes().len() > 0
                && #[trigger] split.ensures((s,), (f,tail)) ==> git_field(s,f,tail),
        decreases rest.spec_bytes().len(),
    {
        let (field, tail) = split(rest);
        assert(split.ensures((rest,), (field,tail)));
        assert(git_field(rest,field,tail));
        if need == 0 {
            let tag = field.as_bytes();
            need = path_count(if tag.len() == 0 { None } else { Some(tag[0]) });
        } else {
            if first_path(&mut seen, field) {
                let owned = field.to_owned();
                assert(owned@ == field@);
                paths.push(owned);
                assert(paths@.drop_last() =~= trace.last().3);
            }
            need -= 1;
        }
        proof {
            let next = (tail,need,seen@,paths@);
            assert(git_step(trace.last(),next,field));
            let longer = trace.push(next);
            assert forall|j:int| 0 <= j && j+1 < longer.len() implies
                #[trigger] git_advanced(longer[j],longer[j+1]) by {
                if j+1 < trace.len() {
                    assert(git_advanced(trace[j],trace[j+1]));
                } else {
                    assert(git_step(longer[j],longer[j+1],field));
                }
            }
            trace = longer;
        }
        rest = tail;
    }
    let result = if need == 0 { Ok(paths) } else { Err("incomplete Git name-status record") };
    assert(git_end(input,trace,result));
    result
}

#[verifier::prophetic]
pub(crate) open spec fn compared_path<'a,'b,B: FnOnce(&'a str) -> Option<(u32,&'b str)>>(
    path: &'a str, base: B, disk: Option<(u32,String)>, out: Result<bool,String>,
) -> bool {
    exists|old_entry:Option<(u32,&'b str)>| #[trigger] base.ensures((path,),old_entry)
        && out == Ok::<bool,String>(match (old_entry,disk) {
            (Some((bm,bi)),Some((cm,ci))) => bm != cm || bi@ != ci@,
            (None,None) => false,
            _ => true,
        })
}

/// A duplicate does not need any observations. A first, unlisted path can be a deletion.
pub(crate) fn first_change<'a,'b,P,R,B>(
    visited: &mut vstd::hash_set::StringHashSet, path: &'a str, listed: P, read: R, base: B,
) -> (out: Result<bool,String>)
    where P: FnOnce(&'a str) -> bool, R: FnOnce(&'a str) -> Result<Option<(u32,String)>,String>,
        B: FnOnce(&'a str) -> Option<(u32,&'b str)>,
    requires
        old(visited).well_formed(),
        !old(visited)@.contains(path@) ==> listed.requires((path,)),
        !old(visited)@.contains(path@) && listed.ensures((path,),true) ==>
            read.requires((path,)),
        !old(visited)@.contains(path@) && listed.ensures((path,),false) ==>
            base.requires((path,)),
        forall|d:Option<(u32,String)>| !old(visited)@.contains(path@)
            && listed.ensures((path,),true) && #[trigger] read.ensures((path,),Ok(d))
            ==> base.requires((path,)),
    ensures
        final(visited).well_formed(),
        final(visited)@ == old(visited)@.insert(path@),
        if old(visited)@.contains(path@) { out == Ok::<bool,String>(false) } else {
            (listed.ensures((path,),false) && compared_path(path,base,None,out))
            || (listed.ensures((path,),true) &&
                exists|obs:Result<Option<(u32,String)>,String>|
                    #[trigger] read.ensures((path,),obs) && match obs {
                        Err(e) => out == Err::<bool,String>(e),
                        Ok(d) => compared_path(path,base,d,out),
                    })
        },
{
    if !first_path(visited, path) { return Ok(false); }
    let present = listed(path);
    assert(listed.ensures((path,),present));
    let disk = if present {
        let obs = read(path);
        assert(read.ensures((path,),obs));
        match obs {
            Err(e) => return Err(e),
            Ok(d) => {
                assert(read.ensures((path,),Ok(d)));
                d
            }
        }
    } else { None };
    let original = base(path);
    assert(base.ensures((path,),original));
    let current = match &disk {
        Some((mode,id)) => Some((*mode,id.as_str())),
        None => None,
    };
    let changed = entry_changed(original,current);
    assert(compared_path(path,base,disk,Ok(changed)));
    Ok(changed)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    changed_paths, worktree_inventory, worktree_tree, write_manifest, write_worktree_paths,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Entry, entry_type, file_mode, supported_index_entry};
    use super::{Parent, Record, admit_record, parent_step};
    use crate::path_units::{manifest_read, manifest_shape};
    use crate::verified_literals::visit;
    use serde::Serialize;
    use sha1::Sha1;
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, HashMap, HashSet},
        fmt::Write,
        fs::{self, Metadata},
        io::ErrorKind,
        os::unix::fs::PermissionsExt,
        path::Path,
    };

    use crate::event_git::git_text as git;

    #[derive(Serialize)]
    struct WorktreeEntry<'a> {
        path: &'a str,
        index_mode: Option<&'a str>,
        kind: &'static str,
        effective_mode: Option<String>,
        link_target: Option<String>,
    }

    // verus-boundary 34aa9ef15fd1c35362dfb41e16599bda67f2fba62f159d28c31f86518d20c2c4 Decodes Git index records using supported_tag and supported_index_entry.
    fn index_record(record: &str) -> Result<(&str, &str), String> {
        let (tag, entry) = record.split_once(' ').ok_or("invalid Git index tag")?;
        if !super::supported_tag(tag) {
            return Err(format!("unexpected Git index tag {tag:?}"));
        }
        let (metadata, path) = entry.split_once('\t').ok_or("invalid Git index record")?;
        let mut fields = metadata.split(' ');
        let (Some(mode), Some(oid), Some(stage), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid Git index metadata for {path:?}"));
        };
        if !supported_index_entry(mode, oid, stage) {
            return Err(format!(
                "unsupported Git index mode {mode:?} or stage {stage:?} for {path:?}"
            ));
        }
        Ok((path, mode))
    }

    // verus-boundary f9b3b0d5d6f4350570d5f4c8289bdf6ff57c27e79b4f58c078fd40ca82a54c45 Supplies cached directory membership and lstat facts to parent_step and reads the leaf via manifest_read.
    fn worktree_metadata<'a>(
        root: &Path,
        path: &'a str,
        directories: &mut HashSet<&'a str>,
    ) -> Result<Option<Metadata>, String> {
        let inspect = |name: &str| {
            let read = fs::symlink_metadata(root.join(name))
                .map_err(|e| (e.kind() == ErrorKind::NotFound, e));
            manifest_read(read).map_err(|e| format!("inspect {name:?}: {e}"))
        };
        for (end, _) in path.match_indices('/') {
            let parent = &path[..end];
            match parent_step(directories.contains(parent), || {
                Ok(inspect(parent)?.map(|stat| (stat.is_dir(), stat.is_symlink())))
            })? {
                Parent::Cached => continue,
                Parent::Directory => {
                    directories.insert(parent);
                }
                Parent::Link => {
                    return Err(format!(
                        "repository entry {path:?} has a symlink ancestor {parent:?}"
                    ));
                }
                Parent::Absent => return Ok(None),
            }
        }
        inspect(path)
    }

    // verus-boundary 6be8ab27263f0e95a94fd3d438dfa8b544fcd2eb9b2c120cbcd28a5a07bd602e Supplies Git records and prior map slots to admit_record, sorts UTF-16 paths and serializes disk observations.
    pub(crate) fn worktree_inventory(cwd: &Path) -> Result<String, String> {
        let top = git(cwd, &["rev-parse", "--show-toplevel"])?;
        let root = Path::new(top.strip_suffix('\n').ok_or("invalid Git worktree root")?);
        if !root.is_absolute() {
            return Err("expected an absolute Git worktree root".into());
        }
        // Tagged records distinguish untracked names from index metadata even
        // when the name itself contains tabs or starts with mode-like text.
        let listing = git(
            root,
            &[
                "ls-files",
                "-t",
                "--stage",
                "--cached",
                "--others",
                "--exclude-standard",
                "-z",
            ],
        )?;
        manifest_shape(listing.as_bytes()).map_err(|_| "unterminated Git worktree entry")?;
        let mut paths = HashMap::new();
        for record in listing.split_terminator('\0') {
            let (path, index_mode) = match record.strip_prefix("? ") {
                Some(path) => (path, None),
                None => {
                    let (path, mode) = index_record(record)?;
                    (path, Some(mode))
                }
            };
            match admit_record(path.as_bytes(), || paths.insert(path, index_mode)) {
                Record::New => {}
                Record::Invalid => return Err(format!("invalid Git worktree path {path:?}")),
                Record::Duplicate => {
                    return Err(format!("duplicate Git worktree entry {path:?}"));
                }
            }
        }
        let mut paths: Vec<_> = paths.into_iter().collect();
        // Match .NET StringComparer.Ordinal, including supplementary characters.
        paths.sort_unstable_by(|(left, _), (right, _)| {
            left.encode_utf16().cmp(right.encode_utf16())
        });
        let mut directories = HashSet::new();
        let mut entries = Vec::with_capacity(paths.len());
        for (path, index_mode) in paths {
            let (kind, effective_mode, link_target) =
                match worktree_metadata(root, path, &mut directories)? {
                    None => ("absent", None, None),
                    Some(stat) => {
                        let (kind, link_target) =
                            match entry_type(stat.is_symlink(), stat.is_file()) {
                                Entry::Link => ("symlink", Some(read_link(&root.join(path))?)),
                                Entry::Regular => ("regular", None),
                                Entry::Unsupported => {
                                    return Err(format!("unsupported worktree entry {path:?}"));
                                }
                            };
                        let mode = file_mode(stat.is_symlink(), stat.permissions().mode());
                        (kind, Some(format!("{mode:o}")), link_target)
                    }
                };
            entries.push(WorktreeEntry {
                path,
                index_mode,
                kind,
                effective_mode,
                link_target,
            });
        }
        serde_json::to_string(&entries).map_err(|e| e.to_string())
    }

    // verus-boundary cb0c5d99ac51da106cf55dc6da366d6afde2cf857bdbcde5121ed9d5cc3cf51a Supplies Git name-status text and the first NUL split of each remaining suffix to diff_paths.
    pub(crate) fn changed_paths(
        root: &Path,
        base: &str,
        head: Option<&str>,
    ) -> Result<Vec<String>, String> {
        let mut args = vec![
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--name-status",
            "-z",
            "--find-renames",
            base,
        ];
        args.extend(head);
        args.push("--");
        let changes = git(root, &args)?;
        super::diff_paths(&changes, |s| s.split_once('\0').unwrap_or((s, "")))
            .map_err(str::to_owned)
    }

    type HashObject = fn(&str, &[u8]) -> Vec<u8>;

    // verus-boundary a4fff481c2942fa2a8dbb31076fc63b9b6b6e71697ce01f655bdce3f9cad4917 Feeds a Git object header and content to the selected digest implementation.
    fn object_id<D: Digest>(kind: &str, bytes: &[u8]) -> Vec<u8> {
        let mut hasher = D::new();
        hasher.update(format!("{kind} {}\0", bytes.len()));
        hasher.update(bytes);
        hasher.finalize().to_vec()
    }

    // verus-boundary d66554bde892bc0d879d566b4cd9187843ff5fb73a43a32c52d8c8a75f474e09 Formats each object digest byte with the native hexadecimal writer.
    fn hex_id(bytes: &[u8]) -> String {
        let mut hex = String::with_capacity(bytes.len() * 2);
        for byte in bytes {
            write!(&mut hex, "{byte:02x}").expect("writing to a String");
        }
        hex
    }

    // verus-boundary f3581cd8d8d921f18a984326e5f4727e5f89a6c6000a45618860ea473b439a2e Reads OS link bytes and requires a UTF-8 target.
    fn read_link(path: &Path) -> Result<String, String> {
        fs::read_link(path)
            .map_err(|e| format!("read {}: {e}", path.display()))?
            .into_os_string()
            .into_string()
            .map_err(|_| format!("read {}: non-UTF-8 symlink target", path.display()))
    }

    // verus-boundary aab26ee6d064a1c6b72219e0e0b304aa9fdc663720a1416731d85e4f77943979 Reads the file or symlink payload selected by entry_type for the Git object digest.
    fn candidate_entry(path: &Path, hash: HashObject) -> Result<Option<(u32, Vec<u8>)>, String> {
        let read = fs::symlink_metadata(path).map_err(|e| (e.kind() == ErrorKind::NotFound, e));
        let Some(stat) =
            manifest_read(read).map_err(|e| format!("inspect {}: {e}", path.display()))?
        else {
            return Ok(None);
        };
        let bytes = match entry_type(stat.is_symlink(), stat.is_file()) {
            Entry::Link => read_link(path)?.into_bytes(),
            Entry::Regular => {
                fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?
            }
            Entry::Unsupported => {
                return Err(format!("unsupported candidate entry: {}", path.display()));
            }
        };
        let mode = file_mode(stat.is_symlink(), stat.permissions().mode());
        Ok(Some((mode, hash("blob", &bytes))))
    }

    // verus-boundary a2d6aa47cd082f4185574e569a2568c8f5aa7d97e56ba91d240cc821960dbf13 Groups observed paths, sorts by strict keys and hashes the bytes appended by append_tree_entry.
    pub(crate) fn worktree_tree(root: &Path, format: &str) -> Result<String, String> {
        let hash: HashObject = match super::object_format(format) {
            Some(40) => object_id::<Sha1>,
            Some(64) => object_id::<Sha256>,
            _ => return Err("expected Git object format sha1 or sha256".into()),
        };
        let listing = git(
            root,
            &[
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
            ],
        )?;
        let paths: HashSet<_> = listing.split_terminator('\0').collect();
        let mut directories = BTreeMap::new();
        directories.insert("", Vec::new());
        for path in paths {
            if let Some((mode, id)) = candidate_entry(&root.join(path), hash)? {
                let (parent, name) = path.rsplit_once('/').unwrap_or(("", path));
                directories
                    .entry(parent)
                    .or_default()
                    .push((super::tree_name(name, mode), id));
            }
        }
        // Every directory sorts after its own parent, so child IDs arrive before encoding the parent.
        while let Some((path, mut entries)) = directories.pop_last() {
            // Git compares a directory as NAME/ but encodes just NAME in the tree object.
            entries.sort_unstable_by(|left, right| {
                super::sort_key(&left.0).cmp(super::sort_key(&right.0))
            });
            let mut bytes = Vec::new();
            for (name, id) in entries {
                super::append_tree_entry(&mut bytes, name, id);
            }
            let id = hash("tree", &bytes);
            if path.is_empty() {
                return Ok(hex_id(&id));
            }
            let (parent, name) = path.rsplit_once('/').unwrap_or(("", path));
            directories
                .entry(parent)
                .or_default()
                .push((super::tree_name(name, 0o40000), id));
        }
        unreachable!("root directory is always present")
    }

    // verus-boundary 604adf323fe68a69d528dd3d47d94e723e556ae6b1dd70ac7ba4da8d32b93875 Serializes NUL-separated path bytes and writes the native manifest.
    pub(crate) fn write_manifest(file: &Path, paths: &[String]) -> Result<(), String> {
        let mut bytes = Vec::new();
        for path in paths {
            bytes.extend_from_slice(path.as_bytes());
            bytes.push(0);
        }
        fs::write(file, bytes).map_err(|e| format!("write {}: {e}", file.display()))
    }

    // verus-boundary 7d3a69e932d3eacdd5369d5d9ade319246aa4ffb0d12d1ee21e754e7b2ba036c Assembles paths, supplies candidate, disk and baseline observations to first_change and writes the selected paths.
    pub(crate) fn write_worktree_paths(
        root: &Path,
        revision: &str,
        output: &Path,
    ) -> Result<String, String> {
        let commit = git(
            root,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{revision}^{{commit}}"),
            ],
        )?;
        let base = commit.trim_end();
        let hash: HashObject = match base.len() {
            40 => object_id::<Sha1>,
            64 => object_id::<Sha256>,
            _ => return Err("unsupported Git object format".into()),
        };
        let mut paths = changed_paths(root, base, None)?;
        let tracked = git(root, &["ls-files", "--cached", "-z"])?;
        let others = git(root, &["ls-files", "--others", "--exclude-standard", "-z"])?;
        let candidate: HashSet<&str> = tracked
            .split_terminator('\0')
            .chain(others.split_terminator('\0'))
            .collect();
        let tree = git(root, &["ls-tree", "-r", "-z", base])?;
        let mut baseline = HashMap::new();
        // Preserve Git order: first diff endpoints, then ordinary untracked paths, then
        // comparison-tree paths missing from the candidate index and worktree.
        paths.extend(others.split_terminator('\0').map(str::to_owned));
        for entry in tree.split_terminator('\0') {
            let (header, path) = entry.split_once('\t').ok_or("missing path in Git tree")?;
            let mut fields = header.split_ascii_whitespace();
            let mode = u32::from_str_radix(fields.next().ok_or("missing tree mode")?, 8)
                .map_err(|e| e.to_string())?;
            let id = fields.nth(1).ok_or("missing tree object")?;
            baseline.insert(path, (mode, id));
            if !candidate.contains(path) {
                paths.push(path.to_owned());
            }
        }
        let (manifest, _) = visit(
            (Vec::new(), vstd::hash_set::StringHashSet::new()),
            paths.len(),
            |(mut manifest, mut visited), i| {
                let path = &paths[i];
                if super::first_change(
                    &mut visited,
                    path.as_str(),
                    |p| candidate.contains(p),
                    |p| {
                        let entry = candidate_entry(&root.join(p), hash)?;
                        Ok(entry.map(|(mode, id)| (mode, hex_id(&id))))
                    },
                    |p| baseline.get(p).copied(),
                )? {
                    manifest.push(path.clone());
                }
                Ok::<_, String>((manifest, visited))
            },
        )?;
        write_manifest(output, &manifest)?;
        Ok(String::new())
    }
}
