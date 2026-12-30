//! Read local candidate facts and compare the worktree with a Git commit.
#[cfg(verus_keep_ghost)]
use super::path_units::changed_path;
use super::path_units::valid_changed_path;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    changed_paths, worktree_inventory, worktree_tree, write_manifest, write_worktree_paths,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Entry, entry_changed, entry_type, file_mode, supported_index_entry};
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

    // verus-boundary 7580f8c310f7cd86ba60001e5dff7e6fef791233e8aeac7b0863fa575262ad2e Decodes Git name-status output with path_count and visit retaining both endpoints for copies and renames.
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
        let mut fields = changes.split_terminator('\0');
        let mut seen = HashSet::new();
        let mut paths = Vec::new();
        while let Some(status) = fields.next() {
            let count = super::path_count(status.as_bytes().first().copied());
            visit(
                (&mut fields, &mut seen, &mut paths),
                count,
                |(fields, seen, paths), _| {
                    let path = fields.next().ok_or("incomplete Git name-status record")?;
                    if seen.insert(path) {
                        paths.push(path.to_owned());
                    }
                    Ok::<_, String>((fields, seen, paths))
                },
            )?;
        }
        Ok(paths)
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

    // verus-boundary f755f143c489bc1c65da8dba6eacd961cbf29dda9761e866c31098819c51fb3c Encodes sorted Git tree entries with the digest selected by object_format.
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
                    .push((name.to_owned(), mode, id));
            }
        }
        // Every directory sorts after its own parent, so child IDs arrive before encoding the parent.
        while let Some((path, mut entries)) = directories.pop_last() {
            // Git compares a directory as NAME/ but encodes just NAME in the tree object.
            entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            let mut bytes = Vec::new();
            for (name, mode, id) in entries {
                bytes.extend_from_slice(format!("{mode:o} ").as_bytes());
                bytes.extend_from_slice(name.trim_end_matches('/').as_bytes());
                bytes.push(0);
                bytes.extend_from_slice(&id);
            }
            let id = hash("tree", &bytes);
            if path.is_empty() {
                return Ok(hex_id(&id));
            }
            let (parent, name) = path.rsplit_once('/').unwrap_or(("", path));
            directories
                .entry(parent)
                .or_default()
                .push((format!("{name}/"), 0o40000, id));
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

    // verus-boundary fad77f3a9f736302b394778fc9fc857865d1fa8119f594e2d8056427aacdf8eb Visits the combined index, other and baseline paths and serializes those selected by entry_changed.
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
            (Vec::new(), HashSet::new()),
            paths.len(),
            |(mut manifest, mut visited), i| {
                let path = &paths[i];
                if !visited.insert(path.as_str()) {
                    return Ok::<_, String>((manifest, visited));
                }
                let on_disk = if candidate.contains(path.as_str()) {
                    candidate_entry(&root.join(path), hash)?.map(|(mode, id)| (mode, hex_id(&id)))
                } else {
                    None
                };
                if entry_changed(
                    baseline.get(path.as_str()).copied(),
                    on_disk.as_ref().map(|(mode, id)| (*mode, id.as_str())),
                ) {
                    manifest.push(path.clone());
                }
                Ok((manifest, visited))
            },
        )?;
        write_manifest(output, &manifest)?;
        Ok(String::new())
    }
}
