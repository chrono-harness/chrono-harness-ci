//! Read local candidate facts and compare the worktree with a Git commit.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn file_mode(symlink: bool, permissions: u32) -> (mode: u32)
    ensures mode == (if symlink { 0o120000u32 } else if permissions & 0o111u32 != 0 { 0o100755u32 } else { 0o100644u32 }),
{
    if symlink { 0o120000 } else if permissions & 0o111 != 0 { 0o100755 } else { 0o100644 }
}

fn supported_index_entry(mode: &str, stage: &str) -> (supported: bool)
    ensures supported == (stage@ == "0"@ && (mode@ == "100644"@ || mode@ == "100755"@ || mode@ == "120000"@)),
{
    str::eq(stage, "0")
        && (str::eq(mode, "100644") || str::eq(mode, "100755")
            || str::eq(mode, "120000"))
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
    use super::{entry_changed, file_mode, supported_index_entry};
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

    fn index_record(record: &str) -> Result<(&str, &str), String> {
        let (tag, entry) = record.split_once(' ').ok_or("invalid Git index tag")?;
        if !matches!(tag, "H" | "M" | "S") {
            return Err(format!("unexpected Git index tag {tag:?}"));
        }
        let (metadata, path) = entry.split_once('\t').ok_or("invalid Git index record")?;
        let mut fields = metadata.split(' ');
        let (Some(mode), Some(oid), Some(stage), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid Git index metadata for {path:?}"));
        };
        if oid.is_empty() || !supported_index_entry(mode, stage) {
            return Err(format!(
                "unsupported Git index mode {mode:?} or stage {stage:?} for {path:?}"
            ));
        }
        Ok((path, mode))
    }

    fn worktree_metadata<'a>(
        root: &Path,
        path: &'a str,
        directories: &mut HashSet<&'a str>,
    ) -> Result<Option<Metadata>, String> {
        for (end, _) in path.match_indices('/') {
            let parent = &path[..end];
            if directories.contains(parent) {
                continue;
            }
            match fs::symlink_metadata(root.join(parent)) {
                Ok(stat) if stat.is_dir() => {
                    directories.insert(parent);
                }
                Ok(stat) if stat.is_symlink() => {
                    return Err(format!(
                        "repository entry {path:?} has a symlink ancestor {parent:?}"
                    ));
                }
                Ok(_) => return Ok(None),
                Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(format!("inspect {parent:?}: {e}")),
            }
        }
        match fs::symlink_metadata(root.join(path)) {
            Ok(stat) => Ok(Some(stat)),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("inspect {path:?}: {e}")),
        }
    }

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
        if !listing.is_empty() && !listing.ends_with('\0') {
            return Err("unterminated Git worktree entry".into());
        }
        let mut paths = HashMap::new();
        for record in listing.split_terminator('\0') {
            let (path, index_mode) = match record.strip_prefix("? ") {
                Some(path) => (path, None),
                None => {
                    let (path, mode) = index_record(record)?;
                    (path, Some(mode))
                }
            };
            if path.split('/').any(|part| matches!(part, "" | "." | "..")) {
                return Err(format!("invalid Git worktree path {path:?}"));
            }
            if paths.insert(path, index_mode).is_some() {
                return Err(format!("duplicate Git worktree entry {path:?}"));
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
                        let (kind, link_target) = if stat.is_symlink() {
                            ("symlink", Some(read_link(&root.join(path))?))
                        } else if stat.is_file() {
                            ("regular", None)
                        } else {
                            return Err(format!("unsupported worktree entry {path:?}"));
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
            let count = if status.starts_with(['R', 'C']) { 2 } else { 1 };
            for _ in 0..count {
                let path = fields.next().ok_or("incomplete Git name-status record")?;
                if seen.insert(path) {
                    paths.push(path.to_owned());
                }
            }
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

    fn candidate_entry(path: &Path, hash: HashObject) -> Result<Option<(u32, Vec<u8>)>, String> {
        let stat = match fs::symlink_metadata(path) {
            Ok(stat) => stat,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("inspect {}: {e}", path.display())),
        };
        let bytes = if stat.is_symlink() {
            read_link(path)?.into_bytes()
        } else if stat.is_file() {
            fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?
        } else {
            return Err(format!("unsupported candidate entry: {}", path.display()));
        };
        let mode = file_mode(stat.is_symlink(), stat.permissions().mode());
        Ok(Some((mode, hash("blob", &bytes))))
    }

    pub(crate) fn worktree_tree(root: &Path, format: &str) -> Result<String, String> {
        let hash: HashObject = match format {
            "sha1" => object_id::<Sha1>,
            "sha256" => object_id::<Sha256>,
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
        let mut manifest = Vec::new();
        let mut visited = HashSet::new();
        for path in &paths {
            if !visited.insert(path.as_str()) {
                continue;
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
        }
        write_manifest(output, &manifest)?;
        Ok(String::new())
    }
}
