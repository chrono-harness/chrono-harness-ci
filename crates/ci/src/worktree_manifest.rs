//! Compare a Git commit with the local candidate, including ordinary untracked paths.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
use vstd::contrib::exec_spec::ExecSpecEq;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn file_mode(symlink: bool, permissions: u32) -> (mode: u32)
    ensures mode == (if symlink { 0o120000u32 } else if permissions & 0o111u32 != 0 { 0o100755u32 } else { 0o100644u32 }),
{
    if symlink { 0o120000 } else if permissions & 0o111 != 0 { 0o100755 } else { 0o100644 }
}

pub fn entry_changed(base: Option<(u32, &str)>, candidate: Option<(u32, &str)>) -> (changed: bool)
    ensures changed == match (base, candidate) {
        (Some((bm, bi)), Some((cm, ci))) => bm != cm || bi@ != ci@,
        (None, None) => false,
        _ => true,
    },
{
    match (base, candidate) {
        (Some((bm, bi)), Some((cm, ci))) => bm != cm || !<&str>::exec_eq(bi, ci),
        (None, None) => false,
        _ => true,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{changed_paths, worktree_tree, write_manifest, write_worktree_paths};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{entry_changed, file_mode};
    use sha1::Sha1;
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, HashMap, HashSet},
        fmt::Write,
        fs,
        io::ErrorKind,
        os::unix::fs::PermissionsExt,
        path::Path,
    };

    use crate::event_git::git_text as git;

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

    fn object_id<D: Digest>(kind: &str, bytes: &[u8]) -> Vec<u8> {
        let mut hasher = D::new();
        hasher.update(format!("{kind} {}\0", bytes.len()));
        hasher.update(bytes);
        hasher.finalize().to_vec()
    }

    fn hex_id(bytes: &[u8]) -> String {
        let mut hex = String::with_capacity(bytes.len() * 2);
        for byte in bytes {
            write!(&mut hex, "{byte:02x}").expect("writing to a String");
        }
        hex
    }

    fn candidate_entry(path: &Path, hash: HashObject) -> Result<Option<(u32, Vec<u8>)>, String> {
        let stat = match fs::symlink_metadata(path) {
            Ok(stat) => stat,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("inspect {}: {e}", path.display())),
        };
        let content = if stat.is_symlink() {
            fs::read_link(path).and_then(|target| {
                target
                    .to_str()
                    .map(|text| text.as_bytes().to_vec())
                    .ok_or_else(|| {
                        std::io::Error::new(ErrorKind::InvalidData, "non-UTF-8 symlink target")
                    })
            })
        } else if stat.is_file() {
            fs::read(path)
        } else {
            return Err(format!("unsupported candidate entry: {}", path.display()));
        };
        let bytes = content.map_err(|e| format!("read {}: {e}", path.display()))?;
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
