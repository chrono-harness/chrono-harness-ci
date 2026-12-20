//! Select sibling inputs from the parent's declared path patterns.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn sibling_name(name: &[u8], suffix: &[u8]) -> (selected: bool)
    ensures selected == (0 < suffix.len() <= name.len()
        && super::cache_action::path_part(name@, name.len() - suffix.len(), suffix@)),
{
    !suffix.is_empty() && suffix.len() <= name.len()
        && super::cache_action::has_part(name, name.len() - suffix.len(), suffix)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod native {
    use super::sibling_name;
    use glob::Pattern;
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::{Component, Path, PathBuf};

    // A repeated star inside a name has the same meaning as a single star.
    // An unmatched opening bracket denotes a literal bracket.
    fn name_pattern(input: &str) -> Result<Pattern, String> {
        let mut chars: Vec<_> = input.chars().collect();
        loop {
            match Pattern::new(&chars.iter().collect::<String>()) {
                Ok(pattern) => return Ok(pattern),
                Err(error) => {
                    let i = error.pos.min(chars.len().saturating_sub(1));
                    if chars[i] == '[' {
                        chars.splice(i..=i, ['[', '[', ']']);
                    } else if let Some(star) = chars.windows(2).position(|w| w == ['*', '*']) {
                        chars.remove(star);
                    } else {
                        return Err(error.to_string());
                    }
                }
            }
        }
    }

    // verus-boundary e331540084d2a4ead8b395011f96167cb5ebf6852038564ca2ae6fb8370d81b3 Exposes successfully read OS directory entries.
    fn entries(dir: &Path) -> impl Iterator<Item = fs::DirEntry> {
        fs::read_dir(dir).into_iter().flatten().flatten()
    }

    // Follow repository aliases with their original spelling. Track ancestors to stop cycles.
    fn expand(
        dir: &Path,
        parts: &[&str],
        root: &Path,
        visited: &mut Vec<PathBuf>,
        parents: &mut BTreeSet<PathBuf>,
    ) -> Result<(), String> {
        let Some((head, tail)) = parts.split_first() else {
            if let Some(parent) = dir.parent() {
                parents.insert(parent.to_owned());
            }
            return Ok(());
        };
        let Ok(real) = dir.canonicalize() else {
            return Ok(());
        };
        if !real.starts_with(root) {
            return Err("input pattern leaves its working directory".into());
        }
        if *head == "**" {
            if dir != Path::new(".") || !tail.is_empty() {
                expand(dir, tail, root, &mut Vec::new(), parents)?;
            }
            if visited.contains(&real) {
                return Ok(());
            }
            visited.push(real);
            for entry in entries(dir) {
                if entry.file_name().as_encoded_bytes().starts_with(b".") {
                    continue;
                }
                let child = entry.path();
                if child.is_dir() {
                    expand(&child, parts, root, visited, parents)?;
                } else if tail.is_empty() {
                    parents.insert(dir.to_owned());
                }
            }
            visited.pop();
        } else if head.contains(['*', '?', '[']) {
            let pattern = name_pattern(head)?;
            for entry in entries(dir) {
                let name = entry.file_name();
                let Some(name) = name.to_str() else {
                    continue;
                };
                if (!name.starts_with('.') || head.starts_with('.')) && pattern.matches(name) {
                    expand(&entry.path(), tail, root, &mut Vec::new(), parents)?;
                }
            }
        } else {
            let child = dir.join(head);
            if fs::symlink_metadata(&child).is_ok() {
                expand(&child, tail, root, &mut Vec::new(), parents)?;
            }
        }
        Ok(())
    }

    pub(crate) fn select(suffix: &str, patterns: &[String]) -> Result<Vec<PathBuf>, String> {
        if suffix.is_empty() || suffix.contains(['/', '\0']) {
            return Err("expected a filename suffix".into());
        }
        let root = std::env::current_dir()
            .and_then(fs::canonicalize)
            .map_err(|e| e.to_string())?;
        let mut parents = BTreeSet::new();
        for pattern in patterns {
            if pattern.is_empty() {
                continue;
            }
            let path = Path::new(pattern);
            let absolute = path.is_absolute();
            let path = if absolute {
                path.strip_prefix(&root)
                    .map_err(|_| "input pattern leaves its working directory")?
            } else {
                path
            };
            let mut parts = Vec::new();
            for component in path.components() {
                match component {
                    Component::Normal(name) => {
                        parts.push(name.to_str().ok_or("non-UTF-8 pattern")?)
                    }
                    Component::CurDir => {}
                    Component::ParentDir => parts.push(".."),
                    _ => return Err("expected a working-directory-relative pattern".into()),
                }
            }
            if pattern.ends_with('/') {
                parts.push(".");
            }
            let start = if absolute {
                root.as_path()
            } else {
                Path::new(".")
            };
            expand(start, &parts, &root, &mut Vec::new(), &mut parents)?;
        }
        let mut paths = BTreeSet::new();
        for dir in parents {
            let dir = if dir.as_os_str().is_empty() {
                Path::new(".")
            } else {
                dir.as_path()
            };
            let Ok(real) = dir.canonicalize() else {
                continue;
            };
            if !real.starts_with(&root) {
                return Err("input pattern leaves its working directory".into());
            }
            let parent = dir.strip_prefix(".").unwrap_or(dir);
            for entry in entries(dir) {
                if sibling_name(entry.file_name().as_encoded_bytes(), suffix.as_bytes()) {
                    paths.insert(parent.join(entry.file_name()));
                }
            }
        }
        Ok(paths.into_iter().collect())
    }
}
