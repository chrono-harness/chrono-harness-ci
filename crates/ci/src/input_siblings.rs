//! Select sibling inputs from the parent's declared path patterns.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn recursive_path(inside:bool, at_root:bool, has_tail:bool, visited:bool)
    -> (steps:Result<(bool,bool), &'static str>)
    ensures steps.is_ok() == inside,
        inside ==> steps == Ok::<(bool,bool),&str>((!at_root || has_tail, !visited)),
{
    if !inside { return Err("input pattern leaves its working directory"); }
    Ok((!at_root || has_tail, !visited))
}

pub fn visible_match(hidden:bool, explicit:bool, matched:bool) -> (keep:bool)
    ensures keep == (matched && (hidden ==> explicit)),
{
    matched && (!hidden || explicit)
}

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
    // verus-boundary d3b1152e51297154d9e8a9f71c5c106b9e471f3d545cfb7935ac04c2e4989daf Adapts glob syntax errors by escaping unmatched brackets and collapsing adjacent stars at native pattern offsets.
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
    // verus-boundary a14105e62cc2c115adbff41811ad7b76ac57961998632974014aa6a1405d440c Walks directory entries with native glob and canonical path observations constrained by recursive_path and visible_match.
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
        let recursive = *head == "**";
        let (advance, descend) = super::recursive_path(
            real.starts_with(root),
            dir == Path::new("."),
            !tail.is_empty(),
            recursive && visited.contains(&real),
        )?;
        if recursive {
            if advance {
                expand(dir, tail, root, &mut Vec::new(), parents)?;
            }
            if !descend {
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
                if super::visible_match(
                    name.starts_with('.'),
                    head.starts_with('.'),
                    pattern.matches(name),
                ) {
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

    // verus-boundary c4b620f85dcdf434b979a3d4d4d980f5429d3f53303118b6fea200eac53b626a Resolves pattern roots, checks canonical parents and deduplicates paths admitted by sibling_name.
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
