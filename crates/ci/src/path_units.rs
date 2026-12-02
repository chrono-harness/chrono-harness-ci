//! Select one named job from its registered whole-path include and exclude patterns.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn selects_path(matches: &[(bool, bool)]) -> (hit: bool)
    ensures hit == (exists|i: int| 0 <= i < matches.len()
        && #[trigger] matches@[i].0 && !matches@[i].1),
{
    let mut i = 0;
    while i < matches.len()
        invariant i <= matches.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] matches@[j].0 && !matches@[j].1),
        decreases matches.len() - i,
    {
        if matches[i].0 && !matches[i].1 { return true; }
        i += 1;
    }
    false
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use regex::{RegexSet, RegexSetBuilder};
    use std::collections::{BTreeMap, BTreeSet};
    fn patterns(lines: &[String], exclude: bool) -> Result<RegexSet, String> {
        let mut expressions = Vec::new();
        for line in lines.iter().filter(|line| line.starts_with('!') == exclude) {
            let pattern = line.strip_prefix('!').unwrap_or(line);
            if pattern.is_empty()
                || pattern == "!"
                || pattern
                    .chars()
                    .any(|ch| ch.is_ascii_control() || "[]{}()|\\@".contains(ch))
            {
                return Err(format!("unsupported CI pattern {line:?}").into());
            }
            let mut expression = String::from(r"\A");
            for ch in pattern.chars() {
                match ch {
                    '*' => expression.push_str(".*"),
                    '?' => expression.push('.'),
                    literal => expression.push_str(&regex::escape(&literal.to_string())),
                }
            }
            expression.push_str(r"\z");
            expressions.push(expression);
        }
        RegexSetBuilder::new(expressions)
            .dot_matches_new_line(true)
            .build()
            .map_err(|e| e.to_string())
    }

    pub(crate) struct PathScope {
        includes: RegexSet,
        excludes: RegexSet,
    }

    impl PathScope {
        pub(crate) fn from_lines(lines: &[String]) -> Result<Self, String> {
            if !lines.iter().any(|line| !line.starts_with('!')) {
                return Err("path scope has no include".into());
            }
            Ok(Self {
                includes: patterns(lines, false)?,
                excludes: patterns(lines, true)?,
            })
        }

        pub(crate) fn selects(&self, bytes: &[u8]) -> Result<bool, String> {
            let observations: Vec<_> = changed_paths(bytes)?
                .into_iter()
                .map(|path| (self.includes.is_match(path), self.excludes.is_match(path)))
                .collect();
            Ok(super::selects_path(&observations))
        }
    }

    fn unit_patterns(rules: &[String], unit: &str) -> Result<PathScope, String> {
        let mut sections = BTreeMap::new();
        let mut current = None;
        for line in rules
            .iter()
            // Each JSON string may contain several section or pattern lines.
            .flat_map(|line| {
                line.split([
                    '\n', '\r', '\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}',
                    '\u{2028}', '\u{2029}',
                ])
            })
            .map(|line| line.trim_matches(|ch: char| ch.is_whitespace() || ch == '\u{1f}'))
        {
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if line.starts_with('[') {
                let name = line
                    .strip_prefix('[')
                    .and_then(|s| s.strip_suffix(']'))
                    .ok_or("invalid section")?;
                if name != "*"
                    && !name.split('-').all(|part| {
                        !part.is_empty()
                            && part
                                .bytes()
                                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
                    })
                {
                    return Err(format!("invalid section {line:?}").into());
                }
                if sections.insert(name, BTreeSet::new()).is_some() {
                    return Err(format!("duplicate section {name}").into());
                }
                current = Some(name);
            } else if !sections
                .get_mut(current.ok_or("pattern before section")?)
                .unwrap()
                .insert(line.to_owned())
            {
                return Err(format!("duplicate pattern {line:?}").into());
            }
        }
        let shared = sections.remove("*").unwrap_or_default();
        if shared.iter().any(|line| line.starts_with('!')) {
            return Err("shared exclusions are unsupported".into());
        }
        let mut rules = sections
            .remove(unit)
            .ok_or_else(|| format!("unknown path unit {unit:?}"))?;
        rules.extend(shared);
        if !rules.iter().any(|line| !line.starts_with('!')) {
            return Err(format!("unit {unit:?} has no include"));
        }
        let lines: Vec<_> = rules.into_iter().collect();
        PathScope::from_lines(&lines)
    }

    fn changed_paths(bytes: &[u8]) -> Result<Vec<&str>, String> {
        if bytes.is_empty() {
            return Ok(Vec::new());
        }
        let list = std::str::from_utf8(
            bytes
                .strip_suffix(&[0])
                .ok_or("unterminated changed path list")?,
        )
        .map_err(|e| e.to_string())?;
        let paths: Vec<_> = list.split('\0').collect();
        if paths
            .iter()
            .any(|path| path.split('/').any(|part| matches!(part, "" | "." | "..")))
        {
            return Err("invalid relative changed path".into());
        }
        Ok(paths)
    }

    pub(super) fn select(unit: &str, manifest: &str) -> Result<String, String> {
        let rules: Vec<String> =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let scope = unit_patterns(&rules, unit)?;
        let bytes = std::fs::read(manifest).map_err(|e| e.to_string())?;
        Ok(scope.selects(&bytes)?.to_string())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::PathScope;

#[cfg(not(verus_keep_ghost))]
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let [_, unit, manifest] = args else {
        return Err(
            "usage: select-path-unit UNIT CHANGED_PATHS (read pattern lines as JSON on stdin)"
                .into(),
        );
    };
    native::select(unit, manifest)
}
