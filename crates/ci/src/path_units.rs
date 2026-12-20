//! Select registered jobs from their whole-path include and exclude patterns.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn valid_changed_component(part: &[u8]) -> (valid: bool)
    ensures valid == (part@.len() > 0
        && !(part@.len() == 1 && part@[0] == 46)
        && !(part@.len() == 2 && part@[0] == 46 && part@[1] == 46)),
{
    !part.is_empty()
        && !(part.len() == 1 && part[0] == 46)
        && !(part.len() == 2 && part[0] == 46 && part[1] == 46)
}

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
    use serde::Serializer;
    use std::collections::BTreeSet;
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

        // verus-boundary 4974a1b87bcf32691d45bace57679650dbe43b8c572b98868afd06726d495336 Decodes the raw Git paths for the registered path selector.
        pub(crate) fn selects(&self, bytes: &[u8]) -> Result<bool, String> {
            Ok(self.selects_paths(&changed_paths(bytes)?))
        }

        // verus-boundary aa3c820b1a35b47814a6437e8a087929c28ed438e78003853f50e3fb1dddd988 Supplies include and exclude glob matches to selects_path.
        fn selects_paths(&self, paths: &[&str]) -> bool {
            let observations: Vec<_> = paths
                .iter()
                .map(|path| (self.includes.is_match(path), self.excludes.is_match(path)))
                .collect();
            super::selects_path(&observations)
        }
    }

    struct Registration<'a> {
        shared: BTreeSet<String>,
        units: Vec<(&'a str, BTreeSet<String>)>,
    }

    fn registration(rules: &[String]) -> Result<Registration<'_>, String> {
        let mut sections = Vec::new();
        let mut names = BTreeSet::new();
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
                if !names.insert(name) {
                    return Err(format!("duplicate section {name}").into());
                }
                sections.push((name, BTreeSet::new()));
            } else {
                let (_, patterns) = sections.last_mut().ok_or("pattern before section")?;
                if !patterns.insert(line.to_owned()) {
                    return Err(format!("duplicate pattern {line:?}"));
                }
            }
        }
        let shared = sections
            .iter()
            .position(|(name, _)| *name == "*")
            .map(|i| sections.remove(i).1)
            .unwrap_or_default();
        if shared.iter().any(|line| line.starts_with('!')) {
            return Err("shared exclusions are unsupported".into());
        }
        if sections.is_empty() {
            return Err("no registered path unit".into());
        }
        Ok(Registration {
            shared,
            units: sections,
        })
    }

    // verus-boundary 3b750c7d16db2b2716beea5f06316e544a9421930ff2a12440e8da5d9f45d355 Passes shared and local patterns to the native glob compiler.
    fn scope(
        shared: &BTreeSet<String>,
        mut patterns: BTreeSet<String>,
    ) -> Result<PathScope, String> {
        patterns.extend(shared.iter().cloned());
        let lines: Vec<_> = patterns.into_iter().collect();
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
        if paths.iter().any(|path| {
            !path
                .split('/')
                .all(|part| super::valid_changed_component(part.as_bytes()))
        }) {
            return Err("invalid relative changed path".into());
        }
        Ok(paths)
    }

    pub(super) fn read_manifest(manifest: &str) -> Result<String, String> {
        match std::fs::read(manifest) {
            Ok(bytes) => serde_json::to_string(&changed_paths(&bytes)?).map_err(|e| e.to_string()),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok("null".into()),
            Err(error) => Err(format!("{manifest}: {error}")),
        }
    }

    pub(super) fn select(unit: Option<&str>, manifest: &str) -> Result<String, String> {
        let rules: Vec<String> =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let registered = registration(&rules)?;
        let bytes = std::fs::read(manifest).map_err(|e| e.to_string())?;
        let paths = changed_paths(&bytes)?;
        if let Some(unit) = unit {
            let (_, patterns) = registered
                .units
                .into_iter()
                .find(|(name, _)| *name == unit)
                .ok_or_else(|| format!("unknown path unit {unit:?}"))?;
            return Ok(scope(&registered.shared, patterns)?
                .selects_paths(&paths)
                .to_string());
        }

        let mut hits = Vec::with_capacity(registered.units.len());
        for (name, patterns) in registered.units {
            let selected = scope(&registered.shared, patterns)?.selects_paths(&paths);
            hits.push((name, selected));
        }
        let mut output = Vec::new();
        serde_json::Serializer::new(&mut output)
            .collect_map(hits)
            .map_err(|e| e.to_string())?;
        String::from_utf8(output).map_err(|e| e.to_string())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::PathScope;

#[cfg(not(verus_keep_ghost))]
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    match args {
        [op, manifest] if op == "read-changed-paths" => native::read_manifest(manifest),
        [op, ..] if op == "read-changed-paths" => Err("usage: read-changed-paths CHANGED_PATHS".into()),
        [op, unit, manifest] if op == "select-path-unit" => native::select(Some(unit), manifest),
        [op, manifest] if op == "select-path-units" => native::select(None, manifest),
        _ => Err("usage: select-path-unit UNIT CHANGED_PATHS or select-path-units CHANGED_PATHS (read pattern lines as JSON on stdin)".into()),
    }
}
