//! Select registered jobs from their whole-path include and exclude patterns.
#![allow(unexpected_cfgs)]
use super::cache_action::has_part;
#[cfg(verus_keep_ghost)]
use super::cache_action::path_part;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn section(name:&str,valid_parts:bool) -> (ok:bool)
    ensures ok == (name@ == "*"@ || valid_parts),
{
    name == "*" || valid_parts
}

pub(crate) open spec fn negative(line: Seq<char>) -> bool {
    line.len() > 0 && line[0] == '!'
}

fn excluded(line: &str) -> (yes: bool)
    ensures yes == negative(line@),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = line.chars();
    matches!(chars.next(), Some('!'))
}

pub(crate) open spec fn includes(lines: Seq<String>) -> bool {
    exists|i:int| 0 <= i < lines.len() && !#[trigger] negative(lines[i]@)
}

pub(crate) fn has_include(lines: &[String]) -> (yes: bool)
    ensures yes == includes(lines@),
{
    let mut i = 0;
    while i < lines.len()
        invariant i <= lines.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] negative(lines@[j]@),
        decreases lines.len()-i,
    {
        if !excluded(lines[i].as_str()) { return true; }
        i += 1;
    }
    false
}

/// Both passes receive the original rules. No exclusions are needed after a failed include.
pub(crate) fn compile_scope<T,F: Fn(&[String],bool) -> Result<T,String>>(
    lines: &[String], compile: F,
) -> (out: Result<(T,T),String>)
    requires includes(lines@) ==> compile.requires((lines,false)),
        forall|v:T| includes(lines@) && #[trigger] compile.ensures((lines,false),Ok(v))
            ==> compile.requires((lines,true)),
    ensures if !includes(lines@) { out matches Err(e) && e@ == "path scope has no include"@ }
        else {
            (out matches Err(e) && compile.ensures((lines,false),Err(e)))
            || exists|yes:T| #[trigger] compile.ensures((lines,false),Ok(yes)) && match out {
                Err(error) => compile.ensures((lines,true),Err(error)),
                Ok((a,b)) => a == yes && compile.ensures((lines,true),Ok(b)),
            }
        },
{
    if !has_include(lines) { return Err("path scope has no include".to_string()); }
    let yes = compile(lines,false)?;
    let no = compile(lines,true)?;
    Ok((yes,no))
}

pub(crate) open spec fn forbidden(c: char) -> bool {
    (c as int) < 32 || (c as int) == 127 || c == '[' || c == ']' || c == '{' || c == '}'
        || c == '(' || c == ')' || c == '|' || c == '\\' || c == '@'
}

pub(crate) open spec fn supported(line: Seq<char>) -> bool {
    line != ""@ && line != "!"@ && line != "!!"@
        && forall|i:int| 0 <= i < line.len() ==> !#[trigger] forbidden(line[i])
}

// The input still contains its optional marker. A bare "!" after removing it is invalid.
fn pattern(line: &str) -> (ok: bool)
    ensures ok == supported(line@),
{
    if line == "" || line == "!" || line == "!!" { return false; }
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = line.chars();
    let ghost mut i = 0int;
    loop
        invariant line@ != ""@, line@ != "!"@, line@ != "!!"@,
            0 <= i <= line@.len(), chars.remaining() == line@.skip(i),
            forall|j:int| 0 <= j < i ==> !#[trigger] forbidden(line@[j]),
        decreases line@.len()-i,
    {
        let c = match chars.next() { None => return true, Some(c) => c };
        proof { assert(c == line@[i]); line@.lemma_seq_skip_skip(i); }
        if (c as u32) < 32 || (c as u32) == 127 || matches!(c,'['|']'|'{'|'}'|'('|')'|'|'|'\\'|'@') {
            assert(forbidden(line@[i]));
            return false;
        }
        proof { i = i+1; }
    }
}

pub(crate) open spec fn glob_text(pieces: Seq<Seq<char>>) -> Seq<char>
    decreases pieces.len(),
{
    if pieces.len() == 0 { "\\A"@ } else { glob_text(pieces.drop_last()) + pieces.last() }
}

#[verifier::prophetic]
pub(crate) open spec fn fragment<F: Fn(char) -> String>(escape: F, c: char, text: Seq<char>) -> bool {
    if c == '*' { text == ".*"@ }
    else if c == '?' { text == "."@ }
    else { exists|s:String| #[trigger] escape.ensures((c,),s) && text == s@ }
}

/// Skip the other pass, reject malformed rules, and quote literal Unicode scalars with the regex library.
pub(crate) fn expression<F: Fn(char) -> String>(line:&str, exclude:bool, escape:F)
    -> (out:Result<Option<String>,()>)
    requires forall|c:char| escape.requires((c,)),
    ensures if negative(line@) != exclude { out == Ok::<Option<String>,()>(None) }
        else if !supported(line@) { out.is_err() }
        else {
            let body = if exclude { line@.skip(1) } else { line@ };
            out matches Ok(Some(text)) && exists|parts:Seq<Seq<char>>|
                parts.len() == body.len() && text@ == #[trigger] glob_text(parts) + "\\z"@
                && forall|i:int| 0 <= i < body.len() ==> fragment(escape,body[i],#[trigger] parts[i])
        },
{
    if excluded(line) != exclude { return Ok(None); }
    if !pattern(line) { return Err(()); }
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = line.chars();
    if exclude { chars.next(); }
    let ghost body = if exclude { line@.skip(1) } else { line@ };
    let mut text = "\\A".to_string();
    let ghost mut parts = Seq::<Seq<char>>::empty();
    loop
        invariant
            forall|c:char| escape.requires((c,)),
            negative(line@) == exclude, supported(line@),
            body == (if exclude { line@.skip(1) } else { line@ }),
            parts.len() <= body.len(), chars.remaining() == body.skip(parts.len() as int),
            text@ == glob_text(parts),
            forall|j:int| 0 <= j < parts.len() ==> fragment(escape,body[j],#[trigger] parts[j]),
        decreases body.len()-parts.len(),
    {
        let c = match chars.next() {
            None => { text.push_str("\\z"); return Ok(Some(text)); }
            Some(c) => c,
        };
        let ghost piece;
        match c {
            '*' => { text.push_str(".*"); proof { piece = ".*"@; } }
            '?' => { text.push('.'); proof { piece = "."@; reveal_strlit("."); } }
            _ => {
                let escaped = escape(c);
                text.push_str(escaped.as_str());
                proof { piece = escaped@; assert(escape.ensures((c,),escaped)); }
            }
        }
        proof {
            let i = parts.len() as int;
            assert(c == body[i]);
            body.lemma_seq_skip_skip(i);
            let next = parts.push(piece);
            assert(next.drop_last() =~= parts);
            assert(text@ =~= glob_text(next));
            assert forall|j:int| 0 <= j < next.len() implies fragment(escape,body[j],#[trigger] next[j]) by {
                if j < i { assert(fragment(escape,body[j],parts[j])); }
            }
            parts = next;
        }
    }
}

pub fn manifest_shape(bytes:&[u8]) -> (result:Result<bool,&'static str>)
    ensures (result is Ok) == (bytes.len() == 0 || bytes[bytes.len()-1] == 0),
        result is Ok ==> result.unwrap() == (bytes.len() > 0),
        result is Err ==> result->Err_0@ == "unterminated changed path list"@,
{
    if bytes.len() == 0 { Ok(false) }
    else if bytes[bytes.len()-1] == 0 { Ok(true) }
    else { Err("unterminated changed path list") }
}

pub enum Dispatch { Read, All, Single, Usage, Invalid }

pub fn request(op:&str,count:usize) -> (action:Dispatch)
    ensures action == if op@ == "read-changed-paths"@ { if count == 2 { Dispatch::Read } else { Dispatch::Usage } }
        else if op@ == "select-path-unit"@ && count == 3 { Dispatch::Single }
        else if op@ == "select-path-units"@ && count == 2 { Dispatch::All }
        else { Dispatch::Invalid },
{
    if op == "read-changed-paths" { if count == 2 { Dispatch::Read } else { Dispatch::Usage } }
    else if op == "select-path-unit" && count == 3 { Dispatch::Single }
    else if op == "select-path-units" && count == 2 { Dispatch::All }
    else { Dispatch::Invalid }
}

/// A literal followed by the end of the path or the next component boundary.
pub open spec fn complete_component(path: Seq<u8>, start: int, literal: Seq<u8>) -> bool {
    path_part(path, start, literal)
        && (start + literal.len() == path.len() || path[start + literal.len()] == 47)
}

pub(crate) fn component_is(path: &[u8], start: usize, literal: &[u8]) -> (matches: bool)
    ensures matches == complete_component(path@, start as int, literal@),
{
    if !has_part(path, start, literal) { return false; }
    assert(start as int + literal.len() <= path.len()) by { reveal(path_part); }
    let end = start + literal.len();
    end == path.len() || path[end] == 47
}

pub open spec fn invalid_separator(path: Seq<u8>, i: int) -> bool {
    path[i] == 47 && (i + 1 == path.len() || path[i + 1] == 47
        || complete_component(path, i + 1, ".".spec_bytes())
        || complete_component(path, i + 1, "..".spec_bytes()))
}

pub(crate) fn valid_separators(path: &[u8]) -> (valid: bool)
    ensures valid == (forall|i: int| 0 <= i < path.len() ==> !#[trigger] invalid_separator(path@, i)),
{
    let mut i = 0;
    while i < path.len()
        invariant i <= path.len(),
            forall|j: int| 0 <= j < i ==> !#[trigger] invalid_separator(path@, j),
        decreases path.len() - i,
    {
        if path[i] == 47 {
            let start = i + 1;
            if start == path.len() || path[start] == 47
                || component_is(path, start, ".".as_bytes())
                || component_is(path, start, "..".as_bytes())
            {
                assert(invalid_separator(path@, i as int));
                return false;
            }
        }
        i += 1;
    }
    true
}

pub open spec fn changed_path(path: Seq<u8>) -> bool {
    path.len() > 0 && path[0] != 47
        && !complete_component(path, 0, ".".spec_bytes())
        && !complete_component(path, 0, "..".spec_bytes())
        && forall|i:int| 0 <= i < path.len() ==> !#[trigger] invalid_separator(path, i)
}

/// Git records permit newlines and backslashes. Only slash delimits components.
pub(crate) fn valid_changed_path(path: &[u8]) -> (valid: bool)
    ensures valid == changed_path(path@),
{
    !path.is_empty() && path[0] != 47
        && !component_is(path, 0, ".".as_bytes())
        && !component_is(path, 0, "..".as_bytes())
        && valid_separators(path)
}

pub(crate) fn validate_records<'a>(paths: Vec<&'a str>) -> (out: Result<Vec<&'a str>, &'static str>)
    ensures
        out.is_ok() == (forall|i:int| 0 <= i < paths.len() ==> changed_path(paths@[i].spec_bytes())),
        out.is_ok() ==> out.unwrap() == paths,
        out.is_err() ==> out->Err_0@ == "invalid relative changed path"@,
{
    let mut i = 0;
    while i < paths.len()
        invariant i <= paths.len(),
            forall|j:int| 0 <= j < i ==> changed_path(paths@[j].spec_bytes()),
        decreases paths.len()-i,
    {
        if !valid_changed_path(paths[i].as_bytes()) {
            assert(!changed_path(paths@[i as int].spec_bytes()));
            return Err("invalid relative changed path");
        }
        i += 1;
    }
    Ok(paths)
}

/// The caller supplies the OS NotFound observation alongside the original error.
pub(crate) fn manifest_read<T,E>(read: Result<T,(bool,E)>) -> (out: Result<Option<T>,E>)
    ensures out == match read {
        Ok(data) => Ok(Some(data)),
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
    },
{
    match read {
        Ok(data) => Ok(Some(data)),
        Err((missing,e)) => if missing { Ok(None) } else { Err(e) },
    }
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
    use crate::verified_literals::{require_all, visit};
    use regex::{RegexSet, RegexSetBuilder};
    use serde::Serializer;
    use std::collections::BTreeSet;
    // verus-boundary eb5c0f8f01346bcac2b5e57a7fec7987a4beb1411bf625e82e5e6e0a5f335e7b Supplies literal escaping and builds newline-aware RegexSet values from the verified expressions.
    fn patterns(lines: &[String], exclude: bool) -> Result<RegexSet, String> {
        let expressions = visit(Vec::new(), lines.len(), |mut expressions, i| {
            let line = &lines[i];
            match super::expression(line, exclude, |c| regex::escape(&c.to_string())) {
                Ok(None) => {}
                Ok(Some(text)) => expressions.push(text),
                Err(()) => return Err(format!("unsupported CI pattern {line:?}")),
            }
            Ok(expressions)
        })?;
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
        // verus-boundary eb4a201013a719db1db1a79ab4e28ee0339448157313f0247fcbff642289e6fb Supplies the native regex compiler to compile_scope and stores both returned sets.
        pub(crate) fn from_lines(lines: &[String]) -> Result<Self, String> {
            let (includes, excludes) = super::compile_scope(lines, patterns)?;
            Ok(Self { includes, excludes })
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

    // verus-boundary 2b23a6a096e4b591d1a1c0f3cafe585d6e94502ed711848196465eb2dca46842 Parses Unicode section and pattern lines using section and set insertions for uniqueness.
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
                if !super::section(
                    name,
                    name.split('-').all(|part| {
                        !part.is_empty()
                            && part
                                .bytes()
                                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
                    }),
                ) {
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
        require_all(
            &[!shared.iter().any(|line| line.starts_with('!'))],
            "shared exclusions are unsupported",
        )?;
        require_all(&[!sections.is_empty()], "no registered path unit")?;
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

    // verus-boundary b67f02369fc2fe625ec5283d06980ac79b71e3cb13c9a450563f8d2e6d581799 Decode the NUL-framed UTF-8 input for manifest_shape and validate_records without reordering.
    fn changed_paths(bytes: &[u8]) -> Result<Vec<&str>, String> {
        if !super::manifest_shape(bytes)? {
            return Ok(Vec::new());
        }
        let list = std::str::from_utf8(&bytes[..bytes.len() - 1]).map_err(|e| e.to_string())?;
        let paths: Vec<_> = list.split('\0').collect();
        super::validate_records(paths).map_err(String::from)
    }

    // verus-boundary 2f2aa46945b34497209dc70855ba84160e822a0fc00b19356d7e49545573ae63 Supply OS NotFound to manifest_read and serialize the validated records or absence.
    pub(super) fn read_manifest(manifest: &str) -> Result<String, String> {
        let read = std::fs::read(manifest)
            .map_err(|error| (error.kind() == std::io::ErrorKind::NotFound, error));
        match super::manifest_read(read) {
            Ok(Some(bytes)) => {
                serde_json::to_string(&changed_paths(&bytes)?).map_err(|e| e.to_string())
            }
            Ok(None) => Ok("null".into()),
            Err(error) => Err(format!("{manifest}: {error}")),
        }
    }

    // verus-boundary 22f5f9bb988dc5565f90095034f334e1a5c671080e20b4a7efba9fd98a336cc5 Feeds the declaration order and Git path bytes to visit and selects_path before JSON encoding.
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

        let count = registered.units.len();
        let (hits, _) = visit(
            (Vec::with_capacity(count), registered.units.into_iter()),
            count,
            |(mut hits, mut units), _| {
                let (name, patterns) = units.next().ok_or("registered unit missing")?;
                let selected = scope(&registered.shared, patterns)?.selects_paths(&paths);
                hits.push((name, selected));
                Ok::<_, String>((hits, units))
            },
        )?;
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
// verus-boundary 7167803b42c9f2469ff6203afc53bd465befd201c7ba573b607671bd704584c9 Maps the verified request variant to file and stdin operations.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    match request(args.first().map_or("",String::as_str),args.len()) {
        Dispatch::Read => native::read_manifest(&args[1]),
        Dispatch::Usage => Err("usage: read-changed-paths CHANGED_PATHS".into()),
        Dispatch::Single => native::select(Some(&args[1]),&args[2]),
        Dispatch::All => native::select(None,&args[1]),
        Dispatch::Invalid => Err("usage: select-path-unit UNIT CHANGED_PATHS or select-path-units CHANGED_PATHS (read pattern lines as JSON on stdin)".into()),
    }
}
