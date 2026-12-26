//! Select sibling inputs from the parent's declared path patterns.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) open spec fn double_star(s:Seq<char>, i:int) -> bool {
    0 <= i && i+1 < s.len() && s[i] == '*' && s[i+1] == '*'
}

/// Interpret the parser offset in the character vector passed to glob.
pub(crate) fn repair(chars:&mut Vec<char>, offset:usize) -> (changed:bool)
    ensures ({
        let s = old(chars)@;
        let at = if offset < s.len() { offset as int } else { s.len()-1 };
        if s.len() > 0 && s[at] == '[' {
            changed && final(chars)@ == s.take(at) + seq!['[','[',']'] + s.skip(at+1)
        } else if changed {
            exists|i:int| #[trigger] double_star(s,i) && final(chars)@ == s.remove(i)
                && forall|j:int| 0 <= j < i ==> !double_star(s,j)
        } else {
            final(chars)@ == s && forall|i:int| !double_star(s,i)
        }
    }),
{
    let n = chars.len();
    if n == 0 { return false; }
    let at = if offset < n { offset } else { n-1 };
    if chars[at] == '[' {
        chars.insert(at+1, ']');
        chars.insert(at+1, '[');
        assert(chars@ =~= old(chars)@.take(at as int) + seq!['[','[',']'] + old(chars)@.skip(at+1));
        return true;
    }
    let mut i = 0;
    while i < n-1
        invariant i < n, n == chars.len(), chars@ == old(chars)@,
            at == (if offset < n { offset as int } else { n-1 }), chars@[at as int] != '[',
            forall|j:int| 0 <= j < i ==> !double_star(chars@,j),
        decreases n-i,
    {
        if chars[i] == '*' && chars[i+1] == '*' {
            assert(double_star(chars@,i as int));
            chars.remove(i);
            return true;
        }
        i += 1;
    }
    false
}

pub fn recursive_path(inside:bool, at_root:bool, has_tail:bool, visited:bool)
    -> (steps:Result<(bool,bool), &'static str>)
    ensures steps.is_ok() == inside,
        !inside ==> steps == Err::<(bool,bool),&str>("input pattern leaves its working directory"),
        inside ==> steps == Ok::<(bool,bool),&str>((!at_root || has_tail, !visited)),
{
    if !inside { return Err("input pattern leaves its working directory"); }
    Ok((!at_root || has_tail, !visited))
}

pub(crate) enum Step<'a> {
    Stop,
    Descend,
    Glob(&'a str, bool),
    Literal(&'a str),
}

pub(crate) open spec fn wildcard(name:Seq<u8>) -> bool {
    exists|i:int| 0 <= i < name.len() &&
        (#[trigger] name[i] == b'*' || name[i] == b'?' || name[i] == b'[')
}

/// A repeated directory can still match the remainder of ** before we stop.
pub(crate) fn step<'a,'b,'c,Seen,Advance>(
    head:&'a str, tail:&'b [&'c str], inside:bool, at_root:bool, seen:Seen, advance:Advance,
) -> (out:Result<Step<'a>,String>)
    where Seen:FnOnce()->bool, Advance:FnOnce(&'b [&'c str])->Result<(),String>,
    requires head@ == "**"@ ==> seen.requires(()),
        head@ == "**"@ && inside && (!at_root || tail.len() > 0) ==> advance.requires((tail,)),
    ensures if !inside {
        out matches Err(e) && e@ == "input pattern leaves its working directory"@
    } else if head@ == "**"@ {
        let try_tail = !at_root || tail.len() > 0;
        match out {
            Err(e) => try_tail && advance.ensures((tail,),Err(e)),
            Ok(next) => (!try_tail || advance.ensures((tail,),Ok(()))) &&
                match next {
                    Step::Stop => seen.ensures((),true),
                    Step::Descend => seen.ensures((),false),
                    _ => false,
                },
        }
    } else {
        let s = head.spec_bytes();
        if wildcard(s) { out == Ok::<_,String>(Step::Glob(head,s.len() > 0 && s[0] == b'.')) }
        else { out == Ok::<_,String>(Step::Literal(head)) }
    },
{
    let recursive = head == "**";
    let visited = recursive && seen();
    let (try_tail, descend) = match recursive_path(inside,at_root,!tail.is_empty(),visited) {
        Err(e) => return Err(e.to_string()),
        Ok(plan) => plan,
    };
    if recursive {
        if try_tail { advance(tail)?; }
        return Ok(if descend { Step::Descend } else { Step::Stop });
    }
    let s = head.as_bytes();
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), s@ == head.spec_bytes(), inside, head@ != "**"@,
            forall|j:int| 0 <= j < i ==> #[trigger] s@[j] != b'*' && s@[j] != b'?' && s@[j] != b'[',
        decreases s.len()-i,
    {
        let b = s[i];
        if b == b'*' || b == b'?' || b == b'[' {
            assert(wildcard(s@));
            return Ok(Step::Glob(head,s[0] == b'.'));
        }
        i += 1;
    }
    Ok(Step::Literal(head))
}

pub(crate) enum Child<T> { Skip, Enter(T), Parent }

pub(crate) fn child<T,D:FnOnce()->Option<T>>(name:&[u8],tail:&[&str],directory:D) -> (out:Child<T>)
    requires (name.len() == 0 || name[0] != b'.') ==> directory.requires(()),
    ensures if name.len() > 0 && name[0] == b'.' { out is Skip }
        else { match out {
            Child::Skip => tail.len() > 0 && directory.ensures((),None),
            Child::Enter(path) => directory.ensures((),Some(path)),
            Child::Parent => tail.len() == 0 && directory.ensures((),None),
        } },
{
    if !name.is_empty() && name[0] == b'.' { return Child::Skip; }
    match directory() {
        Some(path) => Child::Enter(path),
        None if tail.is_empty() => Child::Parent,
        None => Child::Skip,
    }
}

pub fn visible_match(hidden:bool, explicit:bool, matched:bool) -> (keep:bool)
    ensures keep == (matched && (hidden ==> explicit)),
{
    matched && (!hidden || explicit)
}

pub(crate) open spec fn valid_suffix(s:Seq<u8>) -> bool {
    s.len() > 0 && forall|i:int| 0 <= i < s.len() ==> #[trigger] s[i] != 0 && s[i] != b'/'
}

pub(crate) fn suffix_ok(s:&[u8]) -> (ok:bool)
    ensures ok == valid_suffix(s@),
{
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), forall|j:int| 0 <= j < i ==> #[trigger] s@[j] != 0 && s@[j] != b'/',
        decreases s.len()-i,
    {
        if s[i] == 0 || s[i] == b'/' { return false; }
        i += 1;
    }
    !s.is_empty()
}

#[verifier::prophetic]
pub(crate) open spec fn expanded<'a,S,F:Fn(S,&'a String,bool)->Result<S,String>>(
    f:F, before:S, pattern:&'a String, result:Result<S,String>,
) -> bool {
    let s = vstd::utf8::encode_utf8(pattern@);
    if s.len() == 0 { result == Ok::<S,String>(before) }
    else { f.ensures((before,pattern,s.last() == b'/'),result) }
}

/// Keep the original pattern, accumulated parents and first error together.
pub(crate) fn parents<'a,S,Init,Expand>(
    suffix:&str, patterns:&'a [String], init:Init, expand:Expand,
) -> (out:Result<S,String>)
    where Init:FnOnce()->Result<S,String>, Expand:Fn(S,&'a String,bool)->Result<S,String>,
    requires valid_suffix(suffix.spec_bytes()) ==> init.requires(()),
        forall|s:S,i:int,d:bool| valid_suffix(suffix.spec_bytes()) && 0 <= i < patterns.len()
            && vstd::utf8::encode_utf8(patterns[i]@).len() > 0
            && d == (vstd::utf8::encode_utf8(patterns[i]@).last() == b'/') ==>
            #[trigger] expand.requires((s,&patterns[i],d)),
    ensures if !valid_suffix(suffix.spec_bytes()) {
        out matches Err(e) && e@ == "expected a filename suffix"@
    } else {
        (out.is_err() && init.ensures((),out)) ||
        exists|end:int,trace:Seq<S>| 0 <= end <= patterns.len() && trace.len() == end+1 &&
            init.ensures((),Ok(trace[0])) &&
            (forall|i:int| 0 <= i < end ==>
                #[trigger] expanded(expand,trace[i],&patterns[i],Ok(trace[i+1]))) &&
            match out {
                Ok(state) => end == patterns.len() && state == #[trigger] trace[end],
                Err(e) => end < patterns.len() && expanded(expand,trace[end],&patterns[end],Err(e)),
            }
    },
{
    if !suffix_ok(suffix.as_bytes()) { return Err("expected a filename suffix".to_string()); }
    let mut state = init()?;
    let ghost mut trace = seq![state];
    let mut i = 0;
    while i < patterns.len()
        invariant i <= patterns.len(), trace.len() == i+1, state == trace[i as int],
            valid_suffix(suffix.spec_bytes()), init.ensures((),Ok(trace[0])),
            forall|s:S,j:int,d:bool| 0 <= j < patterns.len()
                && vstd::utf8::encode_utf8(patterns[j]@).len() > 0
                && d == (vstd::utf8::encode_utf8(patterns[j]@).last() == b'/') ==>
                #[trigger] expand.requires((s,&patterns[j],d)),
            forall|j:int| 0 <= j < i ==>
                #[trigger] expanded(expand,trace[j],&patterns[j],Ok(trace[j+1])),
        decreases patterns.len()-i,
    {
        let p = &patterns[i];
        let bytes = p.as_str().as_bytes();
        if !bytes.is_empty() {
            let dir = bytes[bytes.len()-1] == b'/';
            let result = expand(state,p,dir);
            assert(expanded(expand,state,p,result));
            state = result?;
        }
        proof {
            assert(expanded(expand,trace[i as int],p,Ok(state)));
            let next = trace.push(state);
            assert forall|j:int| 0 <= j <= i implies
                #[trigger] expanded(expand,next[j],&patterns[j],Ok(next[j+1])) by {
                if j < i { assert(expanded(expand,trace[j],&patterns[j],Ok(trace[j+1]))); }
            }
            trace = next;
        }
        i += 1;
    }
    Ok(state)
}

/// Canonicalization establishes containment only. Return the original path on success.
pub(crate) fn checked_parent<T:Copy,F:FnOnce(T)->Option<bool>>(original:T,observe:F)
    -> (out:Result<Option<T>,&'static str>)
    requires observe.requires((original,)),
    ensures match out {
        Ok(None) => observe.ensures((original,),None),
        Ok(Some(path)) => path == original && observe.ensures((original,),Some(true)),
        Err(e) => e == "input pattern leaves its working directory" &&
            observe.ensures((original,),Some(false)),
    },
{
    match observe(original) {
        None => Ok(None),
        Some(true) => Ok(Some(original)),
        Some(false) => Err("input pattern leaves its working directory"),
    }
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
    // verus-boundary a4d09ea5047d213fac3838a1afdc61d57cb3efcbd749f0c3b9877ef8e287f8de Retries the glob parser on characters edited by repair using the reported offset.
    fn name_pattern(input: &str) -> Result<Pattern, String> {
        let mut chars: Vec<_> = input.chars().collect();
        loop {
            match Pattern::new(&chars.iter().collect::<String>()) {
                Ok(pattern) => return Ok(pattern),
                Err(error) => {
                    if !super::repair(&mut chars, error.pos) {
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
    // verus-boundary 115dd18dea90896e87929d7d4693b931e82d546dd6efafae695dd96a9c3ff437 Walks OS paths and ancestor stack using step, child and visible_match, with native glob matching.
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
        use super::{Child, Step};
        match super::step(
            head,
            tail,
            real.starts_with(root),
            dir == Path::new("."),
            || visited.contains(&real),
            |rest| expand(dir, rest, root, &mut Vec::new(), parents),
        )? {
            Step::Stop => {}
            Step::Descend => {
                visited.push(real);
                for entry in entries(dir) {
                    match super::child(entry.file_name().as_encoded_bytes(), tail, || {
                        let path = entry.path();
                        path.is_dir().then_some(path)
                    }) {
                        Child::Skip => {}
                        Child::Enter(path) => expand(&path, parts, root, visited, parents)?,
                        Child::Parent => {
                            parents.insert(dir.to_owned());
                        }
                    }
                }
                visited.pop();
            }
            Step::Glob(segment, explicit) => {
                let pattern = name_pattern(segment)?;
                for entry in entries(dir) {
                    let name = entry.file_name();
                    let Some(name) = name.to_str() else {
                        continue;
                    };
                    if super::visible_match(name.starts_with('.'), explicit, pattern.matches(name))
                    {
                        expand(&entry.path(), tail, root, &mut Vec::new(), parents)?;
                    }
                }
            }
            Step::Literal(segment) => {
                let child = dir.join(segment);
                if fs::symlink_metadata(&child).is_ok() {
                    expand(&child, tail, root, &mut Vec::new(), parents)?;
                }
            }
        }
        Ok(())
    }

    // verus-boundary 0be9328e7527ce817b3b657b296f46b49056b77d4790353889933d407d34a101 Supplies native path components and canonical observations to parents and checked_parent, sorting sibling_name hits.
    pub(crate) fn select(suffix: &str, patterns: &[String]) -> Result<Vec<PathBuf>, String> {
        let (root, parents) = super::parents(
            suffix,
            patterns,
            || {
                let root = std::env::current_dir()
                    .and_then(fs::canonicalize)
                    .map_err(|e| e.to_string())?;
                Ok((root, BTreeSet::new()))
            },
            |(root, mut parents), pattern, directory| {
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
                if directory {
                    parts.push(".");
                }
                let start = if absolute {
                    root.as_path()
                } else {
                    Path::new(".")
                };
                expand(start, &parts, &root, &mut Vec::new(), &mut parents)?;
                Ok((root, parents))
            },
        )?;
        let mut paths = BTreeSet::new();
        for dir in parents {
            let dir = if dir.as_os_str().is_empty() {
                Path::new(".")
            } else {
                dir.as_path()
            };
            let Some(dir) = super::checked_parent(dir, |original| {
                original
                    .canonicalize()
                    .ok()
                    .map(|real| real.starts_with(&root))
            })?
            else {
                continue;
            };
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
