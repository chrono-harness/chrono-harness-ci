//! Select registered jobs from their whole-path include and exclude patterns.
#![allow(unexpected_cfgs)]
use super::cache_action::has_part;
#[cfg(verus_keep_ghost)]
use super::cache_action::path_part;
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) open spec fn unit_byte(b: Seq<u8>, i: int) -> bool {
    48 <= b[i] <= 57 || 97 <= b[i] <= 122 ||
        (b[i] == 45 && i > 0 && i + 1 < b.len() && b[i-1] != 45)
}

pub(crate) open spec fn valid_section(name: &str) -> bool {
    name@ == "*"@ || (name.spec_bytes().len() > 0 && forall|i:int|
        0 <= i < name.spec_bytes().len() ==> #[trigger] unit_byte(name.spec_bytes(),i))
}

pub(crate) fn section(name: &str) -> (ok: bool)
    ensures ok == valid_section(name),
{
    if name == "*" { return true; }
    let bytes = name.as_bytes();
    let mut i = 0;
    while i < bytes.len()
        invariant name@ != "*"@, bytes@ == name.spec_bytes(), i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] unit_byte(bytes@,j),
        decreases bytes.len()-i,
    {
        let b = bytes[i];
        if !(b >= b'a' && b <= b'z' || b >= b'0' && b <= b'9'
            || (b == b'-' && i > 0 && i + 1 < bytes.len() && bytes[i-1] != b'-')) {
            assert(!unit_byte(name.spec_bytes(),i as int));
            return false;
        }
        i += 1;
    }
    i > 0
}

type Patterns = BTreeSet<String>;

pub(crate) struct Registration<'a> {
    pub(crate) shared: Patterns,
    pub(crate) units: Vec<(&'a str,Patterns)>,
}

pub(crate) struct Groups<'a> {
    pub(crate) data: Registration<'a>,
    pub(crate) names: BTreeSet<&'a str>,
    pub(crate) in_shared: bool,
    pub(crate) shared_exclusion: bool,
}

pub(crate) enum RuleError<'a> {
    Incomplete,
    Invalid(&'a str),
    Repeated(&'a str),
    Orphan,
    Duplicate(&'a str),
    Exclusion,
    Empty,
}

pub(crate) open spec fn ready(g: Groups) -> bool {
    btree_set_inv(&g.names) && btree_set_inv(&g.data.shared)
        && forall|i:int| 0 <= i < g.data.units.len() ==> btree_set_inv(&g.data.units@[i].1)
}

pub(crate) fn groups<'a>() -> (g: Groups<'a>)
    ensures ready(g), g.names.deep_view() == Set::<Seq<char>>::empty(),
        g.data.units.len() == 0, g.data.shared.deep_view() == Set::<Seq<char>>::empty(),
        !g.in_shared, !g.shared_exclusion,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    Groups {
        data: Registration { shared: BTreeSet::new(), units: Vec::new() },
        names: BTreeSet::new(), in_shared: false, shared_exclusion: false,
    }
}

fn add_pattern(patterns: &mut Patterns, line: &str) -> (new: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(old(patterns)),
    ensures btree_set_inv(final(patterns)),
        new == !old(patterns).deep_view().contains(line@),
        final(patterns).deep_view() == old(patterns).deep_view().insert(line@),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    patterns.insert(line.to_string())
}

/// The reader borrows the exact text between the outer brackets, without trimming it.
pub(crate) open spec fn bracket_interior(line: &str, interior: Option<&str>) -> bool {
    let s = line@;
    let paired = s.len() >= 2 && s[0] == '[' && s.last() == ']';
    match interior {
        Some(name) => paired && name@ == s.subrange(1,s.len()-1),
        None => !paired,
    }
}

/// Unicode splitting, trimming and the borrowed bracket interior come from the reader.
pub(crate) fn register_line<'a>(g: &mut Groups<'a>, line: &'a str, interior: Option<&'a str>)
    -> (result: Result<(),RuleError<'a>>)
    requires ready(*old(g)), vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&str>(),
        bracket_interior(line,interior),
    ensures
        result is Ok ==> ready(*final(g)),
        ({
            let bytes = line.spec_bytes();
            let a = *old(g);
            let b = *final(g);
            let units = a.data.units@;
            let next = b.data.units@;
            let same = b.names.deep_view() == a.names.deep_view() && b.in_shared == a.in_shared;
            let shared = a.data.shared.deep_view();
            if bytes.len() == 0 || bytes[0] == 35 {
                result is Ok && a == b
            } else if bytes[0] == 91 {
                match interior {
                    None => result == Err::<(),_>(RuleError::Incomplete),
                    Some(name) => if !valid_section(name) {
                        result == Err::<(),_>(RuleError::Invalid(line))
                    } else if a.names.deep_view().contains(name@) {
                        result == Err::<(),_>(RuleError::Repeated(name))
                    } else {
                        result is Ok && b.names.deep_view() == a.names.deep_view().insert(name@)
                        && b.shared_exclusion == a.shared_exclusion && b.data.shared == a.data.shared
                        && b.in_shared == (name@ == "*"@)
                        && (if b.in_shared { next == units } else {
                            next.len() == units.len()+1 && next.drop_last() == units
                                && next.last().0 == name && next.last().1.deep_view().is_empty()
                        })
                    },
                }
            } else if a.in_shared {
                if shared.contains(line@) { result == Err::<(),_>(RuleError::Duplicate(line)) }
                else { result is Ok && same && units == next
                    && b.data.shared.deep_view() == shared.insert(line@)
                    && b.shared_exclusion == (a.shared_exclusion || negative(line@)) }
            } else if units.len() == 0 { result == Err::<(),_>(RuleError::Orphan) }
            else if units.last().1.deep_view().contains(line@) {
                result == Err::<(),_>(RuleError::Duplicate(line))
            } else {
                result is Ok && same && b.data.shared == a.data.shared && b.shared_exclusion == a.shared_exclusion
                    && next.len() == units.len() && next.drop_last() == units.drop_last()
                    && next.last().0 == units.last().0
                    && next.last().1.deep_view() == units.last().1.deep_view().insert(line@)
            }
        }),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let bytes = line.as_bytes();
    if bytes.is_empty() || bytes[0] == b'#' { return Ok(()); }
    if bytes[0] == b'[' {
        let Some(name) = interior else { return Err(RuleError::Incomplete); };
        if !section(name) { return Err(RuleError::Invalid(line)); }
        proof {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&str>());
        }
        if !g.names.insert(name) { return Err(RuleError::Repeated(name)); }
        g.in_shared = name == "*";
        if !g.in_shared {
            g.data.units.push((name,BTreeSet::new()));
            assert(g.data.units@.drop_last() =~= old(g).data.units@);
        }
    } else if g.in_shared {
        if !add_pattern(&mut g.data.shared,line) { return Err(RuleError::Duplicate(line)); }
        g.shared_exclusion = g.shared_exclusion || excluded(line);
    } else {
        let n = g.data.units.len();
        if n == 0 { return Err(RuleError::Orphan); }
        if !add_pattern(&mut g.data.units[n-1].1,line) { return Err(RuleError::Duplicate(line)); }
        assert(g.data.units@.drop_last() =~= old(g).data.units@.drop_last());
    }
    Ok(())
}

/// Defer whole-registration errors until every individual line was accepted.
pub(crate) fn finish_groups<'a>(g: Groups<'a>) -> (out: Result<Registration<'a>,RuleError<'a>>)
    ensures out == if g.shared_exclusion { Err(RuleError::Exclusion) }
        else if g.data.units.len() == 0 { Err(RuleError::Empty) }
        else { Ok(g.data) },
{
    if g.shared_exclusion { return Err(RuleError::Exclusion); }
    if g.data.units.is_empty() { return Err(RuleError::Empty); }
    Ok(g.data)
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

pub(crate) enum Selection<'a> {
    Missing(&'a str),
    Single(bool),
    All(Vec<(&'a str,bool)>),
}

#[verifier::prophetic]
pub(crate) open spec fn hits_prefix<'a,F: Fn(&Patterns,Patterns,&[&str]) -> Result<bool,String>>(
    g: Registration<'a>, paths: &[&str], check: F, hits: Seq<(&'a str,bool)>,
) -> bool {
    hits.len() <= g.units.len() && forall|i:int| 0 <= i < hits.len() ==>
        (#[trigger] hits[i]).0 == g.units@[i].0 &&
        check.ensures((&g.shared,g.units@[i].1,paths),Ok(hits[i].1))
}

#[verifier::prophetic]
pub(crate) open spec fn selected<'a,F: Fn(&Patterns,Patterns,&[&str]) -> Result<bool,String>>(
    g: Registration<'a>, unit: Option<&'a str>, paths: &[&str], check: F, out: Result<Selection<'a>,String>,
) -> bool {
    match unit {
        Some(wanted) => if out matches Ok(Selection::Missing(_)) {
            out == Ok::<_,String>(Selection::Missing(wanted)) &&
            forall|i:int| 0 <= i < g.units.len() ==> (#[trigger] g.units@[i]).0@ != wanted@
        } else {
            exists|i:int| 0 <= i < g.units.len() && (#[trigger] g.units@[i]).0@ == wanted@
                && (forall|j:int| 0 <= j < i ==> (#[trigger] g.units@[j]).0@ != wanted@)
                && match out {
                    Ok(Selection::Single(b)) => check.ensures((&g.shared,g.units@[i].1,paths),Ok(b)),
                    Err(e) => check.ensures((&g.shared,g.units@[i].1,paths),Err(e)),
                    _ => false,
                }
        },
        None => match out {
            Ok(Selection::All(hits)) => hits.len() == g.units.len() && hits_prefix(g,paths,check,hits@),
            Err(e) => exists|prefix:Seq<(&'a str,bool)>| #[trigger] hits_prefix(g,paths,check,prefix)
                && prefix.len() < g.units.len()
                && check.ensures((&g.shared,g.units@[prefix.len() as int].1,paths),Err(e)),
            _ => false,
        },
    }
}

/// Compile only the requested group, or every group in declaration order until the first error.
pub(crate) fn choose_units<'a,F: Fn(&Patterns,Patterns,&[&str]) -> Result<bool,String>>(
    g: Registration<'a>, unit: Option<&'a str>, paths: &[&str], check: F,
) -> (out: Result<Selection<'a>,String>)
    requires forall|p:Patterns| #[trigger] check.requires((&g.shared,p,paths)),
    ensures selected(g,unit,paths,check,out),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let capacity = if unit.is_some() { 0 } else { g.units.len() };
    let mut units = g.units.into_iter();
    let mut hits = Vec::with_capacity(capacity);
    let ghost mut i = 0int;
    loop
        invariant 0 <= i <= g.units.len(), units.remaining() == g.units@.skip(i),
            forall|p:Patterns| #[trigger] check.requires((&g.shared,p,paths)),
            match unit {
                Some(wanted) => forall|j:int| 0 <= j < i ==> (#[trigger] g.units@[j]).0@ != wanted@,
                None => hits.len() == i && hits_prefix(g,paths,check,hits@),
            },
        decreases g.units.len()-i,
    {
        let Some((name,patterns)) = units.next() else {
            return Ok(match unit { Some(name) => Selection::Missing(name), None => Selection::All(hits) });
        };
        proof { assert((name,patterns) == g.units@[i]); g.units@.lemma_seq_skip_skip(i); }
        if let Some(wanted) = unit {
            if name == wanted {
                let selected = check(&g.shared,patterns,paths)?;
                return Ok(Selection::Single(selected));
            }
        } else {
            let selected = check(&g.shared,patterns,paths)?;
            let ghost before = hits@;
            hits.push((name,selected));
            assert forall|j:int| 0 <= j < hits.len() implies
                (#[trigger] hits@[j]).0 == g.units@[j].0 &&
                check.ensures((&g.shared,g.units@[j].1,paths),Ok(hits@[j].1)) by {
                if j < i { assert(hits@[j] == before[j]); }
            }
        }
        proof { i = i+1; }
    }
}

pub(crate) fn select_units<'a,R,D,F>(
    registered: Result<Registration<'a>,String>, unit: Option<&'a str>, read: R, decode: D, check: F,
) -> (out: Result<Selection<'a>,String>)
    where R: FnOnce() -> Result<Vec<u8>,String>,
        D: FnOnce(&[u8]) -> Result<Vec<&str>,String>,
        F: Fn(&Patterns,Patterns,&[&str]) -> Result<bool,String>,
    requires registered.is_ok() ==> read.requires(()),
        forall|bytes:&[u8]| #[trigger] decode.requires((bytes,)),
        forall|s:&Patterns,p:Patterns,paths:&[&str]| #[trigger] check.requires((s,p,paths)),
    ensures match registered {
        Err(e) => out == Err::<Selection,String>(e),
        Ok(g) => (out matches Err(e) && read.ensures((),Err(e))) || exists|bytes:Vec<u8>,data:&[u8]|
            #[trigger] read.ensures((),Ok(bytes)) && #[trigger] data@ == bytes@ && (
                (out matches Err(e) && decode.ensures((data,),Err(e))) ||
                exists|paths:Vec<&str>,list:&[&str]| #[trigger] decode.ensures((data,),Ok(paths))
                    && list@ == paths@ && #[trigger] selected(g,unit,list,check,out)
            ),
    },
{
    let g = registered?;
    let input = read();
    assert(read.ensures((),input));
    let bytes = input?;
    let data = bytes.as_slice();
    let decoded = decode(data);
    assert(decode.ensures((data,),decoded));
    let paths = decoded?;
    let list = paths.as_slice();
    choose_units(g,unit,list,check)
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
    use super::{Registration, RuleError, Selection};
    use crate::verified_literals::visit;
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

    // verus-boundary 77857fa19fdecb18933385b1f21ef77ebb3f8634202ac5cb3b41211f2a21fda4 Supplies trimmed Unicode lines and bracket interiors in source order, formatting the first registration error.
    fn registration(rules: &[String]) -> Result<Registration<'_>, String> {
        let diagnostic = |e| match e {
            RuleError::Incomplete => "invalid section".to_string(),
            RuleError::Invalid(line) => format!("invalid section {line:?}"),
            RuleError::Repeated(name) => format!("duplicate section {name}"),
            RuleError::Orphan => "pattern before section".to_string(),
            RuleError::Duplicate(line) => format!("duplicate pattern {line:?}"),
            RuleError::Exclusion => "shared exclusions are unsupported".to_string(),
            RuleError::Empty => "no registered path unit".to_string(),
        };
        let mut groups = super::groups();
        rules
            .iter()
            // Each JSON string may contain several section or pattern lines.
            .flat_map(|line| {
                line.split([
                    '\n', '\r', '\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}',
                    '\u{2028}', '\u{2029}',
                ])
            })
            .map(|line| line.trim_matches(|ch: char| ch.is_whitespace() || ch == '\u{1f}'))
            .try_for_each(|line| {
                let interior = line.strip_prefix('[').and_then(|s| s.strip_suffix(']'));
                super::register_line(&mut groups, line, interior)
            })
            .map_err(diagnostic)?;
        super::finish_groups(groups).map_err(diagnostic)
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

    // verus-boundary 06b362b200472a91db91867b7e0d32f4edc27bd2d5382a82a6b0c8587b6acfea Supplies JSON rules, the file reader, decoder and regex evaluator to select_units and serializes its result.
    pub(super) fn select(unit: Option<&str>, manifest: &str) -> Result<String, String> {
        let rules: Vec<String> =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let hits = match super::select_units(
            registration(&rules),
            unit,
            || std::fs::read(manifest).map_err(|e| e.to_string()),
            changed_paths,
            |shared, patterns, paths| Ok(scope(shared, patterns)?.selects_paths(paths)),
        )? {
            Selection::Missing(name) => return Err(format!("unknown path unit {name:?}")),
            Selection::Single(hit) => return Ok(hit.to_string()),
            Selection::All(hits) => hits,
        };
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
