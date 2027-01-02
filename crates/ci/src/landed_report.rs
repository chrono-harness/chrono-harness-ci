//! Read a fixed host check and retain the files its landing workflow can upload.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::cache_action::has_part;
#[cfg(verus_keep_ghost)]
use super::cache_action::path_part;
#[cfg(verus_keep_ghost)]
use super::path_units::{complete_component, invalid_separator};
use super::path_units::{component_is, valid_separators};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{btree::btree_map_inv, cmp::OrdSpec};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
fn runner_location(standalone:bool,profile:bool) -> (location:(usize,usize))
    ensures location.0 == (if profile { 33int } else { 38int }) + if standalone { 0int } else { 6int },
        location.1 == if standalone { 2int } else { 0int },
{
    (if profile { if standalone { 33 } else { 39 } } else if standalone { 38 } else { 44 },
        if standalone { 2 } else { 0 })
}

fn runner_trace_site(operation: Option<&str>) -> (profile: Option<bool>)
    ensures profile == match operation {
        Some(name) if name@ == "scoped-check-profile"@ => Some(true),
        Some(name) if name@ == "read-bounded-text"@ => Some(false),
        _ => None,
    },
{
    match operation {
        Some(name) if name == "scoped-check-profile" => Some(true),
        Some(name) if name == "read-bounded-text" => Some(false),
        _ => None,
    }
}

fn runner_marker<'a>(minor:u32,profile:bool,rejected:bool,call:&'a str) -> (marked:&'a str)
    ensures marked@ == if minor >= 14 && profile && rejected { ""@ } else { call@ },
{
    if minor >= 14 && profile && rejected { "" } else { call }
}

fn config_marker<'a>(json:bool,calls:bool,reader:&'a str,loads:&'a str) -> (mark:&'a str)
    ensures mark@ == if !json { reader@ } else if calls { ""@ } else { loads@ },
{
    if json && calls { "" } else if json { loads } else { reader }
}

fn modern_diagnostic(minor:u32) -> (flags:(bool,bool,bool))
    ensures flags.0 == (minor >= 11), flags.1 == (minor >= 12), flags.2 == (minor >= 13),
{
    (minor >= 11,minor >= 12,minor >= 13)
}

pub fn valid_member(link:bool,inside:bool,file:bool) -> (ok:bool)
    ensures ok == (link && inside && file),
{
    link && inside && file
}

pub fn report_input<F:FnOnce()->bool>(canonical:bool,literal:bool,symlink:F) -> (ok:bool)
    requires canonical && literal ==> symlink.requires(()),
    ensures if canonical && literal { symlink.ensures((),!ok) } else { !ok },
{
    if !canonical || !literal { return false; }
    let linked = symlink();
    assert(symlink.ensures((),linked));
    !linked
}

pub fn report_flags(runner:&str,upload:&str) -> (ok:bool)
    ensures ok == (runner@ == "--runner"@ && upload@ == "--upload-prefix"@),
{
    runner == "--runner" && upload == "--upload-prefix"
}

pub(crate) fn report_command(args: &[String]) -> (out: Result<(&String,&String,&String,&String),&'static str>)
    ensures if args.len() != 7 {
        out matches Err(error) && error@ ==
            "usage: landed-report BASE CANDIDATE --runner PATH --upload-prefix DIR"@
        }
        else if args@[3]@ != "--runner"@ || args@[5]@ != "--upload-prefix"@ {
            out matches Err(error) && error@ == "expected --runner PATH --upload-prefix DIR"@
        } else {
            out == Ok((&args@[1],&args@[2],&args@[4],&args@[6]))
        },
{
    if args.len() != 7 {
        return Err("usage: landed-report BASE CANDIDATE --runner PATH --upload-prefix DIR");
    }
    if !report_flags(args[3].as_str(),args[5].as_str()) {
        return Err("expected --runner PATH --upload-prefix DIR");
    }
    Ok((&args[1],&args[2],&args[4],&args[6]))
}

pub(crate) enum ReportPrefixError { Path, Artifact }

pub(crate) fn report_prefix(prefix: &str) -> (out: Result<(),ReportPrefixError>)
    ensures {
        let p = prefix.spec_bytes();
        let relative = p.len() > 0 && p[0] != 47 &&
            !(p[0] == 46 && (p.len() == 1 || p[1] == 47)) &&
            (forall|i:int| 0 <= i < p.len() ==> !#[trigger] super::files::unsafe_position(p,i));
        if !relative { out == Err(ReportPrefixError::Path) }
        else if forall|i:int| 0 <= i < p.len() ==>
            !(#[trigger] p[i] == 13 || p[i] == 10 || p[i] == 42 || p[i] == 63 || p[i] == 91
                || p[i] == 93 || p[i] == 33 || p[i] == 123 || p[i] == 125) {
            out == Ok(())
        } else { out == Err(ReportPrefixError::Artifact) }
    },
{
    if !super::files::lexical_path(prefix.as_bytes()) { return Err(ReportPrefixError::Path); }
    if !artifact_name(prefix.as_bytes()) { return Err(ReportPrefixError::Artifact); }
    Ok(())
}

pub(crate) enum ReportInvocationError<'a> {
    Arguments(&'static str),
    Prefix(ReportPrefixError, &'a str),
}

pub(crate) fn report_invocation(args: &[String])
    -> (out: Result<(&String,&String,&String,&String),ReportInvocationError<'_>>)
    ensures
        match out {
            Ok((base, candidate, runner, prefix)) => args.len() == 7
                && args@[3]@ == "--runner"@ && args@[5]@ == "--upload-prefix"@
                && (base,candidate,runner,prefix) == (&args@[1],&args@[2],&args@[4],&args@[6]),
            Err(ReportInvocationError::Arguments(_)) => args.len() != 7
                || args@[3]@ != "--runner"@ || args@[5]@ != "--upload-prefix"@,
            Err(ReportInvocationError::Prefix(_, prefix)) => args.len() == 7
                && args@[3]@ == "--runner"@ && args@[5]@ == "--upload-prefix"@
                && prefix@ == args@[6]@,
        },
{
    let selected = match report_command(args) {
        Ok(selected) => selected,
        Err(error) => return Err(ReportInvocationError::Arguments(error)),
    };
    match report_prefix(selected.3) {
        Ok(()) => Ok(selected),
        Err(error) => Err(ReportInvocationError::Prefix(error,selected.3.as_str())),
    }
}

pub fn project_object(first:Option<u8>,leaf:bool) -> (project:bool)
    ensures project == (first == Some(123u8) && !leaf),
{
    !leaf && first == Some(123)
}

pub enum Operand { List, StringValue, Null, Boolean, Float, Integer }

pub fn operand_kind(first:u8,floating:bool) -> (kind:Operand)
    ensures kind == if first == 91 { Operand::List } else if first == 34 { Operand::StringValue }
        else if first == 110 { Operand::Null } else if first == 116 || first == 102 { Operand::Boolean }
        else if floating { Operand::Float } else { Operand::Integer },
{
    match first {
        91 => Operand::List,34 => Operand::StringValue,110 => Operand::Null,
        116 | 102 => Operand::Boolean,_ if floating => Operand::Float,_ => Operand::Integer,
    }
}

// A JSON object is the one receiver that supports a string key. The other
// receivers share the type classification already used by subscript_operand.
fn report_type_name(kind: Option<Operand>) -> (name: &'static str)
    ensures name@ == match kind {
        None => "dict"@,
        Some(Operand::List) => "list"@,
        Some(Operand::StringValue) => "str"@,
        Some(Operand::Null) => "NoneType"@,
        Some(Operand::Boolean) => "bool"@,
        Some(Operand::Float) => "float"@,
        Some(Operand::Integer) => "int"@,
    },
{
    match kind {
        None => "dict",
        Some(Operand::List) => "list",
        Some(Operand::StringValue) => "str",
        Some(Operand::Null) => "NoneType",
        Some(Operand::Boolean) => "bool",
        Some(Operand::Float) => "float",
        Some(Operand::Integer) => "int",
    }
}

enum ReportFieldError {
    MissingKey,
    InvalidSubscript(&'static str),
}

spec fn missing_report_field(kind: Option<Operand>) -> ReportFieldError {
    use ReportFieldError::*;
    match kind {
        None => MissingKey,
        Some(Operand::List) => InvalidSubscript("list indices must be integers or slices, not str"),
        Some(Operand::StringValue) => InvalidSubscript("string indices must be integers"),
        Some(Operand::Null) => InvalidSubscript("'NoneType' object is not subscriptable"),
        Some(Operand::Boolean) => InvalidSubscript("'bool' object is not subscriptable"),
        Some(Operand::Float) => InvalidSubscript("'float' object is not subscriptable"),
        Some(Operand::Integer) => InvalidSubscript("'int' object is not subscriptable"),
    }
}

// Classify the receiver only after the lookup fails. A present JSON null is
// returned as the observed member.
fn observed_report_field<'a, T, F: FnOnce() -> Option<Operand>>(
    member: Option<&'a T>, receiver: F,
) -> (out: Result<&'a T, ReportFieldError>)
    requires member is None ==> receiver.requires(()),
    ensures match member {
        Some(value) => out == Ok::<&'a T, ReportFieldError>(value),
        None => exists|kind: Option<Operand>| #[trigger] receiver.ensures((), kind)
            && out == Err::<&'a T, ReportFieldError>(missing_report_field(kind)),
    },
{
    let Some(value) = member else {
        use ReportFieldError::*;
        let kind = receiver();
        assert(receiver.ensures((), kind));
        return Err(match kind {
            None => MissingKey,
            Some(Operand::List) => InvalidSubscript("list indices must be integers or slices, not str"),
            Some(Operand::StringValue) => InvalidSubscript("string indices must be integers"),
            Some(Operand::Null) => InvalidSubscript("'NoneType' object is not subscriptable"),
            Some(Operand::Boolean) => InvalidSubscript("'bool' object is not subscriptable"),
            Some(Operand::Float) => InvalidSubscript("'float' object is not subscriptable"),
            Some(Operand::Integer) => InvalidSubscript("'int' object is not subscriptable"),
        });
    };
    Ok(value)
}

pub fn scanner_needed<F:FnOnce()->bool>(bytes:usize,limit:usize,valid_encoding:F) -> (scan:bool)
    requires bytes > limit ==> valid_encoding.requires(()),
    ensures if bytes > limit { valid_encoding.ensures((),scan) } else { !scan },
{
    if bytes <= limit { false } else { valid_encoding() }
}

pub fn diagnostic_source(origin:&str) -> (registration:Option<bool>)
    ensures registration == if origin@ == "copier"@ { Some(false) }
        else if origin@ == "registration"@ { Some(true) } else { None },
{
    if origin == "copier" { Some(false) } else if origin == "registration" { Some(true) } else { None }
}

#[derive(Debug, PartialEq, Eq)]
pub enum PythonArguments { MissingBoth, MissingCandidate, Range, DuplicatePaths }

pub fn python_arguments(count: usize) -> (kind: PythonArguments)
    ensures kind == (if count == 0 { PythonArguments::MissingBoth }
        else if count == 1 { PythonArguments::MissingCandidate }
        else if count == 2 { PythonArguments::Range }
        else { PythonArguments::DuplicatePaths }),
{
    match count {
        0 => PythonArguments::MissingBoth,
        1 => PythonArguments::MissingCandidate,
        2 => PythonArguments::Range,
        _ => PythonArguments::DuplicatePaths,
    }
}

/// Source locations belonging to the two deployed report readers.
pub fn legacy_line_numbers(registration: bool) -> (lines: (usize, usize))
    ensures lines == (if registration { (95usize, 31usize) } else { (113usize, 37usize) }),
{
    if registration { (95, 31) } else { (113, 37) }
}

/// Python creates a float for a fractional number, an exponent or a named float constant.
/// The caller has already validated the JSON token and identified it as numeric.
pub fn python_float_token(bytes: &[u8]) -> (floating: bool)
    ensures floating == (exists|i: int| 0 <= i < bytes.len()
        && (bytes@[i] == b'.' || bytes@[i] == b'e' || bytes@[i] == b'E'
            || bytes@[i] == b'I' || bytes@[i] == b'N')),
{
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> !(bytes@[j] == b'.' || bytes@[j] == b'e'
                || bytes@[j] == b'E' || bytes@[j] == b'I' || bytes@[j] == b'N'),
        decreases bytes.len() - i,
    {
        if matches!(bytes[i], b'.' | b'e' | b'E' | b'I' | b'N') {
            assert(exists|j: int| 0 <= j < bytes.len() && (bytes@[j] == b'.' || bytes@[j] == b'e'
                || bytes@[j] == b'E' || bytes@[j] == b'I' || bytes@[j] == b'N'));
            return true;
        }
        i += 1;
    }
    false
}

#[derive(Clone, Copy)]
pub enum ProfileFile<'a> { Current, Named(&'a str), Invalid }

/// A profile that names another file can be read before selecting the runner protocol.
/// A non-path still goes through the original scoped runner before its deferred error.
pub fn select_profile_file<'a>(path: Option<&'a str>, current: &str) -> (file: ProfileFile<'a>)
    ensures match (path, file) {
        (None, ProfileFile::Invalid) => true,
        (Some(name), ProfileFile::Current) => name@ == current@,
        (Some(name), ProfileFile::Named(other)) => name@ == other@ && name@ != current@,
        _ => false,
    },
{
    match path {
        Some(name) if name == current => ProfileFile::Current,
        Some(name) => ProfileFile::Named(name),
        None => ProfileFile::Invalid,
    }
}

// Look left of the closing delimiter. Subscripts select the last '['. Calls
// select the '(' that balances the final ')', counting intervening calls.
pub open spec fn marker_open(bytes: Seq<u8>, end: int, subscript: bool, depth: int) -> int
    decreases end,
{
    if end <= 0 || end > bytes.len() { 0 }
    else {
        let i = end - 1;
        let byte = bytes[i];
        if subscript && byte == 91 || !subscript && byte == 40 && depth == 1 { i }
        else {
            let next_depth = if !subscript && byte == 41 { depth + 1 }
                else if !subscript && byte == 40 { depth - 1 } else { depth };
            marker_open(bytes, i, subscript, next_depth)
        }
    }
}

/// Byte offset that separates the tildes from the carets in a traceback frame.
pub fn traceback_marker_prefix(bytes: &[u8], calls: bool) -> (prefix: usize)
    ensures
        prefix == 0 || (prefix < bytes.len() && (bytes@[prefix as int] == 91 || bytes@[prefix as int] == 40)),
        prefix as int == {
            let last = bytes@.len() - 1;
            if last >= 0 && (bytes@[last] == 93 || (calls && bytes@[last] == 41)) {
                marker_open(bytes@, last, bytes@[last] == 93, 1)
            } else { 0 }
        },
{
    if bytes.is_empty() { return 0; }
    let last = bytes.len() - 1;
    let subscript = bytes[last] == b']';
    if !subscript && (!calls || bytes[last] != b')') { return 0; }

    let mut end = last;
    let mut depth: usize = 1;
    while end > 0
        invariant
            last + 1 == bytes.len(),
            subscript == (bytes@[last as int] == 93),
            subscript || (calls && bytes@[last as int] == 41),
            end <= last,
            1 <= depth <= bytes.len() - end,
            marker_open(bytes@, last as int, subscript, 1)
                == marker_open(bytes@, end as int, subscript, depth as int),
        decreases end,
    {
        let i = end - 1;
        let byte = bytes[i];
        if subscript {
            if byte == b'[' { return i; }
        } else if byte == b'(' {
            if depth == 1 { return i; }
            depth -= 1;
        } else if byte == b')' {
            depth += 1;
        }
        end = i;
    }
    0
}

/// An error in finally supersedes the report error and chains both tracebacks.
#[derive(PartialEq, Eq)]
pub enum PublicationResult { Success, ReportFailed, PublishFailed, Chained }

pub fn final_result(report_ok: bool, output_ok: bool) -> (result: PublicationResult)
    ensures
        (result == PublicationResult::Success) == (report_ok && output_ok),
        (result == PublicationResult::ReportFailed) == (!report_ok && output_ok),
        (result == PublicationResult::PublishFailed) == (report_ok && !output_ok),
        (result == PublicationResult::Chained) == (!report_ok && !output_ok),
{
    match (report_ok, output_ok) {
        (true, true) => PublicationResult::Success,
        (false, true) => PublicationResult::ReportFailed,
        (true, false) => PublicationResult::PublishFailed,
        (false, false) => PublicationResult::Chained,
    }
}

/// Publish the paths already observed even when collection fails.
pub(crate) fn finish_report<S,E,R,P,C>(state: S, prefix: &str, collect: R, publish: P, chain: C)
    -> (out: Result<(),E>)
    where R: FnOnce(S) -> (S,Result<(),E>), P: FnOnce(&str,S) -> Result<(),E>,
        C: FnOnce(E,E) -> E,
    requires collect.requires((state,)),
        forall|s:S| publish.requires((prefix,s)),
        forall|report:E, output:E| chain.requires((report,output)),
    ensures exists|s:S, report:Result<(),E>, output:Result<(),E>|
        #[trigger] collect.ensures((state,),(s,report)) &&
        #[trigger] publish.ensures((prefix,s),output) &&
        match (report,output) {
            (_,Ok(())) => out == report,
            (Ok(()),Err(error)) => out == Err(error),
            (Err(cause),Err(error)) => match out {
                Err(chained) => chain.ensures((cause,error),chained),
                Ok(()) => false,
            },
        },
{
    let (s, report) = collect(state);
    assert(collect.ensures((state,),(s,report)));
    let output = publish(prefix,s);
    assert(publish.ensures((prefix,s),output));
    match final_result(report.is_ok(), output.is_ok()) {
        PublicationResult::Success | PublicationResult::ReportFailed => report,
        PublicationResult::PublishFailed => output,
        PublicationResult::Chained => {
            let (Err(cause), Err(error)) = (report,output) else {
                unreachable!()
            };
            Err(chain(cause,error))
        }
    }
}

pub open spec fn json_space(byte: u8) -> bool {
    byte == 32 || byte == 9 || byte == 10 || byte == 13
}

spec fn whitespace_end(bytes: Seq<u8>, i: int) -> int
    decreases bytes.len() - i,
{
    if 0 <= i < bytes.len() && json_space(bytes[i]) { whitespace_end(bytes, i + 1) } else { i }
}

/// The first byte after JSON whitespace, including the end of the document.
fn skip_json_space(bytes: &[u8], start: usize) -> (end: usize)
    requires start <= bytes.len(),
    ensures start <= end <= bytes.len(), end as int == whitespace_end(bytes@, start as int),
        forall|i: int| start <= i < end ==> json_space(#[trigger] bytes@[i]),
        end < bytes.len() ==> !json_space(bytes@[end as int]),
{
    let mut i = start;
    while i < bytes.len()
        invariant start <= i <= bytes.len(), whitespace_end(bytes@, start as int) == whitespace_end(bytes@, i as int),
            forall|j: int| start <= j < i ==> json_space(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        if byte != 32 && byte != 9 && byte != 10 && byte != 13 { return i; }
        assert(whitespace_end(bytes@, i as int) == whitespace_end(bytes@, i as int + 1));
        i += 1;
    }
    i
}

pub open spec fn decimal_digit(b: u8) -> bool {
    48 <= b <= 57
}

pub open spec fn digit_end(bytes: Seq<u8>, start: int) -> int
    decreases bytes.len() - start,
{
    if 0 <= start < bytes.len() && decimal_digit(bytes[start]) {
        digit_end(bytes, start + 1)
    } else { start }
}

fn digits(bytes: &[u8], start: usize) -> (end: usize)
    requires start <= bytes.len(),
    ensures start <= end <= bytes.len(), end as int == digit_end(bytes@, start as int),
{
    let mut i = start;
    while i < bytes.len()
        invariant start <= i <= bytes.len(), digit_end(bytes@, start as int) == digit_end(bytes@, i as int),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if b < 48 || b > 57 { return i; }
        assert(digit_end(bytes@, i as int) == digit_end(bytes@, i as int + 1));
        i += 1;
    }
    i
}

pub open spec fn numeric_integer(bytes: Seq<u8>, i: int) -> Option<int> {
    if i < 0 || i >= bytes.len() { None }
    else if bytes[i] == 48 { Some(i + 1) }
    else if 49 <= bytes[i] <= 57 { Some(digit_end(bytes, i)) }
    else { None }
}

pub open spec fn numeric_fraction(bytes: Seq<u8>, i: int) -> int {
    if 0 <= i && i + 1 < bytes.len() && bytes[i] == 46 && decimal_digit(bytes[i+1]) {
        digit_end(bytes, i+1)
    } else { i }
}

pub open spec fn numeric_exponent(bytes: Seq<u8>, i: int) -> int {
    if 0 <= i && i + 1 < bytes.len() && (bytes[i] == 69 || bytes[i] == 101) {
        let first = if bytes[i+1] == 43 || bytes[i+1] == 45 { i+2 } else { i+1 };
        if first < bytes.len() && decimal_digit(bytes[first]) { digit_end(bytes, first) } else { i }
    } else { i }
}

pub open spec fn json_number_end(bytes: Seq<u8>, start: int) -> Option<int> {
    let first = if 0 <= start < bytes.len() && bytes[start] == 45 { start+1 } else { start };
    match numeric_integer(bytes, first) {
        Some(end) => Some(numeric_exponent(bytes, numeric_fraction(bytes, end))),
        None => None,
    }
}

/// Consume precisely the numeric prefix used by the historical JSON error scanner.
/// An incomplete fraction or exponent leaves its delimiter for the next diagnostic.
pub fn scan_json_number(bytes: &[u8], start: usize) -> (end: Option<usize>)
    requires start <= bytes.len(),
    ensures (match end { Some(n) => Some(n as int), None => None }) == json_number_end(bytes@, start as int),
        end.is_some() ==> start < end.unwrap() <= bytes.len(),
{
    let mut i = start;
    if i < bytes.len() && bytes[i] == 45 { i += 1; }
    if i == bytes.len() { return None; }
    let b = bytes[i];
    if b == 48 { i += 1; }
    else if b >= 49 && b <= 57 {
        let first = i;
        i = digits(bytes, first + 1);
        assert(digit_end(bytes@, first as int) == digit_end(bytes@, first as int + 1));
    } else { return None; }
    if bytes.len() - i >= 2 && bytes[i] == 46 {
        let b = bytes[i+1];
        if b >= 48 && b <= 57 { i = digits(bytes, i+1); }
    }
    let mantissa = i;
    if bytes.len() - i >= 2 && (bytes[i] == 69 || bytes[i] == 101) {
        i += 1;
        if bytes[i] == 43 || bytes[i] == 45 { i += 1; }
        if i < bytes.len() {
            let b = bytes[i];
            if b >= 48 && b <= 57 { return Some(digits(bytes, i)); }
        }
    }
    Some(mantissa)
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum JsonEscape { Simple, Unicode, Invalid, InvalidUnicode, Truncated }

pub open spec fn json_hex(b: u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 70 || 97 <= b <= 102
}

pub open spec fn simple_json_escape(b: u8) -> bool {
    b == 34 || b == 47 || b == 92 || b == 98 || b == 102 || b == 110 || b == 114 || b == 116
}

pub(super) open spec fn escape_kind(bytes: Seq<u8>, slash: int) -> JsonEscape {
    if slash + 1 >= bytes.len() { JsonEscape::Truncated }
    else if simple_json_escape(bytes[slash + 1]) { JsonEscape::Simple }
    else if bytes[slash + 1] != 117 { JsonEscape::Invalid }
    else if slash + 6 <= bytes.len()
        && forall|j: int| slash + 2 <= j < slash + 6 ==> json_hex(#[trigger] bytes[j])
    { JsonEscape::Unicode }
    else { JsonEscape::InvalidUnicode }
}

/// Classify a backslash's suffix and the number of bytes the diagnostic scanner may consume.
pub(super) fn json_escape(bytes: &[u8], slash: usize) -> (kind: JsonEscape)
    requires slash < bytes.len(), bytes@[slash as int] == 92,
    ensures kind == escape_kind(bytes@, slash as int),
{
    if slash + 1 == bytes.len() { return JsonEscape::Truncated; }
    let suffix = bytes[slash + 1];
    if suffix == 34 || suffix == 47 || suffix == 92 || suffix == 98
        || suffix == 102 || suffix == 110 || suffix == 114 || suffix == 116
    { return JsonEscape::Simple; }
    if suffix != 117 { return JsonEscape::Invalid; }
    if bytes.len() - slash < 6 { return JsonEscape::InvalidUnicode; }
    let end = slash + 6;
    let mut i = slash + 2;
    while i < end
        invariant slash + 2 <= i <= end, end == slash + 6, end <= bytes.len(),
            bytes@[slash as int + 1] == 117,
            forall|j: int| slash + 2 <= j < i ==> json_hex(#[trigger] bytes@[j]),
        decreases end - i,
    {
        let b = bytes[i];
        if !(48 <= b && b <= 57 || 65 <= b && b <= 70 || 97 <= b && b <= 102) {
            assert(!json_hex(bytes@[i as int]));
            return JsonEscape::InvalidUnicode;
        }
        i += 1;
    }
    JsonEscape::Unicode
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum StringToken { Closed, Unterminated, Control, Escape, UnicodeEscape }

/// Starting just inside a quoted value (or key), consume complete characters and escapes
/// until a closing quote or the first malformed character.
pub(super) open spec fn string_suffix(bytes: Seq<u8>, quote: int, i: int) -> (StringToken, int)
    decreases bytes.len() - i,
{
    if i < 0 || i >= bytes.len() { (StringToken::Unterminated, quote) }
    else if bytes[i] == 34 { (StringToken::Closed, i + 1) }
    else if bytes[i] < 32 { (StringToken::Control, i) }
    else if bytes[i] == 92 {
        match escape_kind(bytes, i) {
            JsonEscape::Simple => string_suffix(bytes, quote, i + 2),
            JsonEscape::Unicode => string_suffix(bytes, quote, i + 6),
            JsonEscape::Invalid => (StringToken::Escape, i),
            JsonEscape::InvalidUnicode => (StringToken::UnicodeEscape, i + 1),
            JsonEscape::Truncated => (StringToken::Unterminated, quote),
        }
    } else { string_suffix(bytes, quote, i + 1) }
}

pub(super) fn json_string(bytes: &[u8], quote: usize) -> (token: (StringToken, usize))
    requires quote < bytes.len(), bytes@[quote as int] == 34,
    ensures (token.0, token.1 as int) == string_suffix(bytes@, quote as int, quote as int + 1),
        quote <= token.1 <= bytes.len(),
        token.0 == StringToken::Closed ==> quote < token.1,
{
    let mut i = quote + 1;
    while i < bytes.len()
        invariant quote < i <= bytes.len(),
            string_suffix(bytes@, quote as int, quote as int + 1) == string_suffix(bytes@, quote as int, i as int),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        if byte == 34 { return (StringToken::Closed, i + 1); }
        if byte < 32 { return (StringToken::Control, i); }
        if byte == 92 {
            match json_escape(bytes, i) {
                JsonEscape::Truncated => return (StringToken::Unterminated, quote),
                JsonEscape::Invalid => return (StringToken::Escape, i),
                JsonEscape::InvalidUnicode => return (StringToken::UnicodeEscape, i + 1),
                JsonEscape::Simple => { i += 2; }
                JsonEscape::Unicode => { i += 6; }
            }
        } else { i += 1; }
    }
    (StringToken::Unterminated, quote)
}

pub open spec fn json_literal_width(bytes: Seq<u8>, start: int) -> nat {
    if path_part(bytes, start, "true".spec_bytes()) { "true".spec_bytes().len() }
    else if path_part(bytes, start, "false".spec_bytes()) { "false".spec_bytes().len() }
    else if path_part(bytes, start, "null".spec_bytes()) { "null".spec_bytes().len() }
    else if path_part(bytes, start, "NaN".spec_bytes()) { "NaN".spec_bytes().len() }
    else if path_part(bytes, start, "Infinity".spec_bytes()) { "Infinity".spec_bytes().len() }
    else if path_part(bytes, start, "-Infinity".spec_bytes()) { "-Infinity".spec_bytes().len() }
    else { 0 }
}

/// Python accepts the three non-finite constants in addition to the standard literals.
pub(super) fn literal_width(bytes: &[u8], start: usize) -> (width: usize)
    requires start <= bytes.len(),
    ensures width == json_literal_width(bytes@, start as int), start as int + width <= bytes.len(),
{
    proof { reveal(path_part); }
    if has_part(bytes, start, "true".as_bytes()) { "true".len() }
    else if has_part(bytes, start, "false".as_bytes()) { "false".len() }
    else if has_part(bytes, start, "null".as_bytes()) { "null".len() }
    else if has_part(bytes, start, "NaN".as_bytes()) { "NaN".len() }
    else if has_part(bytes, start, "Infinity".as_bytes()) { "Infinity".len() }
    else if has_part(bytes, start, "-Infinity".as_bytes()) { "-Infinity".len() }
    else { 0 }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Expect { Value, Key, Colon, After(bool), End }

#[derive(Clone, Copy, PartialEq, Eq)]
enum JsonFailure {
    Rejected, Extra, Comma, Colon, Key, Value, Unterminated, Control, Escape, UnicodeEscape, IntegerLimit(usize), Recursion(bool),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Turn { Stop(JsonFailure), Value, Key, Colon, Comma(bool), Open(bool), Close }

pub(crate) open spec fn byte_at(bytes: Seq<u8>, i: int) -> u8 {
    if 0 <= i < bytes.len() { bytes[i] } else { 0 }
}

fn peek(bytes: &[u8], i: usize) -> (b: u8)
    ensures b == byte_at(bytes@, i as int),
{
    if i < bytes.len() { bytes[i] } else { 0 }
}

#[derive(Clone, Copy)]
pub(crate) enum JsonEncoding { Utf8, Utf16Le, Utf16Be, Utf32Le, Utf32Be }

/// CPython json.detect_encoding gives four-byte BOMs precedence over two-byte BOMs.
pub(crate) open spec fn detected_encoding(bytes: Seq<u8>) -> (JsonEncoding, int) {
    let b0 = byte_at(bytes, 0); let b1 = byte_at(bytes, 1);
    let b2 = byte_at(bytes, 2); let b3 = byte_at(bytes, 3);
    if bytes.len() >= 4 && b0 == 255 && b1 == 254 && b2 == 0 && b3 == 0 { (JsonEncoding::Utf32Le, 4) }
    else if bytes.len() >= 4 && b0 == 0 && b1 == 0 && b2 == 254 && b3 == 255 { (JsonEncoding::Utf32Be, 4) }
    else if bytes.len() >= 2 && b0 == 255 && b1 == 254 { (JsonEncoding::Utf16Le, 2) }
    else if bytes.len() >= 2 && b0 == 254 && b1 == 255 { (JsonEncoding::Utf16Be, 2) }
    else if bytes.len() >= 3 && b0 == 239 && b1 == 187 && b2 == 191 { (JsonEncoding::Utf8, 3) }
    else if bytes.len() >= 4 && b0 == 0 {
        if b1 == 0 { (JsonEncoding::Utf32Be, 0) } else { (JsonEncoding::Utf16Be, 0) }
    }
    else if bytes.len() >= 4 && b1 == 0 {
        if b2 == 0 && b3 == 0 { (JsonEncoding::Utf32Le, 0) } else { (JsonEncoding::Utf16Le, 0) }
    }
    else if bytes.len() == 2 && b0 == 0 { (JsonEncoding::Utf16Be, 0) }
    else if bytes.len() == 2 && b1 == 0 { (JsonEncoding::Utf16Le, 0) }
    else { (JsonEncoding::Utf8, 0) }
}

fn config_encoding(bytes: &[u8]) -> (encoding: (JsonEncoding, usize))
    ensures (encoding.0, encoding.1 as int) == detected_encoding(bytes@), encoding.1 <= bytes.len(),
{
    let a = peek(bytes, 0); let b = peek(bytes, 1);
    let c = peek(bytes, 2); let d = peek(bytes, 3);
    if bytes.len() >= 4 {
        if a == 255 && b == 254 && c == 0 && d == 0 { return (JsonEncoding::Utf32Le, 4); }
        if a == 0 && b == 0 && c == 254 && d == 255 { return (JsonEncoding::Utf32Be, 4); }
    }
    if bytes.len() >= 2 {
        if a == 255 && b == 254 { return (JsonEncoding::Utf16Le, 2); }
        if a == 254 && b == 255 { return (JsonEncoding::Utf16Be, 2); }
    }
    if bytes.len() >= 3 && a == 239 && b == 187 && c == 191 { return (JsonEncoding::Utf8, 3); }
    if bytes.len() >= 4 && a == 0 {
        return if b == 0 { (JsonEncoding::Utf32Be, 0) } else { (JsonEncoding::Utf16Be, 0) };
    }
    if bytes.len() >= 4 && b == 0 {
        return if c == 0 && d == 0 { (JsonEncoding::Utf32Le, 0) } else { (JsonEncoding::Utf16Le, 0) };
    }
    if bytes.len() == 2 && a == 0 { return (JsonEncoding::Utf16Be, 0); }
    if bytes.len() == 2 && b == 0 { return (JsonEncoding::Utf16Le, 0); }
    (JsonEncoding::Utf8, 0)
}

/// Select the original payload after the detected signature. Keep the
/// encoding and offset to diagnose a codec failure on the same file.
pub(crate) fn config_payload(bytes: &[u8]) -> (out: (JsonEncoding, usize, &[u8]))
    ensures
        (out.0, out.1 as int) == detected_encoding(bytes@),
        out.1 <= bytes.len(),
        out.2@ == bytes@.subrange(out.1 as int, bytes.len() as int),
{
    let (encoding, start) = config_encoding(bytes);
    (encoding, start, member_slice(bytes, start, bytes.len()))
}

/// The decoder and its diagnostic use the same width and byte order.
fn wide_config_codec(encoding: JsonEncoding) -> (codec: Option<(bool, bool, &'static str)>)
    ensures codec == match encoding {
        JsonEncoding::Utf8 => None,
        JsonEncoding::Utf16Le => Some((false, true, "utf-16-le")),
        JsonEncoding::Utf16Be => Some((false, false, "utf-16-be")),
        JsonEncoding::Utf32Le => Some((true, true, "utf-32-le")),
        JsonEncoding::Utf32Be => Some((true, false, "utf-32-be")),
    },
{
    match encoding {
        JsonEncoding::Utf8 => None,
        JsonEncoding::Utf16Le => Some((false, true, "utf-16-le")),
        JsonEncoding::Utf16Be => Some((false, false, "utf-16-be")),
        JsonEncoding::Utf32Le => Some((true, true, "utf-32-le")),
        JsonEncoding::Utf32Be => Some((true, false, "utf-32-be")),
    }
}

spec fn wide_failure(bytes: Seq<u8>, start: int, utf32: bool, little: bool) -> Option<(int, int, bool)>
    recommends 0 <= start <= bytes.len()
    decreases bytes.len() - start,
{
    let width: int = if utf32 { 4 } else { 2 };
    if start >= bytes.len() { None }
    else if bytes.len() - start < width { Some((start, bytes.len() as int, false)) }
    else if utf32 && (if little { bytes[start + 3] != 0 || bytes[start + 2] > 16 }
        else { bytes[start] != 0 || bytes[start + 1] > 16 }) { Some((start, start + width, true)) }
    else { wide_failure(bytes, start + width, utf32, little) }
}

/// Python's surrogatepass accepts unpaired surrogate code units during decoding.
/// A partial code unit or a UTF-32 value above U+10FFFF is still an error.
fn wide_decode_error(bytes: &[u8], start: usize, utf32: bool, little: bool)
    -> (error: Option<(usize, usize, bool)>)
    requires start <= bytes.len(),
    ensures match error {
        None => wide_failure(bytes@, start as int, utf32, little).is_none(),
        Some((first, end, range)) =>  start <= first < end <= bytes.len()
            && wide_failure(bytes@, start as int, utf32, little) == Some((first as int, end as int, range)),
    }
{
    let width: usize = if utf32 { 4 } else { 2 };
    let mut i = start;
    while i < bytes.len()
        invariant start <= i <= bytes.len(), width == (if utf32 { 4usize } else { 2usize }),
            wide_failure(bytes@, start as int, utf32, little) == wide_failure(bytes@, i as int, utf32, little),
        decreases bytes.len() - i,
    {
        proof { reveal(wide_failure); }
        if bytes.len() - i < width { return Some((i, bytes.len(), false)); }
        if utf32 && (if little { bytes[i + 3] != 0 || bytes[i + 2] > 16 }
            else { bytes[i] != 0 || bytes[i + 1] > 16 }) { return Some((i, i + width, true)); }
        i += width;
    }
    None
}

spec fn close_byte(object: bool) -> u8 { if object { 125 } else { 93 } }

fn closing(object: bool) -> (b: u8)
    ensures b == close_byte(object),
{ if object { 125 } else { 93 } }

spec fn integer_width(bytes: Seq<u8>, i: int, end: int) -> int {
    let first = if byte_at(bytes, i) == 45 { i + 1 } else { i };
    if first < end && (forall|j: int| first <= j < end ==> decimal_digit(#[trigger] bytes[j]))
    { end - first } else { 0 }
}

/// Python bounds integer conversion only. A fraction or exponent is decoded as a float.
fn exceeds_integer_limit(bytes: &[u8], i: usize, end: usize, limit: usize) -> (width: usize)
    requires i < end <= bytes.len(),
    ensures width == (if limit > 0 && integer_width(bytes@, i as int, end as int) > limit
        { integer_width(bytes@, i as int, end as int) } else { 0 }),
{
    let first = if bytes[i] == 45 { i + 1 } else { i };
    if limit == 0 || end - first <= limit { return 0; }
    let mut j = first;
    while j < end
        invariant first <= j <= end, end <= bytes.len(),
            i < end, first == (if byte_at(bytes@, i as int) == 45 { i as int + 1 } else { i as int }),
            forall|k: int| first <= k < j ==> decimal_digit(#[trigger] bytes@[k]),
        decreases end - j,
    {
        if bytes[j] < 48 || bytes[j] > 57 {
            assert(!decimal_digit(bytes@[j as int]));
            return 0;
        }
        j += 1;
    }
    end - first
}

/// One grammatical action at the first nonblank byte. Finishing a quoted key consumes
/// the same token as a quoted value, but leaves its object expecting a colon.
spec fn grammar_turn(bytes: Seq<u8>, i: int, expect: Expect, max_digits: usize) -> (Turn, int) {
    let b = byte_at(bytes, i);
    match expect {
        Expect::End => (Turn::Stop(JsonFailure::Extra), i),
        Expect::After(object) => {
            if b == close_byte(object) { (Turn::Close, i + 1) }
            else if b == 44 { (Turn::Comma(object), i + 1) }
            else { (Turn::Stop(JsonFailure::Comma), i) }
        }
        Expect::Colon => if b == 58 { (Turn::Colon, i + 1) } else { (Turn::Stop(JsonFailure::Colon), i) },
        _ => {
            if expect == Expect::Key && b != 34 { (Turn::Stop(JsonFailure::Key), i) }
            else if b == 123 || b == 91 {
                let object = b == 123;
                let first = whitespace_end(bytes, i + 1);
                if byte_at(bytes, first) == close_byte(object) { (Turn::Value, first + 1) }
                else { (Turn::Open(object), first) }
            } else if b == 34 {
                let (string, end) = string_suffix(bytes, i, i + 1);
                let turn = match string {
                    StringToken::Closed => if expect == Expect::Key { Turn::Key } else { Turn::Value },
                    StringToken::Unterminated => Turn::Stop(JsonFailure::Unterminated),
                    StringToken::Control => Turn::Stop(JsonFailure::Control),
                    StringToken::Escape => Turn::Stop(JsonFailure::Escape),
                    StringToken::UnicodeEscape => Turn::Stop(JsonFailure::UnicodeEscape),
                };
                (turn, end)
            } else {
                let width = json_literal_width(bytes, i);
                if width > 0 { (Turn::Value, i + width) }
                else {
                    match json_number_end(bytes, i) {
                        Some(end) => {
                            let width = integer_width(bytes, i, end);
                            if max_digits > 0 && width > max_digits { (Turn::Stop(JsonFailure::IntegerLimit(width as usize)), i) }
                            else { (Turn::Value, end) }
                        }
                        None => (Turn::Stop(JsonFailure::Value), i),
                    }
                }
            }
        }
    }
}

fn read_turn(bytes: &[u8], i: usize, expect: Expect, max_digits: usize) -> (step: (Turn, usize))
    requires i <= bytes.len(),
    ensures (step.0, step.1 as int) == grammar_turn(bytes@, i as int, expect, max_digits),
        i <= step.1 <= bytes.len(),
        !(step.0 is Stop) ==> i < step.1,
{
    let b = peek(bytes, i);
    match expect {
        Expect::End => (Turn::Stop(JsonFailure::Extra), i),
        Expect::After(object) => {
            if b == closing(object) { (Turn::Close, i + 1) }
            else if b == 44 { (Turn::Comma(object), i + 1) }
            else { (Turn::Stop(JsonFailure::Comma), i) }
        }
        Expect::Colon => {
            if b == 58 { (Turn::Colon, i + 1) } else { (Turn::Stop(JsonFailure::Colon), i) }
        }
        _ => {
            if matches!(expect, Expect::Key) && b != 34 { return (Turn::Stop(JsonFailure::Key), i); }
            if b == 123 || b == 91 {
                let object = b == 123;
                let first = skip_json_space(bytes, i + 1);
                if peek(bytes, first) == closing(object) { (Turn::Value, first + 1) }
                else { (Turn::Open(object), first) }
            } else if b == 34 {
                let (string, end) = json_string(bytes, i);
                let turn = match string {
                    StringToken::Closed => if matches!(expect, Expect::Key) { Turn::Key } else { Turn::Value },
                    StringToken::Unterminated => Turn::Stop(JsonFailure::Unterminated),
                    StringToken::Control => Turn::Stop(JsonFailure::Control),
                    StringToken::Escape => Turn::Stop(JsonFailure::Escape),
                    StringToken::UnicodeEscape => Turn::Stop(JsonFailure::UnicodeEscape),
                };
                (turn, end)
            } else {
                let width = literal_width(bytes, i);
                if width > 0 { (Turn::Value, i + width) }
                else {
                    match scan_json_number(bytes, i) {
                        Some(end) => {
                            let width = exceeds_integer_limit(bytes, i, end, max_digits);
                            if width > 0 { (Turn::Stop(JsonFailure::IntegerLimit(width)), i) }
                            else { (Turn::Value, end) }
                        }
                        None => (Turn::Stop(JsonFailure::Value), i),
                    }
                }
            }
        }
    }
}

spec fn finished(parents: Seq<bool>) -> Expect {
    if parents.len() == 0 { Expect::End } else { Expect::After(parents.last()) }
}

spec fn expect_member(object: bool) -> Expect { if object { Expect::Key } else { Expect::Value } }

spec fn depth_error(bytes: Seq<u8>, i: int, expect: Expect, depth: int, limit: Option<usize>) -> bool {
    &&& expect == Expect::Value
    &&& limit is Some
    &&& depth >= limit.unwrap() as int
    &&& (byte_at(bytes, i) == 91 || byte_at(bytes, i) == 123)
}

/// The diagnostic returned by the first failed transition from this container stack.
spec fn document_error(bytes: Seq<u8>, cursor: int, expect: Expect, parents: Seq<bool>, first_value: bool, max_digits: usize, max_depth: Option<usize>)
    -> (JsonFailure, int)
    decreases bytes.len() - cursor,
{
    if cursor < 0 || cursor > bytes.len() || (expect == Expect::End && (first_value || cursor == bytes.len())) {
        (JsonFailure::Rejected, cursor)
    } else {
        let i = whitespace_end(bytes, cursor);
        if depth_error(bytes, i, expect, parents.len() as int, max_depth) {
            (JsonFailure::Recursion(byte_at(bytes, i) == 123), i)
        } else {
            let (turn, offset) = grammar_turn(bytes, i, expect, max_digits);
            if turn is Stop { (turn->Stop_0, offset) }
            else if offset <= cursor || offset > bytes.len() { (JsonFailure::Rejected, cursor) }
            else {
                match turn {
                    Turn::Value => document_error(bytes, offset, finished(parents), parents, first_value, max_digits, max_depth),
                    Turn::Key => document_error(bytes, offset, Expect::Colon, parents, first_value, max_digits, max_depth),
                    Turn::Colon => document_error(bytes, offset, Expect::Value, parents, first_value, max_digits, max_depth),
                    Turn::Comma(object) => document_error(bytes, offset, expect_member(object), parents, first_value, max_digits, max_depth),
                    Turn::Open(object) => document_error(bytes, offset, expect_member(object), parents.push(object), first_value, max_digits, max_depth),
                    Turn::Close => {
                        let outer = parents.drop_last();
                        document_error(bytes, offset, finished(outer), outer, first_value, max_digits, max_depth)
                    }
                    Turn::Stop(reason) => (reason, offset),
                }
            }
        }
    }
}

/// Run the grammar iteratively so deeply nested malformed reports use a bounded call stack.
fn scan_json(bytes: &[u8], start: usize, first_value: bool, max_digits: usize, max_depth: Option<usize>) -> (result: (JsonFailure, usize))
    requires start <= bytes.len(),
    ensures start <= result.1 <= bytes.len(),
        result.0 == JsonFailure::Rejected ==> start < result.1,
        (result.0, result.1 as int) == document_error(bytes@, start as int, Expect::Value, Seq::empty(), first_value, max_digits, max_depth),
{
    let mut cursor = start;
    let mut expect = Expect::Value;
    let mut parents: Vec<bool> = Vec::new();
    loop
        invariant start <= cursor <= bytes.len(),
            expect == Expect::End ==> start < cursor,
            expect is After ==> parents.len() > 0,
            document_error(bytes@, start as int, Expect::Value, Seq::empty(), first_value, max_digits, max_depth)
                == document_error(bytes@, cursor as int, expect, parents@, first_value, max_digits, max_depth),
        decreases bytes.len() - cursor,
    {
        if matches!(expect, Expect::End) && (first_value || cursor == bytes.len()) {
            return (JsonFailure::Rejected, cursor);
        }
        let i = skip_json_space(bytes, cursor);
        if let Some(limit) = max_depth {
            if parents.len() >= limit && matches!(expect, Expect::Value) {
                let b = peek(bytes, i);
                if b == 91 || b == 123 { return (JsonFailure::Recursion(b == 123), i); }
            }
        }
        let (turn, offset) = read_turn(bytes, i, expect, max_digits);
        assert((turn, offset as int) == grammar_turn(bytes@, whitespace_end(bytes@, cursor as int), expect, max_digits));
        match turn {
            Turn::Stop(reason) => return (reason, offset),
            Turn::Open(object) => {
                parents.push(object);
                expect = if object { Expect::Key } else { Expect::Value };
            }
            Turn::Comma(object) => { expect = if object { Expect::Key } else { Expect::Value }; }
            Turn::Key => { expect = Expect::Colon; }
            Turn::Colon => { expect = Expect::Value; }
            Turn::Value | Turn::Close => {
                if matches!(turn, Turn::Close) {
                    assert(expect is After);
                    parents.pop();
                }
                expect = if parents.len() == 0 { Expect::End } else { Expect::After(parents[parents.len()-1]) };
            }
        }
        cursor = offset;
    }
}

fn scan_document(bytes: &[u8]) -> (result: (JsonFailure, usize))
    ensures result.1 <= bytes.len(),
        (result.0, result.1 as int) == document_error(bytes@, 0, Expect::Value, Seq::empty(), false, 0, None),
{
    scan_json(bytes, 0, false, 0, None)
}

enum LegacyConfig<'a> { Rejected, Object(&'a [u8]), Operand(&'a [u8]) }

/// A serde rejection can still be a valid Python document. Only a complete,
/// UTF-8 document can supply the legacy object or operand.
fn legacy_config_document(bytes: &[u8], utf8: bool, max_digits: usize)
    -> (out: LegacyConfig<'_>)
    ensures
        match out {
            LegacyConfig::Rejected => !utf8 ||
                ({
                    let start = whitespace_end(bytes@, 0);
                    let end = before_json_space(bytes@, bytes.len() as int);
                    start >= end || document_error(bytes@.subrange(start, end), 0,
                        Expect::Value, Seq::empty(), false, max_digits, None).0 != JsonFailure::Rejected
                }),
            LegacyConfig::Object(doc) | LegacyConfig::Operand(doc) =>
                utf8 && doc.len() > 0 &&
                doc@ == bytes@.subrange(whitespace_end(bytes@, 0),
                    before_json_space(bytes@, bytes.len() as int)) &&
                document_error(doc@, 0, Expect::Value, Seq::empty(), false, max_digits, None).0
                    == JsonFailure::Rejected &&
                (out is Object) == (doc@[0] == 123),
        },
{
    if !utf8 { return LegacyConfig::Rejected; }
    let start = skip_json_space(bytes, 0);
    let end = trim_json_end(bytes, bytes.len());
    if start >= end { return LegacyConfig::Rejected; }
    let doc = member_slice(bytes, start, end);
    if !matches!(scan_json(doc, 0, false, max_digits, None).0, JsonFailure::Rejected) {
        return LegacyConfig::Rejected;
    }
    if doc[0] == b'{' { LegacyConfig::Object(doc) } else { LegacyConfig::Operand(doc) }
}

fn recover_legacy_config<'a,T,E,P,O,H>(
    input: LegacyConfig<'a>, error: E, host: bool, project: P, operand: O, host_error: H,
) -> (out: Result<T,E>)
    where P: FnOnce(&'a [u8]) -> Option<T>, O: FnOnce(&'a [u8]) -> T,
        H: FnOnce(T,E) -> E,
    requires
        input is Object ==> project.requires((input->Object_0,)),
        input is Operand ==> operand.requires((input->Operand_0,)),
        forall|value:T| input is Operand && host && #[trigger] operand.ensures((input->Operand_0,), value)
            ==> host_error.requires((value,error)),
    ensures match input {
        LegacyConfig::Rejected => out == Err(error),
        LegacyConfig::Object(doc) => match out {
            Ok(value) => project.ensures((doc,),Some(value)),
            Err(reported) => reported == error && project.ensures((doc,),None),
        },
        LegacyConfig::Operand(doc) => if host {
            exists|value:T| #[trigger] operand.ensures((doc,),value)
                && out is Err && host_error.ensures((value,error),out->Err_0)
        } else {
            out is Ok && operand.ensures((doc,),out->Ok_0)
        },
    },
{
    match input {
        LegacyConfig::Rejected => Err(error),
        LegacyConfig::Object(doc) => match project(doc) {
            Some(value) => Ok(value),
            None => Err(error),
        },
        LegacyConfig::Operand(doc) => {
            let value = operand(doc);
            assert(operand.ensures((doc,),value));
            if host { Err(host_error(value,error)) } else { Ok(value) }
        }
    }
}

/// Legacy config recovery is enabled only for the host and project settings.
/// Registries keep the shared parser's original error and never recover it.
pub(crate) fn config_parse<'a,T,E,A,B>(
    parsed: Result<T,E>, source: &'a [u8], max_digits: usize, host: bool, project_settings: bool,
    project: A, recover: B,
) -> (out: Result<T,E>)
    where A: FnOnce(T,&'a [u8],bool) -> T, B: FnOnce(E,&'a [u8],usize,bool) -> Result<T,E>,
    requires host || project_settings ==> match parsed {
        Ok(value) => project.requires((value,source,host)),
        Err(error) => recover.requires((error,source,max_digits,host)),
    },
    ensures if !host && !project_settings { out == parsed } else {
        match parsed {
            Ok(value) => match out {
                Ok(projected) => project.ensures((value,source,host), projected),
                Err(_) => false,
            },
            Err(error) => recover.ensures((error,source,max_digits,host), out),
        }
    },
{
    if host || project_settings {
        match parsed {
            Ok(value) => Ok(project(value,source,host)),
            Err(error) => recover(error,source,max_digits,host),
        }
    } else {
        parsed
    }
}

/// Runner replies and embedded text accept one UTF-8 signature. Configuration
/// files have already passed through config_text before the shared parser.
pub(crate) fn json_payload(bytes: &[u8]) -> (body: &[u8])
    ensures body@ == if bytes@.len() >= 3 && bytes@[0] == 239 && bytes@[1] == 187 && bytes@[2] == 191 {
        bytes@.subrange(3, bytes@.len() as int)
    } else { bytes@ },
{
    match config_encoding(bytes) {
        (JsonEncoding::Utf8, 3) => member_slice(bytes, 3, bytes.len()),
        _ => bytes,
    }
}

/// Consume one complete value and leave the containing object's delimiter untouched.
fn value_end(bytes: &[u8], start: usize) -> (end: Option<usize>)
    requires start <= bytes.len(),
    ensures end.is_some() ==> start < end.unwrap() <= bytes.len(),
        end.is_some() == (document_error(bytes@, start as int, Expect::Value, Seq::empty(), true, 0, None).0 == JsonFailure::Rejected),
        end.is_some() ==> end.unwrap() as int == document_error(bytes@, start as int, Expect::Value, Seq::empty(), true, 0, None).1,
{
    let (failure, end) = scan_json(bytes, start, true, 0, None);
    if matches!(failure, JsonFailure::Rejected) { Some(end) } else { None }
}

spec fn hex_character(n: int) -> u8 { if n < 10 { (48 + n) as u8 } else { (87 + n) as u8 } }

fn hex_character_byte(n: u32) -> (b: u8)
    requires n < 16,
    ensures b == hex_character(n as int),
{
    if n < 10 { (48 + n) as u8 } else { (87 + n) as u8 }
}

/// Python's ensure_ascii encoder writes four lower-case digits for each UTF-16 unit.
spec fn repr_hex(value: int, width: nat) -> Seq<char>
    decreases width,
{
    if width == 0 { Seq::empty() }
    else { repr_hex(value / 16, (width - 1) as nat).push(hex_character(value % 16) as char) }
}

fn push_repr_hex(out: &mut String, value: u32, width: u8)
    requires width <= 8,
    ensures final(out)@ == old(out)@ + repr_hex(value as int, width as nat),
    decreases width,
{
    if width > 0 {
        push_repr_hex(out, value / 16, width - 1);
        out.push(hex_character_byte(value % 16) as char);
        assert(out@ =~= old(out)@ + repr_hex(value as int, width as nat));
    }
}

spec fn repr_scalar(c: char, quote: char, printable: bool) -> Seq<char> {
    match c {
        '\n' => seq!['\\', 'n'],
        '\r' => seq!['\\', 'r'],
        '\t' => seq!['\\', 't'],
        _ if c == '\\' || c == quote => seq!['\\', c],
        _ if printable => seq![c],
        _ if (c as int) < 256 => seq!['\\', 'x'] + repr_hex(c as int, 2),
        _ if (c as int) < 65536 => seq!['\\', 'u'] + repr_hex(c as int, 4),
        _ => seq!['\\', 'U'] + repr_hex(c as int, 8),
    }
}

fn push_repr_scalar(out: &mut String, c: char, quote: char, printable: bool)
    ensures final(out)@ == old(out)@ + repr_scalar(c, quote, printable),
{
    let short = match c {
        '\n' => Some('n'), '\r' => Some('r'), '\t' => Some('t'),
        _ if c == '\\' || c == quote => Some(c),
        _ => None,
    };
    if let Some(code) = short {
        out.push('\\');
        out.push(code);
    } else if printable {
        out.push(c);
    } else {
        let n = c as u32;
        let (code, width) = if n < 256 { ('x', 2u8) }
            else if n < 65536 { ('u', 4u8) } else { ('U', 8u8) };
        out.push('\\');
        out.push(code);
        push_repr_hex(out, n, width);
    }
    assert(out@ =~= old(out)@ + repr_scalar(c, quote, printable));
}

spec fn repr_delimiter(bytes: Seq<u8>) -> char {
    if bytes.contains(39u8) && !bytes.contains(34u8) { '"' } else { '\'' }
}

spec fn repr_body(chars: Seq<char>, quote: char, observations: Seq<bool>, count: int) -> Seq<char>
    decreases count,
{
    if count <= 0 { seq![quote] } else {
        repr_body(chars, quote, observations.take(count - 1), count - 1)
            + repr_scalar(chars[count - 1], quote, observations[count - 1])
    }
}

/// ASCII space and graphic characters are printable. Only the invoking
/// interpreter's non-ASCII repertoire needs a Unicode observation.
pub(crate) fn python_printable<F: FnOnce(char) -> bool>(c: char, unicode: F) -> (yes: bool)
    requires c as int >= 128 ==> unicode.requires((c,)),
    ensures if (c as int) < 128 { yes == (32 <= c as int <= 126) }
        else { unicode.ensures((c,), yes) },
{
    let code = c as u32;
    if code < 128 {
        code == 32 || (33 <= code && code < 127)
    } else {
        unicode(c)
    }
}

/// Quoting, escaping and the order of the diagnostic characters are verified
/// for every printability observation.
fn quoted_python_string<F: Fn(char) -> bool>(text: &str, printable: F) -> (out: String)
    requires forall|c: char| printable.requires((c,)),
    ensures exists|seen: Seq<bool>| {
        &&& seen.len() == text@.len()
        &&& forall|i: int| 0 <= i < seen.len() ==> printable.ensures((text@[i],), #[trigger] seen[i])
        &&& out@ == (#[trigger] repr_body(text@, repr_delimiter(text.spec_bytes()), seen, text@.len() as int)).push(repr_delimiter(text.spec_bytes()))
    },
{
    let bytes = text.as_bytes();
    let quote = if bytes.contains(&39u8) && !bytes.contains(&34u8) { '"' } else { '\'' };
    assert(quote == repr_delimiter(text.spec_bytes()));
    let mut out = String::new();
    out.push(quote);
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = text.chars();
    let ghost mut seen = Seq::<bool>::empty();
    loop
        invariant
            forall|c: char| printable.requires((c,)),
            seen.len() <= text@.len(),
            chars.remaining() == text@.skip(seen.len() as int),
            forall|i: int| 0 <= i < seen.len() ==> printable.ensures((text@[i],), #[trigger] seen[i]),
            out@ == repr_body(text@, quote, seen, seen.len() as int),
            quote == repr_delimiter(text.spec_bytes()),
        decreases text@.len() - seen.len(),
    {
        match chars.next() {
            None => {
                out.push(quote);
                return out;
            }
            Some(c) => {
                let yes = printable(c);
                push_repr_scalar(&mut out, c, quote, yes);
                proof {
                    let count = seen.len() as int;
                    assert(c == text@[count]);
                    text@.lemma_seq_skip_skip(count);
                    let next = seen.push(yes);
                    assert(next.take(count) =~= seen);
                    assert forall|i: int| 0 <= i < next.len() implies
                        printable.ensures((text@[i],), #[trigger] next[i]) by {
                        if i < count { assert(next[i] == seen[i]); }
                    }
                    assert(repr_body(text@, quote, next, count+1)
                        == repr_body(text@, quote, seen, count) + repr_scalar(c, quote, yes));
                    seen = next;
                }
            }
        }
    }
}

spec fn escaped_unit(unit: int) -> Seq<u8> {
    seq![92u8, 117u8, hex_character(unit / 4096), hex_character(unit / 256 % 16),
        hex_character(unit / 16 % 16), hex_character(unit % 16)]
}

fn append_unit(bytes: &mut Vec<u8>, unit: u32)
    requires unit <= 65535,
    ensures final(bytes)@ == old(bytes)@ + escaped_unit(unit as int),
{
    bytes.push(92);
    bytes.push(117);
    bytes.push(hex_character_byte(unit / 4096));
    bytes.push(hex_character_byte(unit / 256 % 16));
    bytes.push(hex_character_byte(unit / 16 % 16));
    bytes.push(hex_character_byte(unit % 16));
    assert(bytes@ =~= old(bytes)@ + escaped_unit(unit as int));
}

spec fn escaped_character(c: char) -> Seq<u8> {
    let n = c as int;
    if n < 127 { seq![n as u8] }
    else if n <= 65535 { escaped_unit(n) }
    else {
        let rest = n - 65536;
        escaped_unit(55296 + rest / 1024) + escaped_unit(56320 + rest % 1024)
    }
}

fn append_character(bytes: &mut Vec<u8>, c: char)
    ensures final(bytes)@ == old(bytes)@ + escaped_character(c),
{
    let n = c as u32;
    if n < 127 { bytes.push(n as u8); }
    else if n <= 65535 { append_unit(bytes, n); }
    else {
        let rest = n - 65536;
        append_unit(bytes, 55296 + rest / 1024);
        append_unit(bytes, 56320 + rest % 1024);
    }
    assert(bytes@ =~= old(bytes)@ + escaped_character(c));
}

spec fn short_escape(c: char) -> Option<u8> {
    match c as u32 {
        8 => Some(98), 9 => Some(116), 10 => Some(110), 12 => Some(102),
        13 => Some(114), 34 => Some(34), 92 => Some(92), _ => None,
    }
}

spec fn json_string_character(c: char) -> Seq<u8> {
    match short_escape(c) {
        Some(code) => seq![92u8, code],
        None if (c as int) < 32 => escaped_unit(c as int),
        None => escaped_character(c),
    }
}

fn append_json_string_character(bytes: &mut Vec<u8>, c: char)
    ensures final(bytes)@ == old(bytes)@ + json_string_character(c),
{
    let short: Option<u8> = match c as u32 {
        8 => Some(98), 9 => Some(116), 10 => Some(110), 12 => Some(102),
        13 => Some(114), 34 => Some(34), 92 => Some(92), _ => None,
    };
    if let Some(code) = short {
        bytes.push(92);
        bytes.push(code);
    } else if (c as u32) < 32 {
        append_unit(bytes, c as u32);
    } else {
        append_character(bytes, c);
    }
    assert(bytes@ =~= old(bytes)@ + json_string_character(c));
}

spec fn json_string_prefix(chars: Seq<char>, count: int) -> Seq<u8>
    decreases count,
{
    if count <= 0 { seq![34u8] }
    else { json_string_prefix(chars, count - 1) + json_string_character(chars[count - 1]) }
}

fn quoted_json_string(text: &str) -> (bytes: Vec<u8>)
    ensures bytes@ == json_string_prefix(text@, text@.len() as int) + seq![34u8],
{
    let mut bytes = Vec::new();
    bytes.push(34);
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = text.chars();
    let ghost mut count = 0int;
    loop
        invariant chars.remaining() == text@.skip(count), 0 <= count <= text@.len(),
            bytes@ == json_string_prefix(text@, count),
        decreases text@.len() - count,
    {
        match chars.next() {
            None => {
                bytes.push(34);
                assert(bytes@ =~= json_string_prefix(text@, count) + seq![34u8]);
                return bytes;
            }
            Some(c) => {
                append_json_string_character(&mut bytes, c);
                assert(json_string_prefix(text@, count + 1) == json_string_prefix(text@, count) + json_string_character(c));
                proof {
                    text@.lemma_seq_skip_skip(count);
                    count = count + 1;
                }
            }
        }
    }
}

spec fn wire_prefix(chars: Seq<char>, count: int) -> Seq<u8>
    decreases count,
{
    if count <= 0 { Seq::empty() }
    else { wire_prefix(chars, count - 1) + escaped_character(chars[count - 1]) }
}

/// The formatter has already escaped quotes and JSON control characters. Encode
/// the remaining Unicode scalars into the ASCII transport used on runner stdin.
fn append_wire_text(bytes: &mut Vec<u8>, text: &str)
    ensures final(bytes)@ == old(bytes)@ + wire_prefix(text@, text@.len() as int),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = text.chars();
    let ghost mut count = 0int;
    loop
        invariant chars.remaining() == text@.skip(count), 0 <= count <= text@.len(),
            bytes@ == old(bytes)@ + wire_prefix(text@, count),
        decreases text@.len() - count,
    {
        match chars.next() {
            None => return,
            Some(c) => {
                append_character(bytes, c);
                assert(wire_prefix(text@, count + 1) == wire_prefix(text@, count) + escaped_character(c));
                assert(bytes@ =~= old(bytes)@ + wire_prefix(text@, count + 1));
                proof {
                    text@.lemma_seq_skip_skip(count);
                    count = count + 1;
                }
            }
        }
    }
}

spec fn wire_text(text: &str) -> Seq<u8> {
    wire_prefix(text@, text@.len() as int)
}

/// Serde supplies the position within each nested array or object.
pub(crate) fn member_separator<E, W: FnOnce(&'static str) -> Result<(), E>>(
    first: bool, write: W,
) -> (out: Result<(), E>)
    requires !first ==> write.requires((", ",)),
    ensures if first { out == Ok(()) } else { write.ensures((", ",), out) },
{
    if first { Ok(()) } else { write(", ") }
}

spec fn request_field(prefix: Seq<u8>, key: &str, json: Option<&str>) -> Seq<u8> {
    match json {
        None => prefix,
        Some(value) => prefix + (if prefix.len() == 1 { seq![] } else { seq![44u8, 32u8] })
            + wire_text(key) + wire_text(value),
    }
}

fn append_field(bytes: &mut Vec<u8>, key: &str, json: Option<&str>)
    ensures final(bytes)@ == request_field(old(bytes)@, key, json),
{
    if let Some(value) = json {
        if bytes.len() != 1 {
            bytes.push(44);
            bytes.push(32);
        }
        append_wire_text(bytes, key);
        append_wire_text(bytes, value);
        assert(bytes@ =~= request_field(old(bytes)@, key, json));
    }
}

/// Optional members follow the original runner protocol order. Each supplied
/// value is already JSON text formatted with Python's comma and colon spacing.
fn request_bytes(operation: Option<&str>, path: Option<&str>, limit: Option<&str>, original: Option<&str>)
    -> (bytes: Vec<u8>)
    ensures ({
        let operation_fields = request_field(seq![123u8], "\"operation\": ", operation);
        let path_fields = request_field(operation_fields, "\"path\": ", path);
        let limit_fields = request_field(path_fields, "\"limit\": ", limit);
        bytes@ == request_field(limit_fields, "\"original\": ", original) + seq![125u8, 10u8]
    }),
{
    let mut bytes = Vec::new();
    bytes.push(123);
    append_field(&mut bytes, "\"operation\": ", operation);
    append_field(&mut bytes, "\"path\": ", path);
    append_field(&mut bytes, "\"limit\": ", limit);
    append_field(&mut bytes, "\"original\": ", original);
    let ghost fields = bytes@;
    bytes.push(125);
    bytes.push(10);
    assert(bytes@ =~= fields + seq![125u8, 10u8]);
    bytes
}

/// Positions in the original command are Unicode character offsets and one-based line/column.
pub open spec fn position_after(bytes: Seq<u8>, n: int) -> (int, int, int)
    recommends 0 <= n <= bytes.len()
    decreases n,
{
    if n <= 0 { (1, 1, 0) } else {
        let previous = position_after(bytes, n - 1);
        let byte = bytes[n - 1];
        if byte == 10 { (previous.0 + 1, 1, previous.2 + 1) }
        else if byte < 128 || byte >= 192 { (previous.0, previous.1 + 1, previous.2 + 1) }
        else { previous }
    }
}

pub fn diagnostic_position(bytes: &[u8]) -> (pos: (u128, u128, u128))
    ensures (pos.0 as int, pos.1 as int, pos.2 as int) == position_after(bytes@, bytes.len() as int),
{
    let (mut line, mut column, mut chars) = (1u128, 1u128, 0u128);
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), line <= i as int + 1, column <= i as int + 1, chars <= i as int,
            (line as int, column as int, chars as int) == position_after(bytes@, i as int),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        if byte == 10 { line += 1; column = 1; chars += 1; }
        else if byte < 128 || byte >= 192 { column += 1; chars += 1; }
        i += 1;
    }
    (line, column, chars)
}

pub fn charge_original(remaining: u64, size: u64) -> (left: Option<u64>)
    ensures left.is_some() == (size <= remaining),
        left.is_some() ==> left.unwrap() as int + size as int == remaining as int,
{
    if size > remaining { None } else { Some(remaining - size) }
}

// Values are rendered recursively at the serde boundary. Keep the original
// insertion order and use CPython's repr separators inside nested messages.
spec fn joined_parts(values: Seq<String>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 || n > values.len() { Seq::empty() }
    else if n == 1 { values[0]@ }
    else { joined_parts(values, n-1) + ", "@ + values[n-1]@ }
}

fn repr_container(object: bool, values: &[String]) -> (out: String)
    ensures out@ == (if object { "{"@ } else { "["@ }) + joined_parts(values@, values.len() as int)
        + (if object { "}"@ } else { "]"@ }),
{
    let opening = if object { "{" } else { "[" };
    let mut body = opening.to_owned();
    let mut i = 0;
    while i < values.len()
        invariant i <= values.len(), body@ == opening@ + joined_parts(values@, i as int),
        decreases values.len() - i,
    {
        if i > 0 { body.push_str(", "); }
        body.push_str(values[i].as_str());
        assert(body@ =~= opening@ + joined_parts(values@, i + 1)) by {
            reveal_with_fuel(joined_parts, 2);
        }
        i += 1;
    }
    body.push_str(if object { "}" } else { "]" });
    body
}

fn repr_member(mut key: String, value: &str) -> (member: String)
    ensures member@ == key@ + ": "@ + value@,
{
    key.push_str(": ");
    key.push_str(value);
    key
}

fn repr_primitive(value: Option<bool>) -> (text: String)
    ensures text@ == match value { None => "None"@, Some(true) => "True"@, Some(false) => "False"@ },
{
    match value { None => "None", Some(true) => "True", Some(false) => "False" }.to_owned()
}

fn unicode_version(minor: u32) -> (version: (usize, &'static str))
    ensures version.0 < 5,
        (version.0, version.1@) == match minor {
            9 | 10 => (0usize, "13.0"@),
            11 => (1usize, "14.0"@),
            12 => (2usize, "15.0"@),
            13 => (3usize, "15.1"@),
            _ => (4usize, "16.0"@),
        },
{
    match minor {
        9 | 10 => (0, "13.0"),
        11 => (1, "14.0"),
        12 => (2, "15.0"),
        13 => (3, "15.1"),
        _ => (4, "16.0"),
    }
}

spec fn decode_reason_text(truncated: bool, lead: u8) -> Seq<char> {
    if truncated { "unexpected end of data"@ }
    else if 194 <= lead <= 244 { "invalid continuation byte"@ }
    else { "invalid start byte"@ }
}

fn decode_reason(truncated: bool, lead: u8) -> (message: &'static str)
    ensures message@ == decode_reason_text(truncated, lead),
{
    if truncated { "unexpected end of data" }
    else if lead >= 0xc2 && lead <= 0xf4 { "invalid continuation byte" }
    else { "invalid start byte" }
}

spec fn decimal_position(position: nat) -> Seq<char>
    decreases position,
{
    let digit = ((48 + position % 10) as u8) as char;
    if position < 10 { seq![digit] }
    else { decimal_position(position / 10).push(digit) }
}

fn push_decimal_position(out: &mut String, position: u128)
    ensures final(out)@ == old(out)@ + decimal_position(position as nat),
    decreases position,
{
    let digit = (b'0' + (position % 10) as u8) as char;
    if position >= 10 {
        push_decimal_position(out, position / 10);
    }
    out.push(digit);
    assert(out@ =~= old(out)@ + decimal_position(position as nat));
}

/// Choose the already observed name for a signal only on a negative status.
fn child_signal<F>(code: i32, name: F) -> (out: Option<(u32,Option<&'static str>)>)
    where F: FnOnce(i32) -> Option<&'static str>,
    requires forall|number:i32| name.requires((number,)),
    ensures if code >= 0 { out.is_none() } else {
        out.is_some() && out.unwrap().0 as int == -(code as int) &&
        if code == i32::MIN { out.unwrap().1.is_none() }
        else { name.ensures(((-code) as i32,),out.unwrap().1) }
    },
{
    if code >= 0 { return None; }
    if code == i32::MIN { return Some((2147483648u32,None)); }
    let number = -code;
    let observed = name(number);
    assert(name.ensures((number,),observed));
    Some((number as u32,observed))
}

/// The native consumer supplies platform codes and their registered names.
pub(crate) fn diagnostic_code_name(code: i32, names: &[(i32, &'static str)])
    -> (name: Option<&'static str>)
    ensures match name {
        Some(text) => exists|i:int| 0 <= i < names.len() && names@[i] == (code,text)
            && forall|j:int| 0 <= j < i ==> (#[trigger] names@[j]).0 != code,
        None => forall|i:int| 0 <= i < names.len() ==> (#[trigger] names@[i]).0 != code,
    },
{
    let mut index = 0;
    while index < names.len()
        invariant index <= names.len(),
            forall|i:int| 0 <= i < index ==> (#[trigger] names@[i]).0 != code,
        decreases names.len() - index,
    {
        let (number, text) = names[index];
        if number == code {
            assert(names@[index as int] == (code,text));
            return Some(text);
        }
        index += 1;
    }
    None
}

fn file_error_message(
    os: Option<(i32,&str,&str,&str)>, display: &str,
) -> (out: String)
    ensures out@ == match os {
        None => "OSError: "@ + display@,
        Some((code,kind,reason,path)) => kind@ + ": [Errno "@
            + (if code < 0 { "-"@ + decimal_position((-(code as int)) as nat) }
                else { decimal_position(code as nat) }) + "] "@ + reason@ + ": "@ + path@,
    },
{
    let Some((code,kind,reason,path)) = os else {
        let mut out = "OSError: ".to_owned();
        out.push_str(display);
        return out;
    };
    let mut out = kind.to_owned();
    out.push_str(": [Errno ");
    let signed = code as i64;
    let magnitude = if code < 0 {
        out.push_str("-");
        -signed
    } else { signed };
    assert(magnitude as int == if code < 0 { -(code as int) } else { code as int });
    assert(magnitude >= 0);
    assert(out@ =~= kind@ + ": [Errno "@ + if code < 0 { "-"@ } else { Seq::<char>::empty() });
    push_decimal_position(&mut out,magnitude as u128);
    assert(out@ =~= kind@ + ": [Errno "@
        + (if code < 0 { "-"@ + decimal_position((-(code as int)) as nat) }
            else { decimal_position(code as nat) }));
    out.push_str("] ");
    out.push_str(reason);
    out.push_str(": ");
    out.push_str(path);
    assert(out@ =~= kind@ + ": [Errno "@
        + (if code < 0 { "-"@ + decimal_position((-(code as int)) as nat) }
            else { decimal_position(code as nat) }) + "] "@ + reason@ + ": "@ + path@);
    out
}

spec fn integer_error(limit: usize, width: usize) -> Seq<char> {
    "Exceeds the limit ("@ + decimal_position(limit as nat)
        + " digits) for integer string conversion: value has "@ + decimal_position(width as nat)
        + " digits; use sys.set_int_max_str_digits() to increase the limit"@
}

/// The interpreter decodes the entire input before applying its integer limit.
/// Leave malformed encoding and all other parse errors to the regular decoder.
fn check_json_integers<F: FnOnce() -> bool>(
    bytes: &[u8], limit: usize, valid_encoding: F,
) -> (result: Result<(), String>)
    requires limit > 0 && bytes.len() > limit ==> valid_encoding.requires(()),
    ensures if limit == 0 || bytes.len() <= limit {
        result is Ok
    } else {
        exists|valid: bool| #[trigger] valid_encoding.ensures((), valid) &&
            if valid {
                match document_error(bytes@, 0, Expect::Value, Seq::empty(), false, limit, None).0 {
                    JsonFailure::IntegerLimit(width) =>
                        result matches Err(message) && message@ == integer_error(limit, width),
                    _ => result is Ok,
                }
            } else { result is Ok }
    },
{
    if limit == 0 { return Ok(()); }
    let scan = scanner_needed(bytes.len(), limit, valid_encoding);
    if !scan { return Ok(()); }
    let (failure, _) = scan_json(bytes, 0, false, limit, None);
    if let JsonFailure::IntegerLimit(width) = failure {
        let mut error = "Exceeds the limit (".to_owned();
        push_decimal_position(&mut error, limit as u128);
        error.push_str(" digits) for integer string conversion: value has ");
        push_decimal_position(&mut error, width as u128);
        error.push_str(" digits; use sys.set_int_max_str_digits() to increase the limit");
        Err(error)
    } else {
        Ok(())
    }
}

/// Only a well-formed byte stream has a JSON syntax location.
pub(crate) fn rejected_json<'a, E, D, Syntax, Encoding>(
    decoded: Result<&'a str, E>, syntax: Syntax, encoding: Encoding,
) -> (diagnostic: D)
    where Syntax: FnOnce(&'a str) -> D, Encoding: FnOnce(E) -> D,
    requires match decoded {
        Ok(text) => syntax.requires((text,)),
        Err(error) => encoding.requires((error,)),
    },
    ensures match decoded {
        Ok(text) => syntax.ensures((text,), diagnostic),
        Err(error) => encoding.ensures((error,), diagnostic),
    },
{
    match decoded {
        Ok(text) => syntax(text),
        Err(error) => encoding(error),
    }
}

// The decoder gives a half-open byte range. Python displays an inclusive end
// for a range and the offending byte for a single position.
spec fn decode_diagnostic(
    bytes: Seq<u8>, encoding: Seq<char>, first: int, end: int, reason: Seq<char>,
) -> Seq<char> {
    let location = if first + 1 == end {
        "byte 0x"@ + repr_hex(bytes[first] as int, 2) + " in position "@
            + decimal_position(first as nat)
    } else {
        "bytes in position "@ + decimal_position(first as nat) + "-"@
            + decimal_position((end - 1) as nat)
    };
    "UnicodeDecodeError: '"@ + encoding + "' codec can't decode "@ + location + ": "@ + reason
}

fn unicode_decode_error(
    bytes: &[u8], encoding: &str, first: usize, end: usize, reason: &str,
) -> (diagnostic: String)
    requires first < end <= bytes.len(),
    ensures diagnostic@ == decode_diagnostic(bytes@, encoding@, first as int, end as int, reason@),
{
    let mut out = "UnicodeDecodeError: '".to_owned();
    out.push_str(encoding);
    out.push_str("' codec can't decode ");
    if end - first == 1 {
        out.push_str("byte 0x");
        push_repr_hex(&mut out, bytes[first] as u32, 2);
        out.push_str(" in position ");
        push_decimal_position(&mut out, first as u128);
    } else {
        out.push_str("bytes in position ");
        push_decimal_position(&mut out, first as u128);
        out.push_str("-");
        push_decimal_position(&mut out, (end - 1) as u128);
    }
    out.push_str(": ");
    out.push_str(reason);
    assert(out@ =~= decode_diagnostic(bytes@, encoding@, first as int, end as int, reason@));
    out
}

fn utf8_decode_error(
    bytes: &[u8], first: usize, error_len: Option<usize>,
) -> (diagnostic: String)
    requires first < bytes.len(),
        error_len matches Some(len) ==> 0 < len <= bytes.len() - first,
    ensures diagnostic@ == decode_diagnostic(
        bytes@, "utf-8"@, first as int,
        match error_len { Some(len) => first as int + len as int, None => bytes.len() as int },
        decode_reason_text(error_len.is_none(), bytes@[first as int]),
    ),
{
    let end = match error_len {
        Some(len) => first + len,
        None => bytes.len(),
    };
    let reason = decode_reason(error_len.is_none(), bytes[first]);
    unicode_decode_error(bytes, "utf-8", first, end, reason)
}

spec fn trailing_comma_kind(token: u8, failure: JsonFailure) -> Option<Seq<char>> {
    if token == 93 && failure is Value { Some("array"@) }
    else if token == 125 && failure is Key { Some("object"@) }
    else { None }
}

fn select_trailing_comma(token: u8, failure: JsonFailure) -> (kind: Option<&'static str>)
    ensures (match kind { Some(name) => Some(name@), None => None })
        == trailing_comma_kind(token, failure),
{
    if token == b']' && matches!(failure, JsonFailure::Value) { Some("array") }
    else if token == b'}' && matches!(failure, JsonFailure::Key) { Some("object") }
    else { None }
}

spec fn before_json_space(bytes: Seq<u8>, end: int) -> int
    decreases end,
{
    if end > 0 && json_space(bytes[end - 1]) {
        before_json_space(bytes, end - 1)
    } else { end }
}

fn trim_json_end(bytes: &[u8], end: usize) -> (trimmed: usize)
    requires end <= bytes.len(),
    ensures trimmed <= end, trimmed as int == before_json_space(bytes@, end as int),
{
    let mut trimmed = end;
    while trimmed > 0
        invariant trimmed <= end <= bytes.len(),
            before_json_space(bytes@, end as int) == before_json_space(bytes@, trimmed as int),
        decreases trimmed,
    {
        proof { reveal(before_json_space); }
        if !matches!(bytes[trimmed - 1], b' ' | b'\n' | b'\r' | b'\t') {
            return trimmed;
        }
        assert(before_json_space(bytes@, trimmed as int) == before_json_space(bytes@, (trimmed - 1) as int));
        trimmed -= 1;
    }
    trimmed
}

spec fn trailing_comma_text(kind: Seq<char>, pos: (int, int, int)) -> Seq<char> {
    "json.decoder.JSONDecodeError: Illegal trailing comma before end of "@ + kind
        + ": line "@ + decimal_position(pos.0 as nat)
        + " column "@ + decimal_position(pos.1 as nat)
        + " (char "@ + decimal_position(pos.2 as nat) + ")"@
}

// The scanner identifies the first invalid token. The modern diagnostic
// points to the preceding comma when only JSON whitespace separates them.
fn trailing_comma_diagnostic(bytes: &[u8], failure: JsonFailure, offset: usize)
    -> (diagnostic: Option<String>)
    requires offset <= bytes.len(),
    ensures (match diagnostic { Some(text) => Some(text@), None => None }) == (
        if offset == bytes.len() { None }
        else {
            let end = before_json_space(bytes@, offset as int);
            match trailing_comma_kind(bytes@[offset as int], failure) {
                Some(kind) if end > 0 && bytes@[end - 1] == 44 =>
                    Some(trailing_comma_text(kind, position_after(bytes@.take(end - 1), end - 1))),
                _ => None,
            }
        }
    ),
{
    if offset == bytes.len() { return None; }
    let Some(kind) = select_trailing_comma(bytes[offset], failure) else { return None; };
    let end = trim_json_end(bytes, offset);
    if end == 0 || bytes[end - 1] != b',' { return None; }
    let prefix = member_slice(bytes, 0, end - 1);
    assert(prefix@ =~= bytes@.take((end - 1) as int));
    let (line, column, character) = diagnostic_position(prefix);
    let mut message = "json.decoder.JSONDecodeError: Illegal trailing comma before end of ".to_owned();
    message.push_str(kind);
    message.push_str(": line ");
    push_decimal_position(&mut message, line);
    message.push_str(" column ");
    push_decimal_position(&mut message, column);
    message.push_str(" (char ");
    push_decimal_position(&mut message, character);
    message.push_str(")");
    assert(message@ =~= trailing_comma_text(kind@, position_after(prefix@, prefix@.len() as int)));
    Some(message)
}

// The path is evidence even if metadata cannot be read. A failed runner
// request still consumes the bytes already observed by stat.
pub(crate) fn read_charged<P,T,V,E,L,S,B,R>(
    paths: &mut Vec<P>, reference: &T, operation: &str, remaining: &mut u64,
    locate: L, stat: S, limit_error: B, read: R,
) -> (out: Result<V,E>)
    where L: FnOnce(&T) -> Result<P,E>, S: FnOnce(&P) -> Result<u64,E>,
        B: FnOnce() -> E, R: FnOnce(&str,&T) -> Result<V,E>,
    requires locate.requires((reference,)), forall|p:&P| stat.requires((p,)),
        limit_error.requires(()), read.requires((operation,reference)),
    ensures
        (exists|e:E| #[trigger] locate.ensures((reference,),Err(e))
            && out == Err(e) && final(paths)@ == old(paths)@
            && *final(remaining) == *old(remaining))
        || (exists|p:P, observed:Result<u64,E>| #[trigger] locate.ensures((reference,),Ok(p))
            && final(paths)@ == old(paths)@.push(p)
            && #[trigger] stat.ensures((&p,),observed)
            && match observed {
                Err(e) => out == Err(e) && *final(remaining) == *old(remaining),
                Ok(size) => if size <= *old(remaining) {
                    *final(remaining) as int + size as int == *old(remaining) as int
                        && read.ensures((operation,reference),out)
                } else {
                    *final(remaining) == *old(remaining) && match out {
                        Err(error) => limit_error.ensures((),error),
                        Ok(_) => false,
                    }
                },
            }),
{
    let path = match locate(reference) {
        Err(error) => {
            assert(locate.ensures((reference,),Err(error)));
            return Err(error);
        }
        Ok(path) => path,
    };
    assert(locate.ensures((reference,),Ok(path)));
    paths.push(path);
    let saved = &paths[paths.len() - 1];
    assert(*saved == path);
    let size = match stat(saved) {
        Err(error) => {
            assert(stat.ensures((saved,),Err(error)));
            return Err(error);
        }
        Ok(size) => size,
    };
    assert(stat.ensures((saved,),Ok(size)));
    match charge_original(*remaining, size) {
        Some(left) => {
            *remaining = left;
            read(operation,reference)
        }
        None => Err(limit_error()),
    }
}

fn first_name(seen: &mut std::collections::HashSet<String>, name: &str) -> (new: bool)
    requires vstd::std_specs::hash::hash_set_inv(old(seen)),
    ensures vstd::std_specs::hash::hash_set_inv(final(seen)),
        final(seen).deep_view() == old(seen).deep_view().insert(name@),
        new == !old(seen).deep_view().contains(name@),
{
    let key = name.to_owned();
    assert(key@ == name@);
    let inserted = seen.insert(key);
    proof {
        reveal(vstd::laws_eq::obeys_deep_eq);
        vstd::std_specs::hash::lemma_hash_set_insert_ensures_if_obeys_deep_eq(
            old(seen), seen, key, inserted);
    }
    inserted
}

// A successful step either skips an already inspected full-report name, or
// inspects one original. Files inside the uploaded slot add no separate entry.
#[verifier::prophetic]
spec fn publication_step<'a, P, E, N: Fn(usize) -> Result<&'a str,E>,
    O: Fn(&'a str) -> Result<(P,bool),E>>(
    unique: bool, name: N, observe: O, i: usize,
    prev: (Set<Seq<char>>, Seq<P>), next: (Set<Seq<char>>, Seq<P>),
) -> bool {
    exists|s: &'a str| #[trigger] name.ensures((i,), Ok(s)) &&
        next.0 == (if unique { prev.0.insert(s@) } else { prev.0 }) &&
        (if unique && prev.0.contains(s@) { next.1 == prev.1 } else {
            exists|p: P, covered: bool| #[trigger] observe.ensures((s,), Ok((p, covered))) &&
                next.1 == if covered { prev.1 } else { prev.1.push(p) }
        })
}

#[verifier::prophetic]
spec fn publication_prefix<'a, P, E, N: Fn(usize) -> Result<&'a str,E>,
    O: Fn(&'a str) -> Result<(P,bool),E>>(
    unique: bool, name: N, observe: O, n: usize, initial: Seq<P>,
    states: Seq<(Set<Seq<char>>, Seq<P>)>, output: Seq<P>,
) -> bool {
    states.len() == n + 1 && states[0] == (Set::<Seq<char>>::empty(), initial)
        && states[n as int].1 == output
        && forall|j: usize| j < n ==> #[trigger] publication_step(unique, name, observe,
            j, states[j as int], states[j + 1])
}

// Full reports inspect distinct names. Scoped references must recheck every
// occurrence, including a path whose previous metadata observation succeeded.
fn publication_paths<'a, P, E, N: Fn(usize) -> Result<&'a str,E>,
    O: Fn(&'a str) -> Result<(P,bool),E>>(
    paths: &mut Vec<P>, count: usize, unique: bool, name: N, observe: O,
) -> (result: Result<(),E>)
    requires forall|i: usize| i < count ==> name.requires((i,)),
        forall|s: &'a str| observe.requires((s,)),
    ensures exists|n: usize, states: Seq<(Set<Seq<char>>, Seq<P>)>|
        #[trigger] publication_prefix(unique, name, observe, n, old(paths)@, states, final(paths)@)
        && match result {
            Ok(()) => n == count,
            Err(e) => n < count && (name.ensures((n,), Err(e)) ||
                exists|s: &'a str| #[trigger] name.ensures((n,), Ok(s)) &&
                    (!unique || !states[n as int].0.contains(s@)) && observe.ensures((s,), Err(e))),
        },
{
    let mut seen = std::collections::HashSet::<String>::new();
    assert(seen.deep_view() == Set::<Seq<char>>::empty());
    let mut i = 0usize;
    let ghost mut states = seq![(seen.deep_view(), paths@)];
    assert(states[0] == (Set::<Seq<char>>::empty(), old(paths)@));
    assert(publication_prefix(unique, name, observe, i, old(paths)@, states, paths@));
    while i < count
        invariant
            i <= count,
            forall|j: usize| j < count ==> name.requires((j,)),
            forall|s: &'a str| observe.requires((s,)),
            vstd::std_specs::hash::hash_set_inv(&seen),
            states[i as int].0 == seen.deep_view(),
            publication_prefix(unique, name, observe, i, old(paths)@, states, paths@),
        decreases count - i,
    {
        let s = match name(i) {
            Err(e) => {
                assert(name.ensures((i,), Err(e)));
                return Err(e);
            }
            Ok(s) => s,
        };
        assert(name.ensures((i,), Ok(s)));
        if !unique || first_name(&mut seen, s) {
            match observe(s) {
                Err(e) => {
                    assert(observe.ensures((s,), Err(e)));
                    return Err(e);
                }
                Ok((p, covered)) => {
                    assert(observe.ensures((s,), Ok((p, covered))));
                    if !covered { paths.push(p); }
                }
            }
        }
        proof {
            let next = (seen.deep_view(), paths@);
            assert(publication_step(unique, name, observe, i, states[i as int], next));
            let extended = states.push(next);
            assert forall|j: usize| j < i + 1 implies #[trigger] publication_step(
                unique, name, observe, j, extended[j as int], extended[j + 1]) by {
                if j < i {
                    assert(publication_step(unique, name, observe, j, states[j as int], states[j + 1]));
                }
            }
            states = extended;
        }
        i += 1;
    }
    Ok(())
}

// Python communicates through a pipe and ignores EPIPE. Waiting for the
// process precedes both these decisions, and parsing comes after them.
enum ProcessOutcome<E> { Write(E), Exit, Decode }

/// Join the child after writing the request, including when the write failed.
/// A wait error takes priority over the write or exit diagnosis.
pub(crate) fn runner_exchange<C,W,O,E,S,J>(child: C, request: &[u8], send: S, join: J)
    -> (out: Result<(W,O),E>)
    where S: FnOnce(C,&[u8]) -> (C,W), J: FnOnce(C) -> Result<O,E>,
    requires send.requires((child,request)), forall|c:C| join.requires((c,)),
    ensures exists|c:C, written:W| #[trigger] send.ensures((child,request),(c,written)) &&
        match out {
            Err(error) => join.ensures((c,),Err(error)),
            Ok((result,output)) => result == written && join.ensures((c,),Ok(output)),
        },
{
    let (c,written) = send(child, request);
    assert(send.ensures((child,request),(c,written)));
    match join(c) {
        Err(error) => Err(error),
        Ok(output) => Ok((written,output)),
    }
}

fn process_outcome<E>(error: Option<E>, broken_pipe: bool, success: bool)
    -> (step: ProcessOutcome<E>)
    ensures
        (step is Write) == (error.is_some() && !broken_pipe),
        (step is Exit) == ((error.is_none() || broken_pipe) && !success),
        (step is Decode) == ((error.is_none() || broken_pipe) && success),
        match step { ProcessOutcome::Write(e) => error == Some(e), _ => true },
{
    if let Some(e) = error {
        if !broken_pipe { return ProcessOutcome::Write(e); }
    }
    if success { ProcessOutcome::Decode } else { ProcessOutcome::Exit }
}

/// Only a successfully decoded reply updates the observations for the request.
/// A terminal process failure outranks any text on its stdout.
pub(crate) fn consume_runner_output<S,O,W,V,E,F,X,D,A>(
    state: S, operation: &str, output: &O, write_error: Option<W>, broken_pipe: bool, success: bool,
    write_failure: F, exit_failure: X, decode: D, observe: A,
) -> (out: (S,Result<V,E>))
    where F: FnOnce(W) -> E, X: FnOnce(&O) -> E, D: FnOnce(&O) -> Result<V,E>,
        A: FnOnce(S,&str,&V) -> S,
    requires forall|error:W| write_failure.requires((error,)),
        exit_failure.requires((output,)), decode.requires((output,)),
        forall|value:&V| observe.requires((state,operation,value)),
    ensures if write_error.is_some() && !broken_pipe {
        out.0 == state && match out.1 {
            Err(error) => write_failure.ensures((write_error.unwrap(),),error), _ => false,
        }
    } else if !success {
        out.0 == state && match out.1 {
            Err(error) => exit_failure.ensures((output,),error), _ => false,
        }
    } else {
        decode.ensures((output,),out.1) && match out.1 {
            Ok(value) => observe.ensures((state,operation,&value),out.0),
            Err(_) => out.0 == state,
        }
    },
{
    match process_outcome(write_error,broken_pipe,success) {
        ProcessOutcome::Write(error) => (state,Err(write_failure(error))),
        ProcessOutcome::Exit => (state,Err(exit_failure(output))),
        ProcessOutcome::Decode => match decode(output) {
            Err(error) => (state,Err(error)),
            Ok(value) => {
                assert(decode.ensures((output,),Ok(value)));
                let observed = observe(state,operation,&value);
                assert(observe.ensures((state,operation,&value),observed));
                (observed,Ok(value))
            }
        },
    }
}

/// Check both streams in the same order as the original text-mode child.
pub(crate) fn child_stream_error<'a, E, F>(
    stdout: &'a [u8], stderr: &'a [u8], inspect: F,
) -> (error: Option<E>)
    where F: Fn(&'a [u8]) -> Option<E>,
    requires inspect.requires((stdout,)), inspect.requires((stderr,)),
    ensures (error.is_some() && inspect.ensures((stdout,),error)) ||
        (inspect.ensures((stdout,),None) && inspect.ensures((stderr,),error)),
{
    let first = inspect(stdout);
    assert(inspect.ensures((stdout,),first));
    match first {
        Some(error) => Some(error),
        None => inspect(stderr),
    }
}

// Presence of Ok, including a JSON null, takes priority over Err. The
// subscript operation on Err can itself fail for a malformed reply.
fn runner_reply<V,E,F: FnOnce() -> E>(ok: Option<V>, rejection: F) -> (answer: Result<V,E>)
    requires rejection.requires(()),
    ensures match answer {
        Ok(value) => ok == Some(value),
        Err(error) => ok.is_none() && rejection.ensures((), error),
    },
{
    match ok {
        Some(value) => Ok(value),
        None => Err(rejection()),
    }
}

fn frame_offset(hidden: bool, carets: bool, empty: bool, entire_line: bool, found: Option<usize>)
    -> (offset: Option<usize>)
    ensures offset == if hidden || empty || (carets && entire_line) { None } else { found },
{
    if hidden || empty || (carets && entire_line) { None } else { found }
}

/// The host workflow uses POSIX paths. Check their original spelling before consulting the filesystem.
pub fn canonical_state_path(path: &[u8]) -> (valid: bool)
    ensures valid == (complete_component(path@, 0, ".chrono-harness/state".spec_bytes())
        && forall|i: int| 0 <= i < path.len() ==> !#[trigger] invalid_separator(path@, i)),
{
    component_is(path, 0, ".chrono-harness/state".as_bytes()) && valid_separators(path)
}

pub fn artifact_name(bytes: &[u8]) -> (literal: bool)
    ensures literal == (forall|i: int| 0 <= i < bytes.len() ==>
        !(#[trigger] bytes@[i] == 13 || bytes@[i] == 10 || bytes@[i] == 42
        || bytes@[i] == 63 || bytes@[i] == 91 || bytes@[i] == 93 || bytes@[i] == 33
        || bytes@[i] == 123 || bytes@[i] == 125)),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==>
            !(#[trigger] bytes@[j] == 13 || bytes@[j] == 10 || bytes@[j] == 42
            || bytes@[j] == 63 || bytes@[j] == 91 || bytes@[j] == 93 || bytes@[j] == 33
            || bytes@[j] == 123 || bytes@[j] == 125),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if b == 13 || b == 10 || b == 42 || b == 63 || b == 91 || b == 93
            || b == 33 || b == 123 || b == 125 { return false; }
        i += 1;
    }
    true
}

struct ConfigMember {
    key_end: usize,
    value_start: usize,
    value_end: usize,
    next: usize,
}

/// The enclosing object has already passed the document grammar. A member
/// ends at its own delimiter, even when nested values contain commas.
spec fn member_ranges(bytes: Seq<u8>, key: int) -> Option<(int, int, int, int)> {
    let (token, key_end) = string_suffix(bytes, key, key + 1);
    let colon = whitespace_end(bytes, key_end);
    let start = whitespace_end(bytes, colon + 1);
    let (failure, end) = document_error(bytes, start, Expect::Value, Seq::empty(), true, 0, None);
    let delimiter = whitespace_end(bytes, end);
    if byte_at(bytes, key) != 34 || token != StringToken::Closed ||
        byte_at(bytes, colon) != 58 || failure != JsonFailure::Rejected {
        None
    } else if byte_at(bytes, delimiter) == 125 {
        Some((key_end, start, end, delimiter))
    } else if byte_at(bytes, delimiter) == 44 {
        Some((key_end, start, end, whitespace_end(bytes, delimiter + 1)))
    } else {
        None
    }
}

fn scan_member(bytes: &[u8], key: usize) -> (result: Option<ConfigMember>)
    requires key <= bytes.len(),
    ensures match result {
        None => member_ranges(bytes@, key as int).is_none(),
        Some(m) => {
            &&& key < m.key_end < m.value_start < m.value_end <= m.next <= bytes.len()
            &&& member_ranges(bytes@, key as int) ==
                Some((m.key_end as int, m.value_start as int, m.value_end as int, m.next as int))
        },
    },
{
    if key == bytes.len() || bytes[key] != b'"' { return None; }
    let (token, key_end) = json_string(bytes, key);
    if !matches!(token, StringToken::Closed) { return None; }
    let colon = skip_json_space(bytes, key_end);
    if colon == bytes.len() || bytes[colon] != b':' { return None; }
    let value_start = skip_json_space(bytes, colon + 1);
    let value_end = match value_end(bytes, value_start) {
        Some(end) => end,
        None => return None,
    };
    let delimiter = skip_json_space(bytes, value_end);
    if delimiter == bytes.len() { return None; }
    let next = match bytes[delimiter] {
        b'}' => delimiter,
        b',' => skip_json_space(bytes, delimiter + 1),
        _ => return None,
    };
    Some(ConfigMember { key_end, value_start, value_end, next })
}

/// The report reader only interprets these configuration fields. Keep the
/// selected member's source range, so unused Python JSON values never have
/// to fit in serde_json::Value.
#[derive(Clone, Copy)]
enum ConfigShape {
    Host,
    Canonical,
    Policy,
    Limits,
    Registries,
    Leaf,
}

impl ConfigShape {
    /// A failed string subscript or .get lookup depends on the receiver's
    /// Python type, even for numbers or arrays that serde cannot represent.
    fn type_only_receiver(self, first: u8) -> (type_only: bool)
        ensures type_only == (first != 123 && (self == Self::Canonical
            || self == Self::Policy || self == Self::Limits)),
    {
        first != b'{' && matches!(self, Self::Canonical | Self::Policy | Self::Limits)
    }

    spec fn selection(self, key: Seq<char>) -> Option<Self> {
        match self {
            Self::Host if key == "schema"@ || key == "schema_version"@ => Some(Self::Leaf),
            Self::Host if key == "canonical_check"@ => Some(Self::Canonical),
            Self::Host if key == "policy"@ => Some(Self::Policy),
            Self::Host if key == "registries"@ => Some(Self::Registries),
            Self::Canonical if key == "profile"@ => Some(Self::Leaf),
            Self::Limits if key == "report_bytes"@ => Some(Self::Leaf),
            Self::Registries if key == "judges"@ => Some(Self::Leaf),
            Self::Policy if key == "collection_limits"@ => Some(Self::Limits),
            _ => None,
        }
    }

    fn member(self, key: &str) -> (child: Option<Self>)
        ensures
            child == self.selection(key@),
            (child == Some(Self::Canonical)) == (self == Self::Host && key@ == "canonical_check"@),
            (child == Some(Self::Policy)) == (self == Self::Host && key@ == "policy"@),
            (child == Some(Self::Registries)) == (self == Self::Host && key@ == "registries"@),
            (child == Some(Self::Limits)) == (self == Self::Policy && key@ == "collection_limits"@),
            (child == Some(Self::Leaf)) == ((self == Self::Host && (key@ == "schema"@ || key@ == "schema_version"@))
                || (self == Self::Canonical && key@ == "profile"@)
                || (self == Self::Limits && key@ == "report_bytes"@)
                || (self == Self::Registries && key@ == "judges"@)),
            child != Some(Self::Host),
    {
        use ConfigShape::*;
        match self {
            Host if key == "schema" || key == "schema_version" => Some(Leaf),
            Host if key == "canonical_check" => Some(Canonical),
            Host if key == "policy" => Some(Policy),
            Host if key == "registries" => Some(Registries),
            Canonical if key == "profile" => Some(Leaf),
            Limits if key == "report_bytes" => Some(Leaf),
            Registries if key == "judges" => Some(Leaf),
            Policy if key == "collection_limits" => Some(Limits),
            _ => None,
        }
    }
}

/// Each step starts at the first non-space byte of a member. A successful
/// insertion keeps the last selected value, even if the map keeps the first
/// allocation for two keys with equal decoded text.
type Fields<'a> = std::collections::BTreeMap<String, (ConfigShape, &'a [u8])>;
#[cfg(verus_keep_ghost)]
type FieldState<'a> = (int, Map<String, (ConfigShape, &'a [u8])>);

spec fn member_update(
    shape: ConfigShape, decoded: Option<String>, source: Seq<u8>,
    before: Map<String, (ConfigShape, &[u8])>, after: Map<String, (ConfigShape, &[u8])>,
) -> bool {
    match decoded {
        None => after == before,
        Some(key) => match shape.selection(key@) {
            None => after == before,
            Some(child) => exists|stored: String, value: &[u8]|
                after == #[trigger] before.insert(stored, (child, value))
                && stored@ == key@ && value@ == source,
        },
    }
}

#[verifier::prophetic]
spec fn config_step<Decode: Fn(&[u8]) -> Option<String>>(
    bytes: Seq<u8>, shape: ConfigShape, decode: Decode,
    before: FieldState, after: FieldState,
) -> bool {
    match member_ranges(bytes, before.0) {
        None => false,
        Some((key_end, start, end, next)) => {
            &&& before.0 < key_end < start < end <= next <= bytes.len()
            &&& next == after.0
            &&& exists|raw: &[u8], key: Option<String>| #[trigger] decode.ensures((raw,), key)
                && raw@ == bytes.subrange(before.0, key_end)
                && member_update(shape, key, bytes.subrange(start, end), before.1, after.1)
        },
    }
}

#[verifier::prophetic]
spec fn config_scan<Decode: Fn(&[u8]) -> Option<String>>(
    bytes: Seq<u8>, shape: ConfigShape, decode: Decode, trace: Seq<FieldState>, out: Option<Fields>,
) -> bool {
    let last = trace.last();
    &&& trace.len() > 0
    &&& trace[0] == (whitespace_end(bytes, 1), Map::empty())
    &&& forall|i: int| 0 <= i < trace.len() - 1 ==>
        #[trigger] config_step(bytes, shape, decode, trace[i], trace[i+1])
    &&& if byte_at(bytes, last.0) == 125 {
        out matches Some(fields) && btree_map_inv(&fields) && fields@ == last.1
    } else {
        out is None && member_ranges(bytes, last.0) is None
    }
}

fn member_slice(bytes: &[u8], start: usize, end: usize) -> (part: &[u8])
    requires start <= end <= bytes.len(),
    ensures part@ == bytes@.subrange(start as int, end as int),
{
    let part = bytes.split_at(end).0.split_at(start).1;
    assert(part@ =~= bytes@.subrange(start as int, end as int));
    part
}

fn selected_members<Decode: Fn(&[u8]) -> Option<String>>(
    bytes: &[u8], shape: ConfigShape, decode: Decode,
) -> (out: Option<Fields<'_>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        forall|raw: &[u8]| decode.requires((raw,)),
    ensures if bytes.len() == 0 { out is None } else {
        exists|trace: Seq<FieldState>| #[trigger] config_scan(bytes@, shape, decode, trace, out)
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    if bytes.is_empty() { return None; }
    let mut retained: Fields = std::collections::BTreeMap::new();
    let mut cursor = skip_json_space(bytes, 1);
    let ghost mut trace = seq![(cursor as int, retained@)];
    loop
        invariant 0 < bytes.len(), cursor <= bytes.len(),
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_map_inv(&retained), forall|raw: &[u8]| decode.requires((raw,)),
            trace.len() > 0, trace[0] == (whitespace_end(bytes@, 1), Map::empty()),
            trace.last() == (cursor as int, retained@),
            forall|j: int| 0 <= j < trace.len() - 1 ==>
                #[trigger] config_step(bytes@, shape, decode, trace[j], trace[j+1]),
        decreases bytes.len() - cursor,
    {
        if peek(bytes, cursor) == b'}' {
            let out = Some(retained);
            assert(config_scan(bytes@, shape, decode, trace, out));
            return out;
        }
        let Some(member) = scan_member(bytes, cursor) else {
            assert(config_scan(bytes@, shape, decode, trace, None));
            return None;
        };
        let raw = member_slice(bytes, cursor, member.key_end);
        let decoded = decode(raw);
        assert(decode.ensures((raw,), decoded));
        let ghost before = trace.last();
        if let Some(key) = decoded {
            if let Some(child) = shape.member(key.as_str()) {
                let value = member_slice(bytes, member.value_start, member.value_end);
                let _prior = retained.insert(key, (child, value));
                proof {
                    if _prior.is_some() {
                        let stored = choose|k: String| before.1.contains_key(k)
                            && key.cmp_spec(&k) is Equal && retained@ == before.1.insert(k, (child, value));
                        assert(stored@ == key@);
                    } else {
                        assert(retained@ == before.1.insert(key, (child, value)));
                    }
                }
            }
        }
        proof {
            assert(member_update(shape, decoded,
                bytes@.subrange(member.value_start as int, member.value_end as int), before.1, retained@));
            let after = (member.next as int, retained@);
            assert(config_step(bytes@, shape, decode, before, after));
            trace = trace.push(after);
        }
        cursor = member.next;
    }
}

/// Select the native decoding operation before reading its result. In
/// particular, a type-only receiver must bypass even a successful JSON decode.
fn config_projection<T, Receiver, Decode, Project>(
    first: Option<u8>,
    shape: ConfigShape,
    receiver: Receiver,
    decode: Decode,
    project: Project,
) -> (out: Option<T>)
    where Receiver: FnOnce() -> T, Decode: FnOnce() -> Option<T>, Project: FnOnce() -> Option<T>,
    requires
        first is Some && first.unwrap() != 123
            && (shape == ConfigShape::Canonical || shape == ConfigShape::Policy
                || shape == ConfigShape::Limits) ==> receiver.requires(()),
        first is Some && !(first.unwrap() != 123
            && (shape == ConfigShape::Canonical || shape == ConfigShape::Policy
                || shape == ConfigShape::Limits)) ==> decode.requires(()),
        first == Some(123u8) && shape != ConfigShape::Leaf ==> project.requires(()),
    ensures match first {
        None => out is None,
        Some(byte) => {
            if byte != 123 && (shape == ConfigShape::Canonical || shape == ConfigShape::Policy
                || shape == ConfigShape::Limits) {
                out is Some && receiver.ensures((), out.unwrap())
            } else {
                exists|decoded: Option<T>| #[trigger] decode.ensures((), decoded)
                    && if decoded is Some {
                        out == decoded
                    } else if byte == 123 && shape != ConfigShape::Leaf {
                        project.ensures((), out)
                    } else {
                        out is None
                    }
            }
        }
    },
{
    let byte = match first {
        Some(byte) => byte,
        None => return None,
    };
    if shape.type_only_receiver(byte) {
        let value = receiver();
        assert(receiver.ensures((), value));
        return Some(value);
    }
    let decoded = decode();
    assert(decode.ensures((), decoded));
    match decoded {
        Some(value) => Some(value),
        None => {
            if project_object(first, matches!(shape, ConfigShape::Leaf)) {
                project()
            } else {
                None
            }
        }
    }
}


// Preserve the field order of the four reference objects that Python forwards
// verbatim. The JSON decoder supplies observations only for the selected reply.
struct ReferenceOrder<T> {
    expect_reference: bool,
    expect_report: bool,
    pending: std::collections::VecDeque<T>,
}

struct StreamReferences<T> {
    stdout: Option<T>,
    stderr: Option<T>,
    launch: Option<T>,
}

spec fn optional_reference<T>(reference: Option<T>) -> Seq<T> {
    match reference { Some(value) => seq![value], None => Seq::empty() }
}

impl<T> ReferenceOrder<T> {
    fn new() -> (order: Self)
        ensures !order.expect_reference, !order.expect_report, order.pending@.len() == 0,
    {
        Self { expect_reference: false, expect_report: false, pending: std::collections::VecDeque::new() }
    }

    fn enqueue(&mut self, reference: Option<T>)
        ensures final(self).pending@ == old(self).pending@ + optional_reference(reference),
            final(self).expect_reference == old(self).expect_reference,
            final(self).expect_report == old(self).expect_report,
    {
        if let Some(value) = reference { self.pending.push_back(value); }
        assert(self.pending@ =~= old(self).pending@ + optional_reference(reference));
    }

    fn observe<P, S, R>(&mut self, operation: &str, retained: P, slot: S, streams: R)
        where P: FnOnce() -> bool, S: FnOnce() -> Option<Option<T>>,
            R: FnOnce() -> Option<StreamReferences<T>>,
        requires retained.requires(()), slot.requires(()), streams.requires(()),
        ensures
            if operation@ == "scoped-check-profile"@ {
                &&& retained.ensures((), final(self).expect_reference)
                &&& final(self).expect_report == old(self).expect_report
                &&& final(self).pending@ == old(self).pending@
            } else if operation@ == "read-bounded-text"@ && old(self).expect_reference {
                &&& !final(self).expect_reference
                &&& exists|observed: Option<Option<T>>| #[trigger] slot.ensures((), observed)
                    && match observed {
                        None => final(self).expect_report == old(self).expect_report
                            && final(self).pending@ == old(self).pending@,
                        Some(reference) => final(self).expect_report == reference.is_some()
                            && final(self).pending@ == old(self).pending@ + optional_reference(reference),
                    }
            } else if operation@ == "read-original"@ && old(self).expect_report {
                &&& final(self).expect_reference == old(self).expect_reference
                &&& !final(self).expect_report
                &&& exists|observed: Option<StreamReferences<T>>| #[trigger] streams.ensures((), observed)
                    && match observed {
                        None => final(self).pending@ == old(self).pending@,
                        Some(StreamReferences { stdout, stderr, launch }) => final(self).pending@ == old(self).pending@
                            + optional_reference(stdout) + optional_reference(stderr) + optional_reference(launch),
                    }
            } else { *final(self) == *old(self) },
    {
        if operation == "scoped-check-profile" {
            self.expect_reference = retained();
        } else if operation == "read-bounded-text" && self.expect_reference {
            self.expect_reference = false;
            if let Some(reference) = slot() {
                self.expect_report = reference.is_some();
                self.enqueue(reference);
            }
        } else if operation == "read-original" && self.expect_report {
            self.expect_report = false;
            if let Some(StreamReferences { stdout, stderr, launch }) = streams() {
                self.enqueue(stdout);
                self.enqueue(stderr);
                self.enqueue(launch);
            }
        }
    }

    fn take_matching<F: FnOnce(&T) -> bool>(&mut self, matches: F) -> (result: Option<T>)
        requires forall|reference: &T| matches.requires((reference,)),
        ensures final(self).expect_reference == old(self).expect_reference,
            final(self).expect_report == old(self).expect_report,
            if old(self).pending@.len() == 0 { result.is_none() && final(self).pending@.len() == 0 }
            else {
                let first = old(self).pending@[0];
                &&& final(self).pending@ == old(self).pending@.skip(1)
                &&& matches.ensures((&first,), result.is_some())
                &&& result.is_some() ==> result == Some(first)
            },
    {
        match self.pending.pop_front() {
            Some(reference) if matches(&reference) => Some(reference),
            _ => None,
        }
    }
}

/// GitHub's multiline output contains each collected path in first-seen order.
struct PathOutput {
    seen: std::collections::HashSet<String>,
    bytes: Vec<u8>,
}

impl PathOutput {
    fn new() -> (out: Self)
        ensures out.seen.deep_view() == Set::<Seq<char>>::empty(),
            vstd::std_specs::hash::hash_set_inv(&out.seen),
            out.bytes@ == "paths<<LANDED_CHECK_PATHS\n".spec_bytes(),
    {
        let mut bytes = Vec::new();
        bytes.extend_from_slice("paths<<LANDED_CHECK_PATHS\n".as_bytes());
        Self { seen: std::collections::HashSet::new(), bytes }
    }

    fn append(&mut self, prefix: &str, path: &str)
        requires vstd::std_specs::hash::hash_set_inv(&old(self).seen),
        ensures vstd::std_specs::hash::hash_set_inv(&final(self).seen),
            final(self).seen.deep_view() == old(self).seen.deep_view().insert(path@),
            final(self).bytes@ == if old(self).seen.deep_view().contains(path@) {
                old(self).bytes@
            } else {
                old(self).bytes@ + prefix.spec_bytes() + seq![47u8]
                    + path.spec_bytes() + seq![10u8]
            },
    {
        if first_name(&mut self.seen, path) {
            self.bytes.extend_from_slice(prefix.as_bytes());
            self.bytes.push(b'/');
            self.bytes.extend_from_slice(path.as_bytes());
            self.bytes.push(b'\n');
            assert(self.bytes@ =~= old(self).bytes@ + prefix.spec_bytes() + seq![47u8]
                + path.spec_bytes() + seq![10u8]);
        }
    }

    spec fn partial_record(prefix: &str, paths: Seq<&str>, count: int)
        -> (Set<Seq<char>>, Seq<u8>)
        recommends 0 <= count <= paths.len()
        decreases count,
    {
        if count <= 0 {
            (Set::empty(), "paths<<LANDED_CHECK_PATHS\n".spec_bytes())
        } else {
            let previous = Self::partial_record(prefix, paths, count - 1);
            let path = paths[count - 1];
            (previous.0.insert(path@), if previous.0.contains(path@) {
                previous.1
            } else {
                previous.1 + prefix.spec_bytes() + seq![47u8] + path.spec_bytes() + seq![10u8]
            })
        }
    }

    fn encode(prefix: &str, paths: &[&str]) -> (record: Option<Vec<u8>>)
        ensures match record {
            None => paths.len() == 0,
            Some(bytes) => paths.len() > 0 &&
                bytes@ == Self::partial_record(prefix, paths@, paths.len() as int).1
                    + "LANDED_CHECK_PATHS\n".spec_bytes(),
        },
    {
        if paths.len() == 0 { return None; }
        let mut out = Self::new();
        let mut i = 0;
        while i < paths.len()
            invariant
                0 < paths.len(), i <= paths.len(),
                vstd::std_specs::hash::hash_set_inv(&out.seen),
                (out.seen.deep_view(), out.bytes@) == Self::partial_record(prefix, paths@, i as int),
            decreases paths.len() - i,
        {
            out.append(prefix, paths[i]);
            assert((out.seen.deep_view(), out.bytes@) == Self::partial_record(prefix, paths@, i + 1));
            i += 1;
        }
        out.bytes.extend_from_slice("LANDED_CHECK_PATHS\n".as_bytes());
        Some(out.bytes)
    }
}

// The legacy report readers observe these fields from left to right. A false
// verdict or lookup failure stops before any later, potentially missing field.
#[derive(Clone, Copy)]
enum RangeField { Base, Candidate, RequestId, JudgeExit, PublicationExit, Failure, Joined, Status }

spec fn field_keys(field: RangeField) -> (&'static str,&'static str) {
    match field {
        RangeField::Base => ("request", "base"),
        RangeField::Candidate => ("request", "candidate"),
        RangeField::RequestId => ("request", "request_id"),
        RangeField::JudgeExit => ("judge", "exit_code"),
        RangeField::PublicationExit => ("publication", "exit_code"),
        RangeField::Failure => ("judge", "failure"),
        RangeField::Joined => ("judge", "owned_work_joined"),
        RangeField::Status => ("", "status"),
    }
}

impl RangeField {
    fn keys(self) -> (pair: (&'static str, &'static str))
        ensures pair == field_keys(self),
    {
        use RangeField::*;
        match self {
            Base => ("request", "base"),
            Candidate => ("request", "candidate"),
            RequestId => ("request", "request_id"),
            JudgeExit => ("judge", "exit_code"),
            PublicationExit => ("publication", "exit_code"),
            Failure => ("judge", "failure"),
            Joined => ("judge", "owned_work_joined"),
            Status => ("", "status"),
        }
    }
}

#[derive(Clone, Copy)]
enum RangeLookup { Container, Value, ResponseId }

fn range_expression(field: RangeField, part: RangeLookup) -> (expression: String)
    ensures {
        let group = field_keys(field).0@;
        let key = field_keys(field).1@;
        let parent = if group == ""@ { "response"@ } else { "report[\""@ + group + "\"]"@ };
        expression@ == match part {
            RangeLookup::Container => parent,
            RangeLookup::Value => parent + "[\""@ + key + "\"]"@,
            RangeLookup::ResponseId => "response[\"request_id\"]"@,
        }
    },
{
    if matches!(part, RangeLookup::ResponseId) {
        return "response[\"request_id\"]".to_owned();
    }
    let (group, key) = field.keys();
    let mut parent = if group == "" { "response".to_owned() } else {
        let mut parent = "report[\"".to_owned();
        parent.push_str(group);
        parent.push_str("\"]");
        parent
    };
    if matches!(part, RangeLookup::Value) {
        parent.push_str("[\"");
        parent.push_str(key);
        parent.push_str("\"]");
    }
    parent
}

#[derive(Clone, Copy)]
enum Markers { Hidden, Carets, Calls }

#[derive(Clone, Copy)]
enum RunnerFailure { Exit, BadJson, Rejected }

#[derive(Clone, Copy)]
enum RetainedPhase {
    ReferenceSchema, Publication, MissingOriginal, StreamCopy, Incomplete,
    InvalidSource, InvalidSlot, ReportJson, ResponseJson, Stat, Budget,
}

#[derive(Clone, Copy)]
enum OriginalUse { Report, Stdout, Stderr, Launch }

enum RetainedReadTail { Json, Budget(usize), Stat(usize) }

fn retained_read_tail(phase: RetainedPhase, registration: bool) -> (out: RetainedReadTail)
    ensures out == match phase {
        RetainedPhase::ReportJson | RetainedPhase::ResponseJson => RetainedReadTail::Json,
        RetainedPhase::Budget => RetainedReadTail::Budget(if registration { 51usize } else { 57usize }),
        _ => RetainedReadTail::Stat(if registration { 49usize } else { 55usize }),
    },
{
    match phase {
        RetainedPhase::ReportJson | RetainedPhase::ResponseJson => RetainedReadTail::Json,
        RetainedPhase::Budget => RetainedReadTail::Budget(if registration { 51 } else { 57 }),
        _ => RetainedReadTail::Stat(if registration { 49 } else { 55 }),
    }
}

fn runner_reader_frame(standalone: bool, calls: bool, issue: RunnerFailure)
    -> (out: (usize,&'static str,&'static str))
    ensures out.0 == (match issue {
        RunnerFailure::Exit => 13int,
        RunnerFailure::BadJson => 17int,
        RunnerFailure::Rejected => 19int,
    }) - if standalone { 2int } else { 0int },
    out.2@ == if calls { ""@ } else { match issue {
        RunnerFailure::Exit => "subprocess.run("@,
        RunnerFailure::BadJson => "json.loads(result.stdout)"@,
        RunnerFailure::Rejected => ""@,
    } },
{
    let (_,shift) = runner_location(standalone,false);
    match issue {
        RunnerFailure::Exit => (13-shift,"result = subprocess.run(",if calls { "" } else { "subprocess.run(" }),
        RunnerFailure::BadJson => (17-shift,"reply = json.loads(result.stdout)",if calls { "" } else { "json.loads(result.stdout)" }),
        RunnerFailure::Rejected => (19-shift,"raise ValueError(reply[\"Err\"])",""),
    }
}

fn retained_statement(phase: RetainedPhase, registration: bool, usage: OriginalUse)
    -> (out: (usize,&'static str,&'static str))
    ensures out.0 == if phase == RetainedPhase::ResponseJson || usage == OriginalUse::Stdout {
        if registration { 73usize } else { 86usize }
    } else { match usage {
        OriginalUse::Report => if registration { 54usize } else { 60usize },
        OriginalUse::Stdout => if registration { 73usize } else { 86usize },
        OriginalUse::Stderr => if registration { 75usize } else { 88usize },
        OriginalUse::Launch => if registration { 77usize } else { 90usize },
    } },
{
    let observed = if matches!(phase,RetainedPhase::ResponseJson) { OriginalUse::Stdout } else { usage };
    match observed {
        OriginalUse::Report => (if registration { 54 } else { 60 },
            "report = json.loads(read_reference(original, \"read-original\"))", "read_reference(original, \"read-original\")"),
        OriginalUse::Stdout => (if registration { 73 } else { 86 },
            "response = json.loads(read_reference(ref, \"read-original\"))", "read_reference(ref, \"read-original\")"),
        OriginalUse::Stderr => (if registration { 75 } else { 88 },
            "read_reference(ref, \"verify-original\")", "read_reference(ref, \"verify-original\")"),
        OriginalUse::Launch => (if registration { 77 } else { 90 },
            "read_reference(judge[\"launch_original\"], \"verify-original\")",
            "read_reference(judge[\"launch_original\"], \"verify-original\")"),
    }
}

fn registration_range_statement(field: RangeField) -> (out: (usize,&'static str))
    ensures out.0 == match field {
        RangeField::Base | RangeField::Candidate => 84usize,
        RangeField::RequestId => 85usize,
        RangeField::JudgeExit | RangeField::PublicationExit => 86usize,
        RangeField::Failure | RangeField::Joined => 87usize,
        RangeField::Status => 88usize,
    },
{
    use RangeField::*;
    match field {
        Base | Candidate => (84,r#"if (report["request"]["base"] != base or report["request"]["candidate"] != candidate"#),
        RequestId => (85,r#"or report["request"]["request_id"] != response["request_id"]"#),
        JudgeExit | PublicationExit => (86,r#"or report["judge"]["exit_code"] != 0 or report["publication"]["exit_code"] != 0"#),
        Failure | Joined => (87,r#"or report["judge"]["failure"] is not None or not report["judge"]["owned_work_joined"]"#),
        Status => (88,r#"or response["status"] != "passed"):"#),
    }
}

fn copier_range_position(field: RangeField) -> (out: (usize,usize,usize))
    ensures out.0 < 8, range_fields()[out.0 as int] == field,
        out.1 == 126 + out.0 * 2, out.2 == 98 + out.0,
{
    let i = verdict_position(field);
    (i,126+i*2,98+i)
}

fn configuration_line(registration: bool, host: bool) -> (line: usize)
    ensures line == (if registration { 31usize } else { 37usize }) + if host { 0usize } else { 5usize },
{
    let (_,base) = legacy_line_numbers(registration);
    base + if host { 0 } else { 5 }
}

fn configuration_statement(host: bool, json: bool, calls: bool)
    -> (out: (&'static str,&'static str))
    ensures if host {
        out.0@ == "host = json.loads(Path(\".chrono-harness/config.json\").read_bytes())"@
        && out.1@ == if !json { "Path(\".chrono-harness/config.json\").read_bytes()"@ }
            else if calls { ""@ }
            else { "json.loads(Path(\".chrono-harness/config.json\").read_bytes())"@ }
    } else {
        out.0@ == "settings = json.loads(Path(profile_path).read_bytes())"@
        && out.1@ == if !json { "Path(profile_path).read_bytes()"@ }
            else if calls { ""@ }
            else { "json.loads(Path(profile_path).read_bytes())"@ }
    },
{
    let (statement, reader, loads) = if host {
        (
            "host = json.loads(Path(\".chrono-harness/config.json\").read_bytes())",
            "Path(\".chrono-harness/config.json\").read_bytes()",
            "json.loads(Path(\".chrono-harness/config.json\").read_bytes())",
        )
    } else {
        (
            "settings = json.loads(Path(profile_path).read_bytes())",
            "Path(profile_path).read_bytes()",
            "json.loads(Path(profile_path).read_bytes())",
        )
    };
    (statement,config_marker(json,calls,reader,loads))
}

fn invalid_profile_raise(line: &str, argument_message: bool) -> (matches: bool)
    ensures matches == (line@ == "raise TypeError("@ && argument_message),
{
    line == "raise TypeError(" && argument_message
}

fn artifact_lines(registration: bool, slot: bool) -> (lines: (usize,usize))
    ensures lines.0 == (if slot {
        if registration { 34int } else { 40int }
    } else {
        if registration { 43int } else { 49int }
    }), lines.1 == (if registration { 26int } else { 32int }),
{
    match (registration,slot) {
        (true,true) => (34,26), (true,false) => (43,26),
        (false,true) => (40,32), (false,false) => (49,32),
    }
}

fn trace_markers(minor: u32, ranges: &str) -> (markers: Option<Markers>)
    ensures markers == if ranges@ == "0"@ || minor == 9 || minor == 10 {
        Some(Markers::Hidden)
    } else if ranges@ == "1"@ && (minor == 11 || minor == 12) {
        Some(Markers::Carets)
    } else if ranges@ == "1"@ && (minor == 13 || minor == 14) {
        Some(Markers::Calls)
    } else { None },
{
    if ranges == "0" || minor == 9 || minor == 10 { Some(Markers::Hidden) }
    else if ranges == "1" && (minor == 11 || minor == 12) { Some(Markers::Carets) }
    else if ranges == "1" && (minor == 13 || minor == 14) { Some(Markers::Calls) }
    else { None }
}

// CPython 3.9 enters the script, landed_report, loads, decode and raw_decode
// before the C scanner consumes the next container.
fn scanner_depth(minor: u32, recursion: Option<usize>) -> (depth: Option<usize>)
    ensures match recursion {
        Some(n) if minor == 9 => depth == Some(if n < 6 {0usize} else {(n-6) as usize}),
        _ => depth.is_none(),
    },
{
    match recursion {
        Some(n) if minor == 9 => Some(if n < 6 {0} else {n-6}),
        _ => None,
    }
}

#[derive(Clone, Copy, Default)]
struct ConfigLimits {
    python_minor: u32,
    max_digits: usize,
    // Number of containers the original configuration loads call can open.
    max_depth: Option<usize>,
}

fn trace_config_limits(minor: u32, digits: usize, recursion: Option<usize>) -> (limits: ConfigLimits)
    ensures
        limits.python_minor == minor,
        limits.max_digits == digits,
        limits.max_depth == if minor == 9 && recursion.is_some() {
            Some(if recursion.unwrap() > 6 { (recursion.unwrap() - 6) as usize } else { 0 })
        } else { None },
{
    ConfigLimits {
        python_minor: minor,
        max_digits: digits,
        max_depth: scanner_depth(minor,recursion),
    }
}

pub(crate) open spec fn trace_style(color: bool, code: &str, text: Seq<char>) -> Seq<char> {
    if color && text.len() > 0 {
        "\x1b["@ + code@ + "m"@ + text + "\x1b[0m"@
    } else { text }
}

fn trace_text(color: bool, code: &str, text: &str) -> (out: String)
    ensures out@ == trace_style(color,code,text@),
{
    if !color || text.is_empty() { return text.to_owned(); }
    let mut out = "\x1b[".to_owned();
    out.push_str(code);
    out.push_str("m");
    out.push_str(text);
    out.push_str("\x1b[0m");
    out
}

fn chained_diagnostic(cause: &str, publication: &str) -> (out: String)
    ensures out@ == cause@ + "\n\nDuring handling of the above exception, another exception occurred:\n\n"@
        + publication@,
{
    let mut out = cause.to_owned();
    out.push_str("\n\nDuring handling of the above exception, another exception occurred:\n\n");
    out.push_str(publication);
    out
}

fn trace_header(out: &mut String, file: &str, line: &str, function: &str)
    ensures final(out)@ == old(out)@ + "  File "@ + file@ + ", line "@ + line@
        + ", in "@ + function@ + "\n"@,
{
    out.push_str("  File ");
    out.push_str(file);
    out.push_str(", line ");
    out.push_str(line);
    out.push_str(", in ");
    out.push_str(function);
    out.push_str("\n");
}

fn trace_source(out: &mut String, before: &str, prefix: &str, body: &str, after: &str)
    ensures final(out)@ == old(out)@ + "    "@ + before@ + prefix@ + body@ + after@ + "\n"@,
{
    out.push_str("    ");
    out.push_str(before);
    out.push_str(prefix);
    out.push_str(body);
    out.push_str(after);
    out.push_str("\n");
}

fn frozen_os_frame(file: &str, source: &str) -> (header_only: bool)
    ensures header_only == (file@ == "os.py"@ && path_part(source.spec_bytes(),0,"<".spec_bytes())),
{
    file == "os.py" && has_part(source.as_bytes(),0,"<".as_bytes())
}

fn continuation_line(multiline: bool, markers: Markers) -> (show: bool)
    ensures show == (multiline && markers == Markers::Calls),
{
    multiline && matches!(markers, Markers::Calls)
}

fn omitted_trace_lines(out: &mut String, count: usize)
    ensures final(out)@ == old(out)@ + if count > 0 {
        "    ...<"@ + decimal_position(count as nat) + " lines>...\n"@
    } else { Seq::<char>::empty() },
{
    if count > 0 {
        out.push_str("    ...<");
        push_decimal_position(out,count as u128);
        out.push_str(" lines>...\n");
    }
}

fn trace_diagnostic_tail(out: &mut String, color: bool, original: &str, split: Option<(&str,&str)>)
    ensures final(out)@ == old(out)@ + match split {
        None => original@,
        Some((kind,message)) => trace_style(color,"1;35",kind@) + ": "@ + trace_style(color,"35",message@),
    },
{
    if let Some((kind,message)) = split {
        out.push_str(&trace_text(color,"1;35",kind));
        out.push_str(": ");
        out.push_str(&trace_text(color,"35",message));
    } else {
        out.push_str(original);
    }
}

/// The underline widths come from the same UTF-8 slices rendered above them.
pub(crate) fn marked_source<R>(
    out: &mut String, color: bool, before: &str, prefix: &str, body: &str, after: &str,
    repeat: R,
)
    where R: Fn(&'static str,usize) -> String,
    requires forall|ch:&'static str,n:usize| repeat.requires((ch,n)),
    ensures exists|spaces:String, tildes:String, carets:String|
        #[trigger] repeat.ensures((" ",before.spec_bytes().len() as usize),spaces)
        && #[trigger] repeat.ensures(("~",prefix.spec_bytes().len() as usize),tildes)
        && #[trigger] repeat.ensures(("^",body.spec_bytes().len() as usize),carets) &&
        final(out)@ == old(out)@ + "    "@ + before@ + trace_style(color,"31",prefix@)
            + trace_style(color,"1;31",body@) + after@ + "\n"@
            + "    "@ + spaces@ + trace_style(color,"31",tildes@)
            + trace_style(color,"1;31",carets@) + ""@ + "\n"@,
{
    trace_source(out,before,&trace_text(color,"31",prefix),&trace_text(color,"1;31",body),after);
    assert(out@ =~= old(out)@ + "    "@ + before@ + trace_style(color,"31",prefix@)
        + trace_style(color,"1;31",body@) + after@ + "\n"@);
    let spaces = repeat(" ",before.as_bytes().len());
    let tildes = repeat("~",prefix.as_bytes().len());
    let carets = repeat("^",body.as_bytes().len());
    assert(repeat.ensures((" ",before.spec_bytes().len() as usize),spaces));
    assert(repeat.ensures(("~",prefix.spec_bytes().len() as usize),tildes));
    assert(repeat.ensures(("^",body.spec_bytes().len() as usize),carets));
    let tilde_style = trace_text(color,"31",&tildes);
    let caret_style = trace_text(color,"1;31",&carets);
    let ghost first_line = out@;
    trace_source(out,&spaces,&tilde_style,&caret_style,"");
    assert(out@ == first_line + "    "@ + spaces@ + tilde_style@ + caret_style@ + ""@ + "\n"@);
    assert(exists|s:String, t:String, c:String| #[trigger] repeat.ensures((" ",before.spec_bytes().len() as usize),s)
        && #[trigger] repeat.ensures(("~",prefix.spec_bytes().len() as usize),t)
        && #[trigger] repeat.ensures(("^",body.spec_bytes().len() as usize),c)
        && out@ == old(out)@ + "    "@ + before@ + trace_style(color,"31",prefix@)
            + trace_style(color,"1;31",body@) + after@ + "\n"@ + "    "@ + s@
            + trace_style(color,"31",t@) + trace_style(color,"1;31",c@) + ""@ + "\n"@);
}

/// A malformed function declaration stops the scan. A different definition
/// closes the preceding function even if the following statement would match.
pub(crate) fn source_line(
    inside: bool, definition: Option<Option<&str>>, function: &str,
    line: &str, statement: &str,
) -> (out: Option<(bool,bool)>)
    ensures match definition {
        Some(None) => out.is_none(),
        _ => {
            let selected = match definition {
                Some(Some(name)) => name@ == function@,
                _ => inside,
            };
            out == Some((selected,selected && path_part(line.spec_bytes(),0,statement.spec_bytes())))
        },
    },
{
    let selected = match definition {
        Some(Some(name)) => name == function,
        Some(None) => return None,
        None => inside,
    };
    Some((selected,selected && has_part(line.as_bytes(),0,statement.as_bytes())))
}

#[derive(Clone, Copy)]
pub(crate) enum JsonTrace {
    Unicode, Extra, Value, Scanner,
}

#[derive(Clone, Copy)]
pub(crate) enum JsonFrame {
    DecodeBytes,
    LoadDocument,
    ExtraData,
    DecodeDocument,
    ExpectValue,
    ScanValue,
}

/// The installed source supplies each location. Earlier frame failures
/// prevent any later frame lookup.
pub(crate) fn render_json_frames<S, F: Fn(S, JsonFrame) -> (S, bool)>(
    state: S, kind: JsonTrace, render: F,
) -> (out: (S, bool))
    requires forall|s:S,f:JsonFrame| render.requires((s,f)),
    ensures match kind {
        JsonTrace::Unicode => render.ensures((state,JsonFrame::DecodeBytes),out),
        _ => exists|loaded:S,found:bool|
            #[trigger] render.ensures((state,JsonFrame::LoadDocument),(loaded,found))
            && if !found { out == (loaded,false) }
            else if kind == JsonTrace::Extra {
                render.ensures((loaded,JsonFrame::ExtraData),out)
            } else {
                exists|decoded:S,located:bool|
                    #[trigger] render.ensures((loaded,JsonFrame::DecodeDocument),(decoded,located))
                    && if !located { out == (decoded,false) }
                    else { render.ensures((decoded,
                        if kind == JsonTrace::Value { JsonFrame::ExpectValue }
                        else { JsonFrame::ScanValue }),out) }
            },
    },
{
    if matches!(kind, JsonTrace::Unicode) {
        return render(state, JsonFrame::DecodeBytes);
    }
    let (loaded, found) = render(state, JsonFrame::LoadDocument);
    assert(render.ensures((state,JsonFrame::LoadDocument),(loaded,found)));
    if !found { return (loaded,false); }
    if matches!(kind, JsonTrace::Extra) {
        return render(loaded, JsonFrame::ExtraData);
    }
    let (decoded, located) = render(loaded, JsonFrame::DecodeDocument);
    assert(render.ensures((loaded,JsonFrame::DecodeDocument),(decoded,located)));
    if !located { return (decoded,false); }
    render(decoded, if matches!(kind,JsonTrace::Value) {
        JsonFrame::ExpectValue
    } else {
        JsonFrame::ScanValue
    })
}

pub(crate) fn json_trace(diagnostic: &str) -> (out: Option<JsonTrace>)
    ensures out == if path_part(diagnostic.spec_bytes(),0,"UnicodeDecodeError: ".spec_bytes()) {
        Some(JsonTrace::Unicode)
    } else if path_part(diagnostic.spec_bytes(),0,"ValueError: Exceeds the limit (".spec_bytes())
        || path_part(diagnostic.spec_bytes(),0,"RecursionError: ".spec_bytes()) {
        Some(JsonTrace::Scanner)
    } else if path_part(diagnostic.spec_bytes(),0,"json.decoder.JSONDecodeError: ".spec_bytes()) {
        let start = "json.decoder.JSONDecodeError: ".spec_bytes().len() as int;
        if path_part(diagnostic.spec_bytes(),start,"Extra data:".spec_bytes()) { Some(JsonTrace::Extra) }
        else if path_part(diagnostic.spec_bytes(),start,"Expecting value:".spec_bytes()) { Some(JsonTrace::Value) }
        else { Some(JsonTrace::Scanner) }
    } else { None },
{
    let bytes = diagnostic.as_bytes();
    let json = "json.decoder.JSONDecodeError: ".as_bytes();
    if has_part(bytes,0,"UnicodeDecodeError: ".as_bytes()) {
        Some(JsonTrace::Unicode)
    } else if has_part(bytes,0,"ValueError: Exceeds the limit (".as_bytes())
        || has_part(bytes,0,"RecursionError: ".as_bytes()) {
        Some(JsonTrace::Scanner)
    } else if has_part(bytes,0,json) {
        assert(json.len() <= bytes.len()) by { reveal(path_part); }
        if has_part(bytes,json.len(),"Extra data:".as_bytes()) { Some(JsonTrace::Extra) }
        else if has_part(bytes,json.len(),"Expecting value:".as_bytes()) { Some(JsonTrace::Value) }
        else { Some(JsonTrace::Scanner) }
    } else { None }
}

pub(crate) enum DiagnosticText<'a> { Text(&'a str), PathType(&'a str) }

pub(crate) fn select_diagnostic<'a>(
    minor: u32, original: &'a str, modern: Option<&'a str>, path_type: Option<&'a str>,
) -> (out: DiagnosticText<'a>)
    ensures out == if minor >= 12 && path_type.is_some() { DiagnosticText::PathType(path_type.unwrap()) }
        else if minor >= 13 && modern.is_some() { DiagnosticText::Text(modern.unwrap()) }
        else if minor >= 11 && original@ == "TypeError: string indices must be integers"@ {
            DiagnosticText::Text("TypeError: string indices must be integers, not 'str'")
        } else { DiagnosticText::Text(original) },
{
    let (names,paths,commas) = modern_diagnostic(minor);
    if paths {
        if let Some(name) = path_type { return DiagnosticText::PathType(name); }
    }
    if commas {
        if let Some(message) = modern { return DiagnosticText::Text(message); }
    }
    if names && original == "TypeError: string indices must be integers" {
        DiagnosticText::Text("TypeError: string indices must be integers, not 'str'")
    } else { DiagnosticText::Text(original) }
}

fn path_type_diagnostic(name: &str) -> (out: String)
    ensures out@ == "TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not '"@
        + name@ + "'"@,
{
    let mut out = "TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not '".to_owned();
    out.push_str(name);
    out.push_str("'");
    out
}

/// Keep the metadata errors in the same order as the original launcher.
pub(crate) fn trace_limits<'a,F>(
    digits: &'a str, recursion: Option<&'a str>, extra: bool, parse: F,
) -> (out: Result<(usize,Option<usize>), &'static str>)
    where F: Fn(&'a str) -> Option<usize>,
    requires forall|value:&'a str| parse.requires((value,)),
    ensures exists|max_digits:Option<usize>| #[trigger] parse.ensures((digits,),max_digits)
        && match max_digits {
            None => out == Err("invalid Python integer limit"),
            Some(n) => match recursion {
                None => out == if extra { Err("invalid Python diagnostic settings") } else { Ok((n,None)) },
                Some(raw) => exists|depth:Option<usize>| #[trigger] parse.ensures((raw,),depth)
                    && out == match depth {
                        None => Err("invalid Python recursion limit"),
                        Some(depth) => if extra { Err("invalid Python diagnostic settings") } else { Ok((n,Some(depth))) },
                    },
            },
        },
{
    let digits_value = parse(digits);
    assert(parse.ensures((digits,),digits_value));
    let Some(max_digits) = digits_value else { return Err("invalid Python integer limit"); };
    let depth = match recursion {
        None => None,
        Some(raw) => {
            let depth = parse(raw);
            assert(parse.ensures((raw,),depth));
            if depth.is_none() { return Err("invalid Python recursion limit"); }
            depth
        },
    };
    if extra { Err("invalid Python diagnostic settings") } else { Ok((max_digits,depth)) }
}

// A scoped profile can fail before its settings are usable. Its runner slot
// must still be requested, and an error in that request has priority.
fn scope_with_slot<S,T,P,E,F: FnOnce() -> Result<(T,P),E>>(
    paths: &mut Vec<P>, settings: Result<S,E>, discover: F,
) -> (out: Result<(T,S),E>)
    requires discover.requires(()),
    ensures
        (exists|e:E| #[trigger] discover.ensures((), Err(e))
            && final(paths)@ == old(paths)@ && out == Err(e))
        || (exists|t:T, parent:P| #[trigger] discover.ensures((), Ok((t,parent)))
            && final(paths)@ == old(paths)@.push(parent)
            && match settings {
                Err(e) => out == Err(e),
                Ok(value) => out == Ok((t,value)),
            }),
{
    match discover() {
        Err(e) => {
            assert(discover.ensures((), Err(e)));
            Err(e)
        }
        Ok((slot, parent)) => {
            assert(discover.ensures((), Ok((slot, parent))));
            paths.push(parent);
            match settings {
                Err(e) => Err(e),
                Ok(value) => Ok((slot,value)),
            }
        }
    }
}

fn local_profile(version: Option<u64>) -> (full: bool)
    ensures full == (version == Some(5u64)),
{
    matches!(version, Some(5))
}

fn report_limit(setting: Option<Option<u64>>) -> (limit: Option<u64>)
    ensures match setting { None => limit == Some(67108864u64), Some(n) => limit == n },
{
    assert((64u64 << 20) == 67108864u64) by (bit_vector);
    match setting { None => Some(64u64 << 20), Some(n) => n }
}

/// Missing limits and missing byte counts use the default. A present invalid
/// value reaches report_limit as Some(None), and a bad receiver keeps its error.
pub(crate) fn scoped_limit<'a,T,E,C,B>(policy: &'a T, collection: C, bytes: B)
    -> (out: Result<Option<u64>,E>)
    where C: FnOnce(&'a T) -> Result<Option<&'a T>,E>,
        B: FnOnce(&'a T) -> Result<Option<Option<u64>>,E>,
    requires collection.requires((policy,)), forall|limits:&'a T| bytes.requires((limits,)),
    ensures exists|found:Result<Option<&'a T>,E>| #[trigger] collection.ensures((policy,),found)
        && match found {
            Err(error) => out == Err(error),
            Ok(None) => out == Ok(Some(67108864u64)),
            Ok(Some(limits)) => exists|count:Result<Option<Option<u64>>,E>|
                #[trigger] bytes.ensures((limits,),count) && match count {
                    Err(error) => out == Err(error),
                    Ok(None) => out == Ok(Some(67108864u64)),
                    Ok(Some(configured)) => out == Ok(configured),
                },
        },
{
    let found = collection(policy);
    assert(collection.ensures((policy,),found));
    match found {
        Err(error) => Err(error),
        Ok(None) => Ok(report_limit(None)),
        Ok(Some(limits)) => match bytes(limits) {
            Err(error) => {
                assert(bytes.ensures((limits,),Err(error)));
                Err(error)
            }
            Ok(count) => {
                assert(bytes.ensures((limits,),Ok(count)));
                Ok(report_limit(count))
            }
        },
    }
}

// Consume the bounded slot before inspecting its profile's report kind. The
// retained consumer receives that same slot and limit, with the same reader.
pub(crate) fn scoped_report<S,P,V,T,E,R,K,D>(
    state: S, slot: &P, limit: u64, read: R, kind: K, decode: D,
) -> (out: Result<T,E>)
    where R: FnOnce(S,&P,&'static str,u64) -> (S,Result<V,E>),
        K: FnOnce() -> Result<bool,E>,
        D: FnOnce(S,&P,u64,V,bool) -> Result<T,E>,
    requires read.requires((state,slot,"read-bounded-text",limit)), kind.requires(()),
        forall|s:S, v:V, retained:bool| decode.requires((s,slot,limit,v,retained)),
    ensures exists|s:S, value:Result<V,E>|
        #[trigger] read.ensures((state,slot,"read-bounded-text",limit), (s,value)) &&
        match value {
            Err(error) => out == Err(error),
            Ok(check) => exists|selected: Result<bool,E>| #[trigger] kind.ensures((), selected) &&
                match selected {
                    Err(error) => out == Err(error),
                    Ok(retained) => decode.ensures((s,slot,limit,check,retained), out),
                },
        },
{
    let (state_after_read, value) = read(state, slot, "read-bounded-text", limit);
    assert(read.ensures((state,slot,"read-bounded-text",limit), (state_after_read,value)));
    let check = match value { Ok(check) => check, Err(error) => return Err(error) };
    match kind() {
        Err(error) => {
            assert(kind.ensures((), Err(error)));
            Err(error)
        }
        Ok(retained) => {
            assert(kind.ensures((), Ok(retained)));
            decode(state_after_read, slot, limit, check, retained)
        }
    }
}

fn full_publication(version: bool, scope: bool, schema: bool, slot: bool, local: bool, report: bool)
    -> (ok: bool)
    ensures ok == (version && scope && schema && slot && local && report),
{
    version && scope && schema && slot && local && report
}

fn snapshot_directory(published: bool, requested: bool, state_root: bool) -> (ok: bool)
    ensures ok == (published && requested && !state_root),
{
    published && requested && !state_root
}

/// Directory entries are visited without resolving symlinks. Resolve other
/// non-regular entries before deciding whether the published tree admits them.
pub(crate) fn snapshot_member<E,F,R>(
    directory: bool, regular: bool, link: bool, resolve: F, rejected: R,
) -> (out: Result<bool,E>)
    where F: FnOnce() -> Result<(bool,bool),E>, R: FnOnce() -> E,
    requires resolve.requires(()), rejected.requires(()),
    ensures if directory || regular {
        out == Ok(directory)
    } else {
        (exists|error:E| #[trigger] resolve.ensures((),Err(error)) && out == Err(error))
        || (exists|inside:bool,file:bool| #[trigger] resolve.ensures((),Ok((inside,file)))
            && if link && inside && file { out == Ok(false) } else {
                match out { Err(e) => rejected.ensures((),e), Ok(_) => false }
            })
    },
{
    if directory || regular { return Ok(directory); }
    match resolve() {
        Err(error) => {
            assert(resolve.ensures((),Err(error)));
            Err(error)
        }
        Ok((inside,file)) => {
            assert(resolve.ensures((),Ok((inside,file))));
            if valid_member(link,inside,file) { Ok(false) } else { Err(rejected()) }
        }
    }
}

fn snapshot_child<P,E,F,R>(
    entry: P, directory: bool, regular: bool, link: bool, resolve: F, rejected: R,
) -> (out: Result<Option<P>,E>)
    where F: FnOnce(&P) -> Result<(bool,bool),E>, R: FnOnce(&P) -> E,
    requires resolve.requires((&entry,)), rejected.requires((&entry,)),
    ensures match out {
        Ok(Some(child)) => directory && child == entry,
        Ok(None) => !directory && (regular
            || exists|inside:bool,file:bool| #[trigger] resolve.ensures((&entry,),Ok((inside,file)))
                && link && inside && file),
        Err(error) => !directory && !regular &&
            (resolve.ensures((&entry,),Err(error))
                || rejected.ensures((&entry,),error)),
    },
{
    let descend = snapshot_member(directory,regular,link,
        || -> (result: Result<(bool,bool),E>) ensures resolve.ensures((&entry,),result),
        {
            let result = resolve(&entry);
            assert(resolve.ensures((&entry,),result));
            result
        },
        || -> (error:E) ensures rejected.ensures((&entry,),error),
        {
            let error = rejected(&entry);
            assert(rejected.ensures((&entry,),error));
            error
        },
    )?;
    Ok(if descend { Some(entry) } else { None })
}

fn read_full_slot<P,V,E,F>(paths: &mut Vec<P>, slot: P, read: F) -> (out: Result<V,E>)
    where F: FnOnce(&P,&'static str,u64) -> Result<V,E>,
    requires forall|p:&P| read.requires((p,"read-bounded-text",67108864u64)),
    ensures final(paths)@ == old(paths)@.push(slot),
        read.ensures((&slot,"read-bounded-text",67108864u64),out),
{
    paths.push(slot);
    let saved = &paths[paths.len() - 1];
    assert(*saved == slot);
    read(saved,"read-bounded-text",67108864u64)
}

/// A publication cannot use its slot as its own immutable original. Once
/// admitted, keep the original path even if verifying the exact slot text fails.
pub(crate) fn verify_full_original<P,E,F,R>(
    paths: &mut Vec<P>, original: P, same_slot: bool, text: &str, verify: F, rejected: R,
) -> (out: Result<(),E>)
    where F: FnOnce(&P,&str,&'static str) -> Result<(),E>, R: FnOnce() -> E,
    requires forall|p:&P| verify.requires((p,text,"verify-original")), rejected.requires(()),
    ensures if same_slot {
        final(paths)@ == old(paths)@ && match out {
            Err(error) => rejected.ensures((),error), Ok(()) => false,
        }
    } else {
        final(paths)@ == old(paths)@.push(original) &&
            verify.ensures((&original,text,"verify-original"),out)
    },
{
    if same_slot { return Err(rejected()); }
    paths.push(original);
    let saved = &paths[paths.len() - 1];
    assert(*saved == original);
    verify(saved,text,"verify-original")
}

/// Publication and registry inspection can only use the state left by
/// successful verification of the immutable report original.
pub(crate) fn after_full_original<S,E,V,N>(
    state: S, verify: V, inspect: N,
) -> (out: Result<(),E>)
    where V: FnOnce(S) -> (S,Result<(),E>), N: FnOnce(S) -> Result<(),E>,
    requires verify.requires((state,)), forall|s:S| inspect.requires((s,)),
    ensures exists|s:S, verified:Result<(),E>|
        #[trigger] verify.ensures((state,),(s,verified))
        && match verified {
            Err(error) => out == Err(error),
            Ok(()) => inspect.ensures((s,),out),
        },
{
    let (after, verified) = verify(state);
    assert(verify.ensures((state,),(after,verified)));
    match verified {
        Err(error) => Err(error),
        Ok(()) => inspect(after),
    }
}

fn verdict_position(field: RangeField) -> (i: usize)
    ensures i < 8, range_fields()[i as int] == field,
{
    use RangeField::*;
    match field {
        Base => 0, Candidate => 1, RequestId => 2, JudgeExit => 3, PublicationExit => 4,
        Failure => 5, Joined => 6, Status => 7,
    }
}

spec fn range_fields() -> Seq<RangeField> {
    use RangeField::*;
    seq![Base, Candidate, RequestId, JudgeExit, PublicationExit, Failure, Joined, Status]
}

#[verifier::prophetic]
spec fn first_verdict<A, E, F: Fn(A) -> Result<bool, E>>(
    fields: Seq<A>, check: F, result: Result<bool, E>,
) -> bool {
    if result == Ok(true) {
        forall|i: int| 0 <= i < fields.len() ==> check.ensures((#[trigger] fields[i],), Ok(true))
    } else {
        exists|i: int| 0 <= i < fields.len()
            && check.ensures((#[trigger] fields[i],), result)
            && forall|j: int| 0 <= j < i ==> check.ensures((#[trigger] fields[j],), Ok(true))
    }
}

fn ordered_fields<A: Copy, E, F: Fn(A) -> Result<bool, E>>(fields: &[A], check: F)
    -> (result: Result<bool, E>)
    requires forall|field: A| check.requires((field,)),
    ensures first_verdict(fields@, check, result),
{
    let mut i = 0;
    while i < fields.len()
        invariant i <= fields.len(),
            forall|field: A| check.requires((field,)),
            forall|j: int| 0 <= j < i ==> check.ensures((#[trigger] fields@[j],), Ok(true)),
        decreases fields.len() - i,
    {
        let outcome = check(fields[i]);
        match outcome {
            Ok(true) => i += 1,
            _ => {
                assert(check.ensures((fields@[i as int],), outcome));
                return outcome;
            }
        }
    }
    Ok(true)
}

fn ordered_range_verdict<E, F: Fn(RangeField) -> Result<bool, E>>(check: F) -> (result: Result<bool, E>)
    requires forall|field: RangeField| check.requires((field,)),
    ensures first_verdict(range_fields(), check, result),
{
    use RangeField::*;
    let fields = [Base, Candidate, RequestId, JudgeExit, PublicationExit, Failure, Joined, Status];
    assert(fields@ =~= range_fields());
    ordered_fields(&fields, check)
}

#[derive(Clone, Copy)]
enum PublicationField { Schema, Source, NoInlineResponse, Slot }

fn retained_publication<E, F: Fn(PublicationField) -> Result<bool, E>>(check: F)
    -> (result: Result<bool, E>)
    requires forall|field: PublicationField| check.requires((field,)),
    ensures first_verdict(seq![PublicationField::Schema, PublicationField::Source,
        PublicationField::NoInlineResponse, PublicationField::Slot], check, result),
{
    use PublicationField::*;
    let fields = [Schema, Source, NoInlineResponse, Slot];
    assert(fields@ =~= seq![Schema, Source, NoInlineResponse, Slot]);
    ordered_fields(&fields, check)
}

fn stream_complete<E, F: FnOnce() -> Result<bool, E>>(complete: bool, digest_matches: F)
    -> (result: Result<bool, E>)
    requires complete ==> digest_matches.requires(()),
    ensures if complete { digest_matches.ensures((), result) } else { result == Ok(false) },
{
    if complete { digest_matches() } else { Ok(false) }
}

#[derive(Clone, Copy)]
enum JudgeStream { Stdout, Stderr, Launch }

/// Read the published report before inspecting its publication. Only a valid
/// publication supplies the judge streams, with the evidence collected so far.
pub(crate) fn retained_report<S,V,E,R,P,T>(state: S, read: R, publication: P, streams: T)
    -> (out: Result<(V,V),E>)
    where R: FnOnce(S,&'static str) -> (S,Result<V,E>),
        P: FnOnce(S,&V) -> (S,Result<(),E>),
        T: FnOnce(S,&V) -> Result<V,E>,
    requires read.requires((state,"read-original")),
        forall|s:S, report:&V| publication.requires((s,report)),
        forall|s:S, report:&V| streams.requires((s,report)),
    ensures exists|s:S, value:Result<V,E>|
        #[trigger] read.ensures((state,"read-original"),(s,value)) &&
        match value {
            Err(error) => out == Err(error),
            Ok(report) => exists|t:S, observed:Result<(),E>|
                #[trigger] publication.ensures((s,&report),(t,observed)) &&
                match observed {
                    Err(error) => out == Err(error),
                    Ok(()) => match out {
                        Err(error) => streams.ensures((t,&report),Err(error)),
                        Ok((value,response)) => value == report &&
                            streams.ensures((t,&report),Ok(response)),
                    },
                },
        },
{
    let (s, value) = read(state, "read-original");
    assert(read.ensures((state,"read-original"),(s,value)));
    let report = match value { Ok(report) => report, Err(error) => return Err(error) };
    assert(read.ensures((state,"read-original"),(s,Ok(report))));
    let (t, observed) = publication(s, &report);
    assert(publication.ensures((s,&report),(t,observed)));
    if let Err(error) = observed { return Err(error); }
    match streams(t, &report) {
        Err(error) => Err(error),
        Ok(response) => Ok((report,response)),
    }
}

// Pass the same evidence, budget and reader through the successful prefix.
// A failed observation returns the state it produced and stops the traversal.
fn retained_streams<S,V,E,F>(state: S, launch: bool, visit: F) -> (out: (S, Result<V,E>))
    where F: Fn(S, JudgeStream, &'static str) -> (S,Result<V,E>),
    requires forall|s:S, stream:JudgeStream, op:&'static str| visit.requires((s,stream,op)),
    ensures exists|s:S, first:Result<V,E>|
        #[trigger] visit.ensures((state,JudgeStream::Stdout,"read-original"), (s,first)) &&
        match first {
            Err(_) => out == (s,first),
            Ok(_) => exists|t:S, second:Result<V,E>|
                #[trigger] visit.ensures((s,JudgeStream::Stderr,"verify-original"), (t,second)) &&
                match second {
                    Err(_) => out == (t,second),
                    Ok(_) => if launch {
                        exists|u:S, third:Result<V,E>|
                            #[trigger] visit.ensures((t,JudgeStream::Launch,"verify-original"), (u,third))
                            && out == (u, if third is Err { third } else { first })
                    } else { out == (t,first) },
                },
        },
{
    let (s, first) = visit(state, JudgeStream::Stdout, "read-original");
    assert(visit.ensures((state, JudgeStream::Stdout, "read-original"), (s,first)));
    let response = match first {
        Err(e) => return (s,Err(e)),
        Ok(value) => value,
    };
    assert(visit.ensures((state, JudgeStream::Stdout, "read-original"), (s,Ok(response))));
    let (t, second) = visit(s, JudgeStream::Stderr, "verify-original");
    assert(visit.ensures((s, JudgeStream::Stderr, "verify-original"), (t,second)));
    match second {
        Err(e) => return (t,Err(e)),
        Ok(_v) => assert(visit.ensures((s, JudgeStream::Stderr, "verify-original"), (t,Ok(_v)))),
    }
    if !launch { return (t,Ok(response)); }
    let (u, third) = visit(t, JudgeStream::Launch, "verify-original");
    assert(visit.ensures((t, JudgeStream::Launch, "verify-original"), (u,third)));
    match third {
        Err(e) => (u,Err(e)),
        Ok(_v) => {
            assert(visit.ensures((t, JudgeStream::Launch, "verify-original"), (u,Ok(_v))));
            (u,Ok(response))
        }
    }
}

fn references_only(stdout: bool, stderr: bool, stdout_bytes: bool, stderr_bytes: bool)
    -> (accepted: bool)
    ensures accepted == !(stdout || stderr || stdout_bytes || stderr_bytes),
{
    !stdout && !stderr && !stdout_bytes && !stderr_bytes
}

pub fn confirms_range(base: bool, candidate: bool, request: bool, judge: bool,
    publication: bool, no_failure: bool, joined: bool, passed: bool) -> (ok: bool)
    ensures ok == (base && candidate && request && judge && publication && no_failure && joined && passed),
{
    base && candidate && request && judge && publication && no_failure && joined && passed
}

/// Full owner reports allow an advisory verdict after all scheduled judges have joined.
fn confirm_judge(
    executed: &mut std::collections::HashSet<String>, warning: &mut bool,
    id: &str, warns: bool, binding: bool, response: bool, ran: bool, confirmed: bool,
) -> (ok: bool)
    requires vstd::std_specs::hash::hash_set_inv(old(executed)),
    ensures vstd::std_specs::hash::hash_set_inv(final(executed)),
        final(executed).deep_view() == old(executed).deep_view().insert(id@),
        *final(warning) == (*old(warning) || warns),
        ok == (!old(executed).deep_view().contains(id@) && binding && response && ran && confirmed),
{
    *warning = *warning || warns;
    first_name(executed, id) && binding && response && ran && confirmed
}

fn all_judges(executed: &std::collections::HashSet<String>, scheduled: usize) -> (ok: bool)
    requires vstd::std_specs::hash::hash_set_inv(executed),
    ensures ok == (scheduled > 0 && executed@.len() == scheduled),
{
    executed.len() > 0 && executed.len() == scheduled
}

pub fn full_verdict(warning: bool, passed: bool, observed_warning: bool, complete: bool) -> (ok: bool)
    ensures ok == (complete && ((observed_warning && warning) || (!observed_warning && passed))),
{
    complete && if observed_warning { warning } else { passed }
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use serde_json::{Value, json};
    use std::{
        collections::HashSet,
        fs,
        io::Write,
        path::{Path, PathBuf},
    };

    enum ReportSite {
        Unknown,
        ConfigOpen(bool),
        ConfigJson(bool, Option<String>),
        ConfigDecode(bool, Option<&'static str>),
        ProfileKey(bool),
        ProfilePath(&'static str),
        SettingsPolicy(&'static str),
        Retained(RetainedPhase, OriginalUse),
        InlineSchema,
        Response,
        RangeLookup(RangeField, RangeLookup),
        Range,
        OutputOpen,
        OutputVariable,
        Runner(bool, RunnerFailure),
        During(Box<ReportError>, Box<ReportError>),
    }

    /// The two public commands have distinct diagnostic contracts.
    struct ReportError {
        native: String,
        python: String,
        site: ReportSite,
    }

    // verus-boundary 2c08c0a585148b10d3202d8d9c254f3bf7af762591f7052a3c9b57e6f50bb0a2 Transfers the actual stdin write result and joins the same native child through runner_exchange.
    fn exchange_child(
        child: std::process::Child,
        request: &[u8],
    ) -> Result<(std::io::Result<()>, std::process::Output), String> {
        runner_exchange(
            child,
            request,
            |mut child, bytes| {
                let written = child.stdin.take().expect("piped stdin").write_all(bytes);
                (child, written)
            },
            |child| child.wait_with_output().map_err(|error| error.to_string()),
        )
    }

    impl From<String> for ReportError {
        // verus-boundary 93a2f44e67e4ddecebd5a8dbaf9aa58524934c61855657a80ac83c8855f43f38 Formats a native ValueError diagnostic for the Python wire format.
        fn from(native: String) -> Self {
            Self {
                site: ReportSite::Unknown,
                python: format!("ValueError: {native}"),
                native,
            }
        }
    }

    impl From<&str> for ReportError {
        // verus-boundary f40f6db8e61e68cca94ba3a53b8d366b0317420d9c03e8675f58c08a64c56630 Owns a borrowed native diagnostic for ReportError conversion.
        fn from(native: &str) -> Self {
            native.to_owned().into()
        }
    }

    impl ReportError {
        // verus-boundary 86a761c7d45c592450492d4313238c2f1e5aaa1233e50eb55afbba09575fc335 Attaches the native diagnostic site to the reported error.
        fn at(mut self, site: ReportSite) -> Self {
            self.site = site;
            self
        }

        // verus-boundary 55b9293e03bfff72436c12843ce5e992aa5f8a9b106a41194c7b5a6db6b75f91 Formats a missing JSON key using the Python diagnostic quoting rules.
        fn key(native: &str, key: &str) -> Self {
            Self {
                native: native.into(),
                site: ReportSite::Unknown,
                python: format!("KeyError: {}", python_string(key, 0)),
            }
        }

        // verus-boundary b5668ea94e12efd2cffcb1e3442cd648d6452ad54ff04bd4beb2e2217ac860dc Formats a native filesystem error for both command interfaces.
        fn file(path: &Path, error: std::io::Error, minor: u32) -> Self {
            Self {
                native: format!("{}: {error}", path.display()),
                site: ReportSite::Unknown,
                python: file_diagnostic(path, &error, minor),
            }
        }
    }

    // A string-key lookup on a non-object depends only on its Python type.
    // Preserve that type when a valid JSON value exceeds serde_json's representation.
    // verus-boundary f2d71cfebfac9646b498a70a7c5515273d0d1d20adab8ac033304a91fbe6549a Materializes native JSON placeholders according to operand_kind and python_float_token.
    fn subscript_operand(bytes: &[u8]) -> Value {
        match operand_kind(bytes[0], python_float_token(bytes)) {
            Operand::List => Value::Array(Vec::new()),
            Operand::StringValue => Value::String(String::new()),
            Operand::Null => Value::Null,
            Operand::Boolean => Value::Bool(false),
            Operand::Float => json!(0.0),
            Operand::Integer => json!(0),
        }
    }

    // verus-boundary d06952b42419efc90e71a74afa1fce544d876d5fd8676d2e5bc540a2e9905fcb Supplies serde key decoding and String ordering to selected_members.
    fn config_members(bytes: &[u8], shape: ConfigShape) -> Option<Fields<'_>> {
        selected_members(bytes, shape, |raw| {
            serde_json::from_slice::<String>(raw).ok()
        })
    }

    // verus-boundary 8544200ea5b0c8e43df7ca44cd3173ab09dd50f24fe17db3e623db0d5ffd65f9 Constructs native serde values from type_only_receiver and project_object projections.
    fn projected_config(bytes: &[u8], shape: ConfigShape) -> Option<Value> {
        config_projection(
            bytes.first().copied(),
            shape,
            || subscript_operand(bytes),
            || serde_json::from_slice(bytes).ok(),
            || {
                let retained = config_members(bytes, shape)?;
                let mut result = serde_json::Map::new();
                for (key, (child, source)) in retained {
                    result.insert(key, projected_config(source, child)?);
                }
                Some(Value::Object(result))
            },
        )
    }

    // verus-boundary e8a3c4b8c4916dc2c762dced7791b92e6b835a74ee62ab7171518cac8fb7c978 Supplies UTF-8 validity, serde projections and the native host subscript diagnostic to the strict legacy recovery path.
    fn legacy_config_json(
        bytes: &[u8],
        error: ReportError,
        max_digits: usize,
        host: bool,
    ) -> Result<Value, ReportError> {
        // The first operation on the decoded root is subscripting with
        // "canonical_check". Its diagnostic needs the scalar kind, never its magnitude.
        recover_legacy_config(
            legacy_config_document(bytes, std::str::from_utf8(bytes).is_ok(), max_digits),
            error,
            host,
            |doc| projected_config(doc, ConfigShape::Host),
            subscript_operand,
            |operand, mut error| {
                error.python = field(&operand, "canonical_check").unwrap_err().python;
                error.site = ReportSite::ProfileKey(false);
                error
            },
        )
    }

    // verus-boundary e9c4183818c60b590849eacf8eafecbd86787cd5b893bce5fdfc2788747533e5 Uses the selected original suffix, width and byte order in the standard codecs.
    fn config_text(bytes: &[u8]) -> ((JsonEncoding, usize), Option<std::borrow::Cow<'_, [u8]>>) {
        use std::borrow::Cow;
        let (encoding, start, source) = config_payload(bytes);
        let decoded = (|| {
            let Some((utf32, little, _)) = wide_config_codec(encoding) else {
                return Some(Cow::Borrowed(source));
            };
            let text: String = match utf32 {
                false => {
                    let units = source.chunks_exact(2);
                    if !units.remainder().is_empty() {
                        return None;
                    }
                    let decoded = units.map(|unit| {
                        let word = [unit[0], unit[1]];
                        if little {
                            u16::from_le_bytes(word)
                        } else {
                            u16::from_be_bytes(word)
                        }
                    });
                    char::decode_utf16(decoded).collect::<Result<_, _>>().ok()?
                }
                true => {
                    let units = source.chunks_exact(4);
                    if !units.remainder().is_empty() {
                        return None;
                    }
                    units
                        .map(|unit| {
                            let word = [unit[0], unit[1], unit[2], unit[3]];
                            let value = if little {
                                u32::from_le_bytes(word)
                            } else {
                                u32::from_be_bytes(word)
                            };
                            char::from_u32(value)
                        })
                        .collect::<Option<_>>()?
                }
            };
            Some(Cow::Owned(text.into_bytes()))
        })();
        ((encoding, start), decoded)
    }

    // verus-boundary 0ff634e4e84dd851357133265a68bdfbc033b2538d2f7b7b693e78743fb5e141 Supplies filesystem bytes, path identity, parser observations and serde projections to config_parse.
    fn read_json(
        root: &Path,
        path: &Path,
        limits: ConfigLimits,
        project_settings: bool,
    ) -> Result<Value, ReportError> {
        let ConfigLimits {
            python_minor,
            max_digits,
            max_depth,
        } = limits;
        let relative = path.strip_prefix(root).unwrap_or(path);
        let bytes = fs::read(path).map_err(|error| {
            let native = format!("{}: {error}", path.display());
            ReportError {
                native,
                site: ReportSite::ConfigOpen(relative == Path::new(HOST_CONFIG)),
                ..ReportError::file(relative, error, python_minor)
            }
        })?;
        let ((encoding, prefix), decoded) = config_text(&bytes);
        let utf8_signature = matches!(encoding, JsonEncoding::Utf8) && prefix != 0;
        if decoded.is_none() {
            let (utf32, little, name) =
                wide_config_codec(encoding).expect("UTF-8 bytes are borrowed before parsing");
            if let Some((first, end, range)) = wide_decode_error(&bytes, prefix, utf32, little) {
                let reason = if range {
                    "code point not in range(0x110000)"
                } else {
                    "truncated data"
                };
                let diagnostic = unicode_decode_error(&bytes, name, first, end, reason);
                return Err(ReportError {
                    native: diagnostic.clone(),
                    python: diagnostic,
                    site: ReportSite::ConfigDecode(
                        relative == Path::new(HOST_CONFIG),
                        (prefix == 0).then_some(name),
                    ),
                });
            }
        }
        let bytes = decoded.as_deref().unwrap_or(&bytes);
        if let Some(depth) = max_depth {
            // The interpreter decodes the entire byte input before entering its JSON scanner.
            if scanner_needed(bytes.len(), depth, || std::str::from_utf8(bytes).is_ok()) {
                if let (JsonFailure::Recursion(object), _) =
                    scan_json(bytes, 0, false, max_digits, Some(depth))
                {
                    let container = if object { "object" } else { "array" };
                    let native = format!(
                        "maximum recursion depth exceeded while decoding a JSON {container} from a unicode string"
                    );
                    return Err(ReportError {
                        python: format!("RecursionError: {native}"),
                        native,
                        site: ReportSite::ConfigJson(relative == Path::new(HOST_CONFIG), None),
                    });
                }
            }
        }
        let host = relative == Path::new(HOST_CONFIG);
        let parsed = parse_json_contents(bytes, max_digits, Some(host)).map_err(|e| {
            if e.python.starts_with("UnicodeDecodeError: ") {
                return e.at(ReportSite::ConfigDecode(
                    host,
                    utf8_signature.then_some("utf-8-sig"),
                ));
            }
            if matches!(e.site, ReportSite::ConfigJson(..)) {
                e
            } else {
                e.at(ReportSite::ConfigJson(host, None))
            }
        });
        config_parse(
            parsed,
            bytes,
            max_digits,
            host,
            project_settings,
            |mut value, bytes, host| {
                // A successfully decoded serde number can still represent a Python integer
                // (a rounded large integer or negative zero). Only its token fixes its type.
                if value.is_f64() {
                    return subscript_operand(bytes.trim_ascii());
                }
                if let Some(operand) = value
                    .get_mut("canonical_check")
                    .filter(|v| host && v.is_f64())
                {
                    let source = config_members(bytes.trim_ascii(), ConfigShape::Host)
                        .and_then(|mut members| members.remove("canonical_check"));
                    if let Some((_, source)) = source {
                        *operand = subscript_operand(source);
                    }
                }
                value
            },
            |error, bytes, max_digits, host| legacy_config_json(bytes, error, max_digits, host),
        )
    }

    // verus-boundary 094c8d6b62405952d22c938f20543b25c0291d091a1741966681ee6587e39484 Observes the registered Unicode age and categories for non-ASCII scalars.
    fn unicode_printable(c: char, minor: u32) -> bool {
        use std::sync::OnceLock;
        static PRINTABLE: [OnceLock<regex::Regex>; 5] = [const { OnceLock::new() }; 5];
        let (slot, age) = unicode_version(minor);
        let class = PRINTABLE[slot].get_or_init(|| {
            regex::Regex::new(&format!(r"\A[[^\pC\pZ]&&\p{{age={age}}}]\z"))
                .expect("registered Unicode age and general categories")
        });
        class.is_match(c.encode_utf8(&mut [0; 4]))
    }

    // verus-boundary 8a60ad3c9bc0ba8019a971f2a7c16112aea8c37b85ec79515f1424268ecc277d Binds the invoking interpreter's Unicode table to python_printable when quoting diagnostics.
    fn python_string(value: &str, minor: u32) -> String {
        quoted_python_string(value, |c| {
            python_printable(c, |scalar| unicode_printable(scalar, minor))
        })
    }

    // verus-boundary b6744fa964e9f376068a9e04a2a2d149b6f7ff673cdb377c53d8df3165734a58 Supplies serde types and iteration order to the original Python scalar and container renderers.
    fn python_repr(value: &Value, minor: u32) -> String {
        match value {
            Value::String(s) => python_string(s, minor),
            Value::Null => repr_primitive(None),
            Value::Bool(value) => repr_primitive(Some(*value)),
            Value::Number(n) => n.to_string(),
            Value::Array(values) => repr_container(
                false,
                &values
                    .iter()
                    .map(|v| python_repr(v, minor))
                    .collect::<Vec<_>>(),
            ),
            Value::Object(values) => repr_container(
                true,
                &values
                    .iter()
                    .map(|(key, val)| {
                        repr_member(python_string(key, minor), &python_repr(val, minor))
                    })
                    .collect::<Vec<_>>(),
            ),
        }
    }

    // verus-boundary 60316e3396aa91e324bb8b7de5234f8d1968484890356134034c124468a00bbf Supplies platform errno constants, display reason and the original quoted path to diagnostic_code_name and file_error_message.
    fn file_diagnostic(path: &Path, error: &std::io::Error, minor: u32) -> String {
        use rustix::io::Errno;
        let Some(code) = error.raw_os_error() else {
            return file_error_message(None, &error.to_string());
        };
        const NAMES: &[(i32, &str)] = &[
            (Errno::NOENT.raw_os_error(), "FileNotFoundError"),
            (Errno::ISDIR.raw_os_error(), "IsADirectoryError"),
            (Errno::NOTDIR.raw_os_error(), "NotADirectoryError"),
            (Errno::ACCESS.raw_os_error(), "PermissionError"),
            (Errno::PERM.raw_os_error(), "PermissionError"),
            (Errno::EXIST.raw_os_error(), "FileExistsError"),
            (Errno::PIPE.raw_os_error(), "BrokenPipeError"),
            (Errno::INTR.raw_os_error(), "InterruptedError"),
            (Errno::AGAIN.raw_os_error(), "BlockingIOError"),
            (Errno::TIMEDOUT.raw_os_error(), "TimeoutError"),
        ];
        let kind = diagnostic_code_name(code, NAMES).unwrap_or("OSError");
        let text = error.to_string();
        let reason = text
            .strip_suffix(&format!(" (os error {code})"))
            .unwrap_or(&text);
        let path = python_string(&path.to_string_lossy(), minor);
        file_error_message(Some((code, kind, reason, &path)), &text)
    }

    // verus-boundary d4a4dd5e918619d3ee8f683c7f4f3bd06023473cb68b0d3fda58596e80a54092 Reads the first invalid offset and optional nonzero width from the standard decoder of these same bytes.
    fn invalid_utf8(bytes: &[u8], error: std::str::Utf8Error) -> String {
        utf8_decode_error(bytes, error.valid_up_to(), error.error_len())
    }

    // verus-boundary 20b21da3c1478c76aae6f9dcda1c18b1a03e06142a9a6d6b4c8191023afc2886 Supplies the platform-specific rustix signal constants and compatibility names to diagnostic_code_name.
    fn signal_name(number: i32) -> Option<&'static str> {
        use rustix::process::Signal;
        const NAMES: &[(i32, &str)] = &[
            (Signal::HUP.as_raw(), "SIGHUP"),
            (Signal::INT.as_raw(), "SIGINT"),
            (Signal::QUIT.as_raw(), "SIGQUIT"),
            (Signal::ILL.as_raw(), "SIGILL"),
            (Signal::TRAP.as_raw(), "SIGTRAP"),
            (Signal::ABORT.as_raw(), "SIGABRT"),
            (Signal::BUS.as_raw(), "SIGBUS"),
            (Signal::FPE.as_raw(), "SIGFPE"),
            (Signal::KILL.as_raw(), "SIGKILL"),
            (Signal::USR1.as_raw(), "SIGUSR1"),
            (Signal::SEGV.as_raw(), "SIGSEGV"),
            (Signal::USR2.as_raw(), "SIGUSR2"),
            (Signal::PIPE.as_raw(), "SIGPIPE"),
            (Signal::ALARM.as_raw(), "SIGALRM"),
            (Signal::TERM.as_raw(), "SIGTERM"),
            (Signal::CHILD.as_raw(), "SIGCHLD"),
            (Signal::CONT.as_raw(), "SIGCONT"),
            (Signal::STOP.as_raw(), "SIGSTOP"),
            (Signal::TSTP.as_raw(), "SIGTSTP"),
            (Signal::TTIN.as_raw(), "SIGTTIN"),
            (Signal::TTOU.as_raw(), "SIGTTOU"),
            (Signal::URG.as_raw(), "SIGURG"),
            (Signal::XCPU.as_raw(), "SIGXCPU"),
            (Signal::XFSZ.as_raw(), "SIGXFSZ"),
            (Signal::VTALARM.as_raw(), "SIGVTALRM"),
            (Signal::PROF.as_raw(), "SIGPROF"),
            (Signal::WINCH.as_raw(), "SIGWINCH"),
            (Signal::IO.as_raw(), "SIGIO"),
            (Signal::SYS.as_raw(), "SIGSYS"),
            #[cfg(target_os = "linux")]
            (Signal::STKFLT.as_raw(), "SIGSTKFLT"),
            #[cfg(target_os = "linux")]
            (Signal::POWER.as_raw(), "SIGPWR"),
            #[cfg(target_os = "macos")]
            (Signal::INFO.as_raw(), "SIGINFO"),
            #[cfg(target_os = "macos")]
            (Signal::EMT.as_raw(), "SIGEMT"),
        ];
        diagnostic_code_name(number, NAMES)
    }

    // verus-boundary 3c7964c4bda76e654cde87d9c25d32785be3e8a09f2ad1cc7895a9311fbecf43 Supplies both UTF-8 observations and platform signal names to child_stream_error and child_signal.
    pub fn child_diagnostic(
        runner: &str,
        capability: &str,
        code: i32,
        stdout: &[u8],
        stderr: &[u8],
    ) -> String {
        if let Some(error) = child_stream_error(stdout, stderr, |bytes| {
            std::str::from_utf8(bytes)
                .err()
                .map(|error| invalid_utf8(bytes, error))
        }) {
            return error;
        }
        let status = match child_signal(code, signal_name) {
            None => format!("returned non-zero exit status {code}."),
            Some((signal, Some(name))) => format!("died with <Signals.{name}: {signal}>."),
            Some((signal, None)) => format!("died with unknown signal {signal}."),
        };
        format!(
            "subprocess.CalledProcessError: Command '[{}, {}]' {status}",
            python_string(runner, 0),
            python_string(capability, 0)
        )
    }

    // verus-boundary 2c57bb60feb9f41de3e5a7eb23ab99d075a60bbbf28218f9035501e463268d24 Passes the bytes selected by json_payload and the original digit limit to the serde adapter.
    fn parse_json(bytes: &[u8], max_digits: usize) -> Result<Value, ReportError> {
        parse_json_contents(json_payload(bytes), max_digits, None)
    }

    // verus-boundary aa189c204ae5842bcc0f29d933be4f0d4926267df05edd6a81fe725633158a0e Supplies UTF-8 and serde observations to check_json_integers and rejected_json and attaches the configuration site.
    fn parse_json_contents(
        bytes: &[u8],
        max_digits: usize,
        config_host: Option<bool>,
    ) -> Result<Value, ReportError> {
        check_json_integers(bytes, max_digits, || std::str::from_utf8(bytes).is_ok())?;
        serde_json::from_slice(bytes).map_err(|error| {
            let (python, modern) = rejected_json(
                std::str::from_utf8(bytes),
                |text| json_diagnostic(text, config_host.is_some()),
                |failure| (invalid_utf8(bytes, failure), None),
            );
            ReportError {
                native: error.to_string(),
                site: config_host.map_or(ReportSite::Unknown, |host| {
                    ReportSite::ConfigJson(host, modern)
                }),
                python,
            }
        })
    }

    // On a syntax failure serde_json reports a byte position after scanning the token.
    // The original command reports the character where the Python JSON token began.
    // verus-boundary 30e0d7a674204bcca757a293541dec5322bfa01668ea23d6d9f32ef67db10cfb Formats the legacy diagnostic and passes the same scanner outcome to the verified modern diagnostic.
    fn json_diagnostic(text: &str, configuration: bool) -> (String, Option<String>) {
        let (failure, offset) = scan_document(text.as_bytes());
        let reason = match failure {
            JsonFailure::Rejected => {
                return (
                    "ValueError: the installed reader rejected this JSON document".into(),
                    None,
                );
            }
            JsonFailure::IntegerLimit(_) | JsonFailure::Recursion(_) => {
                unreachable!("syntax diagnostics use the unbounded scanner")
            }
            JsonFailure::Extra => "Extra data",
            JsonFailure::Comma => "Expecting ',' delimiter",
            JsonFailure::Colon => "Expecting ':' delimiter",
            JsonFailure::Key => "Expecting property name enclosed in double quotes",
            JsonFailure::Value => "Expecting value",
            JsonFailure::Unterminated => "Unterminated string starting at",
            JsonFailure::Control => "Invalid control character at",
            JsonFailure::Escape => "Invalid \\escape",
            JsonFailure::UnicodeEscape => "Invalid \\uXXXX escape",
        };
        let (line, column, character) = diagnostic_position(&text.as_bytes()[..offset]);
        let previous = format!(
            "json.decoder.JSONDecodeError: {reason}: line {line} column {column} (char {character})"
        );
        let modern = if configuration {
            trailing_comma_diagnostic(text.as_bytes(), failure, offset)
        } else {
            None
        };
        (previous, modern)
    }

    // verus-boundary ed9343526c0a971d138f7c5863f51d37e9f8d754fe17dbb9d0fa65c1cb62c5dd Borrows the serde member and renders the verified diagnostic as a report error.
    fn field<'a>(object: &'a Value, key: &str) -> Result<&'a Value, ReportError> {
        observed_report_field(object.get(key), || report_operand(object)).map_err(|error| {
            match error {
                ReportFieldError::MissingKey => ReportError::key("missing report field", key),
                ReportFieldError::InvalidSubscript(message) => ReportError {
                    native: "missing report field".into(),
                    site: ReportSite::Unknown,
                    python: format!("TypeError: {message}"),
                },
            }
        })
    }

    // verus-boundary 12487679226887f45c42878050f9e41e1132df70b605442dc44578123c61a84b Supplies the serde variant to the verified diagnostic type name.
    fn python_type(value: &Value) -> &'static str {
        report_type_name(report_operand(value))
    }

    // verus-boundary fc3dba3ca8aebda6557fa83f456bd0cf8039aaf0898eb9df2eadbd9d7292776e Observes the serde variant and its number representation.
    fn report_operand(value: &Value) -> Option<Operand> {
        match value {
            Value::Null => Some(Operand::Null),
            Value::Bool(_) => Some(Operand::Boolean),
            Value::Number(n) if n.is_f64() => Some(Operand::Float),
            Value::Number(_) => Some(Operand::Integer),
            Value::Array(_) => Some(Operand::List),
            Value::Object(_) => None,
            Value::String(_) => Some(Operand::StringValue),
        }
    }

    // verus-boundary 7c9432142c79c4617314193351108b7eef0773bd369bea61e8549c382e50e86a Extracts the settings object and formats a missing map diagnostic for the original expression.
    fn settings_members<'a>(
        value: &'a Value,
        expression: &'static str,
    ) -> Result<&'a serde_json::Map<String, Value>, ReportError> {
        value.as_object().ok_or_else(|| ReportError {
            native: "invalid report byte limit".into(),
            python: format!(
                "AttributeError: '{}' object has no attribute 'get'",
                python_type(value)
            ),
            site: ReportSite::SettingsPolicy(expression),
        })
    }

    // verus-boundary efde0a47e4b5ea6d4c6ac3af044418fe11d63f7c51a62640ef101d938f2b131c Requires a serde string and borrows its content.
    fn text(value: &Value) -> Result<&str, String> {
        value
            .as_str()
            .ok_or_else(|| "expected a JSON string".into())
    }

    // verus-boundary 8648362651f2579f6fc9a21733a1f60fe3b3778457cea3a91ad8acb697759aa0 Passes the JSON string bytes to the configured parser.
    fn decode(max_digits: usize, value: Value) -> Result<Value, ReportError> {
        parse_json(text(&value)?.as_bytes(), max_digits)
    }

    // verus-boundary 2d8850182b7f688e7e02bf2eed9dd124885e82c7d4dfaf33e970df767cbfe553 Supplies OS ancestor metadata to report_input after canonical_state_path and artifact_name.
    fn path(root: &Path, name: &str) -> Result<PathBuf, String> {
        let p = Path::new(name);
        let invalid = || format!("invalid landed check artifact path: {name}");
        let canonical = canonical_state_path(name.as_bytes());
        let literal = artifact_name(name.as_bytes());
        if !report_input(canonical, literal, || {
            p.ancestors().any(|part| root.join(part).is_symlink())
        }) {
            return Err(invalid());
        }
        Ok(p.into())
    }

    // verus-boundary 1c2f1d5142a41eddaf153e6e2db317fb0810871395769b60f7ac7acc1b98b82b Supplies path resolution, metadata and the runner callback for the charged operation and original reference.
    fn original(
        root: &Path,
        reference: &Value,
        operation: &str,
        source: OriginalUse,
        remaining: &mut u64,
        python_minor: u32,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<Value, ReportError> {
        read_charged(
            paths,
            reference,
            operation,
            remaining,
            |reference| Ok(path(root, text(field(reference, "path")?)?)?),
            |path| {
                fs::metadata(root.join(path))
                    .map(|metadata| metadata.len())
                    .map_err(|error| {
                        ReportError::file(path, error, python_minor)
                            .at(ReportSite::Retained(RetainedPhase::Stat, source))
                    })
            },
            || {
                ReportError::from("landed report exceeds the registered byte limit")
                    .at(ReportSite::Retained(RetainedPhase::Budget, source))
            },
            |operation, reference| read(json!({"operation":operation,"original":reference})),
        )
    }

    // verus-boundary f084c8631913a97f711695425cf8caa605198efa7ebbb11c6d83e1b793ee13fe Supplies JSON and filesystem observations to retained_report, publication_paths and retained_streams.
    fn retained(
        root: &Path,
        check: &Value,
        slot: &Path,
        mut limit: u64,
        limits: ConfigLimits,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<(Value, Value), ReportError> {
        use RetainedPhase::*;
        let max_digits = limits.max_digits;
        let stage = |phase| ReportSite::Retained(phase, OriginalUse::Report);
        if field(&check, "schema")? != "chrono-check-reference/v1" {
            return Err(
                ReportError::from("expected a retained check reference").at(stage(ReferenceSchema))
            );
        }
        let reference = field(check, "original")?;
        let source = path(root, text(field(reference, "path")?)?)
            .map_err(|e| ReportError::from(e).at(stage(InvalidSource)))?;
        paths.push(source.clone());
        retained_report(
            (paths, &mut limit, read),
            |(paths, remaining, read), operation| {
                let value = original(
                    root,
                    reference,
                    operation,
                    OriginalUse::Report,
                    remaining,
                    limits.python_minor,
                    paths,
                    read,
                )
                .and_then(|value| decode(max_digits, value).map_err(|e| e.at(stage(ReportJson))));
                ((paths, remaining, read), value)
            },
            |(paths, remaining, read), report| {
                let publication = (|| {
                    let published = retained_publication(|kind| -> Result<bool, ReportError> {
                        use PublicationField::*;
                        Ok(match kind {
                            Schema => field(report, "schema")? == "chrono-check-report/v2",
                            Source => field(report, "retained_report")? == &json!(source),
                            NoInlineResponse => report.get("response").is_none(),
                            Slot => field(field(report, "publication")?, "slot")? == &json!(slot),
                        })
                    })?;
                    if !published {
                        return Err(ReportError::from("unexpected retained check publication")
                            .at(stage(Publication)));
                    }
                    let names = field(field(report, "publication")?, "originals")?
                        .as_array()
                        .ok_or("expected publication originals")?;
                    publication_paths(
                        paths,
                        names.len(),
                        false,
                        |i| text(&names[i]).map_err(ReportError::from),
                        |name| {
                            let p = path(root, name)?;
                            if !root.join(&p).is_file() {
                                return Err(ReportError::from(format!(
                                    "missing publication original: {name}"
                                ))
                                .at(stage(MissingOriginal)));
                            }
                            let covered = p.starts_with(slot.parent().unwrap());
                            Ok((p, covered))
                        },
                    )?;
                    Ok::<_, ReportError>(())
                })();
                ((paths, remaining, read), publication)
            },
            |(paths, remaining, read), report| {
                let judge = field(report, "judge")?;
                if !references_only(
                    judge.get("stdout").is_some(),
                    judge.get("stderr").is_some(),
                    judge.get("stdout_bytes").is_some(),
                    judge.get("stderr_bytes").is_some(),
                ) {
                    return Err(ReportError::from(
                        "retained process contains a second stream representation",
                    )
                    .at(stage(StreamCopy)));
                }
                let launch = judge.get("launch_original").filter(|v| !v.is_null());
                let (_, response) = retained_streams(
                    (paths, remaining, read),
                    launch.is_some(),
                    |(paths, remaining, read), stream, operation| {
                        let value = (|| {
                            let (name, source) = match stream {
                                JudgeStream::Stdout => ("stdout", OriginalUse::Stdout),
                                JudgeStream::Stderr => ("stderr", OriginalUse::Stderr),
                                JudgeStream::Launch => {
                                    return original(
                                        root,
                                        launch.expect("only scheduled when present"),
                                        operation,
                                        OriginalUse::Launch,
                                        remaining,
                                        limits.python_minor,
                                        paths,
                                        read,
                                    );
                                }
                            };
                            let reference = field(judge, &format!("{name}_original"))?;
                            let complete = field(judge, &format!("{name}_complete"))? == true;
                            if !stream_complete(complete, || -> Result<bool, ReportError> {
                                Ok(field(reference, "sha256")?
                                    == field(judge, &format!("{name}_sha256"))?)
                            })? {
                                return Err(ReportError::from(format!(
                                    "incomplete or mismatched judge {name}"
                                ))
                                .at(stage(Incomplete)));
                            }
                            let value = original(
                                root,
                                reference,
                                operation,
                                source,
                                remaining,
                                limits.python_minor,
                                paths,
                                read,
                            )?;
                            match stream {
                                JudgeStream::Stdout => {
                                    decode(max_digits, value).map_err(|e| e.at(stage(ResponseJson)))
                                }
                                _ => Ok(value),
                            }
                        })();
                        ((paths, remaining, read), value)
                    },
                );
                response
            },
        )
    }

    // The local, unscoped runner publishes one slot. CI unit and collection reports
    // use their own paths and have different evidence contracts.
    const LOCAL_SLOT: &str = ".chrono-harness/state/report.json";
    const HOST_CONFIG: &str = ".chrono-harness/config.json";

    // verus-boundary 548d3478bb118bab49d70f78759cde9554d957013003b7ea5958d50d84b44c9e Walks native directory entries and supplies canonical target observations to snapshot_member.
    fn snapshot_contents(dir: &Path) -> Result<(), String> {
        let mut dirs = vec![dir.to_owned()];
        while let Some(current) = dirs.pop() {
            for entry in fs::read_dir(current).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let kind = entry.file_type().map_err(|e| e.to_string())?;
                let child = snapshot_child(
                    entry,
                    kind.is_dir(),
                    kind.is_file(),
                    kind.is_symlink(),
                    |entry| {
                        let target = entry.path().canonicalize().map_err(|e| e.to_string())?;
                        Ok((target.starts_with(dir), target.is_file()))
                    },
                    |entry| {
                        format!(
                            "unsupported published snapshot member: {}",
                            entry.path().display()
                        )
                    },
                )?;
                if let Some(child) = child {
                    dirs.push(child.path());
                }
            }
        }
        Ok(())
    }

    // verus-boundary 657366b5de38900250ca361f2b575125d433ecf37b7730d9fd3792d234bb0427 Supplies the local slot, observed report fields and original bytes to the full-report checks.
    fn full_report(
        root: &Path,
        limits: ConfigLimits,
        settings: &Value,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<(), ReportError> {
        let slot = path(root, LOCAL_SLOT)?;
        let bytes = read_full_slot(paths, slot.clone(), |path, operation, limit| {
            read(json!({"operation":operation,"path":path,"limit":limit}))
        })?;
        let raw = text(&bytes)?;
        let report: Value = serde_json::from_str(raw).map_err(|e| e.to_string())?;
        let receipt = &report["publication"];
        let request = &report["request"];
        if !full_publication(
            report["schema_version"] == 1,
            report["scope"] == "configured-judges",
            receipt["schema"] == "chrono-report-publication/v1",
            receipt["slot"] == LOCAL_SLOT,
            report["preparation"]["request"]["source"] == "local",
            request["observations"]["report_path"] == report["report_path"],
        ) {
            return Err("unexpected local full report publication".into());
        }
        let original = path(root, text(&report["report_path"])?)?;
        let same_slot = original == slot;
        after_full_original(
            (paths, read),
            |(paths, read)| {
                let result = verify_full_original(
                    paths,
                    original,
                    same_slot,
                    raw,
                    |path, text, operation| {
                        read(json!({"operation":operation,"original":{
                            "path":path,"sha256":crate::files::sha256(text.as_bytes())
                        }}))
                        .map(|_| ())
                    },
                    || "expected a distinct retained full report".into(),
                );
                ((paths, read), result)
            },
            |(paths, read)| {
                inspect_full_publication(
                    root, limits, settings, base, candidate, &report, paths, read,
                )
            },
        )
    }

    // verus-boundary ef6c7680f690662606943fa9a1ac5a9f724bc1715be903d0bb2acc1325c05d55 Supplies publication paths, registry bytes and judge facts after the report original is verified.
    fn inspect_full_publication(
        root: &Path,
        limits: ConfigLimits,
        settings: &Value,
        base: &str,
        candidate: &str,
        report: &Value,
        paths: &mut Vec<PathBuf>,
        read: &mut impl FnMut(Value) -> Result<Value, ReportError>,
    ) -> Result<(), ReportError> {
        let receipt = &report["publication"];
        let request = &report["request"];
        let names = receipt["originals"]
            .as_array()
            .ok_or("expected publication originals")?;
        publication_paths(
            paths,
            names.len(),
            true,
            |i| text(&names[i]).map_err(ReportError::from),
            |name| {
                let p = path(root, name)?;
                let target = root.join(&p);
                if target.is_dir() {
                    if !snapshot_directory(
                        json!(target) == report["base_snapshot"],
                        report["base_snapshot"] == request["base"]["root"],
                        p == Path::new(".chrono-harness/state"),
                    ) {
                        return Err(format!("unexpected publication directory: {name}").into());
                    }
                    snapshot_contents(&target)?;
                } else if !target.is_file() {
                    return Err(format!("missing publication original: {name}").into());
                }
                Ok((p, false))
            },
        )?;
        let registry =
            crate::files::no_symlink_parents(root, text(&settings["registries"]["judges"])?)?;
        let bindings = read_json(
            root,
            &registry,
            ConfigLimits {
                max_depth: None,
                ..limits
            },
            false,
        )?;
        let bindings = bindings["judges"]
            .as_array()
            .ok_or("expected configured judges")?;
        let judges = report["judges"]
            .as_array()
            .ok_or("expected full judge results")?;
        let (executed, warning) = crate::verified_literals::visit(
            (HashSet::new(), false),
            judges.len(),
            |(mut executed, mut warning), i| {
                let judge = &judges[i];
                let response = &judge["response"];
                let process = &judge["process"];
                let id = text(&judge["id"])?;
                let verdict = text(&response["status"])?;
                if !confirm_judge(
                    &mut executed,
                    &mut warning,
                    id,
                    verdict == "warn",
                    bindings
                        .iter()
                        .any(|b| b["id"] == id && b == &judge["binding"]),
                    response["judge_id"] == id,
                    judge["state"] == "executed",
                    confirms_range(
                        report["base"] == base && request["base"]["commit"] == base,
                        report["candidate"] == candidate
                            && request["candidate"]["commit"] == candidate,
                        judge["request_id"].is_string()
                            && judge["request_id"] == response["request_id"],
                        judge["exit_code"] == 0 && process["exit_code"] == 0,
                        receipt["exit_code"] == 0
                            && receipt.get("snapshot_failure") == Some(&Value::Null),
                        process.get("failure") == Some(&Value::Null),
                        process["owned_work_joined"] == true,
                        matches!(verdict, "pass" | "warn"),
                    ),
                ) {
                    return Err(format!("full check does not confirm landed judge {id}").into());
                }
                Ok::<_, ReportError>((executed, warning))
            },
        )?;
        if !full_verdict(
            report["status"] == "warn",
            report["status"] == "pass",
            warning,
            all_judges(&executed, bindings.len()),
        ) {
            return Err("full check does not confirm the configured verdict".into());
        }
        Ok(())
    }

    // verus-boundary a11461a5e021d608025785b3f401864b9528942b704835fde1b7611ef4b55190 Adapts caller IO errors to the native landed-report interface.
    pub fn collect(
        root: &Path,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        mut read: impl FnMut(Value) -> Result<Value, String>,
        mut select: impl FnMut(&str) -> Result<Value, String>,
    ) -> Result<(), String> {
        collect_report(
            root,
            ConfigLimits::default(),
            base,
            candidate,
            paths,
            |value| read(value).map_err(Into::into),
            |file| select(file).map_err(Into::into),
        )
        .map_err(|error| error.native)
    }

    // verus-boundary 486a4b251e4a620516559a20e3cdfba02a614edd5141a8a9abe5f9bdc46dd8db Supplies profile, settings, runner observations and bindings for the bounded read and range verdict.
    fn collect_report(
        root: &Path,
        limits: ConfigLimits,
        base: &str,
        candidate: &str,
        paths: &mut Vec<PathBuf>,
        mut read: impl FnMut(Value) -> Result<Value, ReportError>,
        mut select: impl FnMut(&str) -> Result<Value, ReportError>,
    ) -> Result<(), ReportError> {
        let max_digits = limits.max_digits;
        let mut config = |file: &str| {
            let raw = read_json(
                root,
                &crate::files::no_symlink_parents(root, file)?,
                limits,
                true,
            )?;
            if raw["schema"]
                .as_str()
                .is_some_and(|id| id.starts_with("chrono-git-configs/"))
            {
                select(file)
            } else {
                Ok(raw)
            }
        };
        let host = config(HOST_CONFIG)?;
        let canonical_field = |error: ReportError, profile| ReportError {
            site: ReportSite::ProfileKey(profile),
            native: "expected a JSON string".into(),
            ..error
        };
        let canonical = field(&host, "canonical_check").map_err(|e| canonical_field(e, false))?;
        let profile_file = field(canonical, "profile").map_err(|e| canonical_field(e, true))?;
        // Scoped mode sends the original value and retains its slot before trying Path(value).
        let other = match select_profile_file(profile_file.as_str(), HOST_CONFIG) {
            ProfileFile::Current => Ok(None),
            ProfileFile::Named(file) => config(file).map(Some),
            ProfileFile::Invalid => {
                let name = python_type(profile_file);
                Err(ReportError {
                    native: "expected a JSON string".into(),
                    python: format!(
                        "TypeError: expected str, bytes or os.PathLike object, not {name}"
                    ),
                    site: ReportSite::ProfilePath(name),
                })
            }
        };
        let settings = other
            .as_ref()
            .ok()
            .map(|value| value.as_ref().unwrap_or(&host));
        if let Some(settings) = settings.filter(|s| local_profile(s["schema_version"].as_u64())) {
            return full_report(root, limits, settings, base, candidate, paths, &mut read);
        }
        let ((profile, slot), selected) = scope_with_slot(paths, other, || {
            let profile = read(json!({"operation":"scoped-check-profile","path":profile_file}))?;
            let slot = path(root, text(field(&profile, "report_path")?)?).map_err(|e| {
                ReportError::from(e).at(ReportSite::Retained(
                    RetainedPhase::InvalidSlot,
                    OriginalUse::Report,
                ))
            })?;
            let parent = slot.parent().unwrap().into();
            Ok(((profile, slot), parent))
        })?;
        let settings = selected.unwrap_or(host);
        let policy = field(&settings, "policy")
            .map_err(|error| error.at(ReportSite::SettingsPolicy("settings[\"policy\"]")))?;
        let limit = scoped_limit(
            policy,
            |policy| -> Result<_, ReportError> {
                Ok(settings_members(policy, "settings[\"policy\"].get")?.get("collection_limits"))
            },
            |limits| {
                Ok(settings_members(
                    limits,
                    "settings[\"policy\"].get(\"collection_limits\", {}).get",
                )?
                .get("report_bytes")
                .map(Value::as_u64))
            },
        )?
        .ok_or("invalid report byte limit")?;
        let (report, response) = scoped_report(
            (paths, &mut read),
            &slot,
            limit,
            |(paths, read), slot, operation, limit| {
                let result = read(json!({"operation":operation,"path":slot,"limit":limit}))
                    .and_then(|value| decode(max_digits, value));
                ((paths, read), result)
            },
            || {
                field(&profile, "retained_reference")?
                    .as_bool()
                    .ok_or_else(|| "missing retained_reference".into())
            },
            |(paths, read), slot, limit, check, is_retained| {
                if is_retained {
                    return retained(root, &check, slot, limit, limits, paths, read);
                }
                if field(&check, "schema")? != "chrono-check-report/v1" {
                    return Err(ReportError::from("expected an inline check report")
                        .at(ReportSite::InlineSchema));
                }
                let response = field(&check, "response")
                    .map_err(|e| e.at(ReportSite::Response))?
                    .clone();
                Ok((check, response))
            },
        )?;
        let confirmed = ordered_range_verdict(|kind| -> Result<bool, ReportError> {
            use RangeField::*;
            let (group, key) = kind.keys();
            let at = |part| move |e: ReportError| e.at(ReportSite::RangeLookup(kind, part));
            let parent = if group.is_empty() {
                &response
            } else {
                field(&report, group).map_err(at(RangeLookup::Container))?
            };
            let value = field(parent, key).map_err(at(RangeLookup::Value))?;
            Ok(match kind {
                Base => value == base,
                Candidate => value == candidate,
                RequestId => {
                    value == field(&response, "request_id").map_err(at(RangeLookup::ResponseId))?
                }
                JudgeExit | PublicationExit => value.as_i64() == Some(0),
                Failure => value.is_null(),
                Joined => value == true,
                Status => value == "passed",
            })
        })?;
        if !confirmed {
            return Err(ReportError::from(
                "check result does not confirm the selected landed range",
            )
            .at(ReportSite::Range));
        }
        Ok(())
    }

    // verus-boundary bfc411758e96d2bcae091fa25e516095c4d8929265f9d855537664bf718ef7ce Decodes wire slots and named stream references for ReferenceOrder::observe.
    fn observe_reference_response(
        order: &mut ReferenceOrder<serde_yaml_ng::Value>,
        operation: &str,
        value: &Value,
    ) {
        #[derive(serde::Deserialize)]
        struct Slot {
            original: Option<serde_yaml_ng::Value>,
        }
        #[derive(serde::Deserialize)]
        struct Report {
            judge: Option<Streams>,
        }
        #[derive(serde::Deserialize)]
        struct Streams {
            stdout_original: Option<serde_yaml_ng::Value>,
            stderr_original: Option<serde_yaml_ng::Value>,
            launch_original: Option<serde_yaml_ng::Value>,
        }
        order.observe(
            operation,
            || value["retained_reference"] == true,
            || {
                value
                    .as_str()
                    .and_then(|doc| serde_json::from_str::<Slot>(doc).ok())
                    .map(|slot| slot.original)
            },
            || {
                value
                    .as_str()
                    .and_then(|doc| serde_json::from_str::<Report>(doc).ok())
                    .and_then(|doc| doc.judge)
                    .map(|judge| StreamReferences {
                        stdout: judge.stdout_original,
                        stderr: judge.stderr_original,
                        launch: judge.launch_original,
                    })
            },
        );
    }

    // verus-boundary 9352a856e97f83c84b4d7b36e1473b6b4bb74d8eed02ac975cd52d4d55570879 Serializes the command JSON with the registered serde formatter.
    fn python_json(value: &impl serde::Serialize) -> String {
        use std::io::{self, Write};
        struct Spaces;
        impl serde_json::ser::Formatter for Spaces {
            // verus-boundary ea342bb143e1479d3eeed58c044fe28122a17504f1db0c631a80801358bf95df Pass serde's first-member flag and the original writer to member_separator.
            fn begin_array_value<W: ?Sized + Write>(
                &mut self,
                writer: &mut W,
                first: bool,
            ) -> io::Result<()> {
                member_separator(first, |text| writer.write_all(text.as_bytes()))
            }
            // verus-boundary 55fe838267b8ea0bc09761b7310934af7638a6d4974f5b753f4bc4386ac62eee Uses the same serde formatting callback as array members.
            fn begin_object_key<W: ?Sized + Write>(
                &mut self,
                writer: &mut W,
                first: bool,
            ) -> io::Result<()> {
                self.begin_array_value(writer, first)
            }
            // verus-boundary a4b8dc115d22b8c27de8b8b9b90e3286d22d1d338e5476c15663ab0f49b476d3 Emits the colon and space to the serde writer.
            fn begin_object_value<W: ?Sized + Write>(&mut self, writer: &mut W) -> io::Result<()> {
                writer.write_all(b": ")
            }
        }
        let mut serializer = serde_json::Serializer::with_formatter(Vec::new(), Spaces);
        value
            .serialize(&mut serializer)
            .expect("JSON-compatible report request");
        String::from_utf8(serializer.into_inner()).expect("encoded JSON is UTF-8")
    }

    // verus-boundary 5dadea2b00aa208d2660b4468707ebf2e9207d5856649d8d91d1becfdd9a1132 Feeds serialized request fields to request_bytes, preserving retained key order.
    fn python_request(input: &Value, original: Option<serde_yaml_ng::Value>) -> Vec<u8> {
        let field = |name: &str| {
            input.get(name).map(|value| match value.as_str() {
                Some(text) => {
                    String::from_utf8(quoted_json_string(text)).expect("JSON-quoted ASCII")
                }
                None => python_json(value),
            })
        };
        let original_json = input.get("original").map(|value| match original.as_ref() {
            Some(reference) => python_json(reference),
            None => python_json(value),
        });
        request_bytes(
            field("operation").as_deref(),
            field("path").as_deref(),
            field("limit").as_deref(),
            original_json.as_deref(),
        )
    }

    // verus-boundary b6dd57978557f33bb81b04ef11a3f320f5bfc6fbc91833f65979665b5cf421d1 Supplies child IO to runner_exchange and the joined output and request operation to consume_runner_output.
    fn retained_query(
        root: &Path,
        limits: ConfigLimits,
        runner: &str,
        input: Value,
        references: &mut ReferenceOrder<serde_yaml_ng::Value>,
    ) -> Result<Value, ReportError> {
        use std::os::unix::process::ExitStatusExt;
        use std::process::Stdio;
        let operation = input["operation"].as_str();
        let runner_site = |kind| match runner_trace_site(operation) {
            Some(profile) => ReportSite::Runner(profile, kind),
            None => ReportSite::Unknown,
        };
        let capability = "retained-artifacts-v1";
        use std::os::unix::process::CommandExt;
        let mut command = std::process::Command::new(root.join(runner));
        let child = command
            .arg0(runner)
            .current_dir(root)
            .arg(capability)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| ReportError::file(Path::new(runner), e, limits.python_minor))?;
        let ordered = input.get("original").and_then(|requested| {
            references.take_matching(|ordered| {
                serde_json::to_value(ordered).ok().as_ref() == Some(requested)
            })
        });
        let request = python_request(&input, ordered);
        let (written, output) = exchange_child(child, &request)?;
        let broken_pipe = matches!(&written, Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe);
        let (_, result) = consume_runner_output(
            references,
            operation.unwrap_or(""),
            &output,
            written.err(),
            broken_pipe,
            output.status.success(),
            |error| error.to_string().into(),
            |output| {
                let code = output
                    .status
                    .code()
                    .unwrap_or_else(|| -output.status.signal().unwrap_or(1));
                ReportError {
                    native: format!("{capability} exited {code}"),
                    site: runner_site(RunnerFailure::Exit),
                    python: child_diagnostic(
                        runner,
                        capability,
                        code,
                        &output.stdout,
                        &output.stderr,
                    ),
                }
            },
            |output| {
                let reply = parse_json(&output.stdout, limits.max_digits).map_err(|e| {
                    if e.python
                        .starts_with("json.decoder.JSONDecodeError: Expecting value:")
                    {
                        e.at(runner_site(RunnerFailure::BadJson))
                    } else {
                        e
                    }
                })?;
                runner_reply(reply.get("Ok"), || match field(&reply, "Err") {
                    Err(error) => error,
                    Ok(detail) => ReportError {
                        native: detail.to_string(),
                        site: runner_site(RunnerFailure::Rejected),
                        python: format!(
                            "ValueError: {}",
                            detail
                                .as_str()
                                .map(str::to_owned)
                                .unwrap_or_else(|| python_repr(detail, limits.python_minor))
                        ),
                    },
                })
                .cloned()
            },
            |references, operation, value| {
                observe_reference_response(references, operation, value);
                references
            },
        );
        result
    }

    // verus-boundary 46566f2e6ece4447ddbc49437a7831cd83fc219520de3bd87613141bf5a53491 Appends PathOutput::encode bytes to the native GitHub output descriptor.
    fn publish_paths(prefix: &str, paths: Vec<PathBuf>, minor: u32) -> Result<(), ReportError> {
        // Only validated artifact names and their parent directories reach publication.
        let names: Vec<_> = paths
            .iter()
            .map(|path| path.to_str().expect("artifact names are UTF-8"))
            .collect();
        let Some(record) = PathOutput::encode(prefix, &names) else {
            return Ok(());
        };
        let target = std::env::var_os("GITHUB_OUTPUT").ok_or_else(|| {
            ReportError::key("GITHUB_OUTPUT is required", "GITHUB_OUTPUT")
                .at(ReportSite::OutputVariable)
        })?;
        let target = Path::new(&target);
        let mut output = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(target)
            .map_err(|e| ReportError::file(target, e, minor).at(ReportSite::OutputOpen))?;
        output
            .write_all(&record)
            .map_err(|e| ReportError::file(target, e, minor))
    }

    // verus-boundary a56cec5e2ff43ca425132747e62ca95e7e45f2380a9506456227583703637ea8 Supplies collection, publication and traceback construction to finish_report.
    fn run(
        root: &Path,
        base: &str,
        candidate: &str,
        runner: &str,
        prefix: &str,
        python_limits: Option<ConfigLimits>,
    ) -> Result<(), ReportError> {
        let mut references = ReferenceOrder::new();
        finish_report(
            Vec::new(),
            prefix,
            |mut paths| {
                let result = collect_report(
                    root,
                    python_limits.unwrap_or_default(),
                    base,
                    candidate,
                    &mut paths,
                    |input| {
                        if let Some(limits) = python_limits {
                            retained_query(root, limits, runner, input, &mut references)
                        } else {
                            crate::runtime_session::Session::query(
                                root,
                                runner,
                                "retained-artifacts-v1",
                                input,
                            )
                            .map_err(Into::into)
                        }
                    },
                    |file| {
                        crate::runtime_session::Session::selected_config(root, runner, file)
                            .map_err(Into::into)
                    },
                );
                (paths, result)
            },
            |prefix, paths| {
                publish_paths(
                    prefix,
                    paths,
                    python_limits.unwrap_or_default().python_minor,
                )
            },
            |cause, publication| ReportError {
                native: publication.native.clone(),
                python: chained_diagnostic(&cause.python, &publication.python),
                site: ReportSite::During(Box::new(cause), Box::new(publication)),
            },
        )
    }

    // verus-boundary 8a8de9cca762eff6ce23738b039d941d99f2db126fe9fc39d30c77d01e3f4f63 Renders original argument errors for python_arguments or submits the selected range.
    fn python_report(
        root: &Path,
        args: &[String],
        limits: ConfigLimits,
    ) -> Result<(), ReportError> {
        let message = match python_arguments(args.len()) {
            PythonArguments::MissingBoth => {
                "landed_report() missing 2 required positional arguments: 'base' and 'candidate'"
            }
            PythonArguments::MissingCandidate => {
                "landed_report() missing 1 required positional argument: 'candidate'"
            }
            PythonArguments::DuplicatePaths => {
                "landed_report() got multiple values for argument 'paths'"
            }
            PythonArguments::Range => {
                return run(
                    root,
                    &args[0],
                    &args[1],
                    ".chrono-harness/bin/chrono-harness",
                    "host",
                    Some(limits),
                );
            }
        };
        Err(ReportError {
            native: message.into(),
            python: format!("TypeError: {message}"),
            site: ReportSite::Unknown,
        })
    }

    // verus-boundary 054a5d0cc893505dbf5e681d60a962a3bbdc44ec106080c3b932d1b16c9abe78 Returns the Python-facing command diagnostic on failure.
    pub fn python_command(root: &Path, args: &[String]) -> Result<(), String> {
        python_report(root, args, ConfigLimits::default()).map_err(|error| error.python)
    }

    // verus-boundary 7698c23722c53c1cd9c21fb06d047180596440cbc19753f1e05071e318670e43 Streams installed source through source_line and returns its first selected statement with the raw indentation.
    fn source_statement<'a>(
        lines: &mut std::iter::Enumerate<std::str::Lines<'a>>,
        function: &str,
        statement: &str,
    ) -> Option<(usize, &'a str, &'a str)> {
        let mut inside = false;
        for (i, raw) in lines {
            let line = raw.trim();
            let (selected, matched) = source_line(
                inside,
                line.strip_prefix("def ")
                    .map(|rest| rest.split_once('(').map(|(name, _)| name)),
                function,
                line,
                statement,
            )?;
            inside = selected;
            if matched {
                return Some((i + 1, raw, line));
            }
        }
        None
    }

    struct Trace<'a> {
        script: &'a str,
        pathlib: &'a str,
        os_source: &'a str,
        minor: u32,
        color: bool,
        main_line: usize,
        config_line: usize,
        markers: Markers,
    }

    impl Trace<'_> {
        // verus-boundary be7f8b0457b3b9e6627c6c9008bea76283fbdf003ad6daa451b587d2bba32248 Applies trace_text to the native terminal color option.
        fn styled(&self, code: &str, text: &str) -> String {
            trace_text(self.color, code, text)
        }

        // verus-boundary 8193e0c6e3547823206473b046a6e7cbc70568524719c41a49091949de9cdead Formats a trace header from the native filename, line and function.
        fn header(&self, out: &mut String, filename: &str, line: usize, function: &str) {
            trace_header(
                out,
                &self.styled("35", &format!("\"{filename}\"")),
                &self.styled("35", &line.to_string()),
                &self.styled("35", function),
            );
        }

        // verus-boundary 4fb5dd3877ec69a994567a4d745a37cb06a127321f49e403bef7bbd9b1450ce9 Formats traceback locations with frame_offset and traceback_marker_prefix.
        fn frame(
            &self,
            out: &mut String,
            filename: &str,
            line: usize,
            function: &str,
            source: &str,
            expression: &str,
        ) {
            self.header(out, filename, line, function);
            let Some(start) = frame_offset(
                matches!(self.markers, Markers::Hidden),
                matches!(self.markers, Markers::Carets),
                expression.is_empty(),
                expression == source,
                source.find(expression),
            ) else {
                trace_source(out, source, "", "", "");
                return;
            };
            let prefix = traceback_marker_prefix(
                expression.as_bytes(),
                matches!(self.markers, Markers::Calls),
            );
            self.mark_line(out, source, start, expression, prefix);
        }

        // verus-boundary a93a4af3df8f488bde3a633dd89f992afd98dca1b3534cdc3a63f89cee8e006b Projects matched source slices into marked_source and supplies native glyph repetition.
        fn mark_line(
            &self,
            out: &mut String,
            source: &str,
            start: usize,
            expression: &str,
            prefix: usize,
        ) {
            marked_source(
                out,
                self.color,
                &source[..start],
                &expression[..prefix],
                &expression[prefix..],
                &source[start + expression.len()..],
                |glyph, width| glyph.repeat(width),
            );
        }

        // verus-boundary b2ea740361f4abe9daca5b4fe1d9e1fce0c31d46618feb3744177cd9b5a5f5fe Formats the module entry frame at the interpreter-specific script location.
        fn script_start(&self, out: &mut String) {
            let statement = "landed_report(*sys.argv[1:], paths=paths)";
            self.frame(
                out,
                self.script,
                self.main_line,
                "<module>",
                statement,
                statement,
            );
        }

        // verus-boundary fbbbcfb458c3d471673c707df88d1d53ea4bf6df41b083d5ff4d85a4d1f22b6f Reads installed source and passes each declaration and statement to source_line in order.
        fn std_frame(
            &self,
            out: &mut String,
            file: &str,
            function: &str,
            statement: &str,
            marked: &str,
            multiline: bool,
        ) -> Option<()> {
            use std::fmt::Write;
            let pathlib = Path::new(self.pathlib);
            let parent = pathlib.parent()?;
            let base = if pathlib.file_name()? == "__init__.py" {
                parent.parent()?
            } else {
                parent
            };
            let path = base.join(file);
            let src = fs::read_to_string(&path).ok()?;
            let mut lines = src.lines().enumerate();
            let (number, raw, line) = source_statement(&mut lines, function, statement)?;
            if frozen_os_frame(file, self.os_source) {
                self.header(out, self.os_source, number, function);
            } else {
                let filename = if file == "os.py" {
                    self.os_source
                } else {
                    path.to_str()?
                };
                self.frame(out, filename, number, function, line, marked);
                if continuation_line(multiline, self.markers) {
                    let following = lines.next()?.1;
                    writeln!(
                        out,
                        "    {}",
                        following.get(raw.len() - raw.trim_start().len()..)?
                    )
                    .ok()?;
                }
            }
            Some(())
        }

        // verus-boundary 1cb6fda38e918b8cb6cf7f3fa6211e4a1f1f325cbb6a46db61e6a6bff0537a0c Supplies observed source locations and binds the failing field to the historical traceback positions.
        fn range_lookup_frames(
            &self,
            out: &mut String,
            field: RangeField,
            part: RangeLookup,
        ) -> Option<()> {
            let marked = range_expression(field, part);
            if self.main_line == 95 {
                let (line, source) = registration_range_statement(field);
                self.frame(out, self.script, line, "landed_report", source, &marked);
                return Some(());
            }

            // Fixed lines from the Copier report and its delivery_decisions module.
            let predicates = [
                ("base", r#"lambda: report["request"]["base"] == base,"#),
                (
                    "candidate",
                    r#"lambda: report["request"]["candidate"] == candidate,"#,
                ),
                (
                    "request",
                    r#"lambda: report["request"]["request_id"] == response["request_id"],"#,
                ),
                ("judge", r#"lambda: report["judge"]["exit_code"] == 0,"#),
                (
                    "publication",
                    r#"lambda: report["publication"]["exit_code"] == 0,"#,
                ),
                (
                    "no_failure",
                    r#"lambda: report["judge"]["failure"] is None,"#,
                ),
                ("joined", r#"lambda: report["judge"]["owned_work_joined"],"#),
                ("passed", r#"lambda: response["status"] == "passed","#),
            ];
            let call = "decide.report_passed(";
            let statement = "if not decide.report_passed(";
            if matches!(self.markers, Markers::Calls) {
                self.header(out, self.script, 97, "landed_report");
                self.mark_line(out, statement, 7, call, call.len() - 1);
                let continuation = |out: &mut String, predicate: &str| {
                    self.mark_line(out, &format!("    {predicate}"), 4, predicate, 0)
                };
                continuation(out, predicates[0].1);
                omitted_trace_lines(out, 6);
                continuation(out, predicates[7].1);
                self.mark_line(out, "):", 0, ")", 0);
            } else {
                self.frame(out, self.script, 97, "landed_report", statement, call);
            }
            let (i, decision_line, lambda_line) = copier_range_position(field);
            let (name, lambda) = predicates[i];
            let decisions = Path::new(self.script)
                .parent()?
                .canonicalize()
                .ok()?
                .join("delivery_decisions.py");
            let check = format!("{name}()");
            self.frame(
                out,
                decisions.to_str()?,
                decision_line,
                "report_passed",
                &format!("if not {check}:"),
                &check,
            );
            self.frame(out, self.script, lambda_line, "<lambda>", lambda, &marked);
            Some(())
        }

        // verus-boundary 2fe8731de85d632ece5c0ef7bff8580e4513dade1de7275efcf90bed5b65b710 Supplies subprocess source to the selected runner frames and historical line positions.
        fn runner_frames(
            &self,
            out: &mut String,
            profile: bool,
            issue: RunnerFailure,
        ) -> Option<()> {
            use std::fmt::Write;
            let standalone = self.main_line == 95;
            let (line, _) = runner_location(standalone, profile);
            let (source, call) = if profile {
                (
                    "profile = read({\"operation\": \"scoped-check-profile\", \"path\": profile_path})",
                    "read({\"operation\": \"scoped-check-profile\", \"path\": profile_path})",
                )
            } else {
                (
                    "check = json.loads(read({\"operation\": \"read-bounded-text\", \"path\": str(slot), \"limit\": limit}))",
                    "read({\"operation\": \"read-bounded-text\", \"path\": str(slot), \"limit\": limit})",
                )
            };
            let marked = runner_marker(
                self.minor,
                profile,
                matches!(issue, RunnerFailure::Rejected),
                call,
            );
            self.frame(out, self.script, line, "landed_report", source, marked);
            let long = matches!(self.markers, Markers::Calls);
            let (line, source, marked) = runner_reader_frame(standalone, long, issue);
            self.frame(out, self.script, line, "runner_read", source, marked);
            match issue {
                RunnerFailure::Exit => {
                    if long {
                        writeln!(out, "        [\".chrono-harness/bin/chrono-harness\", \"retained-artifacts-v1\"],").ok()?;
                        writeln!(out, "        input=json.dumps(request) + \"\\n\", capture_output=True, text=True, check=True,").ok()?;
                        writeln!(out, "    )").ok()?;
                    }
                    self.std_frame(
                        out,
                        "subprocess.py",
                        "run",
                        "raise CalledProcessError(retcode, process.args,",
                        "",
                        true,
                    )
                }
                RunnerFailure::Rejected => Some(()),
                RunnerFailure::BadJson => {
                    self.json_frames(out, "json.decoder.JSONDecodeError: Expecting value:")
                }
            }
        }

        // verus-boundary ffad05d5b1159b3bbb5bdb48fb391ca0b03fbd5ea75938f384015500c81e2083 Binds the retained phase and original use to the historical source location.
        fn retained_frames(
            &self,
            out: &mut String,
            phase: RetainedPhase,
            usage: OriginalUse,
            diagnostic: &str,
        ) -> Option<()> {
            use RetainedPhase::*;
            let registration = self.main_line == 95;
            let report = |out: &mut String, copier, standalone, source, mark| {
                self.frame(
                    out,
                    self.script,
                    if registration { standalone } else { copier },
                    "landed_report",
                    source,
                    mark,
                );
            };
            let simple = match phase {
                ReferenceSchema => Some((
                    47,
                    41,
                    "raise ValueError(\"expected a retained check reference\")",
                )),
                Publication => Some((
                    67,
                    57,
                    "raise ValueError(\"unexpected retained check publication\")",
                )),
                MissingOriginal => Some((
                    71,
                    61,
                    "raise ValueError(f\"missing publication original: {name}\")",
                )),
                StreamCopy => Some((
                    77,
                    67,
                    "raise ValueError(\"retained process contains a second stream representation\")",
                )),
                Incomplete => Some((
                    84,
                    71,
                    "raise ValueError(f\"incomplete or mismatched judge {stream}\")",
                )),
                _ => None,
            };
            if let Some((copier, standalone, message)) = simple {
                report(out, copier, standalone, message, "");
                return Some(());
            }
            if matches!(phase, InvalidSource | InvalidSlot) {
                let slot = matches!(phase, InvalidSlot);
                let (site, rejection) = artifact_lines(registration, slot);
                let (statement, expression) = if slot {
                    (
                        "slot = artifact_path(profile[\"report_path\"])",
                        "artifact_path(profile[\"report_path\"])",
                    )
                } else {
                    (
                        "original_path = artifact_path(original[\"path\"])",
                        "artifact_path(original[\"path\"])",
                    )
                };
                self.frame(
                    out,
                    self.script,
                    site,
                    "landed_report",
                    statement,
                    if matches!(self.markers, Markers::Calls) {
                        ""
                    } else {
                        expression
                    },
                );
                self.frame(
                    out,
                    self.script,
                    rejection,
                    "artifact_path",
                    "raise ValueError(f\"invalid landed check artifact path: {name}\")",
                    "",
                );
                return Some(());
            }
            let (line, statement, read_call) = retained_statement(phase, registration, usage);
            let tail = retained_read_tail(phase, registration);
            let json = matches!(tail, RetainedReadTail::Json);
            let marked = if json {
                if matches!(self.markers, Markers::Calls) {
                    ""
                } else {
                    statement.split_once(" = ")?.1
                }
            } else {
                read_call
            };
            self.frame(out, self.script, line, "landed_report", statement, marked);
            let stat_line = match tail {
                RetainedReadTail::Json => return self.json_frames(out, diagnostic),
                RetainedReadTail::Budget(line) => {
                    self.frame(
                        out,
                        self.script,
                        line,
                        "read_reference",
                        "raise ValueError(\"landed report exceeds the registered byte limit\")",
                        "",
                    );
                    return Some(());
                }
                RetainedReadTail::Stat(line) => line,
            };
            self.frame(
                out,
                self.script,
                stat_line,
                "read_reference",
                "limit -= path.stat().st_size",
                "path.stat()",
            );
            let source = fs::read_to_string(self.pathlib).ok()?;
            let mut inside = false;
            for (i, raw) in source.lines().enumerate() {
                let line = raw.trim();
                if let Some(def) = line.strip_prefix("def ") {
                    inside = def.starts_with("stat(");
                }
                if inside
                    && (line.starts_with("return os.stat(")
                        || line.starts_with("return self._accessor.stat("))
                {
                    self.frame(
                        out,
                        self.pathlib,
                        i + 1,
                        "stat",
                        line,
                        line.strip_prefix("return ")?,
                    );
                    return Some(());
                }
            }
            None
        }

        // verus-boundary dde0fe258e9f20a83648e7f40e721b23a58d9cbce34930528b96b39daa27ec48 Uses the classified JSON diagnostic to locate the ordered installed source frames.
        fn json_frames(&self, out: &mut String, diagnostic: &str) -> Option<()> {
            let kind = json_trace(diagnostic)?;
            let (_, success) = render_json_frames(out, kind, |out, frame| {
                use JsonFrame::*;
                let (file, function, line, marked) = match frame {
                    DecodeBytes => (
                        "json/__init__.py",
                        "loads",
                        "s = s.decode(detect_encoding(s),",
                        if self.minor >= 13 {
                            ""
                        } else {
                            "s.decode(detect_encoding(s), 'surrogatepass')"
                        },
                    ),
                    LoadDocument => (
                        "json/__init__.py",
                        "loads",
                        "return _default_decoder.decode(s)",
                        "_default_decoder.decode(s)",
                    ),
                    ExtraData => (
                        "json/decoder.py",
                        "decode",
                        "raise JSONDecodeError(\"Extra data\", s, end)",
                        "",
                    ),
                    DecodeDocument => (
                        "json/decoder.py",
                        "decode",
                        "obj, end = self.raw_decode(s, idx=_w(s, 0).end())",
                        "self.raw_decode(s, idx=_w(s, 0).end())",
                    ),
                    ExpectValue => (
                        "json/decoder.py",
                        "raw_decode",
                        "raise JSONDecodeError(\"Expecting value\", s, err.value) from None",
                        "",
                    ),
                    ScanValue => (
                        "json/decoder.py",
                        "raw_decode",
                        "obj, end = self.scan_once(s, idx)",
                        "self.scan_once(s, idx)",
                    ),
                };
                let found = self
                    .std_frame(out, file, function, line, marked, false)
                    .is_some();
                (out, found)
            });
            success.then_some(())
        }

        // verus-boundary 34b3e01f728319a9fe00c86e75c37cc1fa9e6549599e04b57c15e1e8bb062b2c Selects the version-bound diagnostic and supplies the observed error site to the traceback formatter.
        fn failure(&self, error: &ReportError, arity: bool) -> String {
            use ReportSite::*;
            if let During(cause, publication) = &error.site {
                return chained_diagnostic(
                    &self.failure(cause, false),
                    &self.failure(publication, false),
                );
            }
            let (modern, path_type) = match &error.site {
                ConfigJson(_, modern) => (modern.as_deref(), None),
                ProfilePath(name) => (None, Some(*name)),
                _ => (None, None),
            };
            let path_diagnostic;
            let diagnostic = match select_diagnostic(self.minor, &error.python, modern, path_type) {
                DiagnosticText::Text(text) => text,
                DiagnosticText::PathType(name) => {
                    path_diagnostic = path_type_diagnostic(name);
                    &path_diagnostic
                }
            };
            let mut out = String::from("Traceback (most recent call last):\n");
            let registration = self.main_line == 95;
            if matches!(error.site, OutputOpen | OutputVariable) {
                self.frame(
                    &mut out,
                    self.script,
                    self.main_line + 3,
                    "<module>",
                    "with open(os.environ[\"GITHUB_OUTPUT\"], \"a\") as output:",
                    if matches!(error.site, OutputOpen) {
                        "open(os.environ[\"GITHUB_OUTPUT\"], \"a\")"
                    } else {
                        "os.environ[\"GITHUB_OUTPUT\"]"
                    },
                );
                if matches!(error.site, OutputVariable)
                    && self
                        .std_frame(
                            &mut out,
                            "os.py",
                            "__getitem__",
                            "raise KeyError(key) from None",
                            "",
                            false,
                        )
                        .is_none()
                {
                    return error.python.clone();
                }
            } else {
                self.script_start(&mut out);
                let location = match error.site {
                    Retained(phase, usage) => {
                        if self
                            .retained_frames(&mut out, phase, usage, diagnostic)
                            .is_none()
                        {
                            return diagnostic.to_owned();
                        }
                        None
                    }
                    Runner(profile, issue) => {
                        if self.runner_frames(&mut out, profile, issue).is_none() {
                            return error.python.clone();
                        }
                        None
                    }
                    ConfigOpen(host) | ConfigJson(host, _) | ConfigDecode(host, _) => {
                        let is_json = !matches!(error.site, ConfigOpen(..));
                        if self
                            .config_frames(&mut out, host, is_json, diagnostic)
                            .is_none()
                        {
                            return error.python.clone();
                        }
                        if let ConfigDecode(_, Some(codec)) = error.site {
                            let module = codec.replace('-', "_");
                            let (statement, function) = if codec == "utf-8-sig" {
                                ("(output, consumed) = codecs.", "utf_8")
                            } else {
                                ("return codecs.", module.as_str())
                            };
                            let call = format!("codecs.{function}_decode(input, errors, True)");
                            if self
                                .std_frame(
                                    &mut out,
                                    &format!("encodings/{module}.py"),
                                    "decode",
                                    statement,
                                    &call,
                                    false,
                                )
                                .is_none()
                            {
                                return error.python.clone();
                            }
                        }
                        None
                    }
                    ProfilePath(_) => {
                        if self.invalid_profile_frames(&mut out).is_none() {
                            return diagnostic.to_owned();
                        }
                        None
                    }
                    ProfileKey(inner) => Some((
                        self.config_line + 1,
                        "profile_path = host[\"canonical_check\"][\"profile\"]",
                        if inner {
                            "host[\"canonical_check\"][\"profile\"]"
                        } else {
                            "host[\"canonical_check\"]"
                        },
                    )),
                    SettingsPolicy(expression) => Some((
                        if registration { 37 } else { 43 },
                        "limit = settings[\"policy\"].get(\"collection_limits\", {}).get(\"report_bytes\", 64 << 20)",
                        expression,
                    )),
                    InlineSchema => Some((
                        if registration { 81 } else { 94 },
                        "raise ValueError(\"expected an inline check report\")",
                        "",
                    )),
                    Response => Some((
                        if registration { 82 } else { 95 },
                        "response = report[\"response\"]",
                        "report[\"response\"]",
                    )),
                    RangeLookup(kind, part) => {
                        if self.range_lookup_frames(&mut out, kind, part).is_none() {
                            return diagnostic.to_owned();
                        }
                        None
                    }
                    Range => Some((
                        if registration { 89 } else { 107 },
                        "raise ValueError(\"check result does not confirm the selected landed range\")",
                        "",
                    )),
                    _ if arity => None,
                    _ => return error.python.clone(),
                };
                if let Some((line, source, expression)) = location {
                    self.frame(
                        &mut out,
                        self.script,
                        line,
                        "landed_report",
                        source,
                        expression,
                    );
                }
            }
            trace_diagnostic_tail(
                &mut out,
                self.color,
                diagnostic,
                diagnostic.split_once(": "),
            );
            if let ConfigDecode(_, Some(codec)) = error.site {
                if self.minor >= 11 {
                    out.push_str(&format!("\ndecoding with '{codec}' codec failed"));
                }
            }
            out
        }

        // verus-boundary afd5f8fb6e2abd2699e335fb9fbee1c1231267ec9bdac6593fe30892dca37f1e Observes installed pathlib text and applies the selected profile conversion frames.
        fn invalid_profile_frames(&self, out: &mut String) -> Option<()> {
            let registration = self.main_line == 95;
            let line = configuration_line(registration, false);
            self.frame(
                out,
                self.script,
                line,
                "landed_report",
                "settings = json.loads(Path(profile_path).read_bytes())",
                "Path(profile_path)",
            );
            let source = fs::read_to_string(self.pathlib).ok()?;
            let lines: Vec<_> = source.lines().collect();
            let locate = |statement: &str| lines.iter().position(|s| s.trim() == statement);
            if !modern_diagnostic(self.minor).1 {
                for (function, prefix) in [
                    ("__new__", "self = cls._from_parts(args"),
                    ("_from_parts", "drv, root, parts = self._parse_args(args)"),
                    ("_parse_args", "a = os.fspath(a)"),
                ] {
                    self.std_frame(out, "pathlib.py", function, prefix, "", false)?;
                }
            } else {
                if let Some(index) = locate("super().__init__(*args)") {
                    self.frame(
                        out,
                        self.pathlib,
                        index + 1,
                        "__init__",
                        lines[index].trim(),
                        "",
                    );
                }
                let start = lines.windows(2).position(|pair| {
                    invalid_profile_raise(
                        pair[0].trim(),
                        pair[1].contains("argument should be a str"),
                    )
                })?;
                self.frame(
                    out,
                    self.pathlib,
                    start + 1,
                    "__init__",
                    lines[start].trim(),
                    "",
                );
                if continuation_line(true, self.markers) {
                    let end = lines[start + 1..]
                        .iter()
                        .position(|s| s.trim_end().ends_with(')'))?
                        + start
                        + 1;
                    omitted_trace_lines(out, end - start - 1);
                    let indent = lines[start].len() - lines[start].trim_start().len();
                    trace_source(out, &lines[end][indent..], "", "", "");
                }
            }
            Some(())
        }

        // verus-boundary 399c655b4a631ec158de140c5c1848d603d00ac5b7c45029ae8514d3543248bf Finds the source statements for the selected configuration failure and frame mode.
        fn config_frames(
            &self,
            out: &mut String,
            host: bool,
            json: bool,
            diagnostic: &str,
        ) -> Option<()> {
            let line = configuration_line(self.main_line == 95, host);
            let (statement, mark) =
                configuration_statement(host, json, matches!(self.markers, Markers::Calls));
            self.frame(out, self.script, line, "landed_report", statement, mark);
            if json {
                return self.json_frames(out, diagnostic);
            }
            let source = fs::read_to_string(self.pathlib).ok()?;
            // pathlib's source location comes from the launching interpreter. Read its
            // deployed statements without performing the filesystem operation a second time.
            let frame = |out: &mut String,
                         function: &str,
                         starts: &str,
                         call: Option<&str>|
             -> Option<&str> {
                let (number, _, line) =
                    source_statement(&mut source.lines().enumerate(), function, starts)?;
                let expr = match call {
                    Some(value) => value,
                    None if function == "read_bytes" => {
                        line.strip_prefix("with ")?.strip_suffix(" as f:")?
                    }
                    None => line.strip_prefix("return ")?,
                };
                self.frame(out, self.pathlib, number, function, line, expr);
                Some(line)
            };
            frame(out, "read_bytes", "with self.open(mode='rb'", None)?;
            let open = frame(out, "open", "return io.open(self,", None)?;
            if open.ends_with(',') {
                frame(
                    out,
                    "_opener",
                    "return self._accessor.open(self, flags, mode)",
                    None,
                )?;
            }
            Some(())
        }
    }

    // verus-boundary c809cf0eca1d9d3464fc384d1fc557eba711433678d1303b810f29c3f09d48f0 Projects launcher metadata into trace_limits, scanner_depth, trace_markers and python_report.
    pub fn traced_python_command(root: &Path, input: &[String]) -> Result<(), String> {
        let [
            origin,
            script,
            pathlib,
            version,
            ranges,
            os_source,
            color,
            args @ ..,
        ] = input
        else {
            return Err("missing Python diagnostic provenance".into());
        };
        let (main_line, config_line) =
            legacy_line_numbers(diagnostic_source(origin).ok_or("unknown landed report source")?);
        let minor = version
            .split('.')
            .nth(1)
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        let mut settings = ranges.split('/');
        let ranges = settings.next().unwrap_or_default();
        let digits = settings.next().unwrap_or("0");
        let recursion = settings.next();
        let (max_digits, recursion) =
            trace_limits(digits, recursion, settings.next().is_some(), |value| {
                value.parse::<usize>().ok()
            })?;
        let limits = trace_config_limits(minor, max_digits, recursion);
        let Some(markers) = trace_markers(minor, ranges) else {
            return python_command(root, args);
        };
        let trace = Trace {
            minor,
            color: color == "color",
            script,
            pathlib,
            os_source,
            main_line,
            config_line,
            markers,
        };
        python_report(root, args, limits).map_err(|error| trace.failure(&error, args.len() != 2))
    }

    // verus-boundary 49472b31d32743f6bd43180fe8d1d00af7f9910c9e4b9ac79088837093eb2502 Renders report_command and report_prefix errors or passes the admitted original arguments to run.
    pub fn command(args: &[String]) -> Result<String, String> {
        let (base, candidate, runner, prefix) =
            report_invocation(args).map_err(|error| match error {
                ReportInvocationError::Arguments(message) => message.to_owned(),
                ReportInvocationError::Prefix(ReportPrefixError::Path, prefix) => {
                    format!("invalid relative path: {prefix:?}")
                }
                ReportInvocationError::Prefix(ReportPrefixError::Artifact, _) => {
                    "invalid landed report upload prefix".into()
                }
            })?;
        let root = std::env::current_dir().map_err(|e| e.to_string())?;
        run(&root, base, candidate, runner, prefix, None)
            .map(|()| String::new())
            .map_err(|error| error.native)
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{child_diagnostic, collect, command, python_command, traced_python_command};
