//! Verify explicit Cargo/libtest groups; never discover dependencies or select tests.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{
    binary_hash_suffix, complete_listing, member_count, same_name_sequence, same_names,
    string_comparison_uses_text, suite_counts_valid, valid_binary_hash_suffix,
    valid_complete_listing, valid_suite_counts,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_inventory::{
    same_name_sequence, valid_binary_hash_suffix, valid_complete_listing, valid_suite_counts,
};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_map_wf, btree_set_inv};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(not(verus_keep_ghost))]
use vstd::string::StringExecFns;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    length_of_first_scalar,
};
#[cfg(verus_keep_ghost)]
use vstd::view::DeepView;

verus! {
pub fn inventory_config(schema:&str, duration:bool, positive:bool, limit:usize) -> (ok:Result<(),&'static str>)
    ensures ok.is_ok() == (schema@ == "chrono-workflow-inventory/v1"@ && duration && positive && limit > 0),
        schema@ != "chrono-workflow-inventory/v1"@ ==> ok == Err::<(),&str>("unsupported inventory schema"),
{
    if !str::eq(schema, "chrono-workflow-inventory/v1") { return Err("unsupported inventory schema"); }
    if !duration || !positive || limit == 0 { return Err("invalid inventory process bounds"); }
    Ok(())
}

pub fn listing_status<S, E>(listing: &Result<S, E>) -> (status: &'static str)
    ensures status@ == if listing.is_ok() { "passed"@ } else { "failed"@ },
{
    if listing.is_ok() { "passed" } else { "failed" }
}

pub fn inventory_summary<S, E, P>(listing: Result<S, E>, publication: Result<(), P>)
    -> (result: Result<Result<S, E>, (Result<S, E>, P)>)
    ensures result == match publication {
        Ok(()) => Ok(listing),
        Err(error) => Err((listing, error)),
    },
{
    match publication {
        Ok(()) => Ok(listing),
        Err(error) => Err((listing, error)),
    }
}

/// The group declaration is meaningful only for one matching project.
pub(crate) fn bind_inventory_project<'a, T, Matches>(
    projects: &'a [T], selection: Result<Option<usize>, ()>, groups_match: Matches,
) -> (out: Result<&'a T, &'static str>)
    where Matches: FnOnce(&'a T) -> bool,
    requires
        forall|index: usize| selection == Ok(Some(index)) && index < projects@.len()
            ==> #[trigger] groups_match.requires((&projects[index as int],)),
    ensures
        match selection {
            Ok(Some(index)) if index < projects@.len() =>
                exists|matched: bool|
                    #[trigger] groups_match.ensures((&projects[index as int],), matched)
                    && out == if matched { Ok(&projects[index as int]) }
                        else { Err("inventory group binding drift") },
            _ => out == Err("inventory group binding drift"),
        },
{
    let index = match selection {
        Ok(Some(index)) if index < projects.len() => index,
        _ => return Err("inventory group binding drift"),
    };
    let project = &projects[index];
    let matched = groups_match(project);
    assert(groups_match.ensures((project,), matched));
    if matched { Ok(project) } else { Err("inventory group binding drift") }
}

/// A managed write requires the path that storage actually adopted.
pub(crate) fn inventory_report_directory<Create>(managed: bool, create: Create)
    -> (out: Result<Option<String>, String>)
    where Create: FnOnce() -> Result<(String, bool), String>,
    requires managed ==> create.requires(()),
    ensures
        if !managed { out == Ok(None) }
        else {
            exists|created: Result<(String, bool), String>| #[trigger] create.ensures((), created)
                && match created {
                    Err(error) => out == Err(error),
                    Ok((path, true)) => out == Ok(Some(path)),
                    Ok((_, false)) => out matches Err(error)
                        && error@ == "inventory retention policy disappeared"@,
                }
        },
{
    if !managed {
        return Ok(None);
    }
    let created = create();
    assert(create.ensures((), created));
    let (path, adopted) = created?;
    if adopted {
        Ok(Some(path))
    } else {
        Err(String::from_str("inventory retention policy disappeared"))
    }
}

pub(crate) open spec fn inventory_failure_text(
    listing: Option<String>, publication: Option<String>, directory: &str,
) -> Seq<char> {
    let head = if let Some(error) = listing { error@ } else { seq![] };
    let storage = if let Some(error) = publication {
        (if listing is Some { "; "@ } else { seq![] }) + "inventory publication: "@ + error@
    } else { seq![] };
    head + storage + "; report_directory="@ + directory@
}

fn inventory_failure(listing: Option<String>, publication: Option<String>, directory: &str)
    -> (message: String)
    ensures message@ == inventory_failure_text(listing, publication, directory),
{
    let mut message = String::new();
    let has_listing = listing.is_some();
    if let Some(error) = listing {
        message.push_str(error.as_str());
    }
    if let Some(error) = publication {
        if has_listing {
            message.push_str("; ");
        }
        message.push_str("inventory publication: ");
        message.push_str(error.as_str());
    }
    message.push_str("; report_directory=");
    message.push_str(directory);
    message
}

pub(crate) open spec fn inventory_publication_failure<S>(
    listing: Result<S, String>, error: String, directory: &str, out: Result<S, String>,
) -> bool {
    let first = match listing { Ok(_) => None, Err(first) => Some(first) };
    out matches Err(message) && message@ == inventory_failure_text(first, Some(error), directory)
}

/// Finalize a managed report in order and keep the original listing error first.
pub(crate) fn finish_inventory<S, Complete, Retain, Attach>(
    managed: bool, directory: &str, listing: Result<S, String>,
    complete: Complete, retain: Retain, attach: Attach,
) -> (out: Result<S, String>)
    where Complete: FnOnce(&str, &'static str) -> Result<(), String>,
        Retain: FnOnce(&str) -> Result<(), String>,
        Attach: FnOnce(S, &str) -> S,
    requires
        forall|status: &'static str| managed && status@ == (if listing is Ok { "passed"@ } else { "failed"@ })
            ==> #[trigger] complete.requires((directory, status)),
        forall|status: &'static str, completed: Result<(), String>|
            managed && status@ == (if listing is Ok { "passed"@ } else { "failed"@ })
            && completed is Ok && #[trigger] complete.ensures((directory, status), completed)
            ==> retain.requires((directory,)),
        forall|status: &'static str, summary: S, completed: Result<(), String>, retained: Result<(), String>|
            managed && listing == Ok(summary) && status@ == "passed"@ && completed is Ok && retained is Ok
            && #[trigger] complete.ensures((directory, status), completed)
            && #[trigger] retain.ensures((directory,), retained) ==> #[trigger] attach.requires((summary, directory)),
    ensures
        if !managed { out == listing }
        else {
            exists|status: &'static str, completed: Result<(), String>|
                status@ == (if listing is Ok { "passed"@ } else { "failed"@ })
                && #[trigger] complete.ensures((directory, status), completed)
                && match completed {
                    Err(error) => inventory_publication_failure(listing, error, directory, out),
                    Ok(()) => exists|retained: Result<(), String>|
                        #[trigger] retain.ensures((directory,), retained)
                        && match retained {
                            Err(error) => inventory_publication_failure(listing, error, directory, out),
                            Ok(()) => match listing {
                                Err(error) => out matches Err(message)
                                    && message@ == inventory_failure_text(Some(error), None, directory),
                                Ok(summary) => out matches Ok(value) && attach.ensures((summary, directory), value),
                            },
                        },
                }
        },
{
    if !managed {
        return listing;
    }
    let status = listing_status(&listing);
    let completed = complete(directory, status);
    assert(complete.ensures((directory, status), completed));
    let publication = match completed {
        Err(error) => Err(error),
        Ok(()) => {
            let retained = retain(directory);
            assert(retain.ensures((directory,), retained));
            retained
        },
    };
    assert(publication is Ok ==> completed is Ok && retain.ensures((directory,), publication));
    match inventory_summary(listing, publication) {
        Err((listing, error)) => {
            let first = match listing { Ok(_) => None, Err(first) => Some(first) };
            Err(inventory_failure(first, Some(error), directory))
        },
        Ok(Err(error)) => Err(inventory_failure(Some(error), None, directory)),
        Ok(Ok(summary)) => Ok(attach(summary, directory)),
    }
}

/// Destination checks apply even to writes delegated to managed storage.
/// Only a successful write may publish its relative path in a receipt.
pub(crate) fn write_inventory<D, E, Check, Managed, Local>(
    directory: &str, name: &str, bytes: &[u8], published: bool,
    check: Check, managed: Managed, local: Local,
) -> (out: Result<String, E>)
    where Check: FnOnce(&str) -> Result<D, E>,
        Managed: FnOnce(&str, &str, &[u8]) -> Result<(), E>,
        Local: FnOnce(D, &[u8]) -> Result<(), E>,
    requires
        forall|p: &str| p@ == directory@ + "/"@ + name@ ==> #[trigger] check.requires((p,)),
        forall|p: &str, d: D| p@ == directory@ + "/"@ + name@
            && #[trigger] check.ensures((p,), Ok(d)) ==>
            if published { managed.requires((directory, name, bytes)) }
            else { local.requires((d, bytes)) },
    ensures
        exists|path: &str, target: Result<D, E>|
            path@ == directory@ + "/"@ + name@ && #[trigger] check.ensures((path,), target)
            && match target {
                Err(e) => out == Err::<String, E>(e),
                Ok(d) => {
                    let saved = match out { Ok(_) => Ok(()), Err(e) => Err(e) };
                    &&& out is Ok ==> out->Ok_0@ == path@
                    &&& if published { managed.ensures((directory, name, bytes), saved) }
                        else { local.ensures((d, bytes), saved) }
                },
            },
{
    let mut path = directory.to_owned();
    path.push_str("/");
    path.push_str(name);
    let relative = path.as_str();
    let target = check(relative);
    assert(check.ensures((relative,), target));
    let destination = target?;
    if published {
        managed(directory, name, bytes)?;
    } else {
        local(destination, bytes)?;
    }
    Ok(path)
}

/// Preserve the complete registered invocation. Only a standalone separator
/// switches from Cargo options to libtest arguments.
fn has_listing_separator(argv: &[String]) -> (found: bool)
    ensures found == (exists|i: int| 0 <= i < argv.len() && argv@[i]@ == "--"@),
{
    let mut i = 0;
    while i < argv.len()
        invariant
            i <= argv.len(),
            forall|j: int| 0 <= j < i ==> argv@[j]@ != "--"@,
        decreases argv.len() - i,
    {
        if str::eq(argv[i].as_str(), "--") {
            assert(argv@[i as int]@ == "--"@);
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn listing_request(original: Vec<String>, action: &str, ignored: bool)
    -> (request: (Vec<String>, String))
    ensures
        ({
            let argv = request.0@;
            let n = original.len() as int;
            let present = exists|i: int| 0 <= i < n && original@[i]@ == "--"@;
            let start = if present { n } else { n + 1 };
            &&& argv.len() == start + if ignored { 2int } else { 1int }
            &&& forall|i: int| 0 <= i < n ==> argv[i] == original@[i]
            &&& !present ==> argv[n]@ == "--"@
            &&& ignored ==> argv[start]@ == "--ignored"@
            &&& argv.last()@ == "--list"@
        }),
        request.1@ == if ignored { action@ + "-ignored"@ } else { action@ },
{
    let mut argv = original;
    if !has_listing_separator(&argv) {
        argv.push("--".to_owned());
    }
    let mut label = action.to_owned();
    if ignored {
        argv.push("--ignored".to_owned());
        label.push_str("-ignored");
    }
    argv.push("--list".to_owned());
    (argv, label)
}

#[verifier::prophetic]
pub(crate) open spec fn listing_argument_at<'a,T,F>(
    declared:&'a [T], argv:Seq<String>, string:F, i:int,
) -> bool
    where F: Fn(&'a T) -> Option<&'a str>,
{
    exists|text:&'a str| #[trigger] string.ensures((&declared[i],),Some(text))
        && argv[i + 1]@ == text@
}

#[verifier::prophetic]
pub(crate) open spec fn string_argument_at<'a,T,F>(declared:&'a [T], string:F, i:int) -> bool
    where F: Fn(&'a T) -> Option<&'a str>,
{
    exists|text:&'a str| #[trigger] string.ensures((&declared[i],),Some(text))
}

/// Retain every declared argument, including empty strings, after the
/// resolved tool name. The first non-string declaration stops preparation.
pub(crate) fn declared_listing_arguments<'a,T,F>(
    program: &String, declared: &'a [T], string: F,
) -> (out: Result<Vec<String>,&'static str>)
    where F: Fn(&'a T) -> Option<&'a str>,
    requires forall|i:int| 0 <= i < declared.len() ==> #[trigger] string.requires((&declared[i],)),
    ensures match out {
        Ok(argv) => argv.len() == declared.len() + 1 && argv@[0] == *program
            && forall|i:int| 0 <= i < declared.len() ==>
                #[trigger] listing_argument_at(declared,argv@,string,i),
        Err(error) => error@ == "inventory string field missing"@ &&
            exists|i:int| 0 <= i < declared.len() && #[trigger] string.ensures((&declared[i],), None)
                && forall|j:int| 0 <= j < i ==> #[trigger] string_argument_at(declared,string,j),
    },
{
    let mut argv = vec![program.clone()];
    let mut i = 0usize;
    while i < declared.len()
        invariant
            i <= declared.len(),
            argv.len() == i + 1, argv@[0] == *program,
            forall|j:int| 0 <= j < declared.len() ==> #[trigger] string.requires((&declared[j],)),
            forall|j:int| 0 <= j < i ==> #[trigger] listing_argument_at(declared,argv@,string,j),
        decreases declared.len() - i,
    {
        let observed = string(&declared[i]);
        assert(string.ensures((&declared[i as int],),observed));
        let text = match required_inventory_string(observed) {
            Ok(text) => text,
            Err(error) => {
                assert(forall|j:int| 0 <= j < i ==> #[trigger] string_argument_at(declared,string,j)) by {
                    assert forall|j:int| 0 <= j < i implies #[trigger] string_argument_at(declared,string,j) by {
                        assert(listing_argument_at(declared,argv@,string,j));
                    }
                };
                return Err(error);
            }
        };
        let value = text.to_owned();
        let ghost before = argv@;
        argv.push(value);
        proof {
            assert forall|j:int| 0 <= j < i + 1 implies #[trigger] listing_argument_at(declared,argv@,string,j) by {
                if j < i {
                    assert(listing_argument_at(declared,before,string,j));
                    assert(argv@[j + 1] == before[j + 1]);
                } else {
                    assert(j == i);
                    assert(string.ensures((&declared[j],),Some(text)));
                }
            }
        }
        i += 1;
    }
    Ok(argv)
}

/// Retained argv includes the registered program name. The process receives
/// the resolved executable and exactly the remaining arguments and bounds.
pub(crate) fn observe_listing<T,O,E,F>(
    program: &str, argv: &[String], timeout: T, seconds: u64, limit: usize, observe: F,
) -> (out: Result<O,E>)
    where F: FnOnce(&str,&[String],T,u64,usize) -> Result<O,E>,
    requires argv.len() > 0,
        forall|tail:&[String]| tail@ == argv@.skip(1) ==>
            #[trigger] observe.requires((program,tail,timeout,seconds,limit)),
    ensures exists|tail:&[String]| tail@ == argv@.skip(1)
        && #[trigger] observe.ensures((program,tail,timeout,seconds,limit),out),
{
    let tail = argv.split_at(1).1;
    assert(tail@ =~= argv@.skip(1));
    let observed = observe(program,tail,timeout,seconds,limit);
    assert(observe.ensures((program,tail,timeout,seconds,limit),observed));
    observed
}

/// An operation name is needed for the receipt, after retaining both streams.
pub(crate) fn listing_receipt<'a,V,E,W,O,R>(
    label: &str, stdout: &[u8], stderr: &[u8], streams: W, operation: O, receipt: R,
) -> (out: Result<V,E>)
    where W: FnOnce(&str,&[u8],&[u8]) -> Result<(String,String),E>,
        O: FnOnce() -> Result<&'a str,E>,
        R: FnOnce(&'a str,String,String) -> V,
    requires streams.requires((label,stdout,stderr)), operation.requires(()),
        forall|op:&'a str,a:String,b:String| receipt.requires((op,a,b)),
    ensures exists|saved:Result<(String,String),E>| #[trigger] streams.ensures((label,stdout,stderr),saved)
        && match saved {
            Err(error) => out == Err(error),
            Ok((stdout_path,stderr_path)) => exists|op:Result<&'a str,E>| #[trigger] operation.ensures((),op)
                && match op {
                    Err(error) => out == Err(error),
                    Ok(name) => out is Ok && receipt.ensures((name,stdout_path,stderr_path),out->Ok_0),
                },
        },
{
    let saved = streams(label,stdout,stderr);
    assert(streams.ensures((label,stdout,stderr),saved));
    let (stdout_path,stderr_path) = saved?;
    let op = operation();
    assert(operation.ensures((),op));
    Ok(receipt(op?,stdout_path,stderr_path))
}

/// Retain both original streams in order before serializing the receipt.
pub(crate) fn write_listing_streams<E, Write: Fn(&str, &[u8]) -> Result<String, E>>(
    label: &str, stdout: &[u8], stderr: &[u8], write: Write,
) -> (out: Result<(String, String), E>)
    requires
        forall|p: &str| p@ == label@ + ".stdout"@ ==> #[trigger] write.requires((p, stdout)),
        forall|p: &str, x: String, q: &str| p@ == label@ + ".stdout"@
            && #[trigger] write.ensures((p, stdout), Ok(x)) && q@ == label@ + ".stderr"@
            ==> #[trigger] write.requires((q, stderr)),
    ensures
        exists|first: &str, a: Result<String, E>|
            first@ == label@ + ".stdout"@ && #[trigger] write.ensures((first, stdout), a)
            && match a {
                Err(e) => out == Err::<(String, String), E>(e),
                Ok(x) => exists|second: &str, b: Result<String, E>|
                    second@ == label@ + ".stderr"@ && #[trigger] write.ensures((second, stderr), b)
                    && out == match b { Err(e) => Err(e), Ok(y) => Ok((x, y)) },
            },
{
    let mut first = label.to_owned();
    first.push_str(".stdout");
    let first = first.as_str();
    let a = write(first, stdout);
    assert(write.ensures((first, stdout), a));
    let x = a?;
    let mut second = label.to_owned();
    second.push_str(".stderr");
    let second = second.as_str();
    let b = write(second, stderr);
    assert(write.ensures((second, stderr), b));
    Ok((x, b?))
}

/// Interpret the observation only after retaining the accumulated listing receipts.
pub(crate) fn listing_after_receipts<'r, 'a, R, T, E, Save, Interpret>(
    receipts: &'r R, stdout: &'a [u8], stderr: &'a [u8], save: Save, interpret: Interpret,
) -> (out: Result<T, E>)
    where Save: FnOnce(&'r R) -> Result<(), E>,
        Interpret: FnOnce(&'a [u8], &'a [u8]) -> Result<T, E>,
    requires save.requires((receipts,)),
        save.ensures((receipts,), Ok(())) ==> interpret.requires((stdout, stderr)),
    ensures exists|saved: Result<(), E>| #[trigger] save.ensures((receipts,), saved)
        && match saved {
            Err(error) => out == Err::<T, E>(error),
            Ok(()) => interpret.ensures((stdout, stderr), out),
        },
{
    let saved = save(receipts);
    assert(save.ensures((receipts,), saved));
    saved?;
    interpret(stdout, stderr)
}

/// Decode the original streams in order before using the configured binary names.
pub(crate) fn decode_listing<'a, 'b, T, E, Decode, Lookup, Parse>(
    stdout: &'a [u8], stderr: &'a [u8], decode: Decode, lookup: Lookup, parse: Parse,
) -> (out: Result<T, E>)
    where Decode: Fn(&'a [u8]) -> Result<&'a str, E>,
        Lookup: FnOnce() -> Result<&'b [String], E>,
        Parse: FnOnce(&'a str, &'a str, &'b [String]) -> Result<T, E>,
    requires
        decode.requires((stdout,)),
        forall|output: &'a str| #[trigger] decode.ensures((stdout,), Ok(output))
            ==> decode.requires((stderr,)),
        forall|output: &'a str, diagnostic: &'a str|
            #[trigger] decode.ensures((stdout,), Ok(output))
                && #[trigger] decode.ensures((stderr,), Ok(diagnostic)) ==> lookup.requires(()),
        forall|output: &'a str, diagnostic: &'a str, binaries: &'b [String]|
            #[trigger] decode.ensures((stdout,), Ok(output))
                && #[trigger] decode.ensures((stderr,), Ok(diagnostic))
                && #[trigger] lookup.ensures((), Ok(binaries))
                ==> parse.requires((output, diagnostic, binaries)),
    ensures
        exists|decoded_stdout: Result<&'a str, E>| #[trigger] decode.ensures((stdout,), decoded_stdout)
            && match decoded_stdout {
                Err(error) => out == Err::<T, E>(error),
                Ok(output) => exists|decoded_stderr: Result<&'a str, E>|
                    #[trigger] decode.ensures((stderr,), decoded_stderr) && match decoded_stderr {
                        Err(error) => out == Err::<T, E>(error),
                        Ok(diagnostic) => exists|names: Result<&'b [String], E>|
                            #[trigger] lookup.ensures((), names) && match names {
                                Err(error) => out == Err::<T, E>(error),
                                Ok(binaries) => parse.ensures((output, diagnostic, binaries), out),
                            },
                    },
            },
{
    let decoded_stdout = decode(stdout);
    assert(decode.ensures((stdout,), decoded_stdout));
    let output = decoded_stdout?;
    let decoded_stderr = decode(stderr);
    assert(decode.ensures((stderr,), decoded_stderr));
    let diagnostic = decoded_stderr?;
    let names = lookup();
    assert(lookup.ensures((), names));
    let binaries = names?;
    parse(output, diagnostic, binaries)
}

#[verifier::prophetic]
pub(crate) open spec fn group_listing_prefix<'a, S, List>(
    rows: Seq<(&'a String, &'a String)>, states: Seq<S>,
    observed: Map<String, BTreeSet<String>>, list: List,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<BTreeSet<String>, String>),
{
    &&& 0 < states.len() <= rows.len() + 1
    &&& observed.dom() == rows.take(states.len() - 1).map_values(|row: (&String, &String)| *row.0).to_set()
    &&& forall|i: int| 0 <= i < states.len() - 1 ==>
        #[trigger] list.ensures(
            (states[i], rows[i].1, false),
            (states[i + 1], Ok(observed[*rows[i].0])),
        )
}

#[cfg(verus_keep_ghost)]
pub(crate) proof fn group_listing_at<'a, S, List>(
    rows: Seq<(&'a String, &'a String)>, states: Seq<S>, observed: Map<String, TestNames>,
    list: List, i: int,
)
    where List: Fn(S, &'a String, bool) -> (S, Result<TestNames, String>),
    requires group_listing_prefix(rows, states, observed, list), 0 <= i < states.len() - 1,
    ensures
        observed.contains_key(*rows[i].0),
        list.ensures((states[i], rows[i].1, false), (states[i + 1], Ok(observed[*rows[i].0]))),
{
    let keys = rows.take(states.len() - 1).map_values(|row: (&String, &String)| *row.0);
    assert(keys[i] == *rows[i].0);
    assert(keys.to_set().contains(keys[i]));
}

#[verifier::prophetic]
pub(crate) open spec fn group_listing_steps<'a, S, List>(
    groups: &'a BTreeMap<String, String>, start: S, list: List,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<BTreeSet<String>, String>),
{
    forall|rows: Seq<(&'a String, &'a String)>, states: Seq<S>, observed: Map<String, BTreeSet<String>>|
        #[trigger] group_listing_prefix(rows, states, observed, list)
        && rows.unref().to_set() == groups@.kv_pairs()
        && vstd::std_specs::btree::increasing_seq(rows.map_values(|row: (&String, &String)| *row.0))
        && states[0] == start && states.len() <= rows.len()
        ==> list.requires((states.last(), rows[states.len() - 1].1, false))
}

/// Walk declared groups in map order with the state returned by each listing.
fn collect_group_listings<'a, S, List>(
    state: S, groups: &'a BTreeMap<String, String>, list: &List,
) -> (out: Result<(S, BTreeMap<String, BTreeSet<String>>), String>)
    where List: Fn(S, &'a String, bool) -> (S, Result<BTreeSet<String>, String>),
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_wf(groups),
        group_listing_steps(groups, state, *list),
    ensures collected_group_listings(groups, state, *list, out),
{
    broadcast use vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_deep_eq;
    broadcast use vstd::std_specs::btree::axiom_increasing_seq_meaning;
    let mut remaining = groups.iter();
    let ghost rows = remaining.remaining();
    let ghost keys = rows.map_values(|row: (&String, &String)| *row.0);
    let mut observed = BTreeMap::new();
    let mut current = state;
    let ghost mut states = seq![state];
    let ghost mut position = 0int;
    proof { string_comparison_uses_text(); }
    assert(rows.take(0) =~= Seq::<(&String, &String)>::empty());
    assert(rows.take(0).map_values(|row: (&String, &String)| *row.0) =~= Seq::<String>::empty());
    assert(observed@.dom() =~= Set::<String>::empty());
    assert(states.len() == 1);
    assert(observed@.dom() == rows.take(states.len() - 1).map_values(|row: (&String, &String)| *row.0).to_set());
    assert(group_listing_prefix(rows, states, observed@, *list));
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_map_inv(&observed), btree_map_wf(groups),
            rows.unref().to_set() == groups@.kv_pairs(),
            vstd::std_specs::btree::increasing_seq(rows.map_values(|row: (&String, &String)| *row.0)),
            keys == rows.map_values(|row: (&String, &String)| *row.0),
            remaining.remaining() == rows.skip(position),
            rows.no_duplicates(),
            0 <= position <= rows.len(), states.len() == position + 1,
            states[0] == state, states.last() == current,
            group_listing_prefix(rows, states, observed@, *list),
            group_listing_steps(groups, state, *list),
        decreases rows.len() - position + 1,
    {
        let (id, action) = match remaining.next() {
            Some(row) => row,
            None => {
                assert(position == rows.len());
                assert(listing_group_result(rows, states, observed@, *list, current, Ok((current, observed))));
                assert(collected_group_listings(groups, state, *list, Ok((current, observed))));
                return Ok((current, observed));
            },
        };
        assert(rows[position] == (id, action));
        assert(list.requires((current, action, false)));
        let step = list(current, action, false);
        assert(list.ensures((current, action, false), step));
        let (next, tests) = match step {
            (next, Err(error)) => {
                let failed: Result<(S, GroupListings), String> = Err(error);
                assert(position < rows.len());
                assert(states.len() <= rows.len());
                assert(list.ensures((states.last(), rows[states.len() - 1].1, false),
                    (next, Err(failed->Err_0))));
                assert(group_listing_failed(rows, states, *list, failed->Err_0, next));
                assert(listing_group_result(rows, states, observed@, *list, next, failed));
                assert(group_listing_prefix(rows, states, observed@, *list));
                assert(collected_group_listings(groups, state, *list, failed)) by {
                    assert(rows.unref().to_set() == groups@.kv_pairs());
                    assert(states[0] == state);
                }
                return failed;
            },
            (next, Ok(tests)) => (next, tests),
        };
        let ghost before = observed@;
        let ghost prefix = states;
        let group_id = (*id).clone();
        assert(group_id == *id);
        proof {
            assert(keys[position] == *id);
            assert(rows.unref()[position] == (*id, *action));
            assert(rows.unref().to_set().contains(rows.unref()[position]));
            assert(groups@.contains_pair(*id, *action));
            assert forall|i: int| 0 <= i < position implies *rows[i].0 != *id by {
                assert(rows[i] != rows[position]);
                assert(rows.unref()[i] == (*rows[i].0, *rows[i].1));
                assert(rows.unref()[position] == (*id, *action));
                assert(rows.unref().to_set().contains(rows.unref()[i]));
                assert(rows.unref().to_set().contains(rows.unref()[position]));
                assert(groups@.contains_pair(*rows[i].0, *rows[i].1));
                assert(groups@.contains_pair(*id, *action));
                if *rows[i].0 == *id {
                    assert(*rows[i].1 == *action);
                    assert(rows[i] == rows[position]);
                }
            }
            assert(!before.contains_key(*id)) by {
                if before.contains_key(*id) {
                    let previous = rows.take(position).map_values(|row: (&String, &String)| *row.0);
                    assert(previous.to_set().contains(*id));
                    let i = choose|i: int| 0 <= i < previous.len() && previous[i] == *id;
                    assert(previous[i] == *rows[i].0);
                }
            }
            assert forall|stored: String| #[trigger] before.contains_key(stored)
                implies !(id.cmp_spec(&stored) is Equal) by {
                let previous = rows.take(position).map_values(|row: (&String, &String)| *row.0);
                assert(previous.to_set().contains(stored));
                let i = choose|i: int| 0 <= i < previous.len() && previous[i] == stored;
                assert(previous[i] == *rows[i].0);
                assert(keys[i] == stored);
                assert(keys[i].cmp_spec(&keys[position]) is Less);
                assert(stored.cmp_spec(id) is Less);
                if id.cmp_spec(&stored) is Equal {
                    assert(stored@ == id@);
                    assert(stored.cmp_spec(id) is Equal);
                }
            }
        }
        let ghost selected_tests = tests;
        observed.insert(group_id, tests);
        proof {
            rows.lemma_seq_skip_skip(position);
            states = states.push(next);
            assert(observed@ =~= before.insert(*id, selected_tests));
            let previous = rows.take(position).map_values(|row: (&String, &String)| *row.0);
            previous.lemma_push_to_set_commute(*id);
            assert(rows.take(position + 1).map_values(|row: (&String, &String)| *row.0)
                =~= previous.push(*id));
            assert(observed@.dom() =~= previous.to_set().insert(*id));
            assert forall|i: int| 0 <= i < states.len() - 1 implies
                #[trigger] list.ensures(
                    (states[i], rows[i].1, false),
                    (states[i + 1], Ok(observed@[*rows[i].0])),
                ) by {
                if i < position {
                    assert(prefix[i] == states[i]);
                    assert(prefix[i + 1] == states[i + 1]);
                    assert(previous[i] == *rows[i].0);
                    assert(before.contains_key(*rows[i].0));
                    assert(before[*rows[i].0] == observed@[*rows[i].0]);
                } else {
                    assert(observed@[*id] == selected_tests);
                }
            }
            position = position + 1;
        }
        current = next;
    }
}

#[verifier::prophetic]
pub(crate) open spec fn group_listing_failed<'a, S, List>(
    rows: Seq<(&'a String, &'a String)>, states: Seq<S>, list: List, error: String, after: S,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<BTreeSet<String>, String>),
{
    states.len() <= rows.len()
    && list.ensures((states.last(), rows[states.len() - 1].1, false), (after, Err(error)))
}

#[verifier::prophetic]
pub(crate) open spec fn collected_group_listings<'a, S, List>(
    groups: &'a BTreeMap<String, String>, state: S, list: List,
    out: Result<(S, BTreeMap<String, BTreeSet<String>>), String>,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<BTreeSet<String>, String>),
{
    exists|rows: Seq<(&'a String, &'a String)>, states: Seq<S>,
            observed: Map<String, BTreeSet<String>>, after: S| {
        &&& rows.unref().to_set() == groups@.kv_pairs()
        &&& vstd::std_specs::btree::increasing_seq(rows.map_values(|row: (&String, &String)| *row.0))
        &&& #[trigger] group_listing_prefix(rows, states, observed, list)
        &&& #[trigger] listing_group_result(rows, states, observed, list, after, out)
        &&& states[0] == state
    }
}

#[verifier::prophetic]
pub(crate) open spec fn listing_group_result<'a, S, List>(
    rows: Seq<(&'a String, &'a String)>, states: Seq<S>,
    observed: Map<String, TestNames>, list: List, after: S,
    out: Result<(S, GroupListings), String>,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<TestNames, String>),
{
    match out {
        Ok((next, listings)) => states.len() == rows.len() + 1
            && next == states.last() && next == after && listings@ == observed,
        Err(error) => group_listing_failed(rows, states, list, error, after),
    }
}

pub(crate) type TestNames = BTreeSet<String>;
pub(crate) type GroupListings = BTreeMap<String, TestNames>;
pub(crate) type Listings<S> = Result<(S, TestNames, TestNames, GroupListings), String>;

#[verifier::prophetic]
pub(crate) open spec fn inventory_listings_result<'a, S, List>(
    start: S, all: &'a String, groups: &'a BTreeMap<String, String>, list: List, out: Listings<S>,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<TestNames, String>),
{
    exists|complete_step: (S, Result<TestNames, String>)|
        #[trigger] list.ensures((start, all, false), complete_step)
        && match complete_step.1 {
            Err(error) => out == Err(error),
            Ok(complete) => exists|ignored_step: (S, Result<TestNames, String>)|
                #[trigger] list.ensures((complete_step.0, all, true), ignored_step)
                && match ignored_step.1 {
                    Err(error) => out == Err(error),
                    Ok(ignored) => exists|grouped: Result<(S, GroupListings), String>|
                        #[trigger] collected_group_listings(groups, ignored_step.0, list, grouped)
                        && out == match grouped {
                            Err(error) => Err(error),
                            Ok((state, groups)) => Ok((state, complete, ignored, groups)),
                        },
                },
        }
}

#[verifier::prophetic]
pub(crate) open spec fn inventory_listing_steps<'a, S, List>(
    start: S, all: &'a String, groups: &'a BTreeMap<String, String>, list: List,
) -> bool
    where List: Fn(S, &'a String, bool) -> (S, Result<BTreeSet<String>, String>),
{
    &&& list.requires((start, all, false))
    &&& forall|s: S, complete: TestNames| #[trigger] list.ensures((start, all, false), (s, Ok(complete)))
        ==> list.requires((s, all, true))
    &&& forall|s: S, next: S, complete: TestNames, ignored: TestNames|
        #[trigger] list.ensures((start, all, false), (s, Ok(complete)))
        && #[trigger] list.ensures((s, all, true), (next, Ok(ignored)))
        ==> group_listing_steps(groups, next, list)
}

/// A failed listing prevents the next listing and leaves publication to the caller.
pub(crate) fn collect_inventory_listings<'a, S, List>(
    start: S, all: &'a String, groups: &'a BTreeMap<String, String>, list: &List,
) -> (out: Listings<S>)
    where List: Fn(S, &'a String, bool) -> (S, Result<TestNames, String>),
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_wf(groups),
        inventory_listing_steps(start, all, groups, *list),
    ensures inventory_listings_result(start, all, groups, *list, out),
{
    let complete_step = list(start, all, false);
    assert(list.ensures((start, all, false), complete_step));
    let (state, complete) = complete_step;
    let complete = complete?;
    let ignored_step = list(state, all, true);
    assert(list.ensures((state, all, true), ignored_step));
    let (state, ignored) = ignored_step;
    let ignored = ignored?;
    let grouped = collect_group_listings(state, groups, list);
    assert(collected_group_listings(groups, state, *list, grouped));
    let (state, groups) = grouped?;
    Ok((state, complete, ignored, groups))
}

/// Return a successful summary only after admitting and writing the same report inputs.
pub(crate) fn complete_inventory_report<S, T, Check, Write, Summary>(
    state: &S, config: &[u8], projects: &[u8], complete: &BTreeSet<String>,
    ignored: &BTreeSet<String>, groups: &BTreeMap<String, BTreeSet<String>>,
    check: Check, write: Write, summary: Summary,
) -> (out: Result<T, String>)
    where Check: FnOnce(&BTreeSet<String>, &BTreeSet<String>, &BTreeMap<String, BTreeSet<String>>) -> Result<(), String>,
        Write: FnOnce(&S, &[u8], &[u8], &BTreeSet<String>, &BTreeMap<String, BTreeSet<String>>) -> Result<(), String>,
        Summary: FnOnce(&BTreeSet<String>, &BTreeMap<String, BTreeSet<String>>) -> T,
    requires
        check.requires((complete, ignored, groups)),
        check.ensures((complete, ignored, groups), Ok(()))
            ==> write.requires((state, config, projects, complete, groups)),
        check.ensures((complete, ignored, groups), Ok(()))
            && write.ensures((state, config, projects, complete, groups), Ok(()))
            ==> summary.requires((complete, groups)),
    ensures
        exists|checked: Result<(), String>| #[trigger] check.ensures((complete, ignored, groups), checked)
            && match checked {
                Err(error) => out == Err(error),
                Ok(()) => exists|written: Result<(), String>|
                    #[trigger] write.ensures((state, config, projects, complete, groups), written)
                    && match written {
                        Err(error) => out == Err(error),
                        Ok(()) => out matches Ok(value) && summary.ensures((complete, groups), value),
                    },
            },
{
    let checked = check(complete, ignored, groups);
    assert(check.ensures((complete, ignored, groups), checked));
    checked?;
    let written = write(state, config, projects, complete, groups);
    assert(write.ensures((state, config, projects, complete, groups), written));
    written?;
    Ok(summary(complete, groups))
}

/// Only a complete collection may reach the partition and report stage.
pub(crate) fn collect_inventory<'a, S, T, List, Finish>(
    start: S, all: &'a String, groups: &'a BTreeMap<String, String>, list: &List, finish: Finish,
) -> (out: Result<T, String>)
    where List: Fn(S, &'a String, bool) -> (S, Result<TestNames, String>),
        Finish: FnOnce(S, TestNames, TestNames, GroupListings) -> Result<T, String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_wf(groups),
        inventory_listing_steps(start, all, groups, *list),
        forall|state: S, complete: TestNames, ignored: TestNames, observed: GroupListings|
            #[trigger] inventory_listings_result(start, all, groups, *list, Ok((state, complete, ignored, observed)))
            ==> finish.requires((state, complete, ignored, observed)),
    ensures
        exists|listed: Listings<S>| #[trigger] inventory_listings_result(start, all, groups, *list, listed)
            && match listed {
                Err(error) => out == Err(error),
                Ok((state, complete, ignored, observed)) =>
                    finish.ensures((state, complete, ignored, observed), out),
            },
{
    let listed = collect_inventory_listings(start, all, groups, list);
    assert(inventory_listings_result(start, all, groups, *list, listed));
    let (state, complete, ignored, observed) = listed?;
    finish(state, complete, ignored, observed)
}

pub(crate) fn required_inventory_string(text: Option<&str>) -> (out: Result<&str, &'static str>)
    ensures out == match text {
        Some(value) => Ok(value),
        None => Err("inventory string field missing"),
    },
{
    match text {
        Some(value) => Ok(value),
        None => Err("inventory string field missing"),
    }
}

/// Keep the original Cargo name unless its last suffix is a lowercase hex hash.
pub(crate) fn listing_binary_name<'a>(name: &'a str, suffix: Option<(&'a str, &str)>)
    -> (normalized: &'a str)
    ensures normalized == match suffix {
        Some((prefix, hash)) if binary_hash_suffix(hash.spec_bytes()) => prefix,
        _ => name,
    },
{
    match suffix {
        Some((prefix, hash)) if valid_binary_hash_suffix(hash.as_bytes()) => prefix,
        _ => name,
    }
}

pub(crate) enum ListingRow<'a> {
    Test(&'a str),
    Suite(usize, usize),
    Empty,
    Unexpected,
}

/// A test name takes precedence over interpreting a suite summary.
pub(crate) fn listing_row<'a, F: FnOnce() -> Option<(usize, usize)>>(
    name: Option<&'a str>, blank: bool, counts: F,
) -> (row: ListingRow<'a>)
    requires name is None ==> counts.requires(()),
    ensures match name {
        Some(name) => row == ListingRow::Test(name),
        None => exists|observed: Option<(usize, usize)>| #[trigger] counts.ensures((), observed)
            && row == match observed {
                Some((tests, benches)) => ListingRow::Suite(tests, benches),
                None => if blank { ListingRow::Empty } else { ListingRow::Unexpected },
            },
    },
{
    if let Some(name) = name { return ListingRow::Test(name); }
    let observed = counts();
    assert(counts.ensures((), observed));
    match observed {
        Some((tests, benches)) => ListingRow::Suite(tests, benches),
        None if blank => ListingRow::Empty,
        None => ListingRow::Unexpected,
    }
}

pub(crate) open spec fn listing_marker_at(bytes: Seq<u8>, marker: Seq<u8>, at: int) -> bool {
    0 <= at && at + marker.len() <= bytes.len()
        && bytes.subrange(at, at + marker.len()) == marker
}

fn listing_marker_matches(bytes: &[u8], marker: &[u8], at: usize) -> (matches: bool)
    requires at <= bytes@.len(), marker@.len() <= bytes@.len() - at,
    ensures matches == listing_marker_at(bytes@, marker@, at as int),
{
    let mut i = 0usize;
    while i < marker.len()
        invariant
            at <= bytes.len(), marker.len() <= bytes.len() - at, i <= marker.len(),
            forall|j: int| 0 <= j < i ==> bytes@[at as int + j] == marker@[j],
        decreases marker.len() - i,
    {
        assert(at as int + i < bytes.len());
        if bytes[at + i] != marker[i] {
            assert(bytes@.subrange(at as int, at + marker@.len())[i as int] != marker@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(bytes@.subrange(at as int, at + marker@.len()) =~= marker@);
    true
}

fn find_listing_marker(bytes: &[u8], marker: &[u8]) -> (position: Option<usize>)
    requires marker@.len() > 0,
    ensures match position {
        Some(at) => listing_marker_at(bytes@, marker@, at as int)
            && forall|i: int| 0 <= i < at ==> !listing_marker_at(bytes@, marker@, i),
        None => forall|i: int| 0 <= i ==> !listing_marker_at(bytes@, marker@, i),
    },
{
    if marker.len() > bytes.len() { return None; }
    let limit = bytes.len() - marker.len();
    let mut at = 0usize;
    while at <= limit
        invariant
            marker.len() > 0, limit == bytes.len() - marker.len(), limit < bytes.len(), at <= limit + 1,
            forall|i: int| 0 <= i < at ==> !listing_marker_at(bytes@, marker@, i),
        decreases limit + 1 - at,
    {
        if listing_marker_matches(bytes, marker, at) { return Some(at); }
        at += 1;
    }
    None
}

fn last_listing_byte(bytes: &[u8], start: usize, target: u8) -> (position: Option<usize>)
    requires start <= bytes@.len(),
    ensures match position {
        Some(at) => start <= at < bytes@.len() && bytes@[at as int] == target
            && forall|i: int| at < i < bytes@.len() ==> bytes@[i] != target,
        None => forall|i: int| start <= i < bytes@.len() ==> bytes@[i] != target,
    },
{
    let mut end = bytes.len();
    while end > start
        invariant
            start <= end <= bytes@.len(),
            forall|i: int| end <= i < bytes@.len() ==> bytes@[i] != target,
        decreases end - start,
    {
        end -= 1;
        if bytes[end] == target { return Some(end); }
    }
    None
}

proof fn ascii_listing_boundary(text: &str, at: int)
    requires 0 <= at < text.spec_bytes().len(), text.spec_bytes()[at] < 128,
    ensures is_char_boundary(text.spec_bytes(), at),
{
    encode_utf8_valid_utf8(text@);
    is_char_boundary_iff_not_is_continuation_byte(text.spec_bytes(), at);
}

fn after_listing_delimiter(text: &str, at: usize) -> (tail: &str)
    requires 0 <= at < text.spec_bytes().len(), text.spec_bytes()[at as int] < 128,
    ensures tail.spec_bytes() == text.spec_bytes().subrange(at + 1, text.spec_bytes().len() as int),
{
    let bytes = text.as_bytes();
    proof { ascii_listing_boundary(text, at as int); }
    let (_, delimiter) = text.split_at(at);
    proof {
        let d = delimiter.spec_bytes();
        encode_utf8_valid_utf8(delimiter@);
        assert(d[0] == bytes@[at as int]);
        assert(length_of_first_scalar(d) == 1);
        reveal_with_fuel(is_char_boundary, 2);
        assert(is_char_boundary(d, 1));
    }
    let (_, tail) = delimiter.split_at(1);
    assert(tail.spec_bytes() =~= text.spec_bytes().subrange(at + 1, text.spec_bytes().len() as int));
    tail
}

pub(crate) open spec fn listing_line_step(input: &str, line: &str, rest: &str) -> bool {
    let bytes = input.spec_bytes();
    bytes.len() > 0 &&
    if exists|i: int| 0 <= i < bytes.len() && bytes[i] == 10u8 {
        exists|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] == 10u8
            && (forall|j: int| 0 <= j < i ==> bytes[j] != 10u8)
            && line.spec_bytes() == bytes.subrange(0, if i > 0 && bytes[i-1] == 13u8 { i-1 } else { i })
            && rest.spec_bytes() == bytes.subrange(i + 1, bytes.len() as int)
    } else {
        line == input && rest.spec_bytes().len() == 0
    }
}

fn first_listing_newline(bytes: &[u8]) -> (position: Option<usize>)
    ensures match position {
        Some(at) => at < bytes.len() && bytes@[at as int] == 10u8
            && forall|i: int| 0 <= i < at ==> bytes@[i] != 10u8,
        None => forall|i: int| 0 <= i < bytes.len() ==> bytes@[i] != 10u8,
    },
{
    let mut at = 0usize;
    while at < bytes.len()
        invariant
            at <= bytes.len(),
            forall|i: int| 0 <= i < at ==> bytes@[i] != 10u8,
        decreases bytes.len() - at,
    {
        if bytes[at] == b'\n' { return Some(at); }
        at += 1;
    }
    None
}

/// Match Rust lines: a CR is removed only as part of a CRLF separator.
pub(crate) fn next_inventory_line(input: &str) -> (out: Option<(&str, &str)>)
    ensures match out {
        Some((line, rest)) => listing_line_step(input, line, rest)
            && rest.spec_bytes().len() < input.spec_bytes().len(),
        None => input.spec_bytes().len() == 0,
    },
{
    let bytes = input.as_bytes();
    if bytes.is_empty() { return None; }
    let Some(newline) = first_listing_newline(bytes) else {
        proof { reveal_strlit(""); }
        assert("".spec_bytes() =~= Seq::<u8>::empty());
        assert(listing_line_step(input, input, ""));
        return Some((input, ""));
    };
    let end = if newline > 0 && bytes[newline - 1] == b'\r' { newline - 1 } else { newline };
    proof { ascii_listing_boundary(input, end as int); }
    let (line, _) = input.split_at(end);
    let rest = after_listing_delimiter(input, newline);
    assert(listing_line_step(input, line, rest));
    Some((line, rest))
}

pub(crate) open spec fn cargo_running_marker() -> Seq<u8> {
    "Running ".spec_bytes()
}

pub(crate) open spec fn first_cargo_running(bytes: Seq<u8>, first: int) -> bool {
    listing_marker_at(bytes, cargo_running_marker(), first)
        && forall|i: int| 0 <= i < first ==> !listing_marker_at(bytes, cargo_running_marker(), i)
}

pub(crate) open spec fn cargo_path_open(bytes: Seq<u8>, first: int, open: int) -> bool {
    first + cargo_running_marker().len() <= open < bytes.len() - 1
        && bytes[open] == 40u8 && bytes.last() == 41u8
        && forall|i: int| open < i < bytes.len() ==> bytes[i] != 40u8
}

pub(crate) open spec fn cargo_path_observation(line: &str, output: Result<Option<&str>, &'static str>) -> bool {
    let bytes = line.spec_bytes();
    match output {
        Ok(None) => forall|i: int| 0 <= i ==> !listing_marker_at(bytes, cargo_running_marker(), i),
        Ok(Some(path)) => exists|first: int, open: int| first_cargo_running(bytes, first)
            && cargo_path_open(bytes, first, open)
            && path.spec_bytes() == bytes.subrange(open + 1, bytes.len() - 1),
        Err(error) => error@ == "malformed listing executable"@
            && exists|first: int| first_cargo_running(bytes, first)
                && forall|open: int| !cargo_path_open(bytes, first, open),
    }
}

pub(crate) fn cargo_listing_path(line: &str) -> (path: Result<Option<&str>, &'static str>)
    ensures cargo_path_observation(line, path),
{
    let bytes = line.as_bytes();
    let marker = "Running ".as_bytes();
    proof { reveal_strlit("Running "); }
    assert(marker.len() > 0);
    let Some(first) = find_listing_marker(bytes, marker) else { return Ok(None); };
    assert(first_cargo_running(bytes@, first as int));
    assert(first as int + marker.len() <= bytes.len());
    let Some(open) = last_listing_byte(bytes, first + marker.len(), b'(') else {
        assert forall|i: int| !cargo_path_open(bytes@, first as int, i) by {};
        return Err("malformed listing executable");
    };
    let end = bytes.len() - 1;
    assert(bytes@.last() == bytes@[end as int]);
    if bytes[end] != b')' {
        assert forall|i: int| !cargo_path_open(bytes@, first as int, i) by {};
        return Err("malformed listing executable");
    }
    assert(open < end);
    assert(cargo_path_open(bytes@, first as int, open as int));
    proof { ascii_listing_boundary(line, end as int); }
    let (prefix, _) = line.split_at(end);
    let path = after_listing_delimiter(prefix, open);
    assert(path.spec_bytes() =~= bytes@.subrange(open + 1, end as int));
    Ok(Some(path))
}

pub(crate) open spec fn cargo_listing_name(full: &str, normalized: &str) -> bool {
    let bytes = full.spec_bytes();
    if exists|end: int| 0 <= end < bytes.len() && #[trigger] bytes[end] == 45u8
        && (forall|i: int| end < i < bytes.len() ==> bytes[i] != 45u8)
        && binary_hash_suffix(bytes.subrange(end + 1, bytes.len() as int)) {
        exists|end: int| 0 <= end < bytes.len() && #[trigger] bytes[end] == 45u8
            && (forall|i: int| end < i < bytes.len() ==> bytes[i] != 45u8)
            && binary_hash_suffix(bytes.subrange(end + 1, bytes.len() as int))
            && normalized.spec_bytes() == bytes.subrange(0, end)
    } else {
        normalized == full
    }
}

pub(crate) fn normalize_cargo_listing_name(full: &str) -> (normalized: &str)
    ensures cargo_listing_name(full, normalized),
{
    let bytes = full.as_bytes();
    let Some(dash) = last_listing_byte(bytes, 0, b'-') else { return full; };
    proof { ascii_listing_boundary(full, dash as int); }
    let (name, _) = full.split_at(dash);
    let suffix = after_listing_delimiter(full, dash);
    let normalized = listing_binary_name(full, Some((name, suffix)));
    assert(cargo_listing_name(full, normalized)) by {
        if !binary_hash_suffix(suffix.spec_bytes()) {
            assert forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes@[i] == 45u8
                && (forall|j: int| i < j < bytes.len() ==> bytes@[j] != 45u8)
                implies !binary_hash_suffix(bytes@.subrange(i + 1, bytes.len() as int)) by {
                assert(i == dash);
            }
        }
    }
    normalized
}

#[verifier::prophetic]
pub(crate) open spec fn cargo_listing_step<'a, Base>(
    names: Seq<String>, line: &'a str, basename: &Base, out: Result<Vec<String>, String>,
) -> bool
    where Base: Fn(&'a str) -> Option<&'a str>,
{
    exists|path: Result<Option<&'a str>, &'static str>| #[trigger] cargo_path_observation(line, path)
        && match path {
            Err(error) => out matches Err(message) && message@ == error@,
            Ok(None) => out matches Ok(after) && after@ == names,
            Ok(Some(path)) => exists|raw: Option<&'a str>| #[trigger] basename.ensures((path,), raw)
                && match raw {
                    None => out matches Err(message) && message@ == "malformed listing executable"@,
                    Some(full) => out matches Ok(after) && after@.len() == names.len() + 1
                        && after@.drop_last() =~= names
                        && exists|name: &str| cargo_listing_name(full, name) && after@.last()@ == name@,
                },
        }
}

pub(crate) fn append_cargo_listing_name<'a, Base>(
    mut names: Vec<String>, line: &'a str, basename: &Base,
) -> (out: Result<Vec<String>, String>)
    where Base: Fn(&'a str) -> Option<&'a str>,
    requires forall|path: &'a str| #[trigger] basename.requires((path,)),
    ensures cargo_listing_step(names@, line, basename, out),
{
    let ghost before = names@;
    let path = cargo_listing_path(line);
    assert(cargo_path_observation(line, path));
    match path {
        Err(error) => Err(String::from_str(error)),
        Ok(None) => Ok(names),
        Ok(Some(path)) => {
            let full = basename(path);
            assert(basename.ensures((path,), full));
            let Some(full) = full else { return Err(String::from_str("malformed listing executable")); };
            let name = normalize_cargo_listing_name(full);
            names.push(name.to_owned());
            assert(names@.drop_last() =~= before);
            assert(names@.last()@ == name@);
            Ok(names)
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn listing_fold_prefix<'a, S, E, Step>(
    input: &'a str, initial: S, step: &Step,
    remainders: Seq<&'a str>, lines: Seq<&'a str>, states: Seq<S>,
) -> bool
    where Step: Fn(S, &'a str) -> Result<S, E>,
{
    remainders.len() == lines.len() + 1 && states.len() == remainders.len()
        && remainders[0] == input && states[0] == initial
        && forall|i: int| 0 <= i < lines.len() ==>
            (#[trigger] listing_line_step(remainders[i], lines[i], remainders[i + 1])
            && step.ensures((states[i], lines[i]), Ok(states[i + 1])))
}

#[verifier::prophetic]
pub(crate) open spec fn listing_fold_result<'a, S, E, Step>(
    input: &'a str, initial: S, step: &Step, output: Result<S, E>,
) -> bool
    where Step: Fn(S, &'a str) -> Result<S, E>,
{
    exists|remainders: Seq<&'a str>, lines: Seq<&'a str>, states: Seq<S>|
        #[trigger] listing_fold_prefix(input, initial, step, remainders, lines, states)
        && match output {
            Ok(final_state) => remainders.last().spec_bytes().len() == 0 && final_state == states.last(),
            Err(error) => exists|line: &'a str, rest: &'a str|
                #[trigger] listing_line_step(remainders.last(), line, rest)
                && step.ensures((states.last(), line), Err(error)),
        }
}

/// Consume each actual row once and keep the error from the first failed row.
pub(crate) fn fold_inventory_lines<'a, S, E, Step>(
    input: &'a str, initial: S, step: &Step,
) -> (output: Result<S, E>)
    where Step: Fn(S, &'a str) -> Result<S, E>,
    requires forall|s: S, line: &'a str| #[trigger] step.requires((s, line)),
    ensures listing_fold_result(input, initial, step, output),
{
    let mut remaining = input;
    let mut state = initial;
    let ghost mut remainders = seq![input];
    let ghost mut lines = Seq::<&'a str>::empty();
    let ghost mut states = seq![initial];
    loop
        invariant
            listing_fold_prefix(input, initial, step, remainders, lines, states),
            remaining == remainders.last(), state == states.last(),
            forall|s: S, line: &'a str| #[trigger] step.requires((s, line)),
        decreases remaining.spec_bytes().len(),
    {
        let Some((line, rest)) = next_inventory_line(remaining) else {
            return Ok(state);
        };
        let next = step(state, line);
        assert(step.ensures((states.last(), line), next));
        match next {
            Err(error) => return Err(error),
            Ok(next_state) => {
                proof {
                    let n = lines.len() as int;
                    let more_lines = lines.push(line);
                    let more_remainders = remainders.push(rest);
                    let more_states = states.push(next_state);
                    assert forall|i: int| 0 <= i < more_lines.len() implies
                        #[trigger] listing_line_step(more_remainders[i], more_lines[i], more_remainders[i+1])
                        && step.ensures((more_states[i], more_lines[i]), Ok(more_states[i+1])) by {
                        if i < n {
                            assert(listing_line_step(remainders[i], lines[i], remainders[i+1]));
                            assert(step.ensures((states[i], lines[i]), Ok(states[i+1])));
                        } else {
                            assert(more_remainders[i] == remaining);
                            assert(more_states[i] == states.last());
                        }
                    }
                    assert(listing_fold_prefix(input, initial, step, more_remainders, more_lines, more_states));
                    remainders = more_remainders;
                    lines = more_lines;
                    states = more_states;
                }
                state = next_state;
                remaining = rest;
            },
        }
    }
}

/// Compare the observed Cargo names before evaluating any libtest stdout.
pub(crate) fn listing_for_cargo_names<'a, T, Parse, Describe>(
    observed: &[String], expected: &'a [String], parse: Parse, describe: Describe,
) -> (out: Result<T, String>)
    where Parse: FnOnce(&'a [String]) -> Result<T, String>,
        Describe: FnOnce(&[String]) -> String,
    requires
        same_names(observed@, expected@) ==> parse.requires((expected,)),
        !same_names(observed@, expected@) ==> describe.requires((observed,)),
    ensures
        if same_names(observed@, expected@) { parse.ensures((expected,), out) }
        else { out matches Err(error) && describe.ensures((observed,), error) },
{
    if same_name_sequence(observed, expected) {
        parse(expected)
    } else {
        Err(describe(observed))
    }
}

pub(crate) open spec fn listing_suffix(line: &str, suffix: &str, prefix: Option<&str>) -> bool {
    let bytes = line.spec_bytes();
    let token = suffix.spec_bytes();
    let end = bytes.len() - token.len();
    if listing_marker_at(bytes, token, end) {
        prefix matches Some(prefix) && prefix.spec_bytes() == bytes.subrange(0, end)
    } else {
        prefix is None
    }
}

fn strip_listing_suffix<'a>(line: &'a str, suffix: &str) -> (prefix: Option<&'a str>)
    requires suffix.spec_bytes().len() > 0, suffix.spec_bytes()[0] < 128,
    ensures listing_suffix(line, suffix, prefix),
{
    let bytes = line.as_bytes();
    let token = suffix.as_bytes();
    if token.len() > bytes.len() { return None; }
    let end = bytes.len() - token.len();
    if !listing_marker_matches(bytes, token, end) { return None; }
    proof {
        assert(bytes@[end as int] == token@[0]);
        ascii_listing_boundary(line, end as int);
    }
    let (prefix, _) = line.split_at(end);
    Some(prefix)
}

pub(crate) open spec fn listing_count_fields(line: &str, fields: Option<(&str, &str)>) -> bool {
    let bytes = line.spec_bytes();
    let separator = ", ".spec_bytes();
    match fields {
        Some((tests, benches)) => exists|i: int| #[trigger] listing_marker_at(bytes, separator, i)
            && (forall|j: int| 0 <= j < i ==> !listing_marker_at(bytes, separator, j))
            && tests.spec_bytes() == bytes.subrange(0, i)
            && benches.spec_bytes() == bytes.subrange(i + separator.len(), bytes.len() as int),
        None => forall|i: int| 0 <= i ==> !listing_marker_at(bytes, separator, i),
    }
}

fn split_listing_counts(line: &str) -> (fields: Option<(&str, &str)>)
    ensures listing_count_fields(line, fields),
{
    let bytes = line.as_bytes();
    let sep = ", ".as_bytes();
    proof {
        reveal_strlit(", ");
        vstd::string::is_ascii_spec_bytes(", ");
        assert(sep@ =~= seq![44u8, 32u8]);
    }
    let Some(comma) = find_listing_marker(bytes, sep) else { return None; };
    assert(bytes@.subrange(comma as int, comma + 2) =~= sep@);
    assert(bytes@[comma as int] == b',');
    proof { ascii_listing_boundary(line, comma as int); }
    let (tests, _) = line.split_at(comma);
    let space = after_listing_delimiter(line, comma);
    assert(bytes@[comma + 1] == b' ');
    assert(space.spec_bytes()[0] == b' ');
    let benches = after_listing_delimiter(space, 0);
    assert(benches.spec_bytes() =~= bytes@.subrange(comma + 2, bytes.len() as int));
    Some((tests, benches))
}

pub(crate) open spec fn libtest_number_field(text: &str, singular: &str, plural: &str,
    field: Option<&str>) -> bool {
    listing_suffix(text, singular, field) && field is Some
        || (listing_suffix(text, singular, None) && listing_suffix(text, plural, field))
}

fn strip_libtest_quantity<'a>(text: &'a str, singular: &str, plural: &str) -> (field: Option<&'a str>)
    requires
        singular.spec_bytes().len() > 0, singular.spec_bytes()[0] < 128,
        plural.spec_bytes().len() > 0, plural.spec_bytes()[0] < 128,
    ensures libtest_number_field(text, singular, plural, field),
{
    match strip_listing_suffix(text, singular) {
        Some(number) => Some(number),
        None => strip_listing_suffix(text, plural),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn libtest_count_result<Number>(
    line: &str, number: &Number, counts: Option<(usize, usize)>,
) -> bool
    where Number: Fn(&str) -> Option<usize>,
{
    exists|fields: Option<(&str, &str)>| #[trigger] listing_count_fields(line, fields)
        && match fields {
            None => counts is None,
            Some((tests, benches)) =>
                exists|field: Option<&str>| #[trigger] libtest_number_field(tests, " test", " tests", field)
                    && match field {
                        None => counts is None,
                        Some(test_digits) => exists|parsed: Option<usize>| #[trigger] number.ensures((test_digits,), parsed)
                            && match parsed {
                                None => counts is None,
                                Some(test_count) => exists|field: Option<&str>|
                                    #[trigger] libtest_number_field(benches, " benchmark", " benchmarks", field)
                                    && match field {
                                        None => counts is None,
                                        Some(bench_digits) => exists|parsed: Option<usize>|
                                            #[trigger] number.ensures((bench_digits,), parsed)
                                            && counts == match parsed {
                                                None => None,
                                                Some(bench_count) => Some((test_count, bench_count)),
                                            },
                                    },
                            },
                    },
        }
}

fn libtest_counts<Number>(line: &str, number: &Number) -> (counts: Option<(usize, usize)>)
    where Number: Fn(&str) -> Option<usize>,
    requires forall|text: &str| #[trigger] number.requires((text,)),
    ensures libtest_count_result(line, number, counts),
{
    proof {
        reveal_strlit(" test");
        reveal_strlit(" tests");
        reveal_strlit(" benchmark");
        reveal_strlit(" benchmarks");
        vstd::string::is_ascii_spec_bytes(" test");
        vstd::string::is_ascii_spec_bytes(" tests");
        vstd::string::is_ascii_spec_bytes(" benchmark");
        vstd::string::is_ascii_spec_bytes(" benchmarks");
    }
    let fields = split_listing_counts(line);
    assert(listing_count_fields(line, fields));
    let (tests, benches) = fields?;
    let test_digits = strip_libtest_quantity(tests, " test", " tests");
    assert(libtest_number_field(tests, " test", " tests", test_digits));
    let test_digits = test_digits?;
    let test_count = number(test_digits);
    assert(number.ensures((test_digits,), test_count));
    let test_count = test_count?;
    let bench_digits = strip_libtest_quantity(benches, " benchmark", " benchmarks");
    assert(libtest_number_field(benches, " benchmark", " benchmarks", bench_digits));
    let bench_digits = bench_digits?;
    let bench_count = number(bench_digits);
    assert(number.ensures((bench_digits,), bench_count));
    Some((test_count, bench_count?))
}

pub(crate) fn observed_libtest_row<'a, Number>(line: &'a str, blank: bool, number: &Number)
    -> (row: ListingRow<'a>)
    where Number: Fn(&str) -> Option<usize>,
    requires forall|text: &str| #[trigger] number.requires((text,)),
    ensures exists|name: Option<&'a str>| #[trigger] listing_suffix(line, ": test", name)
        && match name {
            Some(name) => row == ListingRow::Test(name),
            None => exists|counts: Option<(usize, usize)>| #[trigger] libtest_count_result(line, number, counts)
                && row == match counts {
                    Some((tests, benches)) => ListingRow::Suite(tests, benches),
                    None => if blank { ListingRow::Empty } else { ListingRow::Unexpected },
                },
        },
{
    proof {
        reveal_strlit(": test");
        vstd::string::is_ascii_spec_bytes(": test");
    }
    let name = strip_listing_suffix(line, ": test");
    assert(listing_suffix(line, ": test", name));
    listing_row(name, blank, || -> (out: Option<(usize, usize)>)
        ensures libtest_count_result(line, number, out),
        { libtest_counts(line, number) })
}

pub(crate) struct LibtestListing<'a> {
    pub(crate) pending: Vec<&'a str>,
    pub(crate) suites: Vec<Vec<&'a str>>,
}

pub(crate) open spec fn libtest_test_names(names: Seq<&str>) -> Set<Seq<char>> {
    names.map_values(|name: &str| name@).to_set()
}

fn libtest_distinct_count<'a>(names: &[&'a str]) -> (count: usize)
    requires vstd::laws_cmp::obeys_cmp::<&'a str>(),
    ensures count as nat == libtest_test_names(names@).len(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&'a str>());
    }
    let mut distinct = BTreeSet::new();
    let mut position = 0usize;
    assert(names@.take(0) =~= Seq::<&str>::empty());
    assert(libtest_test_names(names@.take(0)) =~= Set::<Seq<char>>::empty());
    while position < names.len()
        invariant
            position <= names.len(),
            btree_set_inv(&distinct),
            vstd::laws_cmp::obeys_cmp::<&'a str>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<&'a str>(),
            distinct.deep_view() == libtest_test_names(names@.take(position as int)),
        decreases names.len() - position,
    {
        let name = names[position];
        distinct.insert(name);
        proof {
            let prefix = names@.take(position as int);
            let next = names@.take(position as int + 1);
            names@.lemma_take_succ_push(position as int);
            assert(next =~= prefix.push(name));
            prefix.lemma_push_map_commute(|item: &str| item@, name);
            prefix.map_values(|item: &str| item@).lemma_push_to_set_commute(name@);
            assert(libtest_test_names(next) =~= libtest_test_names(prefix).insert(name@));
        }
        position += 1;
    }
    assert(names@.take(position as int) =~= names@);
    proof { member_count(&distinct); }
    distinct.len()
}

/// The two indices describe a prefix of the flattened, qualified listing.
pub(crate) open spec fn libtest_members_prefix(
    suites: Seq<Vec<&str>>, binaries: Seq<String>, suite: int, name: int,
) -> vstd::iset::ISet<Seq<char>> {
    vstd::iset::ISet::new(|member: Seq<char>| exists|i: int, j: int|
        #![trigger suites[i]@[j]]
        0 <= i < suites.len() && i < binaries.len()
            && 0 <= j < suites[i]@.len() && (i < suite || (i == suite && j < name))
            && member == binaries[i]@ + "::"@ + suites[i]@[j]@)
}

proof fn libtest_prefix_add(suites: Seq<Vec<&str>>, binaries: Seq<String>, suite: int, name: int)
    requires
        0 <= suite < suites.len(), suite < binaries.len(), 0 <= name < suites[suite]@.len(),
    ensures
        libtest_members_prefix(suites, binaries, suite, name + 1)
            =~= libtest_members_prefix(suites, binaries, suite, name)
                .insert(binaries[suite]@ + "::"@ + suites[suite]@[name]@),
{
    let before = libtest_members_prefix(suites, binaries, suite, name);
    let after = libtest_members_prefix(suites, binaries, suite, name + 1);
    let added = binaries[suite]@ + "::"@ + suites[suite]@[name]@;
    assert(after.contains(added));
    assert forall|member: Seq<char>| after.contains(member)
        implies before.insert(added).contains(member) by {
        let (i, j) = choose|i: int, j: int|
            #![trigger suites[i]@[j]]
            0 <= i < suites.len() && i < binaries.len() && 0 <= j < suites[i]@.len()
                && (i < suite || (i == suite && j < name + 1))
                && member == binaries[i]@ + "::"@ + suites[i]@[j]@;
        if i == suite && j == name {
            assert(member == added);
        } else {
            assert(i < suite || (i == suite && j < name));
            assert(before.contains(member));
        }
    }
    assert forall|member: Seq<char>| before.insert(added).contains(member)
        implies after.contains(member) by {
        if member == added {
            assert(after.contains(member));
        } else {
            let (i, j) = choose|i: int, j: int|
                #![trigger suites[i]@[j]]
                0 <= i < suites.len() && i < binaries.len() && 0 <= j < suites[i]@.len()
                    && (i < suite || (i == suite && j < name))
                    && member == binaries[i]@ + "::"@ + suites[i]@[j]@;
            assert(i < suite || (i == suite && j < name + 1));
            assert(after.contains(member));
        }
    }
}

proof fn libtest_prefix_close(suites: Seq<Vec<&str>>, binaries: Seq<String>, suite: int)
    requires 0 <= suite < suites.len(),
    ensures
        libtest_members_prefix(suites, binaries, suite + 1, 0)
            =~= libtest_members_prefix(suites, binaries, suite, suites[suite]@.len() as int),
{
    let end = suites[suite]@.len() as int;
    let before = libtest_members_prefix(suites, binaries, suite, end);
    let after = libtest_members_prefix(suites, binaries, suite + 1, 0);
    assert forall|member: Seq<char>| before.contains(member) implies after.contains(member) by {
        let (i, j) = choose|i: int, j: int|
            #![trigger suites[i]@[j]]
            0 <= i < suites.len() && i < binaries.len() && 0 <= j < suites[i]@.len()
                && (i < suite || (i == suite && j < end))
                && member == binaries[i]@ + "::"@ + suites[i]@[j]@;
        assert(i < suite + 1);
        assert(after.contains(member));
    }
    assert forall|member: Seq<char>| after.contains(member) implies before.contains(member) by {
        let (i, j) = choose|i: int, j: int|
            #![trigger suites[i]@[j]]
            0 <= i < suites.len() && i < binaries.len() && 0 <= j < suites[i]@.len()
                && (i < suite + 1 || (i == suite + 1 && j < 0))
                && member == binaries[i]@ + "::"@ + suites[i]@[j]@;
        assert(i < suite || (i == suite && j < end));
        assert(before.contains(member));
    }
}

impl<'a> LibtestListing<'a> {
    pub(crate) open spec fn pending_names(self) -> Seq<&'a str> {
        self.pending@
    }

    pub(crate) open spec fn closed_suites(self) -> Seq<Vec<&'a str>> {
        self.suites@
    }

    pub(crate) fn new() -> (state: Self)
        ensures state.pending_names().len() == 0, state.closed_suites().len() == 0,
    {
        Self { pending: Vec::new(), suites: Vec::new() }
    }

    /// A summary closes the current suite. Earlier rows cannot be reconsidered.
    pub(crate) fn accept(self, line: &str, row: ListingRow<'a>) -> (out: Result<Self, String>)
        requires vstd::laws_cmp::obeys_cmp::<&'a str>(),
        ensures match row {
            ListingRow::Test(name) => out matches Ok(state)
                && state.pending_names() == self.pending_names().push(name)
                && state.closed_suites() == self.closed_suites(),
            ListingRow::Suite(tests, benches) =>
                if suite_counts_valid(tests as nat, benches as nat, self.pending_names().len(),
                    libtest_test_names(self.pending_names()).len()) {
                    out matches Ok(state) && state.pending_names().len() == 0
                        && state.closed_suites().len() == self.closed_suites().len() + 1
                        && state.closed_suites().drop_last() =~= self.closed_suites()
                        && state.closed_suites().last()@ == self.pending_names()
                } else {
                    out matches Err(error) && error@ == "malformed/duplicate libtest listing"@
                },
            ListingRow::Empty => out == Ok(self),
            ListingRow::Unexpected => out matches Err(error)
                && error@ == "unexpected libtest listing: "@ + line@,
        },
    {
        match row {
            ListingRow::Test(name) => {
                let mut state = self;
                state.pending.push(name);
                Ok(state)
            },
            ListingRow::Suite(tests, benches) => {
                let ghost closed = self.closed_suites();
                let Self { pending, mut suites } = self;
                let count = libtest_distinct_count(pending.as_slice());
                if !valid_suite_counts(tests, benches, pending.len(), count) {
                    return Err(String::from_str("malformed/duplicate libtest listing"));
                }
                let ghost accepted = pending@;
                suites.push(pending);
                assert(suites@.drop_last() =~= closed);
                assert(suites@.last()@ =~= accepted);
                Ok(Self { pending: Vec::new(), suites })
            },
            ListingRow::Empty => Ok(self),
            ListingRow::Unexpected => Err(String::from_str("unexpected libtest listing: ").concat(line)),
        }
    }

    /// Every closed suite belongs to the binary at the same position.
    pub(crate) fn finish(self, binaries: &[String]) -> (out: Result<BTreeSet<String>, String>)
        requires vstd::laws_cmp::obeys_cmp::<String>(),
        ensures
            if complete_listing(self.pending_names().len() == 0, self.closed_suites().len(),
                binaries@.len()) {
                out matches Ok(names) && btree_set_inv(&names) && names.deep_view().to_iset() ==
                    libtest_members_prefix(self.closed_suites(), binaries@,
                        self.closed_suites().len() as int, 0)
            } else {
                out matches Err(error) && error@ == "incomplete libtest listing"@
            },
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        proof { string_comparison_uses_text(); }
        let Self { pending, suites } = self;
        if !valid_complete_listing(pending.is_empty(), suites.len(), binaries.len()) {
            return Err(String::from_str("incomplete libtest listing"));
        }
        let mut members = BTreeSet::new();
        let mut suite = 0usize;
        assert(libtest_members_prefix(suites@, binaries@, 0, 0)
            =~= Set::<Seq<char>>::empty().to_iset());
        while suite < suites.len()
            invariant
                suite <= suites.len(), suites.len() == binaries.len(),
                btree_set_inv(&members),
                vstd::laws_cmp::obeys_cmp::<String>(),
                vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
                members.deep_view().to_iset() == libtest_members_prefix(suites@, binaries@, suite as int, 0),
            decreases suites.len() - suite,
        {
            let binary = binaries[suite].as_str();
            let names = suites[suite].as_slice();
            let mut name = 0usize;
            while name < names.len()
                invariant
                    suite < suites.len(), suites.len() == binaries.len(), name <= names.len(),
                    binary@ == binaries@[suite as int]@, names@ == suites@[suite as int]@,
                    btree_set_inv(&members),
                    vstd::laws_cmp::obeys_cmp::<String>(),
                    vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
                    members.deep_view().to_iset() == libtest_members_prefix(suites@, binaries@,
                        suite as int, name as int),
                decreases names.len() - name,
            {
                let qualified = String::from_str(binary).concat("::").concat(names[name]);
                let ghost text = qualified@;
                assert(text == binaries@[suite as int]@ + "::"@ + suites@[suite as int]@[name as int]@);
                members.insert(qualified);
                proof { libtest_prefix_add(suites@, binaries@, suite as int, name as int); }
                assert(libtest_members_prefix(suites@, binaries@, suite as int, name as int + 1)
                    =~= libtest_members_prefix(suites@, binaries@, suite as int, name as int).insert(text));
                name += 1;
            }
            proof { libtest_prefix_close(suites@, binaries@, suite as int); }
            suite += 1;
        }
        Ok(members)
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::storage::Storage;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::decode,
    files::{file_identity, no_symlink_parents, sha256},
    observed::CommandSpec,
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::Path,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    schema: String,
    projects: String,
    project: String,
    unfiltered_action: String,
    groups: BTreeMap<String, String>,
    binaries: BTreeMap<String, Vec<String>>,
    tools: BTreeMap<String, String>,
    report_directory: String,
    timeout_seconds: f64,
    output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f9dc030c68a9413c746a56ab2d1414c08a82915096f35f85bb9b351be09e91b Decodes stdin sets and formats symmetric differences from decide_result_partition.
pub(crate) fn result_partition(input: impl std::io::Read) -> Result<String, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        members: BTreeSet<String>,
        groups: BTreeMap<String, BTreeSet<String>>,
    }
    let bytes = std::io::read_to_string(input).map_err(|e| e.to_string())?;
    let request: Request = decode(bytes.as_bytes())?;
    let decision =
        crate::verified_inventory::decide_result_partition(&request.members, &request.groups);
    crate::verified_inventory::inventory_partition_result(
        decision,
        |union| format!("{:?}", union.symmetric_difference(&request.members)),
        &|parts: [&str; 2]| parts.concat(),
    )?;
    Ok(String::new())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 75ddc194db10500fe3c12bc3eb906e0c5089ef2c8defe358b94b5c91bf9fd6ff Supplies a serde JSON string observation to required_inventory_string.
fn string(value: &Value) -> Result<&str, String> {
    required_inventory_string(value.as_str()).map_err(str::to_owned)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8fa86b486be1108136726b6fd8000c62df4213882fb110b0ec65d9a697ecb0be Supplies Path basenames, Unicode blank observations, native usize conversion and mismatch formatting to the checked Cargo and libtest stream decisions.
fn parse_listing(
    stdout: &str,
    stderr: &str,
    binaries: &[String],
) -> Result<BTreeSet<String>, String> {
    let observed = fold_inventory_lines(stderr, Vec::new(), &|names, line| {
        append_cargo_listing_name(names, line, &|path| {
            Path::new(path).file_name().and_then(|name| name.to_str())
        })
    })?;
    listing_for_cargo_names(
        &observed,
        binaries,
        |binaries| {
            let listing = fold_inventory_lines(stdout, LibtestListing::new(), &|listing, line| {
                let row = observed_libtest_row(line, line.trim().is_empty(), &|text: &str| {
                    text.parse::<usize>().ok()
                });
                listing.accept(line, row)
            })?;
            listing.finish(binaries)
        },
        |observed| format!("listing binaries differ: {observed:?}"),
    )
}

#[cfg(not(verus_keep_ghost))]
struct Inventory<'a> {
    root: &'a Path,
    config: Config,
    project: &'a Value,
    receipts: Vec<Value>,
    storage: Storage,
    published: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Inventory<'_> {
    // verus-boundary 284c8977d4ca7489d22d1e109815e0c9102557ee02d733779cf280592e6aba6d Supplies path inspection, storage replacement and local filesystem writes to write_inventory.
    fn write(&self, name: &str, bytes: &[u8]) -> Result<String, String> {
        write_inventory(
            &self.config.report_directory,
            name,
            bytes,
            self.published,
            |path| no_symlink_parents(self.root, path),
            |directory, name, bytes| self.storage.replace(directory, name, bytes),
            |destination, bytes| {
                fs::create_dir_all(
                    destination
                        .parent()
                        .ok_or("inventory output parent missing")?,
                )
                .map_err(|e| e.to_string())?;
                fs::write(destination, bytes).map_err(|e| e.to_string())
            },
        )
    }
    // verus-boundary 7dc41780c016b8cd86a7a3a9c7c3f7ff292189fbc738ac6c98f37d793556f85c Supplies declarations, command observations and retained receipt bytes to the ordered inventory decisions.
    fn listing(&mut self, action: &str, ignored: bool) -> Result<BTreeSet<String>, String> {
        let row = &self.project["actions"][action];
        let tool = string(&row["tool"])?;
        let program = self
            .config
            .tools
            .get(tool)
            .ok_or_else(|| format!("inventory tool missing: {tool}"))?;
        let declared = row["argv"]
            .as_array()
            .ok_or("inventory action argv missing")?;
        let argv = declared_listing_arguments(program, declared, Value::as_str)?;
        // Action IDs also name retained original files; validate before spawning.
        crate::files::relative_path(action)?;
        let (argv, label) = listing_request(argv, action, ignored);
        let environment: BTreeMap<_, _> = std::env::vars().collect();
        let executable = crate::files::resolve_program(
            self.root,
            program,
            environment.get("PATH").map(String::as_str),
        )?;
        let resolved = executable.to_str().ok_or("inventory executable UTF8")?;
        let (start, process) = observe_listing(
            resolved,
            &argv,
            Duration::from_secs_f64(self.config.timeout_seconds),
            self.config.timeout_seconds.ceil() as u64,
            self.config.output_limit_bytes,
            |program, args, timeout, timeout_seconds, output_limit_bytes| {
                let spec = CommandSpec {
                    program: program.into(),
                    args: args.to_vec(),
                    env: environment,
                    timeout_seconds,
                    output_limit_bytes,
                };
                let start = Instant::now();
                crate::observed::run(
                    self.root,
                    &crate::observed::installed(self.root)?,
                    &spec,
                    &[],
                    &file_identity(&executable)?.0,
                    timeout,
                )
                .map(|process| (start, process))
            },
        )?;
        let stdout_bytes = process.stdout_bytes.as_slice();
        let stderr_bytes = process.stderr_bytes.as_slice();
        let receipt = listing_receipt(
            &label,
            stdout_bytes,
            stderr_bytes,
            |label, stdout, stderr| {
                write_listing_streams(label, stdout, stderr, |name, bytes| self.write(name, bytes))
            },
            || string(&row["operation"]),
            |operation, stdout, stderr| {
                json!({"action":action,"operation":operation,
                    "argv":argv,"exit_code":process.exit_code,"error":process.failure,
                    "stdout_complete":process.stdout_complete,"stderr_complete":process.stderr_complete,
                    "duration_seconds":start.elapsed().as_secs_f64(),"stdout":stdout,"stderr":stderr,
                    "stdout_sha256":process.stdout_sha256,"stderr_sha256":process.stderr_sha256})
            },
        )?;
        self.receipts.push(receipt);
        listing_after_receipts(
            &self.receipts,
            stdout_bytes,
            stderr_bytes,
            |receipts| {
                crate::scoped::write_evidence(
                    "receipts.json",
                    receipts,
                    |rows| serde_json::to_vec_pretty(rows).map_err(|e| e.to_string()),
                    |name, bytes| self.write(name, &bytes).map(|_| ()),
                )
            },
            |stdout, stderr| {
                use crate::requirements::{Reply, query_reply};
                let output =
                    match query_reply(process.capture_error(), process.exit_code, stdout, stderr) {
                        Reply::Failed(failure) => {
                            return Err(format!("failed listing: {label}: {failure}"));
                        }
                        Reply::Exited(code, _) => {
                            return Err(format!("failed listing: {label} exit {code}"));
                        }
                        Reply::Output(bytes) => bytes,
                    };
                decode_listing(
                    output,
                    stderr,
                    |bytes| std::str::from_utf8(bytes).map_err(|e| e.to_string()),
                    || {
                        self.config
                            .binaries
                            .get(action)
                            .map(Vec::as_slice)
                            .ok_or_else(|| "inventory action binaries missing".to_owned())
                    },
                    parse_listing,
                )
            },
        )
    }
    // verus-boundary 2747d6cbdbe44aadc38f462413519c57d36a134d871f9374d9aa30624261d9b8 Binds the configured listing actions, partition decision, original inputs and accumulated receipts to the ordered collection and report callbacks.
    fn collect(&mut self, config_bytes: &[u8], projects_bytes: &[u8]) -> Result<Value, String> {
        let all = self.config.unfiltered_action.clone();
        let groups = self.config.groups.clone();
        collect_inventory(
            self,
            &all,
            &groups,
            &|inventory, action, ignored| {
                let listing = inventory.listing(action, ignored);
                (inventory, listing)
            },
            |inventory, complete, ignored, observed| {
                complete_inventory_report(
                    inventory,
                    config_bytes,
                    projects_bytes,
                    &complete,
                    &ignored,
                    &observed,
                    |complete, ignored, observed| {
                        crate::verified_inventory::check_inventory_partition(
                            complete,
                            ignored,
                            observed,
                            |union| format!("{:?}", union.symmetric_difference(complete)),
                            &|parts: [&str; 2]| parts.concat(),
                        )
                    },
                    |inventory, config, projects, complete, observed| {
                        let report = json!({"schema":inventory.config.schema,"project":inventory.config.project,
                        "config_sha256":sha256(config),"projects_sha256":sha256(projects),
                        "complete":complete,"groups":observed,"receipts":inventory.receipts});
                        inventory
                            .write(
                                "inventory.json",
                                &serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
                            )
                            .map(|_| ())
                    },
                    |complete, observed| {
                        json!({"complete":complete.len(),"groups":observed.iter()
                        .map(|(id,tests)|(id,tests.len())).collect::<BTreeMap<_,_>>() })
                    },
                )
            },
        )
    }
}

/// Consume only the declared project, actions, groups, tool bindings and bounds.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d5f3a5d73f8c7fcc44a0f9d55f4cb4ee7d3ef0f7c4632cac8fd10020ea804c98 Projects JSON IDs for unique_index and supplies the selected index, group comparison and native publication callbacks to the inventory decisions.
pub fn execute(root: &Path, path: &str) -> Result<String, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let config_bytes = fs::read(no_symlink_parents(&root, path)?).map_err(|e| e.to_string())?;
    let mut config: Config = decode(&config_bytes)?;
    inventory_config(
        &config.schema,
        Duration::try_from_secs_f64(config.timeout_seconds).is_ok(),
        config.timeout_seconds > 0.0,
        config.output_limit_bytes,
    )?;
    no_symlink_parents(&root, &config.report_directory)?;
    let projects_bytes =
        fs::read(no_symlink_parents(&root, &config.projects)?).map_err(|e| e.to_string())?;
    let projects: Value = decode(&projects_bytes)?;
    let rows = projects["projects"]
        .as_array()
        .ok_or("inventory projects missing")?;
    let selection = crate::run_trace::unique_index(rows, &config.project, |row| row["id"].as_str());
    let project = bind_inventory_project(rows, selection, |row| {
        row["test_groups"] == json!(config.groups)
    })?;
    let storage = Storage::open(&root, &crate::observed::installed(&root)?)?;
    let published:bool=storage.call(json!({"operation":"accepts","producer":"check-original","path":format!("{}-",config.report_directory)}))?;
    if let Some(path) = inventory_report_directory(published, || {
        let base = no_symlink_parents(&root, &config.report_directory)?;
        let parent = base.parent().ok_or("inventory report parent")?;
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        let prefix = base
            .file_name()
            .and_then(|f| f.to_str())
            .ok_or("inventory report basename")?;
        let relative = parent
            .strip_prefix(&root)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("inventory parent UTF-8")?;
        storage.start(
            relative,
            &format!("{prefix}-"),
            None,
            json!({"kind":"test-inventory","project":config.project,"status":"running"}),
        )
    })? {
        config.report_directory = path;
    }
    let mut inventory = Inventory {
        root: &root,
        config,
        project,
        receipts: Vec::new(),
        storage,
        published,
    };
    let listing = inventory.collect(&config_bytes, &projects_bytes);
    let summary = finish_inventory(
        inventory.published,
        &inventory.config.report_directory,
        listing,
        |directory, status| {
            let outcome = json!({"kind":"test-inventory","project":inventory.config.project,
                "status":status});
            inventory.storage.publication(
                json!({"kind":"complete","path":directory,"outcome":outcome,"seal":true}),
            )
        },
        |directory| {
            inventory
                .storage
                .publication(json!({"kind":"retain-diagnostic","path":directory}))
        },
        |mut summary, directory| {
            summary["report_directory"] = json!(directory);
            summary
        },
    )?;
    Ok(format!("{summary}\n"))
}
