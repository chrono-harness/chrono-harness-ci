//! Verify explicit Cargo/libtest groups; never discover dependencies or select tests.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{binary_hash_suffix, valid_binary_hash_suffix};
#[cfg(not(verus_keep_ghost))]
use crate::verified_inventory::valid_binary_hash_suffix;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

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
    collections::{BTreeMap, BTreeSet},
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
// verus-boundary cf09063f052a280ba463bdb07bcc82c3d6a8eafd5f41faec45256a29afaa8f1f Parses Cargo stderr and libtest stdout into verified name sequence, suite count and complete listing checks.
fn parse_listing(
    stdout: &str,
    stderr: &str,
    binaries: &[String],
) -> Result<BTreeSet<String>, String> {
    let observed = stderr
        .lines()
        .filter_map(|line| line.split_once("Running "))
        .map(|(_, line)| {
            let path = line
                .rsplit_once('(')
                .and_then(|(_, path)| path.strip_suffix(')'))
                .ok_or("malformed listing executable")?;
            let name = Path::new(path)
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or("malformed listing executable")?;
            let normalized = listing_binary_name(name, name.rsplit_once('-'));
            Ok(normalized.to_owned())
        })
        .collect::<Result<Vec<_>, String>>()?;
    if !crate::verified_inventory::same_name_sequence(&observed, binaries) {
        return Err(format!("listing binaries differ: {observed:?}"));
    }
    let mut suites = Vec::new();
    let mut names = Vec::new();
    for line in stdout.lines() {
        let row = listing_row(line.strip_suffix(": test"), line.trim().is_empty(), || {
            let (tests, benches) = line.split_once(", ")?;
            let number = |text: &str, singular: &str, plural: &str| {
                text.strip_suffix(singular)
                    .or_else(|| text.strip_suffix(plural))?
                    .parse::<usize>()
                    .ok()
            };
            Some((
                number(tests, " test", " tests")?,
                number(benches, " benchmark", " benchmarks")?,
            ))
        });
        match row {
            ListingRow::Test(name) => names.push(name.to_owned()),
            ListingRow::Suite(tests, benches) => {
                if !crate::verified_inventory::valid_suite_counts(
                    tests,
                    benches,
                    names.len(),
                    names.iter().collect::<BTreeSet<_>>().len(),
                ) {
                    return Err("malformed/duplicate libtest listing".into());
                }
                suites.push(std::mem::take(&mut names));
            }
            ListingRow::Empty => {}
            ListingRow::Unexpected => return Err(format!("unexpected libtest listing: {line}")),
        }
    }
    if !crate::verified_inventory::valid_complete_listing(
        names.is_empty(),
        suites.len(),
        binaries.len(),
    ) {
        return Err("incomplete libtest listing".into());
    }
    Ok(binaries
        .iter()
        .zip(suites)
        .flat_map(|(binary, suite)| {
            suite
                .into_iter()
                .map(move |name| format!("{binary}::{name}"))
        })
        .collect())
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
    // verus-boundary b4571b6a09a9e9c99fc696fbd707c76e6676bae27d5df231109cc57d62322479 Binds the observed command and accumulated receipts to the ordered save, interpretation and parsing calls.
    fn listing(&mut self, action: &str, ignored: bool) -> Result<BTreeSet<String>, String> {
        let row = &self.project["actions"][action];
        let tool = string(&row["tool"])?;
        let program = self
            .config
            .tools
            .get(tool)
            .ok_or_else(|| format!("inventory tool missing: {tool}"))?;
        let mut argv = vec![program.clone()];
        for arg in row["argv"]
            .as_array()
            .ok_or("inventory action argv missing")?
        {
            argv.push(string(arg)?.to_owned());
        }
        // Action IDs also name retained original files; validate before spawning.
        crate::files::relative_path(action)?;
        let (argv, label) = listing_request(argv, action, ignored);
        let environment: BTreeMap<_, _> = std::env::vars().collect();
        let executable = crate::files::resolve_program(
            self.root,
            program,
            environment.get("PATH").map(String::as_str),
        )?;
        let spec = CommandSpec {
            program: executable
                .to_str()
                .ok_or("inventory executable UTF8")?
                .into(),
            args: argv[1..].to_vec(),
            env: environment,
            timeout_seconds: self.config.timeout_seconds.ceil() as u64,
            output_limit_bytes: self.config.output_limit_bytes,
        };
        let start = Instant::now();
        let process = crate::observed::run(
            self.root,
            &crate::observed::installed(self.root)?,
            &spec,
            &[],
            &file_identity(&executable)?.0,
            Duration::from_secs_f64(self.config.timeout_seconds),
        )?;
        let stdout_bytes = process.stdout_bytes.as_slice();
        let stderr_bytes = process.stderr_bytes.as_slice();
        let (stdout, stderr) = write_listing_streams(
            &label,
            stdout_bytes,
            stderr_bytes,
            |name, bytes| self.write(name, bytes),
        )?;
        self.receipts.push(
            json!({"action":action,"operation":string(&row["operation"])?,
            "argv":argv,"exit_code":process.exit_code,"error":process.failure,
            "stdout_complete":process.stdout_complete,"stderr_complete":process.stderr_complete,
            "duration_seconds":start.elapsed().as_secs_f64(),"stdout":stdout,"stderr":stderr,
            "stdout_sha256":process.stdout_sha256,"stderr_sha256":process.stderr_sha256}),
        );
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
                let output = match query_reply(
                    process.capture_error(),
                    process.exit_code,
                    stdout,
                    stderr,
                ) {
                    Reply::Failed(failure) => {
                        return Err(format!("failed listing: {label}: {failure}"));
                    }
                    Reply::Exited(code, _) => return Err(format!("failed listing: {label} exit {code}")),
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
    // verus-boundary 11495a196e051c8383ea78c3b811f0c17394e9da34ef6638146e1d206286633d Acquires full, ignored and grouped listings for check_inventory_partition and writes its report.
    fn collect(&mut self, config_bytes: &[u8], projects_bytes: &[u8]) -> Result<Value, String> {
        let all = self.config.unfiltered_action.clone();
        let groups = self.config.groups.clone();
        let complete = self.listing(&all, false)?;
        let ignored = self.listing(&all, true)?;
        let observed = groups
            .iter()
            .map(|(id, action)| Ok((id.clone(), self.listing(action, false)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        crate::verified_inventory::check_inventory_partition(
            &complete,
            &ignored,
            &observed,
            |union| format!("{:?}", union.symmetric_difference(&complete)),
            &|parts: [&str; 2]| parts.concat(),
        )?;
        let report = json!({"schema":self.config.schema,"project":self.config.project,
        "config_sha256":sha256(config_bytes),"projects_sha256":sha256(projects_bytes),
        "complete":complete,"groups":observed,"receipts":self.receipts});
        self.write(
            "inventory.json",
            &serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
        )?;
        Ok(json!({"complete":complete.len(),"groups":observed.iter()
        .map(|(id,tests)|(id,tests.len())).collect::<BTreeMap<_,_>>() }))
    }
}

/// Consume only the declared project, actions, groups, tool bindings and bounds.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 502c57527b2aea8a9dbd6f3cba994235a31928f72072655081ec88bf796c2a0b Reads bound inventory configuration and storage receipts, using inventory_config and inventory_summary for validation and publication failures.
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
    let rows: Vec<_> = projects["projects"]
        .as_array()
        .ok_or("inventory projects missing")?
        .iter()
        .filter(|row| row["id"].as_str() == Some(&config.project))
        .collect();
    if rows.len() != 1 || rows[0]["test_groups"] != json!(config.groups) {
        return Err("inventory group binding drift".into());
    }
    let storage = Storage::open(&root, &crate::observed::installed(&root)?)?;
    let published:bool=storage.call(json!({"operation":"accepts","producer":"check-original","path":format!("{}-",config.report_directory)}))?;
    if published {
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
        let (path, adopted) = storage.start(
            relative,
            &format!("{prefix}-"),
            None,
            json!({"kind":"test-inventory","project":config.project,"status":"running"}),
        )?;
        if !adopted {
            return Err("inventory retention policy disappeared".into());
        }
        config.report_directory = path;
    }
    let mut inventory = Inventory {
        root: &root,
        config,
        project: rows[0],
        receipts: Vec::new(),
        storage,
        published,
    };
    let mut result = inventory.collect(&config_bytes, &projects_bytes);
    if inventory.published {
        let directory = &inventory.config.report_directory;
        let outcome = json!({"kind":"test-inventory","project":inventory.config.project,
            "status":listing_status(&result)});
        let seal = inventory
            .storage
            .publication::<()>(
                json!({"kind":"complete","path":directory,"outcome":outcome,"seal":true}),
            )
            .and_then(|()| {
                inventory
                    .storage
                    .publication::<()>(json!({"kind":"retain-diagnostic","path":directory}))
            });
        result = inventory_summary(result, seal).map_err(|(listing, error)| {
            let listing = listing.err().map(|e| format!("{e}; ")).unwrap_or_default();
            format!("{listing}inventory publication: {error}; report_directory={directory}")
        })?;
        let summary = result
            .as_mut()
            .map_err(|error| format!("{error}; report_directory={directory}"))?;
        summary["report_directory"] = json!(directory);
    }
    Ok(format!("{}\n", result?))
}
