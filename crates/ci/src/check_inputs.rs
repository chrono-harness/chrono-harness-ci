//! The existing CI producer owns event preparation and declared local collection.
#[cfg(verus_keep_ghost)]
use super::profile_selection::Selection;
#[cfg(verus_keep_ghost)]
use super::single_projection::{
    PushBaseline, configured_baseline, creation_id, first_baseline, push_creation,
};
#[cfg(verus_keep_ghost)]
use super::text_is;
use super::units::{Gather, Scope};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::text_is;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
/// Bind the native source and both profile paths before accepting any upload.
pub(crate) fn unit_request(schema:&str, profile:&str, facts:Option<&str>, requested:&str, host:&str)
    -> (out:Result<(),String>)
    ensures if schema@ == "chrono-github-ci/v4"@ && profile@ == requested@
        && (facts matches Some(p) && p@ == host@) { out is Ok }
        else { out matches Err(e) && e@ == "native short source/profile/facts binding mismatch"@ },
{
    if schema == "chrono-github-ci/v4" && profile == requested {
        if let Some(p) = facts {
            if p == host { return Ok(()); }
        }
    }
    Err("native short source/profile/facts binding mismatch".to_owned())
}

/// The raw bytes and the decoded meaning are independent observations.
/// Pass the very bytes just checked to storage, only for the selected path.
pub(crate) fn unit_context<'a,T,F:FnOnce(&'a [u8])->Result<T,String>>(
    binding:(Option<&str>,Option<&str>,Option<&str>),
    path:&str, digest:&str, semantic:&str, raw:&'a [u8], retain:F,
) -> (out:Result<T,String>)
    requires (binding matches (Some(p),Some(d),Some(s)) && p@ == path@ && d@ == digest@ && s@ == semantic@) ==> retain.requires((raw,)),
    ensures if (binding matches (Some(p),Some(d),Some(s)) && p@ == path@ && d@ == digest@ && s@ == semantic@) { retain.ensures((raw,),out) }
        else { out matches Err(e) && e@ == "full context differs from prepared unit or collection input"@ },
{
    if let (Some(p),Some(d),Some(s)) = binding {
        if p == path && d == digest && s == semantic {
            return retain(raw);
        }
    }
    Err("full context differs from prepared unit or collection input".to_owned())
}

/// A lookup failure takes precedence over every upload mismatch. Hash the
/// provider only for a matching path and inspect the directory last.
pub(crate) fn unit_upload<T,H:FnOnce()->String,D:FnOnce(&T)->&str>(
    workflow:Result<T,String>, upload:Option<(&str,&str,&str)>, path:&str, hash:H, directory:D,
) -> (out:Result<T,String>)
    requires
        workflow is Ok && upload is Some && upload.unwrap().0@ == path@ ==> hash.requires(()),
        forall|digest:String| workflow is Ok && upload is Some && upload.unwrap().0@ == path@
            && #[trigger] hash.ensures((),digest) && digest@ == upload.unwrap().1@
            ==> directory.requires((&workflow.unwrap(),)),
    ensures match workflow {
        Err(e) => out == Err::<T,String>(e),
        Ok(w) => {
            let mismatch = out matches Err(e) && e@ == "unit producer/upload contract mismatch"@;
            match upload {
                Some((source,expected,dir)) if source@ == path@ =>
                    exists|digest:String| #[trigger] hash.ensures((),digest) &&
                        if digest@ != expected@ { mismatch } else {
                            exists|actual:&str| #[trigger] directory.ensures((&w,),actual)
                                && if actual@ == dir@ { out == Ok::<T,String>(w) } else { mismatch }
                        },
                _ => mismatch,
            }
        },
    },
{
    let w = workflow?;
    if let Some((source,expected,dir)) = upload {
        if source == path {
            let digest = hash();
            assert(hash.ensures((),digest));
            if expected == digest.as_str() {
                let actual = directory(&w);
                assert(directory.ensures((&w,),actual));
                if dir == actual { return Ok(w); }
            }
        }
    }
    Err("unit producer/upload contract mismatch".to_owned())
}

pub(crate) fn unit_id(selection:&Selection) -> (out:Option<&str>)
    ensures match selection {
        Selection::Unit{unit} => out matches Some(id) && id@ == unit@,
        _ => out is None,
    },
{
    match selection {
        Selection::Unit{unit} => Some(unit.as_str()),
        _ => None,
    }
}

/// Only the aggregate reads needs. Preserve the first missing, malformed or
/// unsuccessful detector reply before any event preparation can write files.
pub(crate) fn aggregate_ready<T,P,D>(raw:Option<String>, parse:P, result:D)
    -> (out:Result<(),String>)
    where P:FnOnce(&str)->Result<T,String>, D:FnOnce(&T)->Option<&str>,
    requires forall|s:&str| raw is Some && s@ == raw.unwrap()@ ==> #[trigger] parse.requires((s,)),
        forall|s:&str,v:T| raw is Some && s@ == raw.unwrap()@ &&
            #[trigger] parse.ensures((s,),Ok(v)) ==> result.requires((&v,)),
    ensures match raw {
        None => out matches Err(e) && e@ == "aggregate needs missing"@,
        Some(text) => exists|s:&str| s@ == text@ && (
            (out matches Err(e) && parse.ensures((s,),Err(e))) ||
            exists|v:T,r:Option<&str>| #[trigger] parse.ensures((s,),Ok(v)) &&
                #[trigger] result.ensures((&v,),r) &&
                if r matches Some(status) && status@ == "success"@ {
                    out == Ok::<(),String>(())
                } else { out matches Err(e) && e@ == "change detection did not succeed"@ }
        ),
    },
{
    let Some(text) = raw else { return Err("aggregate needs missing".to_owned()); };
    let s = text.as_str();
    let decoded = parse(s);
    assert(parse.ensures((s,),decoded));
    let needs = decoded?;
    let status = result(&needs);
    assert(result.ensures((&needs,),status));
    if super::gating::detector_succeeded(status) { Ok(()) }
    else { Err("change detection did not succeed".to_owned()) }
}

/// Select one producer. A bare check and collection both lack a unit ID, but
/// only the latter requires the detector and carries a manifest in its reply.
pub(crate) fn unit_event<W,T,N,A,J>(upload:Result<W,String>, selection:&Selection, gather:&Gather,
    ready:N, all:A, job:J)
    -> (out:Result<(W,T,Option<Scope>),String>)
    where N:FnOnce()->Result<(),String>, A:FnOnce()->Result<T,String>,
        J:FnOnce(Option<&str>)->Result<T,String>,
    requires upload is Ok && selection is All ==> all.requires(()),
        upload is Ok && selection is Collect ==> ready.requires(()),
        upload is Ok && selection is Collect && ready.ensures((),Ok(())) ==> job.requires((None,)),
        forall|id:&str| upload is Ok && selection is Unit && id@ == (selection->Unit_unit)@
            ==> #[trigger] job.requires((Some(id),)),
    ensures upload is Err ==> out == Err::<(W,T,Option<Scope>),String>(upload->Err_0),
        out is Ok ==> upload == Ok::<W,String>(out.unwrap().0),
        upload is Ok ==> match selection {
            Selection::All => match out {
                Err(e) => all.ensures((),Err(e)),
                Ok((_,value,scope)) => scope is None && all.ensures((),Ok(value)),
            },
            Selection::Unit{unit} => exists|id:&str| id@ == unit@ && match out {
                Err(e) => job.ensures((Some(id),),Err(e)),
                Ok((_,value,scope)) => job.ensures((Some(id),),Ok(value)) &&
                    (scope matches Some(Scope::Unit{unit:name}) && name@ == unit@),
            },
            Selection::Collect =>
                (out matches Err(e) && ready.ensures((),Err(e))) ||
                (ready.ensures((),Ok(())) && match out {
                    Err(e) => job.ensures((None,),Err(e)),
                    Ok((_,value,scope)) => job.ensures((None,),Ok(value)) &&
                        (scope matches Some(Scope::Collect{manifest:path}) && path@ == gather.manifest_path@),
                }),
        },
{
    let workflow = upload?;
    match selection {
        Selection::All => return Ok((workflow,all()?,None)),
        Selection::Collect => ready()?,
        Selection::Unit{..} => {},
    }
    let id = unit_id(selection);
    let event = job(id);
    assert(job.ensures((id,),event));
    Ok((workflow,event?,Some(Scope::for_job(id,gather))))
}

/// Once the event is published, capture a registered unit or signal that the
/// caller must gather. Collection is independent of the optional pair output.
pub(crate) fn published_event<R:FnOnce()->bool,F:FnOnce(&str)->Result<(),String>>(
    publication:Result<(),String>, selection:&Selection, output:R, capture:F,
) -> (gather:Result<bool,String>)
    requires publication is Ok ==> output.requires(()),
        forall|id:&str| publication is Ok && output.ensures((),true) && selection is Unit &&
        id@ == (selection->Unit_unit)@ ==> #[trigger] capture.requires((id,)),
    ensures match publication {
        Err(e) => gather == Err::<bool,String>(e),
        Ok(()) => exists|registered:bool| #[trigger] output.ensures((),registered) && match selection {
            Selection::All => if registered {
                gather matches Err(e) && e@ == "native retained inputs require a unit or collection scope"@
            } else { gather == Ok::<bool,String>(false) },
            Selection::Collect => gather == Ok::<bool,String>(true),
            Selection::Unit{unit} => if registered {
                exists|id:&str| id@ == unit@ && match gather {
                    Err(e) => capture.ensures((id,),Err(e)),
                    Ok(collect) => !collect && capture.ensures((id,),Ok(())),
                }
            } else { gather == Ok::<bool,String>(false) },
        },
    },
{
    publication?;
    let registered = output();
    assert(output.ensures((),registered));
    match selection {
        Selection::All if registered =>
            Err("native retained inputs require a unit or collection scope".to_owned()),
        Selection::Unit{unit} if registered => {
            capture(unit.as_str())?;
            Ok(false)
        },
        Selection::Collect => Ok(true),
        _ => Ok(false),
    }
}

pub enum Provider { Full, Standalone, Units, Short }
pub fn provider(full:bool, unit_schema:bool, full_units:bool, standalone:bool, all:bool)
    -> (route:Provider)
    ensures (route is Full) == full,
        (route is Standalone) == (!full && full_units && standalone && all),
        (route is Units) == (!full && (unit_schema || full_units) && !(full_units && standalone && all)),
        (route is Short) == (!full && !unit_schema && !full_units),
{
    if full { Provider::Full }
    else if full_units && standalone && all { Provider::Standalone }
    else if unit_schema || full_units { Provider::Units }
    else { Provider::Short }
}

pub fn detector_receipt(repo:bool,event:bool,source:bool,revision:bool,run:bool,
    attempt:Option<u64>,current:u64) -> (valid:bool)
    ensures valid == (repo && event && source && revision && run
        && attempt.is_some() && 0 < attempt.unwrap() <= current),
{
    repo && event && source && revision && run && match attempt {
        Some(n) => n > 0 && n <= current, None => false
    }
}


pub const REQUEST_LIMIT: usize = 64 * 1024 * 1024;

pub fn paired_arguments(count: usize) -> (valid: bool)
    ensures valid == (count >= 3 && count % 2 == 1),
{
    count >= 3 && count % 2 == 1
}

pub fn admissible_option(flag: &str, already_present: bool) -> (valid: bool)
    ensures valid == (!already_present && (flag@ == "--config"@ || flag@ == "--event-env"@
        || flag@ == "--payload-env"@ || flag@ == "--revision-env"@ || flag@ == "--repository-env"@)),
{
    !already_present && (str::eq(flag, "--config") || str::eq(flag, "--event-env")
        || str::eq(flag, "--payload-env") || str::eq(flag, "--revision-env")
        || str::eq(flag, "--repository-env"))
}

pub fn config_argument<'a>(selected: Option<&'a str>) -> (path: Result<&'a str, &'static str>)
    ensures match (selected, path) {
        (Some(input), Ok(output)) => input@ == output@,
        (None, Err(message)) => message@ == "input producer --config missing"@,
        _ => false,
    },
{
    match selected { Some(path) => Ok(path), None => Err("input producer --config missing") }
}

pub fn preparation_limits(seconds: u64, job_minutes: u32) -> (valid: bool)
    ensures valid == (seconds > 0 && seconds <= job_minutes as int * 60),
{
    seconds > 0 && seconds <= (job_minutes as u64) * 60
}

pub fn preparation_fields(
    test: &str, argv: &[&str], seconds: u64, job_minutes: u32,
) -> (valid: bool)
    ensures valid == (super::cache_preparation(argv@)
        && seconds > 0 && seconds <= job_minutes as int * 60
        && test.spec_bytes().len() > 5
        && super::cache_action::path_part(test.spec_bytes(), 0, "test:".spec_bytes())),
{
    super::valid_cache_preparation(argv)
        && preparation_limits(seconds, job_minutes)
        && super::cache_action::has_part(test.as_bytes(), 0, "test:".as_bytes())
        && test.as_bytes().len() > 5
}

pub fn standalone_event(event: &str, created: bool, zero_before: bool, configured_push: bool) -> (allowed: bool)
    ensures allowed == (event@ == "workflow_dispatch"@ || (event@ == "push"@ && ((created && zero_before) || (!created && !zero_before && configured_push)))),
{
    str::eq(event, "workflow_dispatch") || (str::eq(event, "push") && ((created && zero_before) || (!created && !zero_before && configured_push)))
}

/// A malformed before is not a creation. The fixed preparation still rejects it.
pub(crate) fn standalone_request(
    event:&str, created:bool, before:Option<&str>, origin:bool,
    reference:Option<&str>, rules:&[PushBaseline],
) -> (route:bool)
    ensures ({
        let zero = before matches Some(b) && creation_id(b.spec_bytes());
        let configured = origin && reference is Some && !first_baseline(rules,reference.unwrap(),None);
        route == (event@ == "workflow_dispatch"@ || (event@ == "push"@ &&
            ((created && zero) || (!created && !zero && configured))))
    }),
{
    let zero = match before { Some(b) => push_creation(b) == Some(true), None => false };
    let configured = origin && match reference {
        Some(r) => configured_baseline(rules,r).is_some(),
        None => false,
    };
    standalone_event(event,created,zero,configured)
}

pub fn bounded_request(bytes: usize) -> (valid: bool)
    ensures valid == (bytes <= 67108864),
{
    bytes <= REQUEST_LIMIT
}

pub(crate) open spec fn environment_name(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len()
        ==> #[trigger] bytes[i] != 0 && bytes[i] != b'='
}

fn valid_environment_name(bytes: &[u8]) -> (valid: bool)
    ensures valid == environment_name(bytes@),
{
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() > 0,
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] != 0 && bytes@[j] != b'=',
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 || bytes[i] == b'=' {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn read_named_environment<'a, R>(
    flag: &str, name: Option<&'a str>, read: R,
) -> (out: Result<String, String>)
    where R: FnOnce(&'a str) -> Option<String>,
    requires name is Some && environment_name(name.unwrap().spec_bytes())
        ==> read.requires((name.unwrap(),)),
    ensures match name {
        None => out matches Err(e) && e@ == "missing registered native input "@ + flag@,
        Some(key) => if !environment_name(key.spec_bytes()) {
            out matches Err(e) && e@ == "invalid native input environment binding"@
        } else {
            (out matches Ok(s) && read.ensures((key,), Some(s))) ||
            (out matches Err(e) && read.ensures((key,), None)
                && e@ == "missing/non-UTF8 native input "@ + key@)
        },
    },
{
    let Some(key) = name else {
        return Err(String::from_str("missing registered native input ").concat(flag));
    };
    if !valid_environment_name(key.as_bytes()) {
        return Err("invalid native input environment binding".to_owned());
    }
    let value = read(key);
    assert(read.ensures((key,), value));
    match value {
        Some(text) => Ok(text),
        None => Err(String::from_str("missing/non-UTF8 native input ").concat(key)),
    }
}

/// The native producer reads the event first, then the declared payload and
/// its decoded contents, and only then the registered revision.
pub(crate) fn native_event_inputs<T, Read, Payload>(
    read: Read, payload: Payload,
) -> (out: Result<(String, T, String), String>)
    where Read: Fn(&'static str) -> Result<String, String>,
        Payload: FnOnce(String) -> Result<T, String>,
    requires read.requires(("--event-env",)),
        forall|event: String| #[trigger] read.ensures(("--event-env",), Ok(event))
            ==> read.requires(("--payload-env",)),
        forall|path: String| #[trigger] read.ensures(("--payload-env",), Ok(path))
            ==> payload.requires((path,)),
        forall|path: String, value: T| #[trigger] payload.ensures((path,), Ok(value))
            ==> read.requires(("--revision-env",)),
    ensures (out matches Err(e) && read.ensures(("--event-env",), Err(e))) ||
        (exists|event: String| #[trigger] read.ensures(("--event-env",), Ok(event)) &&
            ((out matches Err(e) && read.ensures(("--payload-env",), Err(e))) ||
            (exists|path: String| #[trigger] read.ensures(("--payload-env",), Ok(path)) &&
                ((out matches Err(e) && payload.ensures((path,), Err(e))) ||
                (exists|value: T| #[trigger] payload.ensures((path,), Ok(value)) &&
                    ((out matches Err(e) && read.ensures(("--revision-env",), Err(e))) ||
                    (exists|revision: String| #[trigger] read.ensures(("--revision-env",),Ok(revision))
                        && out == Ok::<_, String>((event, value, revision))))))))),
{
    let event = read("--event-env");
    assert(read.ensures(("--event-env",), event));
    let event = event?;
    let path = read("--payload-env");
    assert(read.ensures(("--payload-env",), path));
    let path = path?;
    let decoded = payload(path);
    assert(payload.ensures((path,), decoded));
    let decoded = decoded?;
    let revision = read("--revision-env");
    assert(read.ensures(("--revision-env",), revision));
    Ok((event, decoded, revision?))
}

pub(crate) fn bounded_local_report<'a, Read>(
    path: Option<&'a str>, limit: u64, read: Read,
) -> (out: Result<(&'a str, String), String>)
    where Read: FnOnce(&'a str, u64) -> Result<String, String>,
    requires path is Some ==> read.requires((path.unwrap(), limit)),
    ensures match path {
        None => out matches Err(e) && e@ == "required unit missing provider registration"@,
        Some(path) => (out matches Err(e) && read.ensures((path, limit), Err(e))) ||
            (out matches Ok((observed, hash)) && observed == path
                && read.ensures((path, limit), Ok(hash))),
    },
{
    match path {
        Some(path) => {
            let hash = read(path, limit);
            assert(read.ensures((path, limit), hash));
            Ok((path, hash?))
        },
        None => Err("required unit missing provider registration".to_owned()),
    }
}

pub(crate) fn publish_local_manifest<'a, Verify, Publish>(
    scope: Option<&str>, path: &'a str, bytes: &'a [u8], verify: Verify, publish: Publish,
) -> (out: Result<(), String>)
    where Verify: FnOnce(&'a str) -> Result<(), String>,
        Publish: FnOnce(&'a str, &'a [u8]) -> Result<(), String>,
    requires scope.is_some() && scope.unwrap()@ == path@ ==> verify.requires((path,)),
        scope.is_some() && scope.unwrap()@ == path@ && verify.ensures((path,), Ok(()))
            ==> publish.requires((path, bytes)),
    ensures if scope.is_some() && scope.unwrap()@ == path@ {
        (out matches Err(e) && verify.ensures((path,), Err(e))) ||
            (verify.ensures((path,), Ok(())) && publish.ensures((path, bytes), out))
    } else {
        out matches Err(e) && e@ == "local endpoint/CI collection manifest bindings disagree"@
    },
{
    if !text_is(scope, path) {
        return Err("local endpoint/CI collection manifest bindings disagree".to_owned());
    }
    let checked = verify(path);
    assert(verify.ensures((path,), checked));
    checked?;
    publish(path, bytes)
}

// Only an absolute supplied path may be observed against the current directory.
pub fn source_root<F>(absolute: bool, compare: F) -> (out: Result<bool, String>)
    where F: FnOnce() -> Result<bool, String>,
    requires compare.requires(()),
    ensures if absolute { compare.ensures((), out) } else { out == Ok::<bool, String>(false) },
{
    if absolute { compare() } else { Ok(false) }
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, sha256};
#[cfg(not(verus_keep_ghost))]
use crate::preparation::{
    self as prepared, Context, InputRequest, Original, Originals, PreparedCheck, Selection,
};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, io::Read};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f8c9824d9ae2565a0375e37da26fa52d5d701dfb9f858b24bb30955be7d4e31 Delegates output persistence to the provider's file writer.
pub(crate) fn publish(root: &Path, path: &str, bytes: &[u8]) -> Result<(), String> {
    super::write_file(root, path, bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bcef293fb7be089976d5d6a104df8a4e15e72c696610542cd79ec17c82b115ac Reads configured pins and the required reports in visit order, hashing bounded originals before manifest publication.
fn local_manifest(
    req: &InputRequest,
    c: &units::Config,
    p: &PreparedCheck,
) -> Result<Value, String> {
    let registered = units::profile(&req.host_root, c)?.units;
    let full = c.schema == units::FULL_SCHEMA;
    let pins = if full {
        super::full::executable_pins(&req.host_root, &req.profile, &c.collection.runner)?
    } else {
        let profile = units::scoped_profile(&req.host_root, c)?;
        let judge = crate::files::resolve_program(
            &req.host_root,
            &profile.judge.program,
            profile.judge.env.get("PATH").map(String::as_str),
        )?;
        json!({"runner_sha256":units::installed_runner_sha256(&req.host_root, &c.collection.runner)?,"judge_sha256":file_identity(&judge)?.0})
    };
    let (query, report_limit) = if full {
        let cfg = crate::runtime_session::Session::selected_config(
            &req.host_root,
            &c.collection.runner,
            &req.profile,
        )?;
        let limit = cfg["execution_units"]["collection_limits"]["report_bytes"]
            .as_u64()
            .ok_or("full report bound")?;
        let context = p
            .context
            .as_ref()
            .ok_or("full collection context missing")?;
        (
            json!({"operation":"full-collect","context":context.path,"scope":p.scope,
            "base":p.base.as_deref().ok_or("full base missing")?,"candidate":p.candidate}),
            limit,
        )
    } else {
        (
            json!({"operation":"collect","manifest":c.gather.manifest_path,"base":p.base,
            "candidate":p.candidate,"initial":p.initial}),
            64 * 1024 * 1024,
        )
    };
    let requirements = super::requirements::request(&req.host_root, c, query, None)?;
    let required: Vec<String> = serde_json::from_value(requirements["required_units"].clone())
        .map_err(|e| e.to_string())?;
    let reports = crate::verified_literals::visit(Vec::new(), required.len(), |mut reports, i| {
        let unit = &required[i];
        let (path, report) = bounded_local_report(
            registered.get(unit).map(|input| input.report_path.as_str()),
            report_limit,
            |path, limit| {
                crate::runtime_session::Session::query(
                    &req.host_root,
                    &c.collection.runner,
                    "retained-artifacts-v1",
                    json!({"operation":"bounded-file-sha256","path":path,"limit":limit}),
                )
                .map_err(|e| {
                    format!("missing/invalid registered unit report {unit} at {path}: {e}")
                })
            },
        )?;
        reports.push(json!({"unit": unit, "path": path, "sha256":report,
            "runner_sha256":pins["runner_sha256"].as_str().ok_or("runner pin")?,
            "judge_sha256":pins["judge_sha256"].as_str().ok_or("judge pin")?}));
        Ok::<_, String>(reports)
    })?;
    let schema = if full {
        "chrono-full-collection/v1"
    } else {
        "chrono-ci-collection/v1"
    };
    let manifest = json!({"schema":schema,"reports":reports});
    let raw = serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?;
    let scope = match &p.scope {
        Some(Scope::Collect { manifest }) => Some(manifest.as_str()),
        _ => None,
    };
    publish_local_manifest(
        scope,
        &c.gather.manifest_path,
        &raw,
        |manifest| {
            let unit_paths: Vec<_> = registered.values().map(|unit| &unit.report_path).collect();
            let profile = units::profile(&req.host_root, c)?;
            crate::runtime_session::Session::query(
                &req.host_root,
                &c.collection.runner,
                "judge-evidence-v1",
                json!({"operation":"collection-paths","manifest":manifest,"report":profile.report_path,"units":unit_paths}),
            )
        },
        |path, bytes| publish(&req.host_root, path, bytes),
    )?;
    let mut evidence = json!({"schema":"chrono-local-collection-inputs/v1","manifest_path":c.gather.manifest_path,"manifest_sha256":sha256(&raw),"manifest":manifest,"expected_executables":pins,"endpoint_evidence":p.evidence,"requirements":requirements});
    // Collection must retain the endpoint producer's actual observation before
    // dispatch preserves it in the final response. Its context remains original.
    if let Some(observation) = p.evidence.get("current_observation") {
        evidence["current_observation"] = observation.clone();
    }
    Ok(evidence)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 05d25aff474f9d3abe67510293c5471116cabfc79c60947338f0a096bbd09d4f Reads a registered OS variable by flag, reporting invalid names and non-UTF8 values.
fn named_env(opts: &BTreeMap<&str, &str>, flag: &str) -> Result<String, String> {
    read_named_environment(flag, opts.get(flag).copied(), |key| std::env::var(key).ok())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct SelectedPreparation {
    pub test: String,
    pub argv: Vec<String>,
    pub timeout_seconds: u64,
}

#[cfg(not(verus_keep_ghost))]
impl SelectedPreparation {
    // verus-boundary 0d3460c41b6fd22d74439a605b178645a59342787c69cfba42cbe140b565878c Projects the registered path, literals and deadline to existing validators.
    pub(crate) fn validate(&self, job_minutes: u32) -> Result<(), String> {
        let argv: Vec<_> = self.argv.iter().map(String::as_str).collect();
        if !preparation_fields(&self.test, &argv, self.timeout_seconds, job_minutes) {
            return Err("invalid selected preparation declaration".into());
        }
        crate::files::relative_path(argv[0])
    }

    // verus-boundary e1d889c1907f22396db3d257d2c4b9a803c94d9fbbe6108da7011367436a1553 Resolve the fixed profile and child inputs, retain the observed streams, and delegate run selection and exit admission.
    fn run(
        &self,
        root: &Path,
        p: &PreparedCheck,
        c: &super::Config,
        host_config: &str,
        facts: &crate::event_git::EventGit,
        originals: &mut Originals,
        directory: &str,
    ) -> Result<Original, String> {
        use crate::observed::{CommandSpec, run};
        use std::time::Duration;

        let runner = &c.runner;
        let profile_file = no_symlink_parents(root, &p.profile)?;
        let profile_bytes = fs::read(&profile_file).map_err(|e| e.to_string())?;
        if facts.blob(&p.candidate, &p.profile)? != profile_bytes {
            return Err("selected preparation profile differs from candidate".into());
        }
        let host = super::runtime_session::Session::selected_config(root, runner, host_config)?;
        let credentials: Vec<String> = serde_json::from_value(
            host["environment"]
                .get("credential_environment")
                .cloned()
                .unwrap_or_else(|| json!([])),
        )
        .map_err(|e| e.to_string())?;
        let profile: super::units::ScopedProfile = super::runtime_session::Session::query(
            root,
            runner,
            "retained-artifacts-v1",
            json!({"operation":"scoped-check-profile","path":p.profile}),
        )?;
        let mut judge = profile.judge;
        judge.timeout_seconds = judge.timeout_seconds.min(self.timeout_seconds);
        let host_environment = &host["environment"];
        let overrides: BTreeMap<String, String> =
            serde_json::from_value(host_environment["values"].clone())
                .map_err(|e| e.to_string())?;
        let inherited: Vec<String> = serde_json::from_value(host_environment["inherit"].clone())
            .map_err(|e| e.to_string())?;
        let declared: Vec<_> = profile
            .units
            .as_object()
            .ok_or("missing scoped units")?
            .values()
            .filter_map(|unit| unit["tests"].as_array())
            .flatten()
            .filter_map(serde_json::Value::as_str)
            .collect();
        if !crate::verified_literals::cache_has_text(&declared, &self.test) {
            return Err("selected preparation test is absent from the scoped check units".into());
        }
        let mut judge_env: BTreeMap<_, _> = inherited
            .into_iter()
            .filter_map(|key| std::env::var(&key).ok().map(|value| (key, value)))
            .collect();
        judge_env.extend(overrides);
        judge_env.retain(|key, _| !credentials.contains(key));
        let env = judge_env.clone();
        judge_env.extend(judge.env);
        judge_env.retain(|key, _| !credentials.contains(key));
        let program = crate::files::resolve_program(
            root,
            &judge.program,
            judge_env.get("PATH").map(String::as_str),
        )?;
        judge.program = program
            .to_str()
            .ok_or("schedule executable path is not UTF-8")?
            .into();
        judge.args = vec!["requirements-v1".into()];
        judge.env = judge_env;
        let selection = crate::requirements::run_query(
            root,
            runner,
            judge,
            json!({"operation":"schedule","profile":p.profile,
                "initial":p.initial,"base":p.base,"candidate":p.candidate}),
            None,
        )?;
        let names: Vec<String> = serde_json::from_value(selection["global_selected"].clone())
            .map_err(|e| e.to_string())?;
        let selected: Vec<_> = names.iter().map(String::as_str).collect();
        let mut receipt = json!({"test":self.test,"profile":p.profile,"base":p.base,
            "candidate":p.candidate,"schedule":selection});
        if !crate::verified_literals::cache_has_text(&selected, &self.test) {
            return originals.retain(
                directory,
                "selected-preparation",
                &serde_json::to_vec(&receipt).map_err(|e| e.to_string())?,
            );
        }

        let path = &self.argv[0];
        let entry = no_symlink_parents(root, path)?;
        let bytes = fs::read(&entry).map_err(|e| e.to_string())?;
        if facts.blob(&p.candidate, path)? != bytes {
            return Err("selected preparation executable differs from candidate".into());
        }
        let timeout = Duration::from_secs(self.timeout_seconds);
        let digest = sha256(&bytes);
        let command = CommandSpec {
            program: entry
                .to_str()
                .ok_or("preparation path is not UTF-8")?
                .into(),
            args: self.argv[1..].to_vec(),
            env,
            timeout_seconds: self.timeout_seconds,
            output_limit_bytes: 1_048_576,
        };
        let process = run(root, &root.join(runner), &command, b"", &digest, timeout);
        let result = match process {
            Ok(observed) => {
                let (result, stdout, stderr) = crate::observed::command_streams(
                    &observed,
                    None::<()>,
                    |code, _| format!("selected preparation exited {code}"),
                    |(), _| Ok(()),
                );
                receipt["process"] = json!({
                    "argv":observed.argv, "cwd":observed.cwd, "executable":observed.executable,
                    "sha256":observed.sha256, "environment_digest":observed.environment_digest,
                    "exit_code":observed.exit_code, "exit_signal":observed.exit_signal,
                    "failure":observed.failure, "stdout_complete":observed.stdout_complete,
                    "stderr_complete":observed.stderr_complete, "stdout_sha256":observed.stdout_sha256,
                    "stderr_sha256":observed.stderr_sha256, "stdout":stdout, "stderr":stderr,
                });
                result
            }
            Err(error) => Err(error),
        };
        receipt["error"] = json!(result.as_ref().err());
        let original = originals.retain(
            directory,
            "selected-preparation",
            &serde_json::to_vec(&receipt).map_err(|e| e.to_string())?,
        )?;
        result.map_err(|e| format!("{e}; original: {}", original.path))?;
        if !crate::event_git::pinned_checkout(&p.candidate, facts.head()?.trim()) {
            return Err(format!(
                "selected preparation changed the checkout; original: {}",
                original.path
            ));
        }
        facts.verify_config(&p.candidate)?;
        if fs::read(no_symlink_parents(root, &p.profile)?).map_err(|e| e.to_string())?
            != profile_bytes
            || fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())? != bytes
        {
            return Err(format!(
                "selected preparation changed bound inputs; original: {}",
                original.path
            ));
        }
        Ok(original)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 34dd4a7f7067bdf4f9f9ecf7014701089310aee610a2209a48eb6093d21a9343 Supplies stdin, Git, runner originals, environment and decoded fields to standalone_request, provider, unit_request, unit_context, unit_upload, unit_event, aggregate_ready published_event and detector_receipt. Publishes native contexts and endpoint evidence.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let mut opts = BTreeMap::new();
    if !paired_arguments(args.len()) {
        return Err("check-inputs requires declared paired arguments".into());
    }
    for pair in args[1..].chunks_exact(2) {
        let flag = pair[0].as_str();
        if !admissible_option(flag, opts.contains_key(flag)) {
            return Err("unknown/duplicate input producer argument".into());
        }
        opts.insert(flag, pair[1].as_str());
    }
    let path = config_argument(opts.get("--config").copied())?;
    let mut raw = Vec::new();
    std::io::stdin()
        .take(REQUEST_LIMIT as u64 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| e.to_string())?;
    if !bounded_request(raw.len()) {
        return Err("check input request exceeds bound".into());
    }
    let req: InputRequest = decode(&raw)?;
    let root = &req.host_root;
    if !source_root(root.is_absolute(), || {
        let supplied = root.canonicalize().map_err(|e| e.to_string())?;
        let cwd = std::env::current_dir()
            .and_then(|cwd| cwd.canonicalize())
            .map_err(|e| e.to_string())?;
        Ok(supplied == cwd)
    })? {
        return Err("invalid check input request/source/root".into());
    }
    let config_bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    let projection = decode_projection(&config_bytes)?;
    let (program, schema, standalone) = match &projection {
        Projection::Units(c) => (
            &c.collection.runner,
            &c.schema,
            c.standalone_profile.is_some(),
        ),
        Projection::Full(c) => (&c.runner, &c.schema, false),
        Projection::Check(c) => (&c.runner, &c.schema, false),
        Projection::CacheAction(_) => {
            return Err("native cache action cannot produce runner check inputs".into());
        }
        Projection::Release(_) => {
            return Err("release configuration cannot produce check inputs".into());
        }
    };
    let program = program.as_str();
    let mut retained_originals = Originals::open(root, program)?;
    let dir = retained_originals.request_directory(&req)?;
    let mut originals = vec![];
    let p = if req.source == "local" {
        if req.selection != Selection::Collect {
            return Err("local CI producer only collects declared unit reports".into());
        }
        // Keep the original Units decoding error for a different local input type.
        let local;
        let c = if let Projection::Units(c) = &projection {
            c
        } else {
            local = decode(&config_bytes)?;
            units::validate(&local)?;
            &local
        };
        if c.collection.check_config != req.profile {
            return Err("collection profile binding mismatch".into());
        }
        let previous = req
            .prepared
            .as_ref()
            .ok_or("local collection endpoint preparation missing")?;
        let evidence = local_manifest(&req, c, previous)?;
        PreparedCheck {
            schema: prepared::RESPONSE.into(),
            request_sha256: sha256(&serde_json::to_vec(&req).map_err(|e| e.to_string())?),
            source: req.source.clone(),
            profile: req.profile.clone(),
            base: previous.base.clone(),
            candidate: previous.candidate.clone(),
            initial: previous.initial,
            scope: previous.scope.clone(),
            context: previous.context.clone(),
            evidence,
            originals: previous.originals.clone(),
        }
    } else {
        if req.prepared.is_some() {
            return Err("native preparation cannot consume local prepared endpoints".into());
        }
        let (event, (payload_path, payload_raw, payload), revision) = native_event_inputs(
            |flag| named_env(&opts, flag),
            |path| {
                let raw =
                    fs::read(&path).map_err(|e| format!("native event payload {path}: {e}"))?;
                let decoded: Value = decode(&raw)?;
                Ok((path, raw, decoded))
            },
        )?;
        let route = provider(
            schema == full::SCHEMA,
            schema == units::SCHEMA,
            schema == units::FULL_SCHEMA,
            standalone,
            req.selection == Selection::All,
        );
        let input = (&route, &projection);
        let (mut evidence, context, scope) = if let (Provider::Full, Projection::Full(c)) = input {
            if c.check_config != req.profile || !req.selection.matches(&c.scope) {
                return Err("full native profile binding mismatch".into());
            }
            if event != "workflow_dispatch" {
                return Err("full native check requires exact context dispatch".into());
            }
            let bytes = payload["inputs"]["context"]
                .as_str()
                .ok_or("full native exact context missing")?
                .as_bytes();
            if req.native_artifacts.as_ref().is_none_or(|a| {
                a.config_path != path
                    || a.config_sha256 != sha256(&config_bytes)
                    || a.directory != c.artifact_directory
            }) {
                return Err("full producer/upload contract mismatch".into());
            }
            let mut evidence = full::prepare(root, path, c, bytes, &revision)?;
            let report_raw = fs::read(no_symlink_parents(root, &c.preparation_path)?)
                .map_err(|e| e.to_string())?;
            let original = retained_originals.retain(&dir, "full-inputs", &report_raw)?;
            evidence["preparation_original"] = json!(original);
            originals.push(original);
            let ctx = Context {
                path: retained_originals
                    .retain(&dir, "native-context", bytes)?
                    .path,
                raw: bytes.to_vec(),
                sha256: sha256(bytes),
                semantic_digest: crate::value_digest(&decode::<Value>(bytes)?)?,
            };
            (evidence, Some(ctx), c.scope.clone())
        } else if let (Provider::Standalone, Projection::Units(c)) = input {
            let registered = c
                .standalone_profile
                .as_deref()
                .ok_or("standalone profile missing")?;
            let w = &c.collection;
            if registered != req.profile
                || w.facts_config.as_deref() != Some(&req.host_config)
                || req.native_artifacts.as_ref().is_none_or(|a| {
                    a.config_path != path
                        || a.config_sha256 != sha256(&config_bytes)
                        || a.directory != w.artifact_directory
                })
            {
                return Err("standalone native profile/facts/upload binding mismatch".into());
            }
            let standalone = standalone_request(
                &event,
                payload["created"] == true,
                payload["before"].as_str(),
                c.full_contexts
                    .as_ref()
                    .is_some_and(|ctx| ctx.worktree_origin.is_some()),
                payload["ref"].as_str(),
                &w.push_baselines,
            );
            let direct = if standalone {
                None
            } else {
                let repository = named_env(&opts, "--repository-env")?;
                let receipt: Value =
                    decode(crate::gating::env(crate::gating::DETECTION_ENV)?.as_bytes())?;
                let attempt = crate::gating::number("GITHUB_RUN_ATTEMPT")?;
                let source_matches = if let Some(proof) = receipt.get("initial_publication") {
                    c.initial_publication_event(&event, &payload, &repository)
                        .is_some_and(|policy| policy.matches_receipt(proof, &payload))
                } else {
                    c.promotion_branches(&event, &payload, &repository)
                        .is_some_and(|(target, development)| {
                            receipt["target"] == target
                                && receipt["development"] == development
                                && receipt["source"].is_object()
                        })
                };
                let same_repo = receipt["repository"] == repository;
                let same_event =
                    same_repo && receipt["event_sha256"] == crate::value_digest(&payload)?;
                let same_revision = receipt["workflow_source_revision"] == revision;
                let same_run = same_event
                    && source_matches
                    && same_revision
                    && receipt["run"] == crate::gating::number("GITHUB_RUN_ID")?;
                if !detector_receipt(
                    same_repo,
                    same_event,
                    source_matches,
                    same_revision,
                    same_run,
                    receipt["attempt"].as_u64(),
                    attempt,
                ) {
                    return Err(
                        "standalone detector receipt differs from the native event and workflow"
                            .into(),
                    );
                }
                Some(receipt)
            };
            units::generate(root, path, c, true)?;
            let mut evidence = super::prepare_policy_fixed(
                root, w, &event, &payload, &revision, true, None, true,
            )?;
            let candidate = evidence["candidate"]
                .as_str()
                .ok_or("missing standalone candidate")?;
            let facts = event_git::EventGit::new(root, w, candidate)?;
            if facts.blob(&revision, &w.workflow_path)?
                != fs::read(no_symlink_parents(root, &w.workflow_path)?)
                    .map_err(|e| e.to_string())?
                || sha256(&facts.blob(candidate, registered)?) != req.profile_sha256
            {
                return Err(
                    "standalone workflow or scoped profile differs from the fixed input".into(),
                );
            }
            if c.generated_template_baseline && event == "push" && evidence["initial"] == true {
                let repository = named_env(&opts, "--repository-env")?;
                if let Some(source) = crate::gather::generated_template(
                    root,
                    c,
                    &repository,
                    &payload,
                    candidate,
                    &facts,
                )? {
                    evidence["base"] = source["source_commit"].clone();
                    evidence["initial"] = json!(false);
                    evidence["mode"] = json!("delta");
                    evidence["source"] = json!("github-generated-template");
                    evidence["generated_template"] = source;
                    evidence["generated_template"]["git_facts"] = facts.observation()?;
                }
            }
            if let Some(receipt) = direct {
                crate::verified_literals::require_all(
                    &[
                        receipt["base"] == evidence["base"],
                        receipt["candidate"] == evidence["candidate"],
                    ],
                    "standalone detector receipt differs from the native before/after range",
                )?;
                let key = if receipt.get("initial_publication").is_some() {
                    "initial_publication"
                } else {
                    "promotion"
                };
                evidence[key] = receipt;
            }
            facts.close()?;
            let raw = serde_json::to_vec_pretty(&evidence).map_err(|e| e.to_string())?;
            publish(root, &w.context_path, &raw)?;
            let o = retained_originals.retain(&dir, "native-context", &raw)?;
            evidence["context_original"] = json!(o);
            originals.push(o);
            (evidence, None, None)
        } else if let (Provider::Units, Projection::Units(c)) = input {
            unit_request(
                &c.collection.schema,
                &c.collection.check_config,
                c.collection.facts_config.as_deref(),
                &req.profile,
                &req.host_config,
            )?;
            let unit = unit_id(&req.selection);
            units::profile(root, c)?;
            let upload = unit_upload(
                c.workflow(unit),
                req.native_artifacts.as_ref().map(|a| {
                    (
                        a.config_path.as_str(),
                        a.config_sha256.as_str(),
                        a.directory.as_str(),
                    )
                }),
                path,
                || sha256(&config_bytes),
                |w| w.artifact_directory.as_str(),
            );
            let (w, mut evidence, scope) = unit_event(
                upload,
                &req.selection,
                &c.gather,
                || {
                    aggregate_ready(
                        std::env::var(super::gating::NEEDS_ENV).ok(),
                        |s| decode::<Value>(s.as_bytes()),
                        |needs| needs["detect"]["result"].as_str(),
                    )
                },
                || units::prepare_all(root, path, c, &event, &payload, &revision),
                |id| units::prepare(root, path, c, id, &event, &payload, &revision),
            )?;
            let publication = publish(
                root,
                &w.context_path,
                &serde_json::to_vec_pretty(&evidence).map_err(|e| e.to_string())?,
            );
            if published_event(
                publication,
                &req.selection,
                || crate::native_inputs::registered_output(c).is_some(),
                |id| crate::native_inputs::capture_unit(root, c, id, &evidence),
            )? {
                let repository = named_env(&opts, "--repository-env")?;
                let gathered = super::gather::gather(root, path, c, &repository)?;
                let gathered: Value = decode(gathered.as_bytes())?;
                let retained = gathered["retained_report"]
                    .as_str()
                    .ok_or("gather original report missing")?;
                let o = retained_originals.identify(retained)?;
                evidence["gather"] = json!(o);
                originals.push(o);
                let o: prepared::Original =
                    serde_json::from_value(gathered["result"]["manifest_original"].clone())
                        .map_err(|e| e.to_string())?;
                retained_originals.verify(&o)?;
                evidence["manifest"] = json!(o);
                originals.push(o);
                if let Some(composition) = gathered["result"].get("input_composition") {
                    let o: prepared::Original =
                        serde_json::from_value(composition.clone()).map_err(|e| e.to_string())?;
                    retained_originals.verify(&o)?;
                    evidence["input_composition"] = json!(o);
                    originals.push(o);
                }
            }
            let context_raw =
                fs::read(no_symlink_parents(root, &w.context_path)?).map_err(|e| e.to_string())?;
            let o = retained_originals.retain(&dir, "native-context", &context_raw)?;
            evidence["context_original"] = json!(o);
            originals.push(o);
            let context = if let Some(contexts) = &c.full_contexts {
                let path =
                    units::context_path(unit, &contexts.collection, |id| &contexts.units[id]);
                let raw = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
                let ctx = full::automatic_context(&raw, &event, &payload, &evidence)?;
                let digest = sha256(&raw);
                let semantic_digest = crate::value_digest(&ctx)?;
                let binding = &evidence["full_context"];
                let original = unit_context(
                    (
                        binding["path"].as_str(),
                        binding["sha256"].as_str(),
                        binding["semantic_digest"].as_str(),
                    ),
                    path,
                    &digest,
                    &semantic_digest,
                    &raw,
                    |bytes| retained_originals.retain(&dir, "full-context", bytes),
                )?;
                Some(Context {
                    path: original.path,
                    sha256: digest,
                    semantic_digest,
                    raw,
                })
            } else {
                None
            };
            (evidence, context, scope)
        } else if let (Provider::Short, Projection::Check(c)) = input {
            if req.selection != Selection::All
                || c.schema != "chrono-github-ci/v4"
                || c.check_config != req.profile
                || c.facts_config.as_deref() != Some(&req.host_config)
            {
                return Err("native short profile/facts/scope binding mismatch".into());
            }
            if req.native_artifacts.as_ref().is_none_or(|a| {
                a.config_path != path
                    || a.config_sha256 != sha256(&config_bytes)
                    || a.directory != c.artifact_directory
            }) {
                return Err("native producer/upload contract mismatch".into());
            }
            if c.initial_inventory.as_ref().map(|p| p.path.as_str())
                != req.initial_profile.as_ref().map(|p| p.path.as_str())
            {
                return Err("native initial profile binding mismatch".into());
            }
            if let (Some(inventory), Some(binding)) = (&c.initial_inventory, &req.initial_profile) {
                let raw = fs::read(no_symlink_parents(root, &binding.path)?)
                    .map_err(|e| e.to_string())?;
                if sha256(&raw) != binding.sha256
                    || decode::<Value>(&raw)?
                        != serde_json::to_value(&inventory.profile).map_err(|e| e.to_string())?
                {
                    return Err("native initial inventory differs from bound profile".into());
                }
            }
            generate(root, path, true)?;
            let evidence = super::prepare(root, c, &event, &payload, &revision)?;
            publish(
                root,
                &c.context_path,
                &serde_json::to_vec_pretty(&evidence).map_err(|e| e.to_string())?,
            )?;
            let mut evidence = evidence;
            let context_raw =
                fs::read(no_symlink_parents(root, &c.context_path)?).map_err(|e| e.to_string())?;
            let o = retained_originals.retain(&dir, "native-context", &context_raw)?;
            evidence["context_original"] = json!(o);
            originals.push(o);
            (evidence, None, None)
        } else {
            return Err("unsupported CI provider/schema".into());
        };
        let payload = retained_originals.retain(&dir, "native-payload", &payload_raw)?;
        evidence["payload"] = json!(payload);
        evidence["payload_input_path"] = json!(payload_path);
        originals.push(payload);
        if let Some(ctx) = &context {
            originals.push(retained_originals.identify(&ctx.path)?);
        }
        evidence["originals"] = json!(originals);
        PreparedCheck {
            schema: prepared::RESPONSE.into(),
            request_sha256: sha256(&serde_json::to_vec(&req).map_err(|e| e.to_string())?),
            source: req.source.clone(),
            profile: req
                .profile_for(evidence["initial"].as_bool().unwrap_or(false))?
                .into(),
            base: evidence["base"].as_str().map(str::to_owned),
            candidate: evidence["candidate"]
                .as_str()
                .ok_or("native candidate missing")?
                .into(),
            initial: evidence["initial"].as_bool().unwrap_or(false),
            scope,
            context,
            evidence,
            originals,
        }
    };
    let facts =
        crate::event_git::EventGit::open(root, program, &req.host_config, &p.candidate, false)?;
    facts.verify_config(&p.candidate)?;
    if facts.blob(&p.candidate, path)? != config_bytes {
        return Err("input producer configuration differs from candidate".into());
    }
    if let Some(binding) = &req.initial_profile {
        if sha256(&facts.blob(&p.candidate, &binding.path)?) != binding.sha256 {
            return Err("native initial profile differs from candidate".into());
        }
    }
    let mut p = p;
    if let Projection::Check(c) = &projection {
        if let Some(preparation) = &c.selected_preparation {
            let original = preparation.run(
                root,
                &p,
                c,
                &req.host_config,
                &facts,
                &mut retained_originals,
                &dir,
            )?;
            if fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())? != config_bytes
            {
                return Err(format!(
                    "selected preparation changed its provider configuration; original: {}",
                    original.path
                ));
            }
            p.originals.push(original);
            p.evidence["originals"] = json!(p.originals);
        }
    }
    facts.close()?;
    let report = retained_originals.retain(
        &dir,
        "ci-inputs",
        &serde_json::to_vec(&p.evidence).map_err(|e| e.to_string())?,
    )?;
    let report_path = report.path.clone();
    p.originals.push(report);
    let current = p.evidence.get("current_observation").cloned();
    p.evidence = json!({"report_path":report_path,"report_sha256":file_identity(&no_symlink_parents(root,&report_path)?)?.0,"event":p.evidence["event"],"source":p.evidence["source"],"payload":{ "sha256":p.evidence["payload"]["sha256"],"path":p.evidence["payload"]["path"] }});
    if let Some(current) = current {
        p.evidence["current_observation"] = current;
    }
    retained_originals.validate_result(&req, &p)?;
    retained_originals.close()?;
    Ok(serde_json::to_string(&p).map_err(|e| e.to_string())? + "\n")
}
