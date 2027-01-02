//! Produce fixed endpoint originals in native jobs and compose them in collection.
#[cfg(verus_keep_ghost)]
use super as policy;
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::selected_jobs::key_texts;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn snapshot_export(operation: &str) -> (selected: bool)
    ensures selected == (operation@ == "capture"@ || operation@ == "capture-delta"@
        || operation@ == "pair"@ || operation@ == "compose"@),
{
    str::eq(operation, "capture") || str::eq(operation, "capture-delta")
        || str::eq(operation, "pair") || str::eq(operation, "compose")
}

pub fn inherit(name:&str, credential:bool, transport:bool) -> (keep:bool)
    ensures keep == (!credential && !transport && name@ != "GH_TOKEN"@ && name@ != "GITHUB_TOKEN"@),
{
    !credential && !transport && !str::eq(name,"GH_TOKEN") && !str::eq(name,"GITHUB_TOKEN")
}

pub fn stage_blob(existing:Option<bool>) -> (stage:Result<bool,()>)
    ensures stage == match existing { None => Ok(true), Some(true) => Ok(false), Some(false) => Err(()) },
{
    match existing { None => Ok(true), Some(true) => Ok(false), Some(false) => Err(()) }
}

pub fn successful_baseline(candidate:bool, status:Option<&str>) -> (valid:bool)
    ensures valid == (candidate && match status {
        Some(s) => s@ == "pass"@ || s@ == "warn"@, None => false }),
{
    candidate && match status { Some(s) => str::eq(s,"pass") || str::eq(s,"warn"), None => false }
}


/// Stage all base files before admitting the candidate. A changed endpoint
/// takes precedence over a missing file table on that same endpoint.
pub(crate) fn stage_endpoints<S,T,F:Fn(S,T)->Result<S,String>>(
    initial:S,base:&str,candidate:&str,left:(Option<&str>,Option<T>),
    right:(Option<&str>,Option<T>),stage:F,
) -> (out:Result<S,String>)
    requires forall|state:S,files:T| stage.requires((state,files)),
    ensures if !policy::optional_text_is(left.0,base) {
        out matches Err(e) && e@ == "E_NATIVE_INPUTS: detector pair has a different base"@
    } else if left.1.is_none() {
        out matches Err(e) && e@ == "E_NATIVE_INPUTS: detector pair files missing"@
    } else {
        (out matches Err(e) && stage.ensures((initial,left.1.unwrap()),Err(e))) ||
        (exists|s:S| #[trigger] stage.ensures((initial,left.1.unwrap()),Ok(s)) &&
            if !policy::optional_text_is(right.0,candidate) {
                out matches Err(e) && e@ == "E_NATIVE_INPUTS: detector pair has a different candidate"@
            } else if right.1.is_none() {
                out matches Err(e) && e@ == "E_NATIVE_INPUTS: detector pair files missing"@
            } else { stage.ensures((s,right.1.unwrap()),out) })
    },
{
    if !policy::text_is(left.0,base) {
        return Err("E_NATIVE_INPUTS: detector pair has a different base".to_owned());
    }
    let Some(files) = left.1 else { return Err("E_NATIVE_INPUTS: detector pair files missing".to_owned()); };
    let first = stage(initial,files);
    assert(stage.ensures((initial,files),first));
    let staged = first?;
    if !policy::text_is(right.0,candidate) {
        return Err("E_NATIVE_INPUTS: detector pair has a different candidate".to_owned());
    }
    let Some(files) = right.1 else { return Err("E_NATIVE_INPUTS: detector pair files missing".to_owned()); };
    stage(staged,files)
}

fn valid_digest(text:Option<&str>) -> (out:Option<&str>)
    ensures out == match text {
        Some(s) if super::gating::digest_text(s@) => Some(s), _ => None,
    },
{
    let s = text?;
    if super::codec::is_digest(s) { Some(s) } else { None }
}

pub(crate) fn detector_blob<'a>(absent:bool,sha:Option<&'a str>,blob:Option<&'a str>,length:Option<u64>)
    -> (out:Result<Option<(&'a str,&'a str,u64)>,&'static str>)
    ensures if absent { out == Ok::<_,&str>(None) }
        else if !(sha matches Some(d) && super::gating::digest_text(d@)) {
            out matches Err(e) && e@ == "E_NATIVE_INPUTS: invalid detector blob digest"@
        } else if blob.is_none() { out matches Err(e) && e@ == "E_NATIVE_INPUTS: detector blob missing"@ }
        else if length.is_none() { out matches Err(e) && e@ == "E_NATIVE_INPUTS: invalid detector blob length"@ }
        else { out == Ok::<_,&str>(Some((sha.unwrap(),blob.unwrap(),length.unwrap()))) },
{
    if absent { return Ok(None); }
    let Some(d) = valid_digest(sha) else { return Err("E_NATIVE_INPUTS: invalid detector blob digest"); };
    let Some(b) = blob else { return Err("E_NATIVE_INPUTS: detector blob missing"); };
    let Some(n) = length else { return Err("E_NATIVE_INPUTS: invalid detector blob length"); };
    Ok(Some((d,b,n)))
}

/// An existing destination is acceptable only with identical bytes. Other
/// link failures do not open the destination or change the original error.
pub(crate) fn staged_link<F:FnOnce()->Result<(String,u64),String>>(
    exists:bool,sha:&str,length:u64,identify:F,
) -> (out:Result<bool,String>)
    requires exists ==> identify.requires(()),
    ensures if !exists { out == Ok::<bool,String>(false) } else {
        (out matches Err(e) && identify.ensures((),Err(e))) ||
        (exists|d:String,n:u64| #[trigger] identify.ensures((),Ok((d,n))) &&
            out == Ok::<bool,String>(d@ == sha@ && n == length))
    },
{
    if !exists { return Ok(false); }
    let observed = identify();
    assert(identify.ensures((),observed));
    let (d,n) = observed?;
    Ok(d.as_str() == sha && n == length)
}

/// Without a registered detector artifact all reads must stay local.
pub(crate) fn archive_sources<A,P,L:FnOnce(A)->Result<BTreeMap<String,P>,String>>(
    detector:Option<A>,load:L,
) -> (out:Result<BTreeMap<String,P>,String>)
    requires forall|a:A| detector == Some(a) ==> #[trigger] load.requires((a,)),
    ensures match detector {
        None => out matches Ok(files) && files@ == Map::<String,P>::empty(),
        Some(a) => load.ensures((a,),out),
    },
{
    match detector { None => Ok(BTreeMap::new()), Some(a) => load(a) }
}

/// Check the report descriptor before choosing a shared or local copy.
pub(crate) fn archive_member<'a>(row:Descriptor<'a>,directory:&str,logical:&str)
    -> (out:Result<(&'a str,u64,String),String>)
    ensures if !(row.digest matches Some(d) && super::gating::digest_text(d@)) {
        out matches Err(e) && e@ == "invalid protected baseline member digest"@
    } else if row.length.is_none() {
        out matches Err(e) && e@ == "invalid protected baseline member length"@
    } else if !policy::optional_text_is(row.schema,"chrono-retained-blob/v1") ||
        !(row.storage matches Some(p) && p@ == directory@ + ("blobs/"@ + row.digest.unwrap()@)) {
        out matches Err(e) && e@ == "protected baseline storage differs for "@ + logical@
    } else {
        out matches Ok((d,n,path)) && row.digest == Some(d) && row.length == Some(n)
            && path@ == "blobs/"@ + d@
    },
{
    let Some(d) = valid_digest(row.digest) else {
        return Err("invalid protected baseline member digest".to_owned());
    };
    let Some(n) = row.length else { return Err("invalid protected baseline member length".to_owned()); };
    let member = joined("blobs/",d);
    if !policy::text_is(row.schema,"chrono-retained-blob/v1") ||
        !policy::text_is(row.storage,joined(directory,member.as_str()).as_str()) {
        return Err(joined("protected baseline storage differs for ",logical));
    }
    Ok((d,n,member))
}

pub(crate) open spec fn same_profile(current:Option<&str>,commit:bool,platform:Option<&str>,profile:bool)
    -> bool {
    current matches Some(p) && p@.len() != 0 && commit && policy::optional_text_is(platform,p) && profile
}

/// Do not digest an unrelated configuration or read an unbound original.
pub(crate) fn archive_snapshot<H:FnOnce()->Result<bool,String>,R:FnOnce()->Result<bool,String>>(
    current:Option<&str>,commit:bool,platform:Option<&str>,profile:bool,hash:H,original:R,
) -> (out:Result<(),String>)
    requires same_profile(current,commit,platform,profile) ==> hash.requires(()),
        same_profile(current,commit,platform,profile) && hash.ensures((),Ok(true)) ==> original.requires(()),
    ensures if !(current matches Some(p) && p@.len() != 0) {
        out matches Err(e) && e@ == "current unit platform selection missing"@
    } else {
        let mismatch = out matches Err(e) && e@ == "protected baseline snapshot commit or effective profile differs"@;
        if !same_profile(current,commit,platform,profile) { mismatch } else {
            (out matches Err(e) && hash.ensures((),Err(e))) || (hash.ensures((),Ok(false)) && mismatch) ||
            (hash.ensures((),Ok(true)) && (
                (out matches Err(e) && original.ensures((),Err(e))) ||
                (original.ensures((),Ok(false)) && (out matches Err(e) &&
                    e@ == "protected unit pair differs from its original candidate capture"@)) ||
                (original.ensures((),Ok(true)) && out is Ok)))
        }
    },
{
    let name = match current {
        Some(p) if !p.is_empty() => p,
        _ => return Err("current unit platform selection missing".to_owned()),
    };
    if !commit || !policy::text_is(platform,name) || !profile || !hash()? {
        return Err("protected baseline snapshot commit or effective profile differs".to_owned());
    }
    if !original()? {
        return Err("protected unit pair differs from its original candidate capture".to_owned());
    }
    Ok(())
}

pub(crate) fn archive_input<'a,F:FnOnce(&'a str,&'a str)->bool>(
    absent:bool,blob:Option<&'a str>,sha:Option<&'a str>,length:Option<u64>,reported:F,
) -> (out:Result<Option<&'a str>,&'static str>)
    requires forall|b:&'a str,d:&'a str| blob == Some(b) && sha == Some(d) ==> #[trigger] reported.requires((b,d)),
    ensures if absent { out == Ok::<_,&str>(None) }
        else if blob.is_none() { out matches Err(e) && e@ == "missing protected baseline blob"@ }
        else if !(sha matches Some(d) && super::gating::digest_text(d@)) {
            out matches Err(e) && e@ == "invalid protected baseline file digest"@
        } else {
            let b = blob.unwrap();
            let d = sha.unwrap();
            let mismatch = out matches Err(e) && e@ == "protected baseline input reference differs from the unit report"@;
            if b@ != ".chrono-harness/state/inputs/blobs/"@ + d@ || length.is_none() { mismatch }
            else { (reported.ensures((b,d),false) && mismatch) ||
                (reported.ensures((b,d),true) && out == Ok::<_,&str>(Some(b))) }
        },
{
    if absent { return Ok(None); }
    let Some(b) = blob else { return Err("missing protected baseline blob"); };
    let Some(d) = valid_digest(sha) else { return Err("invalid protected baseline file digest"); };
    if b != joined(".chrono-harness/state/inputs/blobs/",d).as_str() || length.is_none() || !reported(b,d) {
        return Err("protected baseline input reference differs from the unit report");
    }
    Ok(Some(b))
}


/// Only a cross-device link failure permits copying the source.
pub(crate) fn copy_fallback<E,F:FnOnce()->Result<(),E>>(cross_device:bool,error:E,copy:F)
    -> (out:Result<(),E>)
    requires cross_device ==> copy.requires(()),
    ensures if cross_device { copy.ensures((),out) } else { out == Err::<(),E>(error) },
{
    if cross_device { copy() } else { Err(error) }
}

/// Validate every reference, but restore a repeated logical path only once.
pub(crate) fn retain_once<'a,F:FnOnce(&'a str)->Result<(),String>>(
    seen:&mut BTreeSet<&'a str>,logical:&'a str,retain:F,
) -> (out:Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), vstd::std_specs::btree::btree_set_inv(old(seen)),
        !old(seen).deep_view().contains(logical@) ==> retain.requires((logical,)),
    ensures vstd::std_specs::btree::btree_set_inv(final(seen)),
        final(seen).deep_view() == old(seen).deep_view().insert(logical@),
        if old(seen).deep_view().contains(logical@) { out is Ok } else { retain.ensures((logical,),out) },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&str>());
    }
    if seen.insert(logical) { retain(logical) } else { Ok(()) }
}

/// Validate both identities before decoding a manifest or looking up a
/// member. The archived detector can run on a different attempt than the
/// current collection, but must agree with the recorded baseline attempt.
pub(crate) fn baseline_detector<T,F:FnOnce()->Result<T,String>>(
    run:Option<u64>, attempt:Option<u64>, expected_run:u64, expected_attempt:u64,
    repository:bool, event:Option<&str>, head:bool, candidate:bool, load:F,
) -> (out:Result<T,String>)
    requires run == Some(expected_run) && attempt == Some(expected_attempt) && repository &&
        policy::optional_text_is(event,"push") && head && candidate ==> load.requires(()),
    ensures if run == Some(expected_run) && attempt == Some(expected_attempt) && repository &&
        policy::optional_text_is(event,"push") && head && candidate { load.ensures((),out) }
        else { out matches Err(e) && e@ == "protected baseline detector run identity differs"@ },
{
    if let Err(e) = policy::require_all(&[run == Some(expected_run), attempt == Some(expected_attempt),
        repository,policy::text_is(event,"push"),head,candidate],
        "protected baseline detector run identity differs") { return Err(e.to_owned()); }
    load()
}

/// An invalid event cannot read the report. A failed report must stop
/// before selecting the detector or opening any retained member.
pub(crate) fn baseline_report<R,F:FnOnce()->Result<R,String>,V:FnOnce(&R)->(bool,Option<&str>)>(
    push:bool, candidate:bool, revision:bool, job:bool, scope:bool, read:F, fields:V,
) -> (out:Result<R,String>)
    requires push && candidate && revision && job && scope ==> read.requires(()),
        forall|r:R| push && candidate && revision && job && scope && #[trigger] read.ensures((),Ok(r)) ==> fields.requires((&r,)),
    ensures if !push || !candidate || !revision || !job || !scope {
        out matches Err(e) && e@ == "protected baseline artifact event or unit differs"@
    } else {
        (out matches Err(e) && read.ensures((),Err(e))) ||
        (exists|report:R,same:bool,status:Option<&str>|
            read.ensures((),Ok(report)) && #[trigger] fields.ensures((&report,),(same,status)) &&
            if same && (status matches Some(s) && (s@ == "pass"@ || s@ == "warn"@)) {
                out == Ok::<R,String>(report)
            } else { out matches Err(e) && e@ == "protected baseline unit report lacks a successful candidate"@ })
    },
{
    if let Err(e) = policy::require_all(&[push,candidate,revision,job,scope],"protected baseline artifact event or unit differs") { return Err(e.to_owned()); }
    let observed = read();
    assert(read.ensures((),observed));
    let report = observed?;
    let (same,text) = fields(&report);
    assert(fields.ensures((&report,),(same,text)));
    if !successful_baseline(same,text) {
        return Err("protected baseline unit report lacks a successful candidate".to_owned());
    }
    Ok(report)
}

/// Validate the first occurrence before staging. Aliases with exactly the
/// same record are already staged. A conflict precedes any second read.
pub(crate) fn stage_input<P,R:FnOnce()->Result<(P,String,u64),String>,L:FnOnce(P)->Result<(),String>>(
    logical:&str, digest:&str, length:u64, existing:Option<bool>, read:R, link:L,
) -> (out:Result<bool,String>)
    requires existing.is_none() ==> read.requires(()),
        forall|p:P,hash:String| existing.is_none() && hash@ == digest@ &&
            #[trigger] read.ensures((),Ok((p,hash,length))) ==> link.requires((p,)),
    ensures match existing {
        Some(true) => out == Ok::<bool,String>(false),
        Some(false) => out matches Err(e) && e@ == "E_NATIVE_INPUTS: conflicting detector blob "@ + logical@,
        None => (out matches Err(e) && read.ensures((),Err(e))) ||
            (exists|p:P,hash:String,len:u64| #[trigger] read.ensures((),Ok((p,hash,len))) &&
                if hash@ != digest@ || len != length {
                    out matches Err(e) && e@ == "E_NATIVE_INPUTS: detector blob differs from pair: "@ + logical@
                } else {
                    (out matches Err(e) && link.ensures((p,),Err(e))) ||
                    (link.ensures((p,),Ok(())) && out == Ok::<bool,String>(true))
                }),
    },
{
    match stage_blob(existing) {
        Err(()) => return Err(joined("E_NATIVE_INPUTS: conflicting detector blob ",logical)),
        Ok(false) => return Ok(false),
        Ok(true) => {},
    }
    let observed = read();
    assert(read.ensures((),observed));
    let (p,hash,len) = observed?;
    if !str::eq(hash.as_str(),digest) || len != length {
        return Err(joined("E_NATIVE_INPUTS: detector blob differs from pair: ",logical));
    }
    link(p)?;
    Ok(true)
}

/// Restrict the check to the part of the detector manifest consumed by
/// this unit. Extra detector blobs belong to other units.
pub(crate) fn referenced(keys:&BTreeSet<&str>, digest:&str) -> (keep:bool)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), vstd::std_specs::btree::btree_set_inv(keys),
    ensures keep == keys.deep_view().contains(digest@),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&str>());
    }
    keys.contains(&digest)
}

/// strip_suffix supplies a candidate directory. A bare member name or
/// a suffix in the middle of a component is not a manifest path.
pub(crate) fn manifest_directory(prefix:Option<&str>) -> (out:Result<&str,&'static str>)
    ensures if prefix matches Some(dir) && dir.spec_bytes().len() > 0 && dir.spec_bytes().last() == 47 {
        out == Ok::<_,&str>(prefix.unwrap())
    } else { out matches Err(e) && e@ == "unexpected protected baseline detector manifest path"@ },
{
    if let Some(dir) = prefix {
        let bytes = dir.as_bytes();
        if !bytes.is_empty() && bytes[bytes.len()-1] == b'/' { return Ok(dir); }
    }
    Err("unexpected protected baseline detector manifest path")
}

/// Shared originals take precedence. Do not fall back to a local copy on
/// any read error or identity mismatch.
pub(crate) fn archived_copy<P,L:FnOnce()->Result<P,String>,R:FnOnce(&P)->Result<(String,u64),String>>(
    logical:&str, digest:&str, length:u64, shared:Option<P>, local:L, read:R,
) -> (out:Result<P,String>)
    requires shared.is_none() ==> local.requires(()),
        forall|p:P| shared == Some(p) || shared.is_none() && local.ensures((),Ok(p)) ==> #[trigger] read.requires((&p,)),
    ensures (shared.is_none() && (out matches Err(e) && local.ensures((),Err(e)))) ||
        (exists|p:P,r:Result<(String,u64),String>| #[trigger] read.ensures((&p,),r) &&
            (shared == Some(p) || shared.is_none() && local.ensures((),Ok(p))) && match r {
                Err(e) => out == Err::<P,String>(e),
                Ok((hash,len)) => if hash@ == digest@ && len == length { out == Ok::<P,String>(p) }
                    else { out matches Err(e) && e@ == "protected baseline blob differs: "@ + logical@ },
            }),
{
    let path = match shared {
        Some(p) => p,
        None => {
            let found = local();
            assert(local.ensures((),found));
            found?
        },
    };
    let result = read(&path);
    assert(read.ensures((&path,),result));
    let (hash,len) = result?;
    if !str::eq(hash.as_str(),digest) || len != length {
        return Err(joined("protected baseline blob differs: ",logical));
    }
    Ok(path)
}

pub fn composition_receipt(schema:bool, base:bool, candidate:bool, output:bool, digest:bool)
    -> (valid:bool)
    ensures valid == (schema && base && candidate && output && digest),
{
    schema && base && candidate && output && digest
}

pub enum Receipt<E> { Saved, NotSaved(E), Failed(E), Both(E,E) }
pub fn receipt<E>(command:Result<(),E>, retained:Result<(),E>) -> (state:Receipt<E>)
    ensures state == match (command,retained) {
        (Ok(()),Ok(())) => Receipt::Saved, (Ok(()),Err(b)) => Receipt::NotSaved(b),
        (Err(a),Ok(())) => Receipt::Failed(a), (Err(a),Err(b)) => Receipt::Both(a,b),
    },
{
    match (command,retained) {
        (Ok(()),Ok(())) => Receipt::Saved, (Ok(()),Err(b)) => Receipt::NotSaved(b),
        (Err(a),Ok(())) => Receipt::Failed(a), (Err(a),Err(b)) => Receipt::Both(a,b),
    }
}


pub fn native_collection_has_sources(selected: usize) -> (available: bool)
    ensures available == (selected > 0),
{
    selected > 0
}

// Reject an empty collection before acquiring the endpoints or the composer.
pub(crate) fn needs_source_jobs(count: usize) -> (mode: Result<bool, &'static str>)
    ensures mode.is_ok() == (count > 0),
        mode is Ok ==> mode.unwrap() == (count > 1),
        mode is Err ==> mode->Err_0@ == "E_NATIVE_INPUTS: no original sources for collection"@,
{
    if !native_collection_has_sources(count) {
        return Err("E_NATIVE_INPUTS: no original sources for collection");
    }
    Ok(count > 1)
}

// For multiple sources the collector identity takes precedence over missing job fields.
pub(crate) fn collection_job<'a>(collector: Option<&'a str>, present: &[bool])
    -> (job: Result<&'a str, &'static str>)
    ensures ({
        let named = collector is Some && collector.unwrap()@ != ""@;
        let complete = forall|i:int| 0 <= i < present.len() ==> #[trigger] present[i];
        &&& job.is_ok() == (named && complete)
        &&& (job is Ok ==> job.unwrap() == collector.unwrap())
        &&& (job is Err ==> job->Err_0@ == if !named {
            "E_NATIVE_INPUTS: collection job identity missing"@
        } else {
            "E_NATIVE_INPUTS: multi-unit composition requires all source jobs"@
        })
    }),
{
    let name = match collector {
        Some(s) if !str::eq(s, "") => s,
        _ => return Err("E_NATIVE_INPUTS: collection job identity missing"),
    };
    policy::require_all(present, "E_NATIVE_INPUTS: multi-unit composition requires all source jobs")?;
    Ok(name)
}

pub(crate) fn detector_manifest_path(directory: &str) -> (path: String)
    ensures path@ == directory@ + "native-inputs/manifest.json"@,
{
    let mut path = directory.to_owned();
    path.push_str("native-inputs/manifest.json");
    path
}

/// Match keys by Rust string content (the two strings need not share an allocation).
pub(crate) open spec fn found<P>(files: Map<String,P>, digest: &str, file: Option<&P>) -> bool {
    match file {
        None => !key_texts(files).contains(digest@),
        Some(p) => exists|k:String| #[trigger] files.contains_key(k) && k@ == digest@ && files[k] == *p,
    }
}

fn lookup<'a,P>(files: &'a BTreeMap<String,P>, digest: &str) -> (file: Option<&'a P>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(files),
    ensures found(files@, digest, file),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    files.get(&digest.to_owned())
}

fn joined(prefix: &str, suffix: &str) -> (text: String)
    ensures text@ == prefix@ + suffix@,
{
    let mut text = prefix.to_owned();
    text.push_str(suffix);
    text
}

/// Command and retention are independent. A second error never hides the first.
pub(crate) open spec fn delivered(label:&str, report:&str, command:Result<(),String>,
    saved:Result<(),String>, out:Result<(),String>) -> bool {
    match command {
        Ok(()) => match saved { Ok(()) => out is Ok, Err(r) => out == Err::<(),_>(r) },
        Err(e) => {
            let prefix = "E_NATIVE_INPUTS: "@ + label@ + ": "@ + e@;
            out matches Err(m) && m@ == match saved {
                Ok(()) => prefix + "; receipt "@ + report@,
                Err(r) => prefix + "; receipt: "@ + r@,
            }
        },
    }
}

fn command_receipt(label:&str, report:&str, command:Result<(),String>, saved:Result<(),String>)
    -> (out:Result<(),String>)
    ensures delivered(label,report,command,saved,out),
{
    let (first,second) = match receipt(command,saved) {
        Receipt::Saved => return Ok(()),
        Receipt::NotSaved(e) => return Err(e),
        Receipt::Failed(e) => (e,None),
        Receipt::Both(e,r) => (e,Some(r)),
    };
    let mut text = joined("E_NATIVE_INPUTS: ",label);
    text.push_str(": ");
    text.push_str(&first);
    match second {
        None => { text.push_str("; receipt "); text.push_str(report); },
        Some(r) => { text.push_str("; receipt: "); text.push_str(&r); },
    }
    Err(text)
}

#[verifier::prophetic]
pub(crate) open spec fn retained<'a,O,W:Fn(&str,&[u8])->Result<(),String>,
    S:FnOnce(&'a O,&str,&str)->Result<Vec<u8>,String>>(
    p:&'a O, stem:Seq<char>, report:&str, stdout:&'a [u8], stderr:&'a [u8],
    write:W, save:S, out:Result<(),String>,
) -> bool {
    exists|a:&str,first:Result<(),String>|
        a@ == stem + ".stdout"@
        && #[trigger] write.ensures((a,stdout),first) && match first {
            Err(_) => out == first,
            Ok(()) => exists|b:&str,next:Result<(),String>| b@ == stem + ".stderr"@
                && #[trigger] write.ensures((b,stderr),next)
                && match next {
                    Err(_) => out == next,
                    Ok(()) => exists|json:Result<Vec<u8>,String>| #[trigger] save.ensures((p,a,b),json)
                        && match json {
                            Err(e) => out == Err::<(),_>(e),
                            Ok(bytes) => exists|data:&[u8]| data@ == bytes@
                                && #[trigger] write.ensures((report,data),out),
                        },
                },
        }
}

fn retain_streams<'a,O,W:Fn(&str,&[u8])->Result<(),String>,
    S:FnOnce(&'a O,&str,&str)->Result<Vec<u8>,String>>(
    p:&'a O, stem:&str, report:&str, stdout:&'a [u8], stderr:&'a [u8], write:W, save:S,
) -> (out:Result<(),String>)
    requires forall|a:&str| a@ == stem@ + ".stdout"@ ==> #[trigger] write.requires((a,stdout)),
        forall|b:&str| b@ == stem@ + ".stderr"@ ==> #[trigger] write.requires((b,stderr)),
        forall|a:&str,b:&str| a@ == stem@ + ".stdout"@ && b@ == stem@ + ".stderr"@
            ==> #[trigger] save.requires((p,a,b)),
        forall|data:&[u8]| #[trigger] write.requires((report,data)),
    ensures retained(p,stem@,report,stdout,stderr,write,save,out),
{
    let a = joined(stem,".stdout");
    let b = joined(stem,".stderr");
    let a = a.as_str();
    let b = b.as_str();
    let first = write(a,stdout);
    assert(write.ensures((a,stdout),first));
    first?;
    let next = write(b,stderr);
    assert(write.ensures((b,stderr),next));
    next?;
    let json = save(p,a,b);
    assert(save.ensures((p,a,b),json));
    let bytes = json?;
    let data = bytes.as_slice();
    write(report,data)
}

/// Observation failure has no streams. Its JSON encoding and write errors have
/// distinct diagnostics from failures after a complete terminal observation.
pub(crate) fn deliver_command<'a,O,X,E,W,S,F>(
    observed:Result<&'a O,&'a String>, args:&[String], transfer:Option<X>,
    directory:&str, label:&str, evaluate:E, write:W, save:S, failure:F,
) -> (out:Result<(),String>)
    where E:FnOnce(&'a O,Option<X>)->(Result<(),String>,&'a [u8],&'a [u8]),
        W:Fn(&str,&[u8])->Result<(),String>, S:FnOnce(&'a O,&str,&str)->Result<Vec<u8>,String>,
        F:FnOnce(&[String],&String)->Result<Vec<u8>,String>,
    requires
        forall|p:&'a O| observed == Ok::<_,&String>(p) ==> #[trigger] evaluate.requires((p,transfer)),
        forall|e:&'a String| observed == Err::<&O,_>(e) ==> #[trigger] failure.requires((args,e)),
        forall|file:&str,bytes:&[u8]| (file@ == directory@ + label@ + ".json"@
            || (observed is Ok && (file@ == directory@ + label@ + ".stdout"@
                || file@ == directory@ + label@ + ".stderr"@))) ==> #[trigger] write.requires((file,bytes)),
        forall|p:&'a O,a:&str,b:&str| observed == Ok::<_,&String>(p)
            && a@ == directory@ + label@ + ".stdout"@ && b@ == directory@ + label@ + ".stderr"@
            ==> #[trigger] save.requires((p,a,b)),
    ensures exists|report:&str| #[trigger] report@ == directory@ + label@ + ".json"@ && match observed {
        Err(e) => exists|encoded:Result<Vec<u8>,String>| #[trigger] failure.ensures((args,e),encoded)
            && match encoded {
                Err(r) => out == Err::<(),_>(r),
                Ok(bytes) => exists|data:&[u8],saved:Result<(),String>| data@ == bytes@
                    && #[trigger] write.ensures((report,data),saved) && match saved {
                        Ok(()) => delivered(label,report,Err(*e),saved,out),
                        Err(r) => out matches Err(m) && m@ == e@ + "; "@ + label@ + " receipt: "@ + r@,
                    },
            },
        Ok(p) => exists|cmd:Result<(),String>,stdout:&'a [u8],stderr:&'a [u8],saved:Result<(),String>|
            #[trigger] evaluate.ensures((p,transfer),(cmd,stdout,stderr))
            && #[trigger] retained(p,directory@ + label@,report,stdout,stderr,write,save,saved)
            && delivered(label,report,cmd,saved,out),
    },
{
    let stem = joined(directory,label);
    let file = joined(&stem,".json");
    let report = file.as_str();
    match observed {
        Err(e) => {
            let encoded = failure(args,e);
            assert(failure.ensures((args,e),encoded));
            let bytes = encoded?;
            let data = bytes.as_slice();
            let saved = write(report,data);
            assert(write.ensures((report,data),saved));
            match saved {
                Ok(()) => command_receipt(label,report,Err(e.clone()),Ok(())),
                Err(r) => {
                    let mut text = joined(e,"; ");
                    text.push_str(label);
                    text.push_str(" receipt: ");
                    text.push_str(&r);
                    Err(text)
                },
            }
        },
        Ok(p) => {
            let (cmd,stdout,stderr) = evaluate(p,transfer);
            assert(evaluate.ensures((p,transfer),(cmd,stdout,stderr)));
            let saved = retain_streams(p,&stem,report,stdout,stderr,write,save);
            command_receipt(label,report,cmd,saved)
        },
    }
}

/// Only read the registered pair after its producer has succeeded.
pub(crate) fn captured_pair<'a,C,R>(output:Option<&'a str>, capture:C, read:R)
    -> (out:Result<Vec<u8>,String>)
    where C:FnOnce(&'a str)->Result<(),String>, R:FnOnce(&'a str)->Result<Vec<u8>,String>,
    requires forall|path:&'a str| output == Some(path) ==> #[trigger] capture.requires((path,)),
        forall|path:&'a str, r:Result<(),String>| output == Some(path)
            && #[trigger] capture.ensures((path,),r) && r.is_ok() ==> read.requires((path,)),
    ensures match output {
        None => out matches Err(e) && e@ == "native inputs not registered"@,
        Some(path) => exists|r:Result<(),String>| #[trigger] capture.ensures((path,),r)
            && match r {
                Err(e) => out == Err::<Vec<u8>,String>(e),
                Ok(()) => read.ensures((path,),out),
            },
    },
{
    let Some(path) = output else { return Err("native inputs not registered".to_owned()); };
    let result = capture(path);
    assert(capture.ensures((path,),result));
    match result {
        Err(e) => Err(e),
        Ok(()) => {
            assert(read.requires((path,)));
            read(path)
        },
    }
}

/// A failed save keeps its own diagnostic. Only a successful close releases the identity.
pub(crate) fn retain_collection<'a,S,T,Save,Close>(
    opened:Result<S,String>, directory:&str, pair:&'a [u8], save:Save, close:Close,
) -> (out:Result<T,String>)
    where Save:FnOnce(S,String,&'static str,&'a [u8])->(S,Result<T,String>),
        Close:FnOnce(S)->Result<(),String>,
    requires forall|s:S,dir:String| #[trigger] save.requires((s,dir,"native-collection-inputs",pair)),
        forall|s:S| #[trigger] close.requires((s,)),
    ensures match opened {
        Err(e) => out == Err::<T,String>(e),
        Ok(s) => exists|dir:String, next:S, r:Result<T,String>|
            #[trigger] save.ensures((s,dir,"native-collection-inputs",pair),(next,r))
            && dir@ == directory@ + "preparation/"@
            && match r {
                Err(_) => out == r,
                Ok(_) => exists|end:Result<(),String>| #[trigger] close.ensures((next,),end)
                    && match end {
                        Err(e) => out == Err::<T,String>(e),
                        Ok(()) => out == r,
                    },
            },
    },
{
    let s = opened?;
    let dir = joined(directory,"preparation/");
    let (next,r) = save(s,dir,"native-collection-inputs",pair);
    assert(save.ensures((s,dir,"native-collection-inputs",pair),(next,r)));
    let original = r?;
    let end = close(next);
    assert(close.ensures((next,),end));
    end?;
    Ok(original)
}

#[verifier::prophetic]
pub(crate) open spec fn restored<P,Link:Fn(&P,String,String,&str)->Result<(),String>>(
    files: Map<String,P>, destination: &str, request: Option<&str>, link:Link, result:Result<(),String>,
) -> bool {
    match request {
        None => result matches Err(e) && e@ == "invalid shared blob digest"@,
        Some(digest) => if key_texts(files).contains(digest@) {
            exists|p:&P, dir:String, output:String|
                #[trigger] link.ensures((p,dir,output,digest),result)
                && found(files,digest,Some(p)) && dir@ == destination@ + "/blobs"@
                && output@ == dir@ + "/"@ + digest@
        } else {
            result matches Err(e) && e@ == "unit depends on missing detector original "@ + digest@
        },
    }
}

fn restore_one<P,Link:Fn(&P,String,String,&str)->Result<(),String>>(
    files:&BTreeMap<String,P>, destination:&str, request:Option<&str>, link:&Link,
) -> (result:Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(files),
        forall|p:&P,d:String,o:String,k:&str| link.requires((p,d,o,k)),
    ensures restored(files@,destination,request,*link,result),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let Some(digest) = request else { return Err("invalid shared blob digest".to_owned()); };
    let Some(original) = lookup(files,digest) else {
        return Err(joined("unit depends on missing detector original ",digest));
    };
    let dir = joined(destination,"/blobs");
    let mut output = joined(dir.as_str(),"/");
    output.push_str(digest);
    let result = link(original,dir,output,digest);
    assert(link.ensures((original,dir,output,digest),result));
    result
}

#[verifier::prophetic]
pub(crate) open spec fn link_passed<P,Link:Fn(&P,String,String,&str)->Result<(),String>>(
    files:Map<String,P>, dest:&str, request:Option<&str>, link:Link,
) -> bool {
    exists|r:Result<(),String>| #[trigger] restored(files,dest,request,link,r) && r.is_ok()
}

/// Preserve the request order, including duplicates. Stop at the first failed link.
#[verifier::prophetic]
pub(crate) open spec fn restored_prefix<P,Link:Fn(&P,String,String,&str)->Result<(),String>>(
    files:Map<String,P>, dest:&str, requests:Seq<Option<&str>>, link:Link, end:int, out:Result<(),String>,
) -> bool {
    &&& 0 <= end <= requests.len()
    &&& forall|i:int| 0 <= i < end ==> #[trigger] link_passed(files,dest,requests[i],link)
    &&& if out.is_ok() { end == requests.len() }
        else { end < requests.len() && restored(files,dest,requests[end],link,out) }
}

pub(crate) fn restore_batch<P,Link:Fn(&P,String,String,&str)->Result<(),String>>(
    files:&BTreeMap<String,P>, dest:&str, requests:Option<Option<Vec<Option<&str>>>>, link:Link,
) -> (out:Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(files),
        forall|p:&P,d:String,o:String,k:&str| link.requires((p,d,o,k)),
    ensures if requests.is_none() { out.is_ok() } else if requests.unwrap().is_none() {
        out matches Err(e) && e@ == "invalid shared blob projection"@
    } else { exists|end:int| #[trigger] restored_prefix(files@,dest,requests.unwrap().unwrap()@,link,end,out)
    },
{
    let Some(projection) = requests else { return Ok(()); };
    let Some(rows) = projection else { return Err("invalid shared blob projection".to_owned()); };
    let mut i = 0usize;
    while i < rows.len()
        invariant requests == Some(Some(rows)), i <= rows.len(), vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(files),
            forall|p:&P,d:String,o:String,k:&str| link.requires((p,d,o,k)),
            forall|j:int| 0 <= j < i ==> #[trigger] link_passed(files@,dest,rows@[j],link),
        decreases rows.len() - i,
    {
        let result = restore_one(files,dest,rows[i],&link);
        if result.is_err() {
            assert(requests.unwrap().unwrap()@ == rows@);
            assert(restored_prefix(files@,dest,requests.unwrap().unwrap()@,link,i as int,result));
            return result;
        }
        assert(result.is_ok());
        assert(link_passed(files@,dest,rows@[i as int],link));
        i += 1;
    }
    assert(restored_prefix(files@,dest,rows@,link,i as int,Ok(())));
    Ok(())
}

/// Native code borrows the manifest fields in their original iteration order.
pub(crate) struct Descriptor<'a> {
    pub digest: Option<&'a str>,
    pub storage: Option<&'a str>,
    pub schema: Option<&'a str>,
    pub length: Option<u64>,
}

#[verifier::prophetic]
pub(crate) open spec fn descriptor_result<P,Read:Fn(String)->Result<(P,String,u64),String>>(
    expected: Map<String,u64>, dir:&str, prefix:&str, row:&Descriptor, read:Read,
    out: Result<Option<(String,P)>,String>,
) -> bool {
    match row.digest {
        None => out matches Err(e) && e@ == "missing detector digest"@,
        Some(digest) => {
            let member = "native-inputs/blobs/"@ + digest@;
            if !key_texts(expected).contains(digest@)
                || !(row.storage matches Some(path) && path@ == prefix@ + member) {
                out == Ok::<Option<(String,P)>,String>(None)
            } else {
                exists|n:&u64| #[trigger] found(expected,digest,Some(n)) && (
                    if !policy::optional_text_is(row.schema, "chrono-retained-blob/v1") || row.length != Some(*n) {
                        out matches Err(e) && e@ == "detector descriptor differs for "@ + digest@
                    } else {
                        exists|path:String,r:Result<(P,String,u64),String>|
                            #[trigger] read.ensures((path,),r) && path@ == dir@ + member && match r {
                                Err(e) => out == Err::<Option<(String,P)>,String>(e),
                                Ok((file,hash,len)) => if hash@ == digest@ && len == *n {
                                    out matches Ok(Some((k,p))) && k@ == digest@ && p == file
                                } else {
                                    out matches Err(e) && e@ == "shared detector original differs for "@ + digest@
                                },
                            }
                    }
                )
            }
        },
    }
}

fn check_descriptor<P,Read:Fn(String)->Result<(P,String,u64),String>>(
    expected:&BTreeMap<String,u64>, dir:&str, prefix:&str, row:&Descriptor, read:&Read,
) -> (out:Result<Option<(String,P)>,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(expected),
        forall|path:String| read.requires((path,)),
    ensures descriptor_result(expected@,dir,prefix,row,*read,out),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let Some(digest) = row.digest else { return Err("missing detector digest".to_owned()); };
    let Some(length) = lookup(expected,digest) else { return Ok(None); };
    let member = joined("native-inputs/blobs/",digest);
    let storage = joined(prefix,member.as_str());
    if !policy::text_is(row.storage,storage.as_str()) { return Ok(None); }
    assert(found(expected@,digest,Some(length)));
    if !policy::text_is(row.schema,"chrono-retained-blob/v1") || row.length != Some(*length) {
        return Err(joined("detector descriptor differs for ",digest));
    }
    let path = joined(dir,member.as_str());
    let observed = read(path);
    assert(read.ensures((path,),observed));
    let (file,hash,len) = match observed { Ok(item) => item, Err(e) => return Err(e) };
    if !str::eq(hash.as_str(),digest) || len != *length {
        return Err(joined("shared detector original differs for ",digest));
    }
    Ok(Some((digest.to_owned(),file)))
}

// BTreeMap counts distinct keys, even when equal text came from different allocations.
proof fn file_count<P>(files:&BTreeMap<String,P>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(files),
    ensures key_texts(files@).len() == files@.dom().len(),
{
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    vstd::set_lib::lemma_map_size(files@.dom(), key_texts(files@), |k:String| k@);
}

#[verifier::prophetic]
pub(crate) open spec fn collected<P,Read:Fn(String)->Result<(P,String,u64),String>>(
    expected:Map<String,u64>,dir:&str,prefix:&str,row:&Descriptor,read:Read,
    before:Map<String,P>,after:Map<String,P>,
) -> bool {
    ||| after == before && descriptor_result(expected,dir,prefix,row,read,Ok(None))
    ||| exists|k:String,p:P| after == #[trigger] before.insert(k,p)
        && descriptor_result(expected,dir,prefix,row,read,Ok(Some((k,p))))
}

#[verifier::prophetic]
pub(crate) open spec fn scan_result<P,Read:Fn(String)->Result<(P,String,u64),String>>(
    expected:Map<String,u64>,dir:&str,prefix:&str,rows:Seq<Descriptor>,read:Read,
    trace:Seq<Map<String,P>>,end:int,out:Result<BTreeMap<String,P>,String>,
) -> bool {
    &&& 0 <= end <= rows.len() && trace.len() == end+1 && trace[0] == Map::empty()
    &&& forall|i:int| 0 <= i < end ==>
        #[trigger] collected(expected,dir,prefix,&rows[i],read,trace[i],trace[i+1])
    &&& if end < rows.len() {
        out matches Err(e) && descriptor_result(expected,dir,prefix,&rows[end],read,Err(e))
    } else if key_texts(trace[end]) != key_texts(expected) {
        out matches Err(e) && e@ == "shared detector manifest is incomplete"@
    } else {
        out matches Ok(files) && btree_map_inv(&files) && files@ == trace[end]
    }
}

/// A later entry may contradict an earlier one, even after all keys were seen.
fn scan_manifest<P,Read:Fn(String)->Result<(P,String,u64),String>>(
    expected:&BTreeMap<String,u64>,dir:&str,prefix:&str,rows:&[Descriptor],read:Read,
) -> (out:Result<BTreeMap<String,P>,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(expected),
        forall|path:String| read.requires((path,)),
    ensures
        out matches Ok(files) ==> key_texts(files@) == key_texts(expected@),
        exists|trace:Seq<Map<String,P>>,end:int| #[trigger] scan_result(expected@,dir,prefix,rows@,read,trace,end,out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut files:BTreeMap<String,P> = BTreeMap::new();
    let ghost mut trace = seq![files@];
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), vstd::laws_cmp::obeys_cmp::<String>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(), btree_map_inv(expected), btree_map_inv(&files),
            forall|path:String| read.requires((path,)),
            trace.len() == i + 1 && trace[0] == Map::empty() && trace[i as int] == files@,
            forall|j:int| 0 <= j < i ==>
                #[trigger] collected(expected@,dir,prefix,&rows@[j],read,trace[j],trace[j+1]),
            key_texts(files@).subset_of(key_texts(expected@)),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        let ghost at = i as int;
        match check_descriptor(expected,dir,prefix,row,&read) {
            Err(e) => {
                let out = Err(e);
                assert(scan_result(expected@,dir,prefix,rows@,read,trace,at,out));
                return out;
            },
            Ok(None) => {},
            Ok(Some((key,file))) => {
                assert(key_texts(expected@).contains(key@));
                let _prior = files.insert(key,file);
                proof {
                    if _prior.is_some() {
                        let stored = choose|k:String| trace[at].contains_key(k)
                            && key.cmp_spec(&k) is Equal && files@ == trace[at].insert(k,file);
                        assert(stored@ == key@);
                        assert(descriptor_result(expected@,dir,prefix,row,read,Ok(Some((stored,file)))));
                        assert(collected(expected@,dir,prefix,row,read,trace[at],files@));
                    } else {
                        assert(files@ == trace[at].insert(key,file));
                        assert(collected(expected@,dir,prefix,row,read,trace[at],files@));
                    }
                    assert(key_texts(files@).subset_of(key_texts(expected@)));
                }
            },
        }
        proof {
            assert(collected(expected@,dir,prefix,&rows@[at],read,trace[at],files@));
            trace = trace.push(files@);
        }
        i += 1;
    }
    proof { file_count(expected); file_count(&files); }
    if files.len() != expected.len() {
        let out = Err("shared detector manifest is incomplete".to_owned());
        assert(scan_result(expected@,dir,prefix,rows@,read,trace,i as int,out));
        return out;
    }
    proof { vstd::set_lib::lemma_subset_equality(key_texts(files@),key_texts(expected@)); }
    let out = Ok(files);
    assert(scan_result(expected@,dir,prefix,rows@,read,trace,i as int,out));
    out
}

pub(crate) fn detector_files<'a,P,Rows,Read>(
    expected:&BTreeMap<String,u64>, directory:Option<&str>, prefix:Option<&str>, rows:Rows, read:Read,
) -> (out:Result<BTreeMap<String,P>,String>)
    where Rows:FnOnce() -> Option<Vec<Descriptor<'a>>>, Read:Fn(String)->Result<(P,String,u64),String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(expected),
        rows.requires(()), forall|path:String| read.requires((path,)),
    ensures
        out matches Ok(files) ==> btree_map_inv(&files) && key_texts(files@) == key_texts(expected@),
        if expected@.dom().len() == 0 {
            out matches Ok(files) && files@ == Map::empty()
        } else if directory.is_none() {
            out matches Err(e) && e@ == "missing detector download directory"@
        } else if prefix.is_none() {
            out matches Err(e) && e@ == "missing detector upload directory"@
        } else {
            ||| rows.ensures((),None) && (out matches Err(e) && e@ == "missing detector artifacts"@)
            ||| exists|items:Vec<Descriptor<'a>>,trace:Seq<Map<String,P>>,end:int|
                #[trigger] rows.ensures((),Some(items))
                && #[trigger] scan_result(expected@,directory.unwrap(),prefix.unwrap(),items@,read,trace,end,out)
        },
{
    if expected.is_empty() {
        let files = BTreeMap::new();
        assert(expected@ =~= Map::empty());
        assert(key_texts(files@) =~= key_texts(expected@));
        return Ok(files);
    }
    let Some(dir) = directory else { return Err("missing detector download directory".to_owned()); };
    let Some(source) = prefix else { return Err("missing detector upload directory".to_owned()); };
    let projected = rows();
    assert(rows.ensures((),projected));
    let Some(items) = projected else { return Err("missing detector artifacts".to_owned()); };
    scan_manifest(expected,dir,source,&items,read)
}

/// Only the two registered schema versions expose the credential environment.
pub(crate) fn credential_names<'a,C,Q>(version:Option<u64>, config:&'a C, query:Q)
    -> (out:Result<BTreeSet<String>,String>)
    where Q:FnOnce(&'static str,&'static str,&'a C)->Result<BTreeSet<String>,String>,
    requires version == Some(4) || version == Some(5) ==>
        query.requires(("judge-evidence-v1","credential-environment",config)),
    ensures if version == Some(4) || version == Some(5) {
        query.ensures(("judge-evidence-v1","credential-environment",config),out)
    } else { out matches Ok(names) && names@ == Set::<String>::empty() },
{
    match version {
        Some(4) | Some(5) => query("judge-evidence-v1","credential-environment",config),
        _ => Ok(BTreeSet::new()),
    }
}

type Tool<'a> = (Option<&'a str>,Option<&'a str>);

#[verifier::prophetic]
pub(crate) open spec fn misses<'a,T,F:Fn(&'a T)->Tool<'a>>(item:&'a T,id:&str,read:F) -> bool {
    exists|row:Tool| #[trigger] read.ensures((item,),row) && !policy::optional_text_is(row.0,id)
}

#[verifier::prophetic]
pub(crate) open spec fn selected_program<'a,T,F:Fn(&'a T)->Tool<'a>>(
    rows:&'a [T], id:&str, read:F, i:int, out:Result<&str,&str>,
) -> bool {
    &&& 0 <= i <= rows.len()
    &&& forall|j:int| 0 <= j < i ==> #[trigger] misses(&rows[j],id,read)
    &&& if i == rows.len() {
        out matches Err(e) && e@ == "native input Git program not registered"@
    } else {
        exists|row:Tool| #[trigger] read.ensures((&rows[i],),row)
            && policy::optional_text_is(row.0,id) && match row.1 {
                Some(program) => out == Ok::<_,&str>(program),
                None => out matches Err(e) && e@ == "native input Git program not registered"@,
            }
    }
}

/// A missing program on the first matching declaration is final.
pub(crate) fn git_program<'a,T,F:Fn(&'a T)->Tool<'a>>(
    tool:Option<&str>, tools:Option<&'a [T]>, read:F,
) -> (out:Result<&'a str,&'static str>)
    requires forall|r:&'a T| #[trigger] read.requires((r,)),
    ensures match tool {
        None => out matches Err(e) && e@ == "native input Git tool not registered"@,
        Some(id) => match tools {
            None => out matches Err(e) && e@ == "native input tools missing"@,
            Some(rows) => exists|i:int| #[trigger] selected_program(rows,id,read,i,out),
        },
    },
{
    let Some(id) = tool else { return Err("native input Git tool not registered"); };
    let Some(rows) = tools else { return Err("native input tools missing"); };
    let mut i = 0;
    while i < rows.len()
        invariant tool == Some(id), tools == Some(rows), i <= rows.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] misses(&rows[j],id,read),
            forall|r:&'a T| #[trigger] read.requires((r,)),
        decreases rows.len()-i,
    {
        let row = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),row));
        if policy::text_is(row.0,id) {
            let result = match row.1 {
                Some(program) => Ok(program),
                None => Err("native input Git program not registered"),
            };
            assert(selected_program(tools.unwrap(),tool.unwrap(),read,i as int,result));
            assert(exists|k:int| #[trigger] selected_program(tools.unwrap(),tool.unwrap(),read,k,result));
            return result;
        }
        assert(misses(&rows[i as int],id,read));
        i += 1;
    }
    let result = Err("native input Git program not registered");
    assert(selected_program(tools.unwrap(),tool.unwrap(),read,i as int,result));
    assert(exists|k:int| #[trigger] selected_program(tools.unwrap(),tool.unwrap(),read,k,result));
    result
}

/// Do not create anything on a rejected path or absent parent.
pub(crate) fn create_parent<D,F:FnOnce(D)->Result<(),String>>(
    checked:Result<Option<D>,String>, create:F,
) -> (out:Result<(),String>)
    requires forall|dir:D| checked == Ok::<_,String>(Some(dir)) ==> #[trigger] create.requires((dir,)),
    ensures match checked {
        Err(e) => out == Err::<(),String>(e),
        Ok(None) => out matches Err(e) && e@ == "native input output parent missing"@,
        Ok(Some(dir)) => create.ensures((dir,),out),
    },
{
    let Some(dir) = checked? else { return Err("native input output parent missing".to_owned()); };
    create(dir)
}

/// Prepare the retained pair first, then return the exact prepared snapshot path.
pub(crate) fn prepare_outputs<F:Fn(&str)->Result<(),String>>(
    output:&str, evidence:&str, prepare:F,
) -> (out:Result<String,String>)
    requires prepare.requires((output,)),
        forall|path:&str| path@ == evidence@ + "native-candidate-inputs.json"@
            && prepare.ensures((output,),Ok::<(),String>(())) ==> #[trigger] prepare.requires((path,)),
    ensures exists|first:Result<(),String>| #[trigger] prepare.ensures((output,),first) && match first {
        Err(e) => out == Err::<String,String>(e),
        Ok(()) => exists|path:&str,next:Result<(),String>| #[trigger] prepare.ensures((path,),next)
            && path@ == evidence@ + "native-candidate-inputs.json"@ && match next {
                Err(e) => out == Err::<String,String>(e),
                Ok(()) => out matches Ok(file) && file@ == path@,
            },
    },
{
    let first = prepare(output);
    assert(prepare.ensures((output,),first));
    first?;
    let path = joined(evidence,"native-candidate-inputs.json");
    let snapshot = path.as_str();
    let next = prepare(snapshot);
    assert(prepare.ensures((snapshot,),next));
    next?;
    Ok(path)
}

pub(crate) fn fixed_endpoints<'a>(base:Option<&'a str>, candidate:Option<&'a str>)
    -> (out:Result<(&'a str,&'a str),&'static str>)
    ensures if !policy::full_profile::full_endpoint(base) {
        out matches Err(e) && e@ == "E_NATIVE_INPUTS: fixed base missing"@
    } else if !policy::full_profile::full_endpoint(candidate) {
        out matches Err(e) && e@ == "E_NATIVE_INPUTS: fixed candidate missing"@
    } else {
        out == Ok::<_,&str>((base.unwrap(),candidate.unwrap()))
    },
{
    let base = match base {
        Some(oid) if policy::full_oid(oid) => oid,
        _ => return Err("E_NATIVE_INPUTS: fixed base missing"),
    };
    match candidate {
        Some(oid) if policy::full_oid(oid) => Ok((base,oid)),
        _ => Err("E_NATIVE_INPUTS: fixed candidate missing"),
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Producer<'a> {
    Unit(&'a str),
    Detector(Option<&'a str>),
    Collection,
}

impl<'a> Producer<'a> {
    pub(crate) open spec fn selected(self) -> Option<&'a str> {
        match self {
            Self::Unit(unit) => Some(unit),
            Self::Detector(unit) => unit,
            Self::Collection => None,
        }
    }

    pub(crate) fn unit(self) -> (out:Option<&'a str>)
        ensures out == self.selected(),
    {
        match self {
            Self::Unit(unit) => Some(unit),
            Self::Detector(unit) => unit,
            Self::Collection => None,
        }
    }
}

/// Use the measured baseline only when the requested unit has an original
/// for this exact base. Collection and unselected detection are fresh captures.
pub(crate) fn capture_baseline<'a, 'b, T, Read>(
    unit: Option<&'a str>, base: &'b str, read: Read,
) -> (out: Option<(&'a str, T)>)
    where Read: FnOnce(&'a str, &'b str) -> Option<T>,
    requires unit is Some ==> read.requires((unit.unwrap(), base)),
    ensures match unit {
        None => out is None,
        Some(id) => (out is None && read.ensures((id, base), None))
            || (out matches Some((name, original)) && name == id
                && read.ensures((id, base), Some(original))),
    },
{
    let id = unit?;
    let original = read(id, base);
    assert(read.ensures((id, base), original));
    match original {
        Some(source) => Some((id, source)),
        None => None,
    }
}

pub(crate) fn use_baseline<'a, T, Restore, Fresh>(
    original: Option<(&'a str, T)>, restore: Restore, capture: Fresh,
) -> (out: Result<(), String>)
    where Restore: FnOnce(&'a str, T) -> Result<(), String>,
        Fresh: FnOnce() -> Result<(), String>,
    requires match original {
        Some((id, source)) => restore.requires((id, source)),
        None => capture.requires(()),
    },
    ensures match original {
        Some((id, source)) => restore.ensures((id, source), out),
        None => capture.ensures((), out),
    },
{
    match original {
        Some((id, source)) => restore(id, source),
        None => capture(),
    }
}

/// A fresh baseline supplies the candidate checkout and whether it declared the unit.
pub(crate) fn capture_args<'a>(
    config:&'a str, base:&'a str, candidate:&'a str, output:&'a str,
    producer:Producer<'a>, baseline:Option<(&'a str,bool)>,
) -> (args:Vec<&'a str>)
    ensures ({
        let unit = producer.selected();
        let delta = unit.is_none();
        let commit = if baseline.is_some() { base } else { candidate };
        args@ == seq![if delta { "capture-delta" } else { "capture" },
                "--host-root",".","--config",config,"--commit",commit,"--output",output]
            + (if unit.is_some() && (baseline.is_none() || baseline.unwrap().1) {
                seq!["--unit",unit.unwrap()]
            } else { seq![] })
            + (if delta || baseline.is_some() { seq!["--base",base,"--candidate",candidate] } else { seq![] })
            + (if producer is Collection { seq!["--scope","collection"] } else { seq![] })
            + (if baseline.is_some() { seq!["--candidate-root",baseline.unwrap().0] } else { seq![] })
    }),
{
    let unit = producer.unit();
    let delta = unit.is_none();
    let operation = if delta { "capture-delta" } else { "capture" };
    let commit = if baseline.is_some() { base } else { candidate };
    let mut args = vec![operation,"--host-root",".","--config",config,"--commit",commit,"--output",output];
    if let Some(id) = unit {
        let scope = match baseline {
            None => Some(id),
            Some((_,registered)) => baseline_capture_scope(id,registered),
        };
        if let Some(name) = scope {
            args.push("--unit");
            args.push(name);
        }
    } else {
        args.push("--base");
        args.push(base);
        args.push("--candidate");
        args.push(candidate);
        if matches!(producer,Producer::Collection) {
            args.push("--scope");
            args.push("collection");
        }
    }
    if let Some((root,_)) = baseline {
        if let Some((old,new)) = baseline_endpoints(delta,base,candidate) {
            args.push("--base");
            args.push(old);
            args.push("--candidate");
            args.push(new);
        }
        args.push("--candidate-root");
        args.push(root);
    }
    args
}

pub fn detector_captures_inputs(registered: bool, selected: usize) -> (capture: bool)
    ensures capture == (registered && selected == 0),
{
    registered && selected == 0
}

pub fn baseline_capture_scope(unit: &str, registered: bool) -> (scope: Option<&str>)
    ensures scope == if registered { Some(unit) } else { None },
{
    if registered { Some(unit) } else { None }
}

pub fn baseline_endpoints<'a>(delta: bool, base: &'a str, candidate: &'a str)
    -> (pair: Option<(&'a str, &'a str)>)
    ensures pair == if delta { None } else { Some((base, candidate)) },
{
    if delta { None } else { Some((base, candidate)) }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::registered_output;
#[cfg(not(verus_keep_ghost))]
pub use native::{
    capture_collection, capture_detector, capture_detector_unit, capture_unit, compose_collection,
    composition_source, detector_composition_source, restore_shared_files, shared_detector_files,
};
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::detector_manifest_path;
    use super::{Producer, capture_args};
    use crate::{
        Value, decode,
        files::{file_identity, resolve_program},
        json, no_symlink_parents,
        observed::{self, CommandSpec},
        preparation::Original,
        runtime_session::Session,
        units::{self, Config},
        write_file,
    };
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs,
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };

    const SNAPSHOT: &str = ".chrono-harness/state/ci-base-inputs.json";

    // verus-boundary 16aac15d1ea096a39147137ed7f7c79ff5bb326208e9d233d4602db358f20b93 Reads the optional retained input path from the registered worktree origin.
    pub(crate) fn registered_output(c: &Config) -> Option<&str> {
        Some(
            &c.full_contexts
                .as_ref()?
                .worktree_origin
                .as_ref()?
                .retained_inputs,
        )
    }

    struct Commands<'a> {
        root: &'a Path,
        runner: PathBuf,
        evidence: String,
        env: BTreeMap<String, String>,
        deadline: Instant,
        timeout: Duration,
        limit: usize,
    }

    impl<'a> Commands<'a> {
        // verus-boundary d440b2a52009581ac64e254b1ba81726e6d4415406f2ab5e5dc37721a540ef30 Resolves the installed runner and deadline, filtering OS environment entries through inherit.
        fn new(
            root: &'a Path,
            c: &Config,
            cfg: &Value,
            timeout_minutes: u32,
            evidence: String,
        ) -> Result<Self, String> {
            let runner = units::installed_runner_path(root, &c.collection.runner)?;
            let credentials = credentials(root, &runner, cfg)?;
            let env = std::env::vars()
                .filter(|(name, _)| {
                    super::inherit(
                        name,
                        credentials.contains(name),
                        c.gather.credential_environment.contains(name),
                    )
                })
                .collect();
            let timeout = Duration::from_secs(u64::from(timeout_minutes) * 60);
            Ok(Self {
                root,
                runner,
                evidence,
                env,
                deadline: Instant::now()
                    .checked_add(timeout)
                    .ok_or("invalid input acquisition deadline")?,
                timeout,
                limit: c.gather.output_limit_bytes,
            })
        }

        // verus-boundary 490a1601c6a2d719b62467cb32a0f8836b2b3c36a716ad2403d911faec1f4c9b Resolves the executable using the declared PATH from the native environment.
        fn program(&self, name: &str) -> Result<PathBuf, String> {
            resolve_program(
                self.root,
                name,
                Some(self.env.get("PATH").ok_or("native input PATH missing")?),
            )
        }

        // verus-boundary 3e2aa5bbbcdda9d79fe91ae0434a1f2087be3885ac1da74b9eb1940c7eb56406 Configures the exchange and command, passes the observation to deliver_command and command_streams, and supplies exit formatting, exchange IO, JSON and writes.
        fn run(
            &self,
            cwd: &Path,
            program: &Path,
            args: &[&str],
            label: &str,
        ) -> Result<(), String> {
            let remaining = self.deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(format!(
                    "E_NATIVE_INPUTS: {label} acquisition deadline exhausted"
                ));
            }
            let mut command = CommandSpec {
                program: program
                    .to_str()
                    .ok_or("native input executable path must be UTF-8")?
                    .into(),
                args: args.iter().map(|arg| (*arg).into()).collect(),
                env: self.env.clone(),
                timeout_seconds: self.timeout.as_secs(),
                output_limit_bytes: self.limit,
            };
            command.env.remove(chrono_bulk::ENV);
            let transfer = args
                .first()
                .filter(|operation| super::snapshot_export(operation))
                .map(|operation| {
                    let call = chrono_bulk::Exchange::new(
                        operation,
                        &[],
                        self.limit as u64,
                        self.limit as u64,
                        0,
                        chrono_bulk::MAX_BYTES,
                    )?;
                    call.configure(&mut command.env);
                    Ok::<_, String>(call)
                })
                .transpose()?;
            let observed = observed::run(
                cwd,
                &self.runner,
                &command,
                &[],
                &file_identity(program)?.0,
                remaining,
            );
            super::deliver_command(
                observed.as_ref(),
                &command.args,
                transfer,
                &self.evidence,
                label,
                |process, exchange| {
                    observed::command_streams(
                        process,
                        exchange,
                        |code, bytes| {
                            format!(
                                "exited {code}: {}",
                                String::from_utf8_lossy(bytes).trim_end()
                            )
                        },
                        |call, bytes| call.finish(bytes.to_vec()).map(drop),
                    )
                },
                |path, bytes| write_file(self.root, path, bytes),
                |p, stdout, stderr| {
                    serde_json::to_vec(&json!({
                        "argv": p.argv, "cwd": p.cwd, "executable": p.executable,
                        "sha256": p.sha256, "exit_code": p.exit_code, "exit_signal": p.exit_signal,
                        "failure": p.failure,
                        "stdout": {"path":stdout,"sha256":p.stdout_sha256,"complete":p.stdout_complete},
                        "stderr": {"path":stderr,"sha256":p.stderr_sha256,"complete":p.stderr_complete}
                    })).map_err(|e| e.to_string())
                },
                |argv, error| {
                    serde_json::to_vec(&json!({"argv":argv,"observation_error":error}))
                        .map_err(|e| e.to_string())
                },
            )
        }
    }

    // verus-boundary b110471c7a23e1f323336460b73ac69570069908f26d80fbeb572c810ab9cfe0 Projects the schema and supplies JSON and runner IO to credential_names and query_once.
    fn credentials(root: &Path, runner: &Path, cfg: &Value) -> Result<BTreeSet<String>, String> {
        super::credential_names(
            cfg["schema_version"].as_u64(),
            cfg,
            |service, op, config| {
                crate::runtime_session::query_once(
                    Session::open(root, runner, service),
                    (op, config),
                    |mut session, (operation, config)| {
                        let names = session.call(json!({"operation":operation,"config":config}));
                        (session, names)
                    },
                    Session::close,
                )
            },
        )
    }

    // verus-boundary 84aaa9b9fe2c1657c83971c77f41016b181a5e908c915182f8d6c90b62da1d91 Projects JSON endpoint fields and forwards the fixed_endpoints result.
    fn endpoints(context: &Value) -> Result<(&str, &str), String> {
        super::fixed_endpoints(context["base"].as_str(), context["candidate"].as_str())
            .map_err(str::to_owned)
    }

    // verus-boundary 34552170e510aacb2df0ced50c6ae023fc8c69bd2b27b3e4bce138fed5d10e87 Projects the parent of the symlink-checked target and supplies directory creation to create_parent.
    fn output_parent(root: &Path, path: &str) -> Result<(), String> {
        let checked = no_symlink_parents(root, path);
        let parent = match checked {
            Ok(ref target) => Ok(target.parent()),
            Err(error) => Err(error),
        };
        super::create_parent(parent, |dir| {
            fs::create_dir_all(dir).map_err(|e| e.to_string())
        })
    }

    // verus-boundary c5631e891ab5c867b6456a13cfa25f883bc6545970c93a22b97e2acb4cafb9e3 Adapts an optional registered output to a pair capture for the requested unit.
    pub fn capture_unit(
        root: &Path,
        c: &Config,
        unit: &str,
        context: &Value,
    ) -> Result<(), String> {
        let Some(output) = registered_output(c) else {
            return Ok(());
        };
        capture_pair(root, c, Producer::Unit(unit), context, output)
    }

    // verus-boundary 24283dbc02c11ae3cbf8e2814120fc752cf059035e87720c2402071142386f0f Delegates detector capture and returns the retained original.
    pub fn capture_detector(root: &Path, c: &Config, context: &Value) -> Result<Original, String> {
        capture_detector_unit(root, c, context, None).map(|(original, _)| original)
    }

    // verus-boundary cce912133f70262950deba65f436eefd84ea1010995731bb57810965de0fbaf8 Supplies JSON rows, stage_input reads, checked hard links and manifest storage to the detector pair scan.
    pub fn capture_detector_unit(
        root: &Path,
        c: &Config,
        context: &Value,
        unit: Option<&str>,
    ) -> Result<(Original, BTreeMap<String, u64>), String> {
        let directory = detector_directory(c)?;
        let output = format!("{directory}native-inputs/pair.json");
        capture_pair(root, c, Producer::Detector(unit), context, &output)?;
        let (base, candidate) = endpoints(context)?;
        let pair_bytes = fs::read(no_symlink_parents(root, &output)?).map_err(|e| e.to_string())?;
        let pair: Value = decode(&pair_bytes)?;
        let (mut artifacts, shared) = super::stage_endpoints(
            (BTreeMap::new(), BTreeMap::new()),
            base,
            candidate,
            (
                pair["base"]["commit"].as_str(),
                pair["base"]["files"].as_object(),
            ),
            (
                pair["candidate"]["commit"].as_str(),
                pair["candidate"]["files"].as_object(),
            ),
            |(mut artifacts, mut shared), files| {
                for input in files.values() {
                    let Some((digest, blob, length)) = super::detector_blob(
                        input["absent"] == true,
                        input["sha256"].as_str(),
                        input["blob"].as_str(),
                        input["length"].as_u64(),
                    )?
                    else {
                        continue;
                    };
                    units::artifact_path(blob)?;
                    let storage = format!("{directory}native-inputs/blobs/{digest}");
                    let fact = retained_blob(&storage, digest, length);
                    if !super::stage_input(
                        blob,
                        digest,
                        length,
                        artifacts.get(blob).map(|prior| prior == &fact),
                        || {
                            let source = no_symlink_parents(root, blob)?;
                            let (hash, len) = file_identity(&source)?;
                            Ok((source, hash, len))
                        },
                        |source| {
                            output_parent(root, &storage)?;
                            let dest = no_symlink_parents(root, &storage)?;
                            if let Err(e) = fs::hard_link(source, &dest) {
                                if !super::staged_link(
                                    e.kind() == std::io::ErrorKind::AlreadyExists,
                                    digest,
                                    length,
                                    || file_identity(&dest),
                                )? {
                                    return Err(format!(
                                        "E_NATIVE_INPUTS: stage detector blob {blob}: {e}"
                                    ));
                                }
                            }
                            Ok(())
                        },
                    )? {
                        continue;
                    }
                    shared.insert(digest.to_owned(), length);
                    artifacts.insert(blob.to_owned(), fact);
                }
                Ok((artifacts, shared))
            },
        )?;
        let digest = crate::files::sha256(&pair_bytes);
        artifacts.insert(
            output.clone(),
            retained_blob(&output, &digest, pair_bytes.len() as u64),
        );
        let path = detector_manifest_path(directory);
        let bytes = serde_json::to_vec(&json!({"pair":output,"artifacts":artifacts}))
            .map_err(|e| e.to_string())?;
        write_file(root, &path, &bytes)?;
        Ok((
            Original {
                path,
                sha256: crate::files::sha256(&bytes),
            },
            shared,
        ))
    }

    // verus-boundary 9de2412a3905cb523780b085e4a7157634f9e542d85650fa376e3c58316af452 Borrows JSON in manifest order and observes file identity under checked parents for detector_files.
    pub fn shared_detector_files(
        root: &Path,
        expected: &BTreeMap<String, u64>,
        source: &Value,
    ) -> Result<BTreeMap<String, std::path::PathBuf>, String> {
        let transport = &source["transport"];
        super::detector_files(
            expected,
            transport["directory"].as_str(),
            transport["source_directory"].as_str(),
            || {
                source["artifacts"].as_object().map(|table| {
                    table
                        .values()
                        .map(|entry| super::Descriptor {
                            digest: entry["sha256"].as_str(),
                            storage: entry["storage"].as_str(),
                            schema: entry["schema"].as_str(),
                            length: entry["length"].as_u64(),
                        })
                        .collect()
                })
            },
            |path| {
                let physical = no_symlink_parents(root, &path)?;
                let (sha, length) = file_identity(&physical)?;
                Ok((physical, sha, length))
            },
        )
    }

    // verus-boundary affd778067e29bf8fcb2386221839d9e9b71f13cc5f200392afeabe8ff0ae57c Projects the JSON request without reordering and performs checked directory creation and non-replacing hard links for restore_batch.
    pub fn restore_shared_files(
        root: &Path,
        destination: &str,
        production: &Value,
        files: &BTreeMap<String, std::path::PathBuf>,
    ) -> Result<(), String> {
        let requests = production.get("shared_blobs").map(|value| {
            value
                .as_array()
                .map(|items| items.iter().map(Value::as_str).collect())
        });
        super::restore_batch(
            files,
            destination,
            requests,
            |original, dir, output, digest| {
                let directory = no_symlink_parents(root, &dir)?;
                fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
                let output = no_symlink_parents(root, &output)?;
                // Preserve an existing destination, including one from an earlier request.
                fs::hard_link(original, output)
                    .map_err(|e| format!("restore shared original {digest}: {e}"))
            },
        )
    }

    // verus-boundary c6f7a154d8f42b2cba524cdaa99cbbe1e91ed5764d3a724e4d952c93a14467be Borrows the evidence directory from deserialized job settings.
    fn detector_directory(c: &Config) -> Result<&str, String> {
        c.job_gating
            .detector
            .evidence_directory
            .as_deref()
            .ok_or_else(|| "E_NATIVE_INPUTS: detector evidence directory missing".into())
    }

    // verus-boundary 673b771d795d6081bfcbd439068a8e8f0ee71253b5a65c70a4277d49efd54868 Encodes the storage identity, digest and length for the retained blob wire format.
    fn retained_blob(storage: &str, digest: &str, length: u64) -> Value {
        json!({"schema":"chrono-retained-blob/v1","storage":storage,"sha256":digest,"length":length})
    }

    /// Capture this job's endpoint identities when transported unit pairs use another platform.
    // verus-boundary 5113bebc65eb3e217ffa15f5b3be6c11f480959e4d228f20860165d14e8428e3 Binds captured_pair and retain_collection to the registered producer, filesystem and runner storage session.
    pub fn capture_collection(
        root: &Path,
        c: &Config,
        context: &Value,
    ) -> Result<Original, String> {
        let pair = super::captured_pair(
            registered_output(c),
            |output| capture_pair(root, c, Producer::Collection, context, output),
            |output| fs::read(no_symlink_parents(root, output)?).map_err(|error| error.to_string()),
        )?;
        super::retain_collection(
            crate::preparation::Originals::open(root, &c.collection.runner),
            &c.collection.artifact_directory,
            &pair,
            |mut originals, directory, prefix, bytes| {
                let result = originals.retain(&directory, prefix, bytes);
                (originals, result)
            },
            crate::preparation::Originals::close,
        )
    }

    // verus-boundary 786a530d71533be1c554503da7960134c7d27621a89888718ae8fcdd20c7fa1f Projects detector identity, decodes the registered manifest and retains only referenced digests for shared_detector_files.
    fn baseline_detector_files(
        temp: &Path,
        event: &Value,
        report: &Value,
        source: &units::BaselineUnitOriginal,
    ) -> Result<BTreeMap<String, PathBuf>, String> {
        super::archive_sources(source.detector_artifact.as_ref(), |detector| {
            let observed = &event["detection"];
            super::baseline_detector(
                observed["run_id"].as_u64(),
                observed["run_attempt"].as_u64(),
                source.run,
                source.attempt,
                observed["repository"] == event["native_run"]["repository"],
                observed["event"].as_str(),
                observed["event_head"] == source.commit,
                observed["candidate"] == source.commit,
                || {
                    let original: Original = serde_json::from_value(
                        observed["input_original"].clone(),
                    )
                    .map_err(|error| format!("protected baseline detector manifest: {error}"))?;
                    units::artifact_path(&original.path)?;
                    let member = "native-inputs/manifest.json";
                    let prefix = super::manifest_directory(original.path.strip_suffix(member))?;
                    let directory = format!("chrono-baseline-{}/", detector.artifact_id);
                    let path = no_symlink_parents(temp, &format!("{directory}{member}"))?;
                    let manifest = fs::read_to_string(path)
                        .map_err(|e| format!("baseline detector manifest: {e}"))?;
                    let composition = detector_composition_source(
                        &original,
                        &manifest,
                        &json!({"source_directory":prefix,"directory":directory}),
                    )?;
                    let mut shared: BTreeMap<String, u64> =
                        serde_json::from_value(observed["shared_blobs"].clone()).map_err(|e| {
                            format!("protected baseline detector blob declarations: {e}")
                        })?;
                    let unit_blobs = report["artifacts"]
                        .as_object()
                        .ok_or("protected baseline unit artifacts missing")?
                        .values()
                        .filter_map(|value| value["sha256"].as_str())
                        .collect::<BTreeSet<_>>();
                    shared.retain(|digest, _| super::referenced(&unit_blobs, digest.as_str()));
                    shared_detector_files(temp, &shared, &composition)
                },
            )
        })
    }

    // verus-boundary c7310e1ea66455948f6b92adad2ebebe08f02358ec9cb0e3c477991c8d780351 Supplies archive event, member and snapshot observations and copies the selected original files, including cross-device fallback.
    fn restore_baseline_unit(
        base_root: &Path,
        baseline: &Value,
        c: &Config,
        context: &Value,
        unit: &str,
        source: &units::BaselineUnitOriginal,
        profile: &str,
        current_snapshot: &Value,
    ) -> Result<(), String> {
        let temp = PathBuf::from(
            std::env::var_os("RUNNER_TEMP").ok_or("missing runner artifact directory")?,
        );
        let archive =
            no_symlink_parents(&temp, &format!("chrono-baseline-{}", source.artifact_id))?;
        let workflow = c.workflow(Some(unit))?;
        let read = |member: &str| -> Result<Value, String> {
            let path = no_symlink_parents(&archive, member)?;
            decode(&fs::read(path).map_err(|e| format!("baseline artifact {member}: {e}"))?)
        };
        let event_member = workflow
            .context_path
            .strip_prefix(&workflow.artifact_directory)
            .ok_or("baseline unit event outside artifact directory")?;
        let event = read(event_member)?;
        let previous_run = json!({"repository":context["native_run"]["repository"],
            "run_id":source.run,"run_attempt":source.attempt,"job":crate::gating::job_id(unit)});
        let report = super::baseline_report(
            event["source"] == "push-before-after",
            event["candidate"] == source.commit,
            event["workflow_source_revision"] == source.commit,
            event["native_run"] == previous_run,
            event["scope"] == json!({"kind":"unit","unit":unit}),
            || {
                let report_path = baseline["execution_units"]["units"][unit]["report_path"]
                    .as_str()
                    .and_then(|path| path.strip_prefix(&workflow.artifact_directory))
                    .ok_or("baseline unit report outside registered artifact")?;
                read(report_path)
            },
            |report| {
                (
                    report["candidate"] == source.commit,
                    report["status"].as_str(),
                )
            },
        )?;
        let origin = c
            .full_contexts
            .as_ref()
            .and_then(|contexts| contexts.worktree_origin.as_ref())
            .ok_or("missing baseline input registration")?;
        let shared = baseline_detector_files(&temp, &event, &report, source)?;
        let artifact = |logical: &str| -> Result<PathBuf, String> {
            let item = &report["artifacts"][logical];
            let (digest, length, member) = super::archive_member(
                super::Descriptor {
                    digest: item["sha256"].as_str(),
                    storage: item["storage"].as_str(),
                    schema: item["schema"].as_str(),
                    length: item["length"].as_u64(),
                },
                &workflow.artifact_directory,
                logical,
            )?;
            super::archived_copy(
                logical,
                digest,
                length,
                shared.get(digest).cloned(),
                || no_symlink_parents(&archive, &member),
                |file| file_identity(file),
            )
        };
        let pair_path = artifact(&origin.retained_inputs)?;
        let pair: Value = decode(&fs::read(pair_path).map_err(|e| e.to_string())?)?;
        let snapshot = &pair["candidate"];
        super::archive_snapshot(
            current_snapshot["selection"]["platform"].as_str(),
            snapshot["commit"] == source.commit,
            snapshot["selection"]["platform"].as_str(),
            snapshot["config_path"] == profile,
            || Ok(snapshot["config_digest"] == crate::codec::digest(baseline)?),
            || Ok(&read("preparation/native-candidate-inputs.json")? == snapshot),
        )?;
        let mut copied = BTreeSet::new();
        for file in snapshot["files"]
            .as_object()
            .ok_or("missing protected baseline files")?
            .values()
        {
            let Some(logical) = super::archive_input(
                file["absent"] == true,
                file["blob"].as_str(),
                file["sha256"].as_str(),
                file["length"].as_u64(),
                |key, digest| {
                    report["artifacts"][key]["length"] == file["length"]
                        && report["artifacts"][key]["sha256"] == digest
                },
            )?
            else {
                continue;
            };
            super::retain_once(&mut copied, logical, |logical| {
                let from = artifact(logical)?;
                output_parent(base_root, logical)?;
                let to = no_symlink_parents(base_root, logical)?;
                fs::hard_link(&from, &to)
                    .or_else(|error| {
                        super::copy_fallback(
                            error.kind() == std::io::ErrorKind::CrossesDevices,
                            error,
                            || fs::copy(from, to).map(|_| ()),
                        )
                    })
                    .map_err(|e| format!("retain protected baseline blob {logical}: {e}"))
            })?;
        }
        output_parent(base_root, SNAPSHOT)?;
        write_file(
            base_root,
            SNAPSHOT,
            &serde_json::to_vec(snapshot).map_err(|e| e.to_string())?,
        )
    }

    // verus-boundary 75208bc2bf0e39d191e03fe060b4d87c1d3c4a4d82286590b849fd416e2cdfbc Supplies Git tool rows, paths, baseline registration and root to git_program, prepare_outputs and capture_args. Restores protected originals separately.
    fn capture_pair(
        root: &Path,
        c: &Config,
        producer: Producer<'_>,
        context: &Value,
        output: &str,
    ) -> Result<(), String> {
        let root = &fs::canonicalize(root).map_err(|e| e.to_string())?;
        let (base, candidate) = endpoints(context)?;
        let profile = &c.collection.check_config;
        let runner = &c.collection.runner;
        let cfg = Session::selected_config(root, runner, profile)?;
        let (timeout, directory) = match producer {
            Producer::Unit(unit) => {
                let workflow = c.workflow(Some(unit))?;
                (workflow.timeout_minutes, workflow.artifact_directory)
            }
            Producer::Detector(_) => (
                c.job_gating.detector.timeout_minutes,
                detector_directory(c)?.to_owned(),
            ),
            Producer::Collection => (
                c.collection.timeout_minutes,
                c.collection.artifact_directory.clone(),
            ),
        };
        let evidence = format!("{directory}preparation/");
        let unit = producer.unit();
        let mut commands = Commands::new(root, c, &cfg, timeout, evidence)?;
        let inputs = commands.program("chrono-inputs")?;
        let git_program = super::git_program(
            cfg["facts_git"]["tool"].as_str(),
            cfg["tools"].as_array().map(Vec::as_slice),
            |row| (row["id"].as_str(), row["program"].as_str()),
        )?;
        let git = commands.program(git_program)?;
        let candidate_snapshot =
            super::prepare_outputs(output, &commands.evidence, |path| output_parent(root, path))?;
        if unit.is_some() {
            commands.run(
                root,
                &inputs,
                &capture_args(
                    profile,
                    base,
                    candidate,
                    &candidate_snapshot,
                    producer,
                    None,
                ),
                "capture-candidate-inputs",
            )?;
        }

        let scratch = tempfile::Builder::new()
            .prefix("ci-base-")
            .tempdir_in(no_symlink_parents(root, ".chrono-harness/state")?)
            .map_err(|e| e.to_string())?
            .keep();
        let base_root = scratch.join("checkout");
        let checkout = base_root
            .to_str()
            .ok_or("UTF-8 baseline checkout path required")?;
        commands.run(
            root,
            &git,
            &[
                "-c",
                "core.hooksPath=/dev/null",
                "worktree",
                "add",
                "--detach",
                checkout,
                base,
            ],
            "checkout-base-inputs",
        )?;
        let mut facts = Session::open(root, &commands.runner, "git-facts-v1")?;
        let header: Value = facts
            .call(json!({"mode":"config","config":profile,"base":base,"candidate":candidate}))?;
        if header["bound"] != true {
            return Err("unbound native Git configuration".into());
        }
        let snapshot: Value = facts.call(json!({"op":"registry-snapshot","endpoint":"base"}))?;
        facts.close()?;
        let path = snapshot["effective_path"]
            .as_str()
            .ok_or("missing baseline path")?;
        let baseline = snapshot["values"]
            .get(path)
            .ok_or("missing baseline declaration")?;
        for key in credentials(&base_root, &commands.runner, baseline)? {
            commands.env.remove(&key);
        }
        if unit.is_none() {
            commands.run(
                root,
                &inputs,
                &capture_args(
                    profile,
                    base,
                    candidate,
                    &candidate_snapshot,
                    producer,
                    None,
                ),
                "capture-candidate-inputs",
            )?;
        }
        let archived = super::capture_baseline(unit, base, |id, base| {
            c.baseline_unit_original(id, Some(base))
        });
        super::use_baseline(
            archived,
            |unit, source| {
                let current = decode(
                    &fs::read(no_symlink_parents(root, &candidate_snapshot)?)
                        .map_err(|e| e.to_string())?,
                )?;
                restore_baseline_unit(
                    &base_root, baseline, c, context, unit, source, profile, &current,
                )
            },
            || {
                let registered =
                    unit.is_some_and(|id| baseline["execution_units"]["units"].get(id).is_some());
                let candidate_root = root.to_str().ok_or("UTF-8 candidate root required")?;
                let args = capture_args(
                    profile,
                    base,
                    candidate,
                    SNAPSHOT,
                    producer,
                    Some((candidate_root, registered)),
                );
                commands
                    .run(&base_root, &inputs, &args, "capture-base-inputs")
                    .map(|_| ())
            },
        )?;
        let base_snapshot =
            fs::read(no_symlink_parents(&base_root, SNAPSHOT)?).map_err(|e| e.to_string())?;
        write_file(
            root,
            &format!("{}native-base-inputs.json", commands.evidence),
            &base_snapshot,
        )?;
        commands.run(
            root,
            &inputs,
            &[
                "pair",
                "--host-root",
                ".",
                "--base-root",
                checkout,
                "--base-snapshot",
                SNAPSHOT,
                "--candidate-snapshot",
                &candidate_snapshot,
                "--output",
                output,
            ],
            "pair-native-inputs",
        )?;
        commands.run(
            root,
            &git,
            &["worktree", "remove", "--force", checkout],
            "release-base-checkout",
        )?;
        fs::remove_dir(scratch).map_err(|e| e.to_string())?;
        file_identity(&no_symlink_parents(root, output)?)?;
        Ok(())
    }

    // verus-boundary bb41c1446fdcb474a5d96e331dbc5268ab061d0e9b514781ff58ef2d0d98178b Projects JSON job fields into needs_source_jobs and collection_job, invokes the composer and binds the observed output via text_is and composition_receipt.
    pub fn compose_collection(
        root: &Path,
        c: &Config,
        context: &Value,
        sources: Vec<Value>,
    ) -> Result<Original, String> {
        let output = registered_output(c).ok_or("native inputs not registered")?;
        let multiple = super::needs_source_jobs(sources.len())?;
        let (base, candidate) = endpoints(context)?;
        let profile = &c.collection.check_config;
        let cfg = Session::selected_config(root, &c.collection.runner, profile)?;
        let commands = Commands::new(
            root,
            c,
            &cfg,
            c.collection.timeout_minutes,
            format!("{}preparation/", c.collection.artifact_directory),
        )?;
        let inputs = commands.program("chrono-inputs")?;
        let manifest = format!("{}native-input-sources.json", commands.evidence);
        let receipt = format!("{}native-input-composition.json", commands.evidence);
        let mut document = json!({"schema":"chrono-input-composition/v1","sources":sources});
        if multiple {
            let present: Vec<_> = sources
                .iter()
                .map(|source| source.get("unit_job").is_some())
                .collect();
            let job = super::collection_job(context["native_run"]["job"].as_str(), &present)?;
            document["collection_job"] = json!(job);
        } else if let Some(source) = document["sources"][0].as_object_mut() {
            // A sole unit or detector already supplies an unambiguous endpoint environment.
            source.remove("unit_job");
        }
        write_file(
            root,
            &manifest,
            &serde_json::to_vec(&document).map_err(|e| e.to_string())?,
        )?;
        output_parent(root, output)?;
        commands.run(
            root,
            &inputs,
            &[
                "compose",
                "--host-root",
                ".",
                "--config",
                profile,
                "--base",
                base,
                "--candidate",
                candidate,
                "--manifest",
                &manifest,
                "--output",
                output,
                "--receipt",
                &receipt,
            ],
            "compose-native-inputs",
        )?;
        let raw = fs::read(no_symlink_parents(root, &receipt)?).map_err(|e| e.to_string())?;
        let proof: Value = decode(&raw)?;
        let actual = file_identity(&no_symlink_parents(root, output)?)?.0;
        use crate::verified_literals::text_is;
        if !super::composition_receipt(
            text_is(
                proof["schema"].as_str(),
                "chrono-input-composition-result/v1",
            ),
            text_is(proof["base"].as_str(), base),
            text_is(proof["candidate"].as_str(), candidate),
            text_is(proof["output"]["path"].as_str(), output),
            text_is(proof["output"]["sha256"].as_str(), &actual),
        ) {
            return Err(
                "E_NATIVE_INPUTS: composition receipt does not identify the fixed output".into(),
            );
        }
        Ok(Original {
            path: receipt,
            sha256: crate::files::sha256(&raw),
        })
    }

    // verus-boundary 1feb078ff2d7c3dab0e879258c110e1f6f336e3ebfe14adf175b4d4af058b30d Serializes the unit producer and original input paths into a composition source.
    pub fn composition_source(
        path: &str,
        report: &Value,
        transport: &Value,
    ) -> Result<Value, String> {
        let artifacts = &report["artifacts"];
        let digest = artifacts[path]["sha256"]
            .as_str()
            .filter(|value| crate::codec::is_digest(value))
            .ok_or_else(|| format!("E_NATIVE_INPUTS: missing or invalid unit original {path}"))?;
        Ok(
            json!({"pair":{"path": path, "sha256": digest}, "transport": transport, "artifacts": artifacts}),
        )
    }

    // verus-boundary f77e689bc204d3ce2e064ca88cb801dd57f9b5f7c3eed5e2c628dc12a07478dd Binds the raw detector manifest digest with text_is before decoding the pair for composition_source.
    pub fn detector_composition_source(
        original: &Original,
        manifest: &str,
        transport: &Value,
    ) -> Result<Value, String> {
        let observed = crate::files::sha256(manifest.as_bytes());
        if !crate::verified_literals::text_is(Some(&observed), &original.sha256) {
            return Err("E_NATIVE_INPUTS: detector manifest differs from original output".into());
        }
        let report: Value = decode(manifest.as_bytes())?;
        let path = report["pair"]
            .as_str()
            .ok_or("E_NATIVE_INPUTS: detector pair reference missing")?;
        composition_source(path, &report, transport)
    }
}
