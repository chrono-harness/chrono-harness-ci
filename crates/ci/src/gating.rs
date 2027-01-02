//! Single-parent GitHub scheduling. The adjudicator owns DELTA obligations;
//! this provider owns their projection and native job/run transport predicate.
#[cfg(verus_keep_ghost)]
use super as policy;
#[cfg(verus_keep_ghost)]
use super::profile_selection::Original;
#[cfg(not(verus_keep_ghost))]
use crate::preparation::Original;
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals as policy;
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// The renderer consumes candidate bytes. Consult the execution revision only
/// for a distinct commit, and preserve both read errors before reporting drift.
pub(crate) fn renderer_input<F:Fn(&str,&str)->Result<Vec<u8>,String>>(
    candidate:&str, revision:&str, path:&str, blob:F,
) -> (out:Result<Vec<u8>,String>)
    requires blob.requires((candidate,path)),
        forall|v:Vec<u8>| candidate@ != revision@ &&
            #[trigger] blob.ensures((candidate,path),Ok(v)) ==> blob.requires((revision,path)),
    ensures (out matches Err(e) && blob.ensures((candidate,path),Err(e))) ||
        (exists|v:Vec<u8>| #[trigger] blob.ensures((candidate,path),Ok(v)) &&
            if candidate@ == revision@ { out == Ok::<_,String>(v) }
            else {
                (out matches Err(e) && blob.ensures((revision,path),Err(e))) ||
                (exists|w:Vec<u8>| #[trigger] blob.ensures((revision,path),Ok(w)) &&
                    if v@ == w@ { out == Ok::<_,String>(v) }
                    else { out matches Err(e) &&
                        e@ == "detector workflow revision differs from candidate lock: "@ + path@ })
            }),
{
    let original = blob(candidate,path);
    assert(blob.ensures((candidate,path),original));
    let lock = original?;
    if candidate != revision {
        let observed = blob(revision,path);
        assert(blob.ensures((revision,path),observed));
        if !super::incremental_receipts::equal_bytes(&lock,&observed?) {
            return Err(String::from_str("detector workflow revision differs from candidate lock: ").concat(path));
        }
    }
    Ok(lock)
}

pub fn aggregate_condition(standalone:bool,push_default:bool,pull_default:bool) -> (condition:&'static str)
    ensures condition@ == if standalone || push_default || pull_default {
        "always() && needs.detect.result != 'skipped'"@
    } else { "always()"@ },
{
    if standalone || push_default || pull_default { "always() && needs.detect.result != 'skipped'" }
    else { "always()" }
}

pub(crate) fn gated_job_key(unit: Option<&str>) -> (key: String)
    ensures key@ == match unit {
        None => "aggregate"@,
        Some(name) => job_prefix(name.spec_bytes(), name.spec_bytes().len() as int),
    },
{
    match unit {
        Some(name) => job_id(name),
        None => "aggregate".to_owned(),
    }
}

pub(crate) fn unit_condition(key: &str) -> (condition: String)
    ensures condition@ == "    needs: detect\n    if: ${{ needs.detect.outputs."@
        + key@ + " == 'true' }}\n"@,
{
    String::from_str("    needs: detect\n    if: ${{ needs.detect.outputs.")
        .concat(key).concat(" == 'true' }}\n")
}

pub(crate) fn detection_for_job<'a>(unit: Option<&str>, standalone: Option<&'a str>) -> (out: String)
    ensures out@ == if unit.is_none() && standalone.is_some() {
        "needs.detect.outputs."@ + standalone.unwrap()@ + " || needs.detect.outputs.detection"@
    } else { "needs.detect.outputs.detection"@ },
{
    if let (None, Some(output)) = (unit, standalone) {
        String::from_str("needs.detect.outputs.").concat(output)
            .concat(" || needs.detect.outputs.detection")
    } else {
        "needs.detect.outputs.detection".to_owned()
    }
}

pub fn upload_count(separate_failure:bool,count:usize) -> (ok:bool)
    ensures ok == (count == if separate_failure { 2int } else { 1int }),
{
    count == if separate_failure { 2 } else { 1 }
}

pub fn standalone_push(enabled:bool,origin:bool,baselines:usize) -> (active:bool)
    ensures active == (enabled && origin && baselines > 0),
{
    enabled && origin && baselines != 0
}

pub fn share_allowed(same_runner:bool,custom_judge:bool,evidence:bool,inputs:bool,delivery:bool)
    -> (ok:bool)
    ensures ok == (same_runner && !custom_judge && evidence && inputs && !delivery),
{
    same_runner && evidence && inputs && !(custom_judge || delivery)
}

pub enum Component { UnknownJob, InvalidPath, OutsideCheckout, Accepted }
pub fn component_registered(job:&str,unit:bool,checkout:bool,literal:bool,directory:bool) -> (result:Component)
    ensures result == if job@ != "detect"@ && job@ != "aggregate"@ && !unit { Component::UnknownJob }
        else if !literal || directory { Component::InvalidPath }
        else if job@ == "detect"@ && !checkout { Component::OutsideCheckout }
        else { Component::Accepted },
{
    if job != "detect" && job != "aggregate" && !unit { return Component::UnknownJob; }
    if !literal || directory { return Component::InvalidPath; }
    if job == "detect" && !checkout { return Component::OutsideCheckout; }
    Component::Accepted
}

pub(crate) fn validate_component<Observe>(
    job: &str, action: &str, lexical: Result<(), String>, observe: Observe,
) -> (out: Result<(), String>)
    where Observe: FnOnce() -> (bool, bool, bool, bool),
    requires lexical.is_ok() ==> observe.requires(()),
    ensures match lexical {
        Err(e) => out == Err::<(), String>(e),
        Ok(()) => exists|facts: (bool, bool, bool, bool)| #[trigger] observe.ensures((), facts) && {
            let (unit, checkout, literal, directory) = facts;
            if job@ != "detect"@ && job@ != "aggregate"@ && !unit {
                out matches Err(e) && e@ == "component action names unregistered job "@ + job@
            } else if !literal || directory {
                out matches Err(e) && e@ == "component action must be a literal checkout directory: "@ + action@
            } else if job@ == "detect"@ && !checkout {
                out matches Err(e) && e@ == "detector checkout does not include component action "@ + action@
            } else { out == Ok::<(), String>(()) }
        },
    },
{
    lexical?;
    let facts = observe();
    assert(observe.ensures((), facts));
    let (unit, checkout, literal, directory) = facts;
    match component_registered(job, unit, checkout, literal, directory) {
        Component::UnknownJob => Err(String::from_str("component action names unregistered job ").concat(job)),
        Component::InvalidPath => Err(String::from_str("component action must be a literal checkout directory: ").concat(action)),
        Component::OutsideCheckout => Err(String::from_str("detector checkout does not include component action ").concat(action)),
        Component::Accepted => Ok(()),
    }
}

pub(crate) open spec fn checkout_path(prefix: Seq<u8>, action: Seq<u8>) -> bool {
    prefix == action || (prefix.len() < action.len()
        && action.take(prefix.len() as int) == prefix && action[prefix.len() as int] == b'/')
}

pub(crate) fn checkout_contains(path: &[u8], action: &[u8]) -> (included: bool)
    ensures included == checkout_path(path@, action@),
{
    let n = path.len();
    if n > action.len() {
        return false;
    }
    let prefix = &action[..n];
    proof {
        assert(prefix@ =~= action@.take(n as int));
        if n == action.len() { assert(prefix@ =~= action@); }
    }
    if !super::incremental_receipts::equal_bytes(path, prefix) {
        assert(path@ != action@.take(n as int));
        assert(path@ != action@);
        return false;
    }
    proof { assert(action@.take(n as int) == path@); }
    n == action.len() || action[n] == b'/'
}

pub fn installable(count:usize,registered:bool) -> (valid:bool)
    ensures valid == (!registered || count == 1),
{
    !registered || count == 1
}

/// Relative action declarations need a checkout prefix. Keep a lockfile
/// reference byte-for-byte so GitHub uses the caller's fixed revision.
pub(crate) fn component_reference(action: &str) -> (out: String)
    ensures out@ == if action.spec_bytes().len() >= 2
        && action.spec_bytes()[0] == b'$' && action.spec_bytes()[1] == b'/' {
        action@
    } else { "./"@ + action@ },
{
    let bytes = action.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'$' && bytes[1] == b'/' {
        action.to_owned()
    } else {
        String::from_str("./").concat(action)
    }
}

pub(crate) fn detector_identity(job: &str) -> (out: Result<(), &'static str>)
    ensures if job@ == "detect"@ { out is Ok }
        else { out matches Err(e) && e@ == "detector job identity mismatch"@ },
{
    if job == "detect" { Ok(()) } else { Err("detector job identity mismatch") }
}

pub(crate) open spec fn delta_row(path: &String, row: Option<&str>) -> bool {
    row matches Some(s) && s@ == path@
}

/// Confirm the judge's paths in their original order. A non-array, a
/// non-string entry, a different string or a different length is drift.
pub(crate) fn agreed_delta(
    paths: &[String], listed: Option<&[Option<&str>]>,
) -> (out: Result<usize, &'static str>)
    ensures
        (out == Ok::<_, &str>(paths.len())) == (listed matches Some(rows)
            && rows.len() == paths.len() && forall|i: int| 0 <= i < paths.len()
                ==> #[trigger] delta_row(&paths@[i], rows@[i])),
        out matches Err(e) ==> e@ == "selection owner changed paths disagree with complete Git DELTA"@,
        out matches Ok(n) ==> n == paths.len(),
{
    let error = "selection owner changed paths disagree with complete Git DELTA";
    let Some(rows) = listed else { return Err(error); };
    if rows.len() != paths.len() {
        return Err(error);
    }
    let mut i = 0;
    while i < paths.len()
        invariant i <= paths.len(), rows.len() == paths.len(),
            listed == Some(rows),
            error@ == "selection owner changed paths disagree with complete Git DELTA"@,
            forall|j: int| 0 <= j < i ==> #[trigger] delta_row(&paths@[j], rows@[j]),
        decreases paths.len() - i,
    {
        if !policy::text_is(rows[i], &paths[i]) {
            assert(!delta_row(&paths@[i as int], rows@[i as int]));
            return Err(error);
        }
        assert(delta_row(&paths@[i as int], rows@[i as int]));
        i += 1;
    }
    Ok(paths.len())
}

pub fn preserve_detection(event:&str,original:bool,registered:bool) -> (keep:bool)
    ensures keep == (event@ == "push"@ && !original && registered),
{
    event == "push" && registered && !original
}

/// Preserve the detector bytes before making the same receipt visible to jobs.
/// A failure of either step takes precedence over all selection flags.
pub(crate) fn deliver_detection<'a, Sink, Keep, Start, Flags>(
    preserve: bool, raw: &'a str, retain: Keep, publish: Start, flags: Flags,
) -> (out: Result<(), String>)
    where Keep: FnOnce(&'a str) -> Result<(), String>,
        Start: FnOnce(&'a str) -> Result<Sink, String>,
        Flags: FnOnce(Sink) -> Result<(), String>,
    requires preserve ==> retain.requires((raw,)),
        (!preserve || retain.ensures((raw,), Ok(()))) ==> publish.requires((raw,)),
        forall|sink: Sink| (!preserve || retain.ensures((raw,), Ok(())))
            && #[trigger] publish.ensures((raw,), Ok(sink)) ==> flags.requires((sink,)),
    ensures (preserve && (out matches Err(e) && retain.ensures((raw,), Err(e))))
        || ((!preserve || retain.ensures((raw,), Ok(()))) &&
            ((out matches Err(e) && publish.ensures((raw,), Err(e))) ||
            (exists|sink: Sink| #[trigger] publish.ensures((raw,), Ok(sink))
                && flags.ensures((sink,), out)))),
{
    if preserve {
        let retained = retain(raw);
        assert(retain.ensures((raw,), retained));
        retained?;
    }
    let published = publish(raw);
    assert(publish.ensures((raw,), published));
    flags(published?)
}

/// Append the aggregate after all unit fragments, and the optional
/// standalone fragment only after the aggregate has been rendered.
pub(crate) fn finish_workflow<'a, T, Aggregate, Standalone>(
    units: Result<T, String>, standalone: Option<&'a str>, aggregate: Aggregate, render: Standalone,
) -> (out: Result<T, String>)
    where Aggregate: FnOnce(T) -> Result<T, String>,
        Standalone: FnOnce(T, &'a str) -> Result<T, String>,
    requires units is Ok ==> aggregate.requires((units.unwrap(),)),
        forall|body: T| units is Ok && standalone is Some
            && #[trigger] aggregate.ensures((units.unwrap(),), Ok(body))
                ==> render.requires((body, standalone.unwrap())),
    ensures match units {
        Err(e) => out == Err::<T, String>(e),
        Ok(prefix) => (out matches Err(e) && aggregate.ensures((prefix,), Err(e))) ||
            (exists|body: T| #[trigger] aggregate.ensures((prefix,), Ok(body))
                && match standalone {
                    Some(profile) => render.ensures((body, profile), out),
                    None => out == Ok::<T, String>(body),
                }),
    },
{
    let prefix = units?;
    let merged = aggregate(prefix);
    assert(aggregate.ensures((prefix,), merged));
    let body = merged?;
    match standalone {
        Some(profile) => render(body, profile),
        None => Ok(body),
    }
}

pub enum Capture<'a> { Shared(&'a str), Detector, None }
pub fn capture<'a>(shared:Option<&'a str>,needs:bool) -> (out:Capture<'a>)
    ensures out == match shared {
        Some(unit) => Capture::Shared(unit),
        None => if needs { Capture::Detector } else { Capture::None },
    },
{
    match shared {
        Some(unit) => Capture::Shared(unit),
        None if needs => Capture::Detector,
        None => Capture::None,
    }
}

pub fn schedule(full:bool,initial:bool,base:bool) -> (out:Result<bool,&'static str>)
    ensures (out is Ok) == (!full || (!initial && base)),
        out is Ok ==> out.unwrap() == full,
        out is Err ==> out->Err_0@ == if initial {
            "full scheduling requires DELTA endpoints; full initial inventory is a separate contract"@
        } else { "full scheduling base missing"@ },
{
    if full && initial { return Err("full scheduling requires DELTA endpoints; full initial inventory is a separate contract"); }
    if full && !base { return Err("full scheduling base missing"); }
    Ok(full)
}

pub open spec fn observed_heads<'a>(event:&str, after:Option<&'a str>,
    head:Option<&'a str>, revision:&'a str) -> Option<(&'a str,&'a str)> {
    if event@ == "push"@ {
        match after { Some(a) => Some((a,a)),None => None }
    } else if event@ == "pull_request"@ {
        match head { Some(h) => Some((h,revision)),None => None }
    } else { None }
}

pub fn event_inputs<'a>(event:&str,after:Option<&'a str>,head:Option<&'a str>,revision:&'a str)
    -> (pair:Option<(&'a str,&'a str)>)
    ensures pair == observed_heads(event,after,head,revision),
{
    if event == "push" {
        if let Some(a) = after { return Some((a,a)); }
    } else if event == "pull_request" {
        if let Some(h) = head { return Some((h,revision)); }
    }
    None
}

pub fn endpoints(candidate:&str,head:&str,revision:&str,base:Option<&str>,initial:bool) -> (valid:bool)
    ensures valid == (policy::object_id(candidate.spec_bytes()) && policy::object_id(head.spec_bytes()) &&
        policy::object_id(revision.spec_bytes()) && match base {
            None => initial, Some(b) => !initial && policy::object_id(b.spec_bytes()),
        }),
{
    policy::full_oid(candidate) && policy::full_oid(head) && policy::full_oid(revision)
        && match base { None => initial, Some(b) => !initial && policy::full_oid(b) }
}

pub fn declared_option(name:&str,production:bool,duplicate:bool) -> (ok:bool)
    ensures ok == (!duplicate && (name@ == "--host-root"@ || name@ == "--config"@
        || name@ == "--github-output"@ || production && name@ == "--unit"@)),
{
    !duplicate && (name == "--host-root" || name == "--config" || name == "--github-output" ||
        production && name == "--unit")
}

/// Borrow values by flag, never by their position in a particular workflow.
type Slots<'a> = (Option<&'a String>,Option<&'a String>,Option<&'a String>,Option<&'a String>);

pub(crate) open spec fn with_pair<'a>(slots:Option<Slots<'a>>,production:bool,
    key:Seq<char>,value:&'a String) -> Option<Slots<'a>> {
    match slots {
        None => None,
        Some((root,config,unit,output)) =>
            if key == "--host-root"@ && root.is_none() { Some((Some(value),config,unit,output)) }
            else if key == "--config"@ && config.is_none() { Some((root,Some(value),unit,output)) }
            else if production && key == "--unit"@ && unit.is_none() { Some((root,config,Some(value),output)) }
            else if key == "--github-output"@ && output.is_none() { Some((root,config,unit,Some(value))) }
            else { None },
    }
}

fn bind_pair<'a>(slots:Option<Slots<'a>>,production:bool,key:&str,value:&'a String)
    -> (out:Option<Slots<'a>>)
    ensures out == with_pair(slots,production,key@,value),
{
    let (root,config,unit,output) = slots?;
    let (previous,next) = if key == "--host-root" { (root,(Some(value),config,unit,output)) }
        else if key == "--config" { (config,(root,Some(value),unit,output)) }
        else if key == "--unit" { (unit,(root,config,Some(value),output)) }
        else { (output,(root,config,unit,Some(value))) };
    if declared_option(key,production,previous.is_some()) { Some(next) } else { None }
}

pub(crate) open spec fn bound_args(args:&[String],production:bool) -> Option<Slots> {
    let a = with_pair(Some((None,None,None,None)),production,args@[1]@,&args@[2]);
    let b = with_pair(a,production,args@[3]@,&args@[4]);
    let c = with_pair(b,production,args@[5]@,&args@[6]);
    if production { with_pair(c,true,args@[7]@,&args@[8]) } else { c }
}

/// The fixed arity is checked before looking at names. Only production has a unit.
pub(crate) fn command_options(args:&[String],production:bool)
    -> (out:Result<(&String,&String,Option<&String>,&String),&'static str>)
    ensures if args.len() != (if production {9int} else {7int}) {
        out matches Err(e) && e@ == if production {
            "production requires host-root, config, unit and github-output"@
        } else { "detect requires fixed host-root, config and github-output"@ }
    } else {
        match bound_args(args,production) {
            Some((Some(r),Some(c),u,Some(o))) if u.is_some() == production =>
                out == Ok::<_,&str>((r,c,u,o)),
            _ => out matches Err(e) && e@ == if production {
                "unknown/duplicate production option"@
            } else { "unknown/duplicate detector option"@ },
        }
    },
{
    if args.len() != (if production {9} else {7}) {
        return Err(if production { "production requires host-root, config, unit and github-output" }
            else { "detect requires fixed host-root, config and github-output" });
    }
    let a = bind_pair(Some((None,None,None,None)),production,args[1].as_str(),&args[2]);
    let b = bind_pair(a,production,args[3].as_str(),&args[4]);
    let c = bind_pair(b,production,args[5].as_str(),&args[6]);
    let flags = if production { bind_pair(c,true,args[7].as_str(),&args[8]) } else { c };
    match flags {
        Some((Some(root),Some(path),unit,Some(output))) if unit.is_some() == production =>
            Ok((root,path,unit,output)),
        _ => Err(if production { "unknown/duplicate production option" }
            else { "unknown/duplicate detector option" }),
    }
}

pub fn share_inputs(has_base:bool,original:bool,count:usize,selected:bool) -> (share:bool)
    ensures share == (has_base && !original && count > 1 && selected),
{
    has_base && !original && count > 1 && selected
}

/// A pre-existing original for this unit and base takes precedence over sharing.
pub(crate) fn selected_shared_unit<'a, 'b, F: FnOnce(&'a str, Option<&'b str>) -> bool>(
    registered: Option<&'a str>, base: Option<&'b str>, required: &[String], lookup: F,
) -> (unit: Option<&'a str>)
    requires registered.is_some() ==> lookup.requires((registered.unwrap(), base)),
    ensures match registered {
        None => unit.is_none(),
        Some(name) => exists|saved:bool| #[trigger] lookup.ensures((name, base), saved) &&
            unit == if base.is_some() && !saved && required.len() > 1 &&
                (exists|i:int| 0 <= i < required.len() && #[trigger] required@[i]@ == name@) {
                Some(name)
            } else { None },
    },
{
    let Some(name) = registered else { return None; };
    let saved = lookup(name, base);
    assert(lookup.ensures((name, base), saved));
    if share_inputs(base.is_some(), saved, required.len(), super::allocation::names_batch(required, name)) {
        Some(name)
    } else {
        None
    }
}

pub(crate) open spec fn digest_text(text: Seq<char>) -> bool {
    let bytes = vstd::utf8::encode_utf8(text);
    bytes.len() == 64 && forall|i:int| 0 <= i < 64 ==> policy::hex_digit(#[trigger] bytes[i])
}

pub(crate) open spec fn blob_keys_valid(blobs: Map<String, u64>) -> bool {
    forall|key:String| #[trigger] blobs.contains_key(key) ==> digest_text(key@)
}

fn valid_blob_keys(blobs: &BTreeMap<String, u64>) -> (valid: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(blobs),
    ensures valid == blob_keys_valid(blobs@),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut entries = blobs.iter();
    let ghost rows = entries.remaining();
    let ghost mut end: int = 0;
    loop
        invariant
            super::selected_jobs::declared_entries(blobs@, rows),
            0 <= end <= rows.len(), entries.remaining() == rows.skip(end),
            forall|i:int| 0 <= i < end ==> #[trigger] digest_text(rows[i].0@),
        decreases entries.remaining().len(),
    {
        let (key, _length) = match entries.next() {
            None => {
                assert forall|k:String| #[trigger] blobs@.contains_key(k) implies digest_text(k@) by {
                    assert(rows.contains((&k, &blobs@[k])));
                    let i = choose|i:int| 0 <= i < rows.len() && rows[i] == (&k, &blobs@[k]);
                    assert(digest_text(rows[i].0@));
                }
                return true;
            },
            Some(row) => row,
        };
        assert((key, _length) == rows[end]);
        if !super::codec::is_digest(key.as_str()) {
            assert(rows.unref()[end] == (*key, *_length));
            assert(blobs@.kv_pairs().contains((*key, *_length)));
            assert(blobs@.contains_key(*key));
            assert(!digest_text(key@));
            return false;
        }
        proof {
            assert(digest_text(rows[end].0@));
            end = end + 1;
            assert(entries.remaining() =~= rows.skip(end));
        }
    }
}

/// Check the detector's references here. Collection separately checks the stored bytes.
pub(crate) fn bound_detector_input<'a>(
    shared: bool, needed: bool, directory: Option<&str>, original: Option<&'a Original>,
    blobs: &BTreeMap<String,u64>,
) -> (out: Result<Option<&'a Original>, &'static str>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(blobs),
    ensures ({
        let allowed = (shared || blobs@.dom().len() == 0) && blob_keys_valid(blobs@);
        let bound = match original {
            None => !(shared || needed),
            Some(o) => (shared || needed) && directory.is_some()
                && o.path@ == directory.unwrap()@ + "native-inputs/manifest.json"@
                && digest_text(o.sha256@),
        };
        &&& out.is_ok() == (allowed && bound)
        &&& out.is_ok() ==> out.unwrap() == original
        &&& out.is_err() ==> out->Err_0@ == if !allowed {
            "invalid detector shared input binding"@
        } else { "E_NATIVE_INPUTS: missing or invalid detector original binding"@ }
    }),
{
    let empty = blobs.is_empty();
    let digests = valid_blob_keys(blobs);
    let (path, digest) = match original {
        None => (false, false),
        Some(o) => {
            let matches = match directory {
                None => false,
                Some(dir) => o.path == super::native_inputs::detector_manifest_path(dir),
            };
            (matches, super::codec::is_digest(o.sha256.as_str()))
        },
    };
    retained_input(shared, empty, digests, needed, original, path, digest)
}

pub fn retained_input<T>(shared:bool,empty:bool,digests:bool,needed:bool,
    input:Option<T>,path:bool,digest:bool) -> (out:Result<Option<T>,&'static str>)
    ensures (out is Ok) == ((shared || empty) && digests && ((shared || needed) == (input is Some))
        && (input is Some ==> path && digest)),
        out is Ok ==> out.unwrap() == input,
        out is Err ==> out->Err_0@ == if (!shared && !empty) || !digests {
            "invalid detector shared input binding"@
        } else { "E_NATIVE_INPUTS: missing or invalid detector original binding"@ },
{
    if (!shared && !empty) || !digests { return Err("invalid detector shared input binding"); }
    match (needed || shared,input) {
        (true,Some(original)) if path && digest => Ok(Some(original)),
        (false,None) => Ok(None),
        _ => Err("E_NATIVE_INPUTS: missing or invalid detector original binding"),
    }
}

pub fn share_blob<E,F:FnOnce()->Result<bool,E>>(storage:bool,length:Option<u64>,expected:u64,
    schema:bool,identity:F) -> (out:Result<bool,E>)
    requires storage && length == Some(expected) && schema ==> identity.requires(()),
    ensures if storage && length == Some(expected) && schema { identity.ensures((),out) }
        else { out == Ok::<bool,E>(false) },
{
    if storage && length == Some(expected) && schema { identity() } else { Ok(false) }
}

/// A disabled provider never reads detection. An enabled provider must
/// validate its original even if it ultimately needs no exclusions.
pub(crate) fn unit_exclusions<D,R>(enabled:bool, detection:D, scan:R)
    -> (out:Result<BTreeSet<String>,String>)
    where D:FnOnce()->Result<BTreeMap<String,u64>,String>,
        R:FnOnce(BTreeMap<String,u64>)->Result<BTreeSet<String>,String>,
    requires enabled ==> detection.requires(()),
        forall|table:BTreeMap<String,u64>| enabled && #[trigger] detection.ensures((),Ok(table)) ==>
            vstd::std_specs::btree::btree_map_inv(&table) &&
            (table@.dom().len() != 0 ==> scan.requires((table,))),
    ensures if !enabled { out matches Ok(keys) && keys@ == Set::<String>::empty() } else {
        (out matches Err(e) && detection.ensures((),Err(e))) ||
        (exists|table:BTreeMap<String,u64>| #[trigger] detection.ensures((),Ok(table)) &&
            if table@.dom().len() == 0 { out matches Ok(keys) && keys@ == Set::<String>::empty() }
            else { scan.ensures((table,),out) })
    },
{
    if !enabled { return Ok(BTreeSet::new()); }
    let result = detection();
    assert(detection.ensures((),result));
    let table = result?;
    if table.is_empty() { return Ok(BTreeSet::new()); }
    scan(table)
}

/// A unit may omit a blob only when the detector declares the same key
/// and the unit copy is present and identical. Metadata mismatches keep
/// the local copy. A failed observation must instead abort publication.
pub(crate) fn shared_member<'a,L,R>(
    row:super::native_inputs::Descriptor<'a>, directory:&str, declared:L, identify:R,
) -> (out:Result<Option<&'a str>,String>)
    where L:FnOnce(&'a str)->Option<u64>, R:FnOnce(&str)->Result<(String,u64),String>,
    requires forall|d:&'a str| row.digest == Some(d) ==> #[trigger] declared.requires((d,)),
        forall|p:&str| identify.requires((p,)),
    ensures match row.digest {
        None => out == Ok::<_,String>(None),
        Some(d) => declared.ensures((d,),None) && out == Ok::<_,String>(None) ||
            exists|n:u64| #[trigger] declared.ensures((d,),Some(n)) && (
                if row.length != Some(n) || !policy::optional_text_is(row.schema,"chrono-retained-blob/v1")
                    || !(row.storage matches Some(s) && s@ == directory@ + "blobs/"@ + d@) {
                    out == Ok::<_,String>(None)
                } else {
                    exists|p:&str,r:Result<(String,u64),String>| #[trigger] identify.ensures((p,),r) &&
                        p@ == directory@ + "blobs/"@ + d@ && out == match r {
                            Err(e) => Err(e),
                            Ok((hash,len)) => Ok(if hash@ == d@ && len == n { Some(d) } else { None }),
                        }
                }
            ),
    },
{
    let Some(digest) = row.digest else { return Ok(None); };
    let Some(expected) = declared(digest) else { return Ok(None); };
    let mut storage = directory.to_owned(); storage.push_str("blobs/");
    storage.push_str(digest);
    let path = storage.as_str();
    let matches = share_blob(policy::text_is(row.storage,storage.as_str()),
        row.length,expected,policy::text_is(row.schema,"chrono-retained-blob/v1"),
        || -> (r:Result<bool,String>)
            ensures exists|res:Result<(String,u64),String>| #[trigger] identify.ensures((path,),res)
                && r == match res {
                    Err(e) => Err(e),
                    Ok((hash,len)) => Ok(hash@ == digest@ && len == expected),
                },
        {
            let observed = identify(path);
            assert(identify.ensures((path,),observed));
            let (hash,len) = observed?;
            Ok(str::eq(hash.as_str(),digest) && len == expected)
        })?;
    Ok(if matches { Some(digest) } else { None })
}

/// Only a match adds a key. Duplicate report entries and skipped rows
/// preserve the already validated exclusions.
pub(crate) fn include_shared(keys:&mut BTreeSet<String>, selected:Option<&str>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(old(keys)),
    ensures vstd::std_specs::btree::btree_set_inv(final(keys)),
        final(keys).deep_view() == match selected {
            Some(key) => old(keys).deep_view().insert(key@),
            None => old(keys).deep_view(),
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    if let Some(key) = selected { keys.insert(key.to_owned()); }
}

#[verifier::prophetic]
pub(crate) open spec fn exclusion_step<'a,S,N:Fn(S)->(S,Option<super::native_inputs::Descriptor<'a>>),
    F:Fn(super::native_inputs::Descriptor<'a>)->Result<Option<&'a str>,String>>(
    next:N,select:F,before:(S,Set<Seq<char>>),after:(S,Set<Seq<char>>),
    row:super::native_inputs::Descriptor<'a>,key:Option<&'a str>,
) -> bool {
    next.ensures((before.0,),(after.0,Some(row))) &&
    select.ensures((row,),Ok(key)) &&
    after.1 == match key { None => before.1, Some(d) => before.1.insert(d@) }
}

#[verifier::prophetic]
pub(crate) open spec fn exclusion_advanced<'a,S,N:Fn(S)->(S,Option<super::native_inputs::Descriptor<'a>>),
    F:Fn(super::native_inputs::Descriptor<'a>)->Result<Option<&'a str>,String>>(
    next:N,select:F,before:(S,Set<Seq<char>>),after:(S,Set<Seq<char>>),
) -> bool {
    exists|row:super::native_inputs::Descriptor<'a>,key:Option<&'a str>|
        #[trigger] exclusion_step(next,select,before,after,row,key)
}

#[verifier::prophetic]
pub(crate) open spec fn scan_end<'a,S,N:Fn(S)->(S,Option<super::native_inputs::Descriptor<'a>>),
    F:Fn(super::native_inputs::Descriptor<'a>)->Result<Option<&'a str>,String>>(
    start:S,count:usize,next:N,select:F,trace:Seq<(S,Set<Seq<char>>)>,end:S,
    item:Option<super::native_inputs::Descriptor<'a>>,out:Result<BTreeSet<String>,String>,
) -> bool {
    &&& trace.len() > 0 && trace.len() <= count+1 && trace[0] == (start,Set::<Seq<char>>::empty())
    &&& forall|i:int| 0 <= i && i+1 < trace.len() ==>
        #[trigger] exclusion_advanced(next,select,trace[i],trace[i+1])
    &&& next.ensures((trace.last().0,),(end,item))
    &&& match item {
        None if trace.len() == count+1 => out matches Ok(keys) &&
            vstd::std_specs::btree::btree_set_inv(&keys) && keys.deep_view() == trace.last().1,
        Some(row) if trace.len() <= count => out matches Err(e) && select.ensures((row,),Err(e)),
        _ => out matches Err(e) && e@ == "unit artifacts missing"@,
    }
}

/// Scan the actual iterator through EOF. The report count bounds the loop but
/// never authorizes publishing a prefix. A read error stops at that row.
pub(crate) fn scan_shared<'a,S,N,F>(start:S,count:usize,next:N,select:F)
    -> (out:Result<BTreeSet<String>,String>)
    where N:Fn(S)->(S,Option<super::native_inputs::Descriptor<'a>>),
        F:Fn(super::native_inputs::Descriptor<'a>)->Result<Option<&'a str>,String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), forall|s:S| next.requires((s,)),
        forall|row:super::native_inputs::Descriptor<'a>| select.requires((row,)),
    ensures exists|trace:Seq<(S,Set<Seq<char>>)>,end:S,item:Option<super::native_inputs::Descriptor<'a>>|
        #[trigger] scan_end(start,count,next,select,trace,end,item,out),
{
    let mut keys = BTreeSet::<String>::new();
    let mut state = start;
    let mut i = 0usize;
    let ghost mut trace = seq![(start,keys.deep_view())];
    loop
        invariant i <= count, trace.len() == i+1, trace.last() == (state,keys.deep_view()),
            trace[0] == (start,Set::<Seq<char>>::empty()),
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(&keys),
            forall|s:S| next.requires((s,)),
            forall|row:super::native_inputs::Descriptor<'a>| select.requires((row,)),
            forall|j:int| 0 <= j && j+1 < trace.len() ==>
                #[trigger] exclusion_advanced(next,select,trace[j],trace[j+1]),
        decreases count-i,
    {
        let (after,item) = next(state);
        assert(next.ensures((state,),(after,item)));
        match item {
            None if i == count => {
                assert(scan_end(start,count,next,select,trace,after,item,Ok(keys)));
                return Ok(keys);
            },
            Some(row) if i < count => {
                let result = select(row);
                assert(select.ensures((row,),result));
                if let Err(e) = result {
                    assert(scan_end(start,count,next,select,trace,after,item,Err(e)));
                    return Err(e);
                }
                let selected = result.unwrap();
                include_shared(&mut keys,selected);
                proof {
                    assert(next.ensures((trace.last().0,),(after,Some(row))));
                    assert(select.ensures((row,),Ok(selected)));
                    assert(keys.deep_view() == match selected { None => trace.last().1,
                        Some(d) => trace.last().1.insert(d@) });
                    assert(exclusion_step(next,select,trace.last(),(after,keys.deep_view()),row,selected));
                    assert(exclusion_advanced(next,select,trace.last(),(after,keys.deep_view())));
                    trace = trace.push((after,keys.deep_view()));
                }
                state = after;
                i += 1;
            },
            _ => {
                let e = "unit artifacts missing".to_owned();
                assert(scan_end(start,count,next,select,trace,after,item,Err(e)));
                return Err(e);
            },
        }
    }
}

pub(crate) enum OutputLine<'a> {
    Begin(&'a str),
    Exclude(&'a str,&'a String),
    End,
    Receipt(&'a str),
}

/// Keep the upload record streamed, including the directory on its own line.
pub(crate) fn output_parts<'a>(line:OutputLine<'a>) -> (p:(&'a str,&'a str,&'a str,&'a str))
    ensures p.0@ + p.1@ + p.2@ + p.3@ == match line {
        OutputLine::Begin(dir) => "upload_paths<<CHRONO_SHARED_INPUTS\n"@ + dir@,
        OutputLine::Exclude(dir,key) => "!"@ + dir@ + "blobs/"@ + key@,
        OutputLine::End => "CHRONO_SHARED_INPUTS"@,
        OutputLine::Receipt(raw) => "production="@ + raw@,
    },
{
    proof { reveal_strlit(""); }
    match line {
        OutputLine::Begin(dir) => ("upload_paths<<CHRONO_SHARED_INPUTS\n",dir,"",""),
        OutputLine::Exclude(dir,key) => ("!",dir,"blobs/",key.as_str()),
        OutputLine::End => ("CHRONO_SHARED_INPUTS","","",""),
        OutputLine::Receipt(text) => ("production=",text,"",""),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn sent<'a,S,W:Fn(S,OutputLine<'a>)->Result<S,String>>(
    write:W, dir:&'a str, keys:Seq<&'a String>, start:S, states:Seq<S>,
) -> bool {
    &&& states.len() > 0 && states.len() <= keys.len()+1
    &&& write.ensures((start,OutputLine::Begin(dir)),Ok(states[0]))
    &&& forall|i:int| 0 <= i && i+1 < states.len() ==>
        #[trigger] write.ensures((states[i],OutputLine::Exclude(dir,keys[i])),Ok(states[i+1]))
}

/// Stream a single upload_paths record in the set's order. Never close a
/// partial record or emit a production receipt after a failed write.
pub(crate) fn send_output<'a,S,W:Fn(S,OutputLine<'a>)->Result<S,String>>(
    start:S, shared:&'a BTreeSet<String>, dir:&'a str, raw:&'a str, write:W,
) -> (out:Result<S,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(shared),
        forall|s:S,line:OutputLine<'a>| #[trigger] write.requires((s,line)),
    ensures if shared@.len() == 0 { write.ensures((start,OutputLine::Receipt(raw)),out) } else {
        (out matches Err(e) && write.ensures((start,OutputLine::Begin(dir)),Err(e))) ||
        (exists|keys:Seq<&'a String>,states:Seq<S>|
            super::selected_jobs::required_entries(shared@,keys) &&
            #[trigger] sent(write,dir,keys,start,states) && (
                if states.len() <= keys.len() {
                    out matches Err(e) && write.ensures((states.last(),OutputLine::Exclude(dir,keys[states.len()-1])),Err(e))
                } else {
                    (out matches Err(e) && write.ensures((states.last(),OutputLine::End),Err(e))) ||
                    (exists|end:S| #[trigger] write.ensures((states.last(),OutputLine::End),Ok(end)) &&
                        write.ensures((end,OutputLine::Receipt(raw)),out))
                }))
    },
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    if shared.is_empty() { return write(start,OutputLine::Receipt(raw)); }
    let mut sink = write(start,OutputLine::Begin(dir))?;
    let mut iter = shared.iter();
    let ghost keys = iter.remaining();
    let ghost mut states = seq![sink];
    loop
        invariant shared@.len() > 0, super::selected_jobs::required_entries(shared@,keys),
            sent(write,dir,keys,start,states), sink == states.last(),
            iter.remaining() == keys.skip((states.len()-1) as int),
            forall|s:S,line:OutputLine<'a>| #[trigger] write.requires((s,line)),
        decreases iter.remaining().len(),
    {
        let ghost index = states.len()-1;
        let Some(key) = iter.next() else {
            assert(sent(write,dir,keys,start,states));
            let closed = write(sink,OutputLine::End);
            assert(write.ensures((sink,OutputLine::End),closed));
            let end = closed?;
            return write(end,OutputLine::Receipt(raw));
        };
        assert(key == keys[index]);
        let result = write(sink,OutputLine::Exclude(dir,key));
        assert(write.ensures((sink,OutputLine::Exclude(dir,key)),result));
        assert(sent(write,dir,keys,start,states));
        sink = result?;
        proof {
            let after = states.push(sink);
            assert forall|i:int| 0 <= i && i+1 < after.len() implies
                #[trigger] write.ensures((after[i],OutputLine::Exclude(dir,keys[i])),Ok(after[i+1])) by {
                if i < index { assert(write.ensures((states[i],OutputLine::Exclude(dir,keys[i])),Ok(states[i+1]))); }
            }
            states = after;
            assert(iter.remaining() =~= keys.skip(index+1));
        }
    }
}

pub fn job_byte(raw:u8) -> (plain:bool)
    ensures plain == (48 <= raw <= 57 || 65 <= raw <= 90 || 97 <= raw <= 122 || raw == 45),
{
    48 <= raw && raw <= 57 || 65 <= raw && raw <= 90 || 97 <= raw && raw <= 122 || raw == 45
}

pub open spec fn job_prefix(bytes: Seq<u8>, count: int) -> Seq<char>
    decreases count,
{
    if count <= 0 { "unit_"@ } else {
        let b = bytes[count - 1];
        let previous = job_prefix(bytes, count - 1);
        if 48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 45 {
            previous.push(b as char)
        } else {
            previous.push('_').push((super::files::hex_ascii(b as int / 16) as u8) as char)
                .push((super::files::hex_ascii(b as int % 16) as u8) as char)
        }
    }
}

/// Escape bytes, including '_' itself, so a literal escape never names another unit.
pub fn job_id(unit: &str) -> (id: String)
    ensures id@ == job_prefix(unit.spec_bytes(), unit.spec_bytes().len() as int),
{
    let bytes = unit.as_bytes();
    let mut id = "unit_".to_owned();
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), id@ == job_prefix(bytes@, i as int),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if job_byte(b) {
            id.push(b as char);
        } else {
            id.push('_');
            id.push(super::files::hex_char(b / 16) as char);
            id.push(super::files::hex_char(b % 16) as char);
        }
        i += 1;
    }
    id
}

pub fn detector_succeeded(result: Option<&str>) -> (succeeded: bool)
    ensures succeeded == policy::optional_text_is(result, "success"),
{
    policy::text_is(result, "success")
}

pub enum UnitStatus<'a> {
    ContradictorySelection,
    MissingResult,
    RejectedResult(&'a str),
    Accepted,
}

pub fn unit_status<'a>(required: bool, selection: Option<&str>, result: Option<&'a str>)
    -> (status: UnitStatus<'a>)
    ensures ({
        let selected = policy::optional_text_is(selection, if required { "true" } else { "false" });
        let success = policy::optional_text_is(result, "success");
        let skipped = policy::optional_text_is(result, "skipped");
        &&& (status is ContradictorySelection) == !selected
        &&& (status is MissingResult) == (selected && result.is_none())
        &&& (status is RejectedResult) == (selected && result.is_some()
            && !(success || (!required && skipped)))
        &&& (status is RejectedResult) ==> result == Some(status->RejectedResult_0)
        &&& (status is Accepted) == (selected && (success || (!required && skipped)))
    }),
{
    if !policy::text_is(selection, if required { "true" } else { "false" }) {
        UnitStatus::ContradictorySelection
    } else {
        match result {
            None => UnitStatus::MissingResult,
            Some(value) => {
                if detector_succeeded(result) || (!required && policy::text_is(result, "skipped")) {
                    UnitStatus::Accepted
                } else {
                    UnitStatus::RejectedResult(value)
                }
            }
        }
    }
}

/// Reject invalid detection or original evidence before consulting any unit.
/// Otherwise propagate the first unit failure in registered key order.
pub(crate) fn checked_aggregate<'a,'data,V,Compare,Original,Read>(
    state: Option<&str>, input: Option<&'a str>, compare: Compare, original: Original,
    units: &BTreeMap<String,V>, required: &[String], read: Read,
) -> (out: Result<(), String>)
    where Compare: FnOnce(&'a str) -> Result<bool, String>, Original: FnOnce() -> Result<(), String>,
        Read: Fn(&str) -> (Option<&'data str>, Option<&'data str>),
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        policy::optional_text_is(state, "success") && input.is_some() ==>
            compare.requires((input.unwrap(),)),
        policy::optional_text_is(state, "success") && input.is_some()
            && compare.ensures((input.unwrap(),), Ok(true)) ==> original.requires(()),
        policy::optional_text_is(state, "success") && input.is_some()
            && compare.ensures((input.unwrap(),), Ok(true))
            && (exists|b:Result<(),String>| #[trigger] original.ensures((), b) && b.is_ok())
            ==> forall|key:&str| read.requires((key,)),
    ensures if !policy::optional_text_is(state, "success") {
        out matches Err(e) && e@ == "change detection did not succeed"@
    } else if input.is_none() {
        out matches Err(e) && e@ == "detector outputs missing"@
    } else {
        ||| out matches Err(e) && compare.ensures((input.unwrap(),), Err(e))
        ||| compare.ensures((input.unwrap(),), Ok(false))
            && (out matches Err(e) && e@ == "aggregate detector outputs disagree with fixed detection"@)
        ||| compare.ensures((input.unwrap(),), Ok(true)) && (
            (out.is_err() && original.ensures((), out)) ||
            ((exists|b:Result<(),String>| #[trigger] original.ensures((), b) && b.is_ok())
                && exists|rows: Seq<(&String,&V)>, end: int|
                #[trigger] checked_units(units@, rows, end, required@, read, out)))
    },
{
    if !detector_succeeded(state) {
        return Err("change detection did not succeed".to_owned());
    }
    let Some(raw) = input else { return Err("detector outputs missing".to_owned()); };
    match compare(raw) {
        Err(error) => return Err(error),
        Ok(false) => return Err("aggregate detector outputs disagree with fixed detection".to_owned()),
        Ok(true) => {},
    }
    let binding = original();
    assert(original.ensures((), binding));
    match binding {
        Err(error) => return Err(error),
        Ok(()) => {},
    }
    assert(binding.is_ok());
    assert(exists|b:Result<(),String>| #[trigger] original.ensures((), b) && b.is_ok());
    validate_units(units, required, read)
}

pub(crate) open spec fn selected_unit(required: Seq<String>, unit: &String) -> bool {
    exists|i:int| 0 <= i < required.len() && #[trigger] required[i]@ == unit@
}

pub(crate) open spec fn status_result(unit: &String, required: bool, selected: Option<&str>,
    result: Option<&str>, out: Result<(), String>) -> bool {
    if !policy::optional_text_is(selected, if required { "true" } else { "false" }) {
        out matches Err(e) && e@ == "detector output missing/contradictory for "@ + unit@
    } else if result.is_none() {
        out matches Err(e) && e@ == "unit "@ + unit@ + " job result missing"@
    } else if policy::optional_text_is(result, "success")
        || (!required && policy::optional_text_is(result, "skipped")) {
        out.is_ok()
    } else {
        out matches Err(e) && e@ == "unit "@ + unit@ + ": required="@
            + (if required { "true"@ } else { "false"@ }) + ", native_result="@ + result.unwrap()@
    }
}

fn check_unit_result(unit: &String, required: bool, selected: Option<&str>, result: Option<&str>)
    -> (out: Result<(), String>)
    ensures status_result(unit, required, selected, result, out),
{
    match unit_status(required, selected, result) {
        UnitStatus::Accepted => Ok(()),
        UnitStatus::ContradictorySelection => {
            let mut message = "detector output missing/contradictory for ".to_owned();
            message.push_str(unit.as_str());
            Err(message)
        },
        UnitStatus::MissingResult => {
            let mut message = "unit ".to_owned();
            message.push_str(unit.as_str());
            message.push_str(" job result missing");
            Err(message)
        },
        UnitStatus::RejectedResult(value) => {
            let mut message = "unit ".to_owned();
            message.push_str(unit.as_str());
            message.push_str(": required=");
            message.push_str(if required { "true" } else { "false" });
            message.push_str(", native_result=");
            message.push_str(value);
            Err(message)
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn observed_unit<'a, Read: Fn(&str) -> (Option<&'a str>, Option<&'a str>)>(
    read: Read, unit: &String, required: Seq<String>, out: Result<(), String>,
) -> bool {
    exists|name: &str, key: &str, obs: (Option<&'a str>, Option<&'a str>)|
        #[trigger] read.ensures((key,), obs)
        && name@ == unit@ && key@ == job_prefix(#[trigger] name.spec_bytes(), name.spec_bytes().len() as int)
        && status_result(unit, selected_unit(required, unit), obs.0, obs.1, out)
}

#[verifier::prophetic]
pub(crate) open spec fn checked_units<'a,V,Read: Fn(&str) -> (Option<&'a str>, Option<&'a str>)>(
    units: Map<String,V>, rows: Seq<(&String,&V)>, end: int, required: Seq<String>,
    read: Read, out: Result<(), String>,
) -> bool {
    &&& super::selected_jobs::declared_entries(units, rows)
    &&& 0 <= end <= rows.len()
    &&& forall|i:int| 0 <= i < end ==> #[trigger] observed_unit(read, rows[i].0, required, Ok(()))
    &&& if out.is_ok() { end == rows.len() }
        else { end < rows.len() && observed_unit(read, rows[end].0, required, out) }
}

/// Only the provider reads JSON. Visit the registered table in key order,
/// including jobs that will not supply an artifact to collection.
pub(crate) fn validate_units<'a,V,Read: Fn(&str) -> (Option<&'a str>, Option<&'a str>)>(
    units: &BTreeMap<String,V>, required: &[String], read: Read,
) -> (out: Result<(), String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        forall|key:&str| read.requires((key,)),
    ensures exists|rows: Seq<(&String,&V)>, end: int|
        #[trigger] checked_units(units@, rows, end, required@, read, out),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut entries = units.iter();
    let ghost rows = entries.remaining();
    let ghost mut end = 0int;
    loop
        invariant
            forall|key:&str| read.requires((key,)),
            super::selected_jobs::declared_entries(units@, rows),
            0 <= end <= rows.len(), entries.remaining() == rows.skip(end),
            forall|i:int| 0 <= i < end ==> #[trigger] observed_unit(read, rows[i].0, required@, Ok(())),
        decreases entries.remaining().len(),
    {
        let (unit, _) = match entries.next() {
            Some(entry) => entry,
            None => {
                assert(checked_units(units@, rows, end, required@, read, Ok(())));
                return Ok(());
            },
        };
        assert(rows[end].0 == unit);
        let name = unit.as_str();
        let needed = super::allocation::names_batch(required, name);
        let encoded = job_id(name);
        let key = encoded.as_str();
        let obs = read(key);
        assert(read.ensures((key,), obs));
        let result = check_unit_result(unit, needed, obs.0, obs.1);
        assert(observed_unit(read, unit, required@, result));
        if result.is_err() {
            assert(checked_units(units@, rows, end, required@, read, result));
            return result;
        }
        proof {
            end = end + 1;
            assert(entries.remaining() =~= rows.skip(end));
        }
    }
}

/// 这项期限属于单元生产者。汇总有独立的证据保存合同。
pub fn unit_evidence_retention(days: Option<u16>, is_unit: bool) -> (retention: Option<u16>)
    ensures retention == if is_unit { days } else { None },
{
    if is_unit { days } else { None }
}

pub(crate) open spec fn day_digits(n: nat) -> Seq<char>
    decreases n,
{
    let prefix = if n < 10 { Seq::empty() } else { day_digits((n / 10) as nat) };
    prefix.push(((48 + n % 10) as u8) as char)
}

fn push_days(out: &mut String, days: u16)
    ensures final(out)@ == old(out)@ + day_digits(days as nat),
    decreases days,
{
    if days >= 10 {
        push_days(out, days / 10);
    }
    out.push((48u8 + (days % 10) as u8) as char);
    assert(out@ =~= old(out)@ + day_digits(days as nat));
}

pub(crate) open spec fn retention_yaml(days: u16) -> Seq<char> {
    ("          retention-days: "@ + day_digits(days as nat)).push('\n')
}

fn push_retention(out: &mut String, days: u16)
    ensures final(out)@ == old(out)@ + retention_yaml(days),
{
    out.push_str("          retention-days: ");
    push_days(out, days);
    out.push('\n');
    assert(out@ =~= old(out)@ + retention_yaml(days));
}

pub(crate) fn detector_upload(directory: Option<&str>, days: Option<u16>)
    -> (result: Option<(&str, String)>)
    ensures result.is_some() == directory.is_some(),
        result.is_some() ==> result.unwrap().0 == directory.unwrap(),
        result.is_some() ==> result.unwrap().1@ == match days {
            Some(n) => retention_yaml(n), None => Seq::empty(),
        },
{
    let Some(path) = directory else { return None; };
    let mut line = String::new();
    if let Some(n) = days {
        push_retention(&mut line, n);
    }
    Some((path, line))
}

pub(crate) const UPLOAD_END: &str = "          if-no-files-found: error\n";

/// The native split supplies one more fragment than the number of upload anchors.
/// One extra fragment suffices to reject any excess anchors.
pub(crate) fn unit_uploads(directory: &str, failure: Option<&str>, days: u16, parts: &[&str])
    -> (result: Result<String, &'static str>)
    ensures ({
        let separate = failure.is_some() && failure.unwrap()@ != directory@;
        let insert = UPLOAD_END@ + retention_yaml(days);
        &&& result.is_ok() == (parts.len() == if separate { 3int } else { 2int })
        &&& result.is_err() ==> result.unwrap_err()@ == "unit evidence upload projection differs from registered artifacts"@
        &&& result.is_ok() ==> result.unwrap()@ == parts[0]@ + insert + parts[1]@
            + if separate { insert + parts[2]@ } else { Seq::empty() }
    }),
{
    let separate = failure.is_some() && !policy::text_is(failure, directory);
    if parts.len() == 0 || !upload_count(separate, parts.len() - 1) {
        return Err("unit evidence upload projection differs from registered artifacts");
    }
    let mut out = parts[0].to_owned();
    out.push_str(UPLOAD_END);
    push_retention(&mut out, days);
    out.push_str(parts[1]);
    if separate {
        out.push_str(UPLOAD_END);
        push_retention(&mut out, days);
        out.push_str(parts[2]);
    }
    Ok(out)
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::files::{file_identity, sha256};
use std::collections::BTreeSet;

#[cfg(not(verus_keep_ghost))]
pub const SCHEMA: &str = "chrono-job-gating/v1";
#[cfg(not(verus_keep_ghost))]
pub(crate) const MARKER: &str = "# chrono-ci: owned github-job-gating/v1\n";
#[cfg(not(verus_keep_ghost))]
pub const DETECTION_ENV: &str = "CHRONO_CI_DETECTION";
#[cfg(not(verus_keep_ghost))]
pub const NEEDS_ENV: &str = "CHRONO_CI_NEEDS";

verus! {
pub(crate) fn job_fields() -> (keys:[&'static str;5])
    ensures keys[0]@ == "id"@, keys[1]@ == "run_id"@, keys[2]@ == "run_attempt"@,
        keys[3]@ == "head_sha"@, keys[4]@ == "name"@,
{
    ["id", "run_id", "run_attempt", "head_sha", "name"]
}

/// A completed list entry is authoritative. Only an incomplete entry with
/// an explicit null conclusion can request the same job's detail.
pub(crate) fn confirmed_job<T,K,R,B,S>(
    state:policy::NativeJobState, keep:K, read:R, bound:B, status:S,
) -> (out:Result<T,String>)
    where K:FnOnce()->T, R:FnOnce(u64)->Result<T,String>,
        B:FnOnce(&T)->Result<bool,String>, S:FnOnce(&T)->policy::NativeJobState,
    requires
        state is Succeeded ==> keep.requires(()),
        state is ReadDetail ==> read.requires((state->ReadDetail_id,)),
        forall|d:T| state is ReadDetail && #[trigger] read.ensures((state->ReadDetail_id,),Ok(d))
            ==> bound.requires((&d,)) &&
                (bound.ensures((&d,),Ok(true)) ==> status.requires((&d,))),
    ensures ({
        let failed = out matches Err(e) && e@ == "latest native execution did not uniquely succeed"@;
        match state {
            policy::NativeJobState::Succeeded => out matches Ok(j) && keep.ensures((),j),
            policy::NativeJobState::Rejected => failed,
            policy::NativeJobState::ReadDetail { id } =>
                (out matches Err(e) && read.ensures((id,),Err(e))) ||
                (exists|d:T| #[trigger] read.ensures((id,),Ok(d)) && (
                    (out matches Err(e) && bound.ensures((&d,),Err(e))) ||
                    (failed && bound.ensures((&d,),Ok(false))) ||
                    (bound.ensures((&d,),Ok(true)) &&
                        exists|s:policy::NativeJobState| #[trigger] status.ensures((&d,),s)
                            && if s is Succeeded {out == Ok::<T,String>(d)} else {failed})
                )),
        }
    }),
{
    let id = match state {
        policy::NativeJobState::Succeeded => return Ok(keep()),
        policy::NativeJobState::Rejected => return Err("latest native execution did not uniquely succeed".to_owned()),
        policy::NativeJobState::ReadDetail { id } => id,
    };
    let observed = read(id);
    assert(read.ensures((id,),observed));
    let detail = observed?;
    if bound(&detail)? {
        let s = status(&detail);
        assert(status.ensures((&detail,),s));
        if let policy::NativeJobState::Succeeded = s { return Ok(detail); }
    }
    Err("latest native execution did not uniquely succeed".to_owned())
}
}

/// 已由 needs 确认成功的依赖，继续核对所选原生执行的终态。
#[cfg(not(verus_keep_ghost))]
// verus-boundary d5f1d873d444b02c2066a3d654634a582f2588f9794d35b3eb8ccfb2e22522d9 Project the Serde status and exact job_fields pairs for confirmed_job, retaining missing separately from null.
pub fn completed_native_job(
    listed: &Value,
    read: impl FnMut(u64) -> Result<Value, String>,
) -> Result<Value, String> {
    let state = |row: &Value| {
        policy::native_job_state(
            row["status"].as_str(),
            row["conclusion"].as_str(),
            row.get("conclusion").map(Value::is_null),
            row["id"].as_u64(),
        )
    };
    confirmed_job(
        state(listed),
        || listed.clone(),
        read,
        |detail| {
            let fields = job_fields()
                .map(|field| -> Result<_, String> {
                    let bytes = |row: &Value| {
                        row.get(field)
                            .map(serde_json::to_vec)
                            .transpose()
                            .map_err(|e| e.to_string())
                    };
                    Ok((bytes(detail)?, bytes(listed)?))
                })
                .into_iter()
                .collect::<Result<Vec<_>, _>>()?;
            let observed = fields
                .iter()
                .map(|(a, b)| (a.as_deref(), b.as_deref()))
                .collect::<Vec<_>>();
            Ok(policy::native_job_binding(&observed))
        },
        state,
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub detector: Detector,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub component_actions: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub aggregate_name_by_event: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_retention_days: Option<u16>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "startup_present"
    )]
    pub startup: Option<super::startup::Config>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4826130832905f6b01bf86640eeb6d131b6960d6c3dbf224abd2f72f3bf1bd31 Uses serde to distinguish present startup configuration from omission.
fn startup_present<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<super::startup::Config>, D::Error> {
    super::startup::Config::deserialize(d).map(Some)
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Detector {
    pub runs_on: String,
    pub timeout_minutes: u32,
    pub bootstrap: Vec<String>,
    /// Pass the workflow's existing read-only repository token to this step.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub bootstrap_github_token: bool,
    /// Literal source/registration paths chosen by the host, not unit inference.
    pub sparse_checkout: Vec<String>,
    /// Explicit retained originals; omitted preserves the previous detector.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_directory: Option<String>,
    /// Capture this selected unit's inputs as shared detector originals.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub shared_input_unit: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5999cc62d4b1d4b4159a054cf0d5ce9f66005c72a2e18df3a297d92dcaaf1938 Reads workflow registration and path sets for share_allowed, component_registered and literal path checks.
pub(crate) fn validate(c: &units::Config, g: &Config) -> Result<(), String> {
    if c.collection.persistent_cache.is_some() {
        return Err("unit workflows register persistent_cache on the parent provider".into());
    }
    if g.schema != SCHEMA || c.collection.schema != "chrono-github-ci/v4" {
        return Err(
            "job gating requires chrono-job-gating/v1 and the fixed short v4 command".into(),
        );
    }
    if !super::startup::retention_days_valid(g.evidence_retention_days) {
        return Err("CI job evidence retention days must be positive".into());
    }
    if c.collection.name == "Detect registered DELTA"
        || c.units
            .values()
            .any(|u| u.name == "Detect registered DELTA")
    {
        return Err("detector and unit/aggregate job names must be distinct".into());
    }
    if g.aggregate_name_by_event {
        for event in ["pull_request", "push"] {
            let aggregate = format!("{} / {event}", c.collection.name);
            if c.units.values().any(|unit| unit.name == aggregate) {
                return Err("unit job name collides with event-specific aggregate".into());
            }
        }
    }
    let mut detector = c.collection.clone();
    detector.runs_on = g.detector.runs_on.clone();
    detector.timeout_minutes = g.detector.timeout_minutes;
    detector.bootstrap = g.detector.bootstrap.clone();
    super::validate_policy(&detector, c.schema == units::FULL_SCHEMA)?;
    if let Some(directory) = &g.detector.evidence_directory {
        relative_path(directory.trim_end_matches('/'))?;
        if !directory.starts_with(".chrono-harness/state/")
            || !directory.ends_with('/')
            || directory.contains(['\0', '\n', '\r', '*', '?', '[', ']'])
            || directory.contains("${{")
            || !c.collection.include_hidden_files
        {
            return Err("detector evidence requires a literal host state directory and explicit hidden-file upload".into());
        }
    }
    if let Some(unit) = &g.detector.shared_input_unit {
        let provider = c
            .units
            .get(unit)
            .ok_or("shared input unit is not registered")?;
        if !share_allowed(
            provider.runs_on == g.detector.runs_on,
            provider.judge_config.is_some(),
            g.detector.evidence_directory.is_some(),
            crate::native_inputs::registered_output(c).is_some(),
            c.collection.retention_delivery,
        ) {
            return Err("shared detector inputs require co-located unit tools, a native input profile, and separate detector evidence".into());
        }
    }
    if g.detector.sparse_checkout.is_empty() {
        return Err("detector requires explicit source/registration checkout paths".into());
    }
    let mut paths = BTreeSet::new();
    for path in &g.detector.sparse_checkout {
        relative_path(path.trim_end_matches('/'))?;
        if path.contains(['\n', '\r', '*', '?', '[', ']', '!']) || !paths.insert(path) {
            return Err("detector sparse checkout must contain unique literal paths".into());
        }
    }
    for (job, action) in &g.component_actions {
        let action = action.strip_prefix("$/").unwrap_or(action);
        validate_component(job, action, relative_path(action), || {
            let unit = c.units.keys().any(|unit| job_id(unit) == *job);
            let checkout = g.detector.sparse_checkout.iter().any(|path| {
                let path = path.trim_end_matches('/');
                checkout_contains(path.as_bytes(), action.as_bytes())
            });
            (
                unit,
                checkout,
                policy::identifier(action.as_bytes(), true),
                action.ends_with('/'),
            )
        })?;
    }
    if let Some(startup) = &g.startup {
        super::startup::validate(c, startup)?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e29688a896a21eac337cd56653e1290f54060522143a7b3092896ebd759961e2 Projects the registered directory into YAML after installable checks the checkout anchor.
fn install_components(g: &Config, job: &str, body: String) -> Result<String, String> {
    let action = g.component_actions.get(job);
    let checkout = "          persist-credentials: true\n";
    if !installable(body.matches(checkout).count(), action.is_some()) {
        return Err(format!(
            "component action for {job} needs an unambiguous checkout step"
        ));
    }
    let Some(action) = action else {
        return Ok(body);
    };
    let action = component_reference(action);
    let step = format!(
        "{checkout}      - name: Install registered Chrono components\n        uses: {action}\n",
    );
    Ok(body.replacen(checkout, &step, 1))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ad509ae825e75208b689a57019f31aa98c551f0ea1dca078105f6ddd086873d Supplies the rendered upload fragments to unit_uploads after unit_evidence_retention and formats job dependencies.
fn job(c: &units::Config, path: &str, unit: Option<&str>) -> Result<String, String> {
    let key = gated_job_key(unit);
    let mut w = c.workflow(unit)?;
    if unit.is_none() && c.job_gating.aggregate_name_by_event {
        w.name.push_str(" / ${{ github.event_name }}");
    }
    let scope = c.scope(unit);
    let artifact = unit
        .map(|u| format!("chrono-unit-{u}"))
        .unwrap_or("chrono-collection".into());
    let mut body = super::render_job(
        &w,
        path,
        Some(&scope),
        &artifact,
        c.schema == units::FULL_SCHEMA,
        unit.is_none()
            .then(|| {
                c.standalone_detection_output()
                    .zip(c.standalone_profile.as_deref())
            })
            .flatten(),
    )?;
    if let Some(days) =
        unit_evidence_retention(c.job_gating.evidence_retention_days, unit.is_some())
    {
        let parts: Vec<_> = body.splitn(4, UPLOAD_END).collect();
        body = unit_uploads(
            &w.artifact_directory,
            w.failure_artifact_directory.as_deref(),
            days,
            &parts,
        )?;
    }
    let old_if = "    if: ${{ github.event.deleted != true }}\n";
    let condition = if unit.is_some() {
        unit_condition(&key)
    } else {
        let needs: Vec<_> = std::iter::once("detect".into())
            .chain(c.units.keys().map(|u| job_id(u)))
            .collect();
        let condition = aggregate_condition(
            c.standalone_profile.is_some(),
            super::Config::selects_event_default(&c.collection.push_branches),
            super::Config::selects_event_default(&c.collection.pull_request_branches),
        );
        format!(
            "    needs: {}\n    if: ${{{{ {condition} }}}}\n",
            serde_json::to_string(&needs).unwrap()
        )
    };
    let mut body = body.replacen(old_if, &condition, 1);
    let extra = if unit.is_none() {
        "          CHRONO_CI_NEEDS: ${{ toJSON(needs) }}\n"
    } else {
        ""
    };
    let detection = detection_for_job(unit, c.standalone_detection_output());
    body = body.replacen("          CHRONO_CHECK_SOURCE: ci\n", &format!("          CHRONO_CHECK_SOURCE: ci\n          CHRONO_CI_DETECTION: ${{{{ {detection} }}}}\n{extra}"), 1);
    if let Some((unit, source)) = unit.and_then(|unit| {
        c.full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .baseline_unit_originals
            .get(unit)
            .map(|source| (unit, source))
    }) {
        let download = |label: &str, artifact_id: u64| {
            format!(
                "      - name: Download {label}\n        if: ${{{{ fromJSON(needs.detect.outputs.detection).base == '{}' }}}}\n        uses: {}\n        with:\n          artifact-ids: {artifact_id}\n          merge-multiple: true\n          run-id: {}\n          github-token: ${{{{ github.token }}}}\n          path: ${{{{ runner.temp }}}}/chrono-baseline-{artifact_id}\n          digest-mismatch: error\n",
                source.commit, source.download_action, source.run
            )
        };
        let mut original = download(
            &format!("measured {unit} baseline inputs"),
            source.artifact_id,
        );
        if let Some(detector) = &source.detector_artifact {
            original.push_str(&download(
                "shared baseline detector inputs",
                detector.artifact_id,
            ));
        }
        body = body.replacen(
            "      - name: Canonical harness check",
            &format!("{original}      - name: Canonical harness check"),
            1,
        );
    }
    if unit.is_some() {
        let command = format!(
            "{} production --host-root . --config {} --unit {} --github-output \"$GITHUB_OUTPUT\"",
            shell(&c.collection.generator),
            shell(path),
            shell(unit.unwrap())
        );
        if c.job_gating.detector.shared_input_unit.is_some() {
            let directory = w.artifact_directory.replace("'", "''");
            let path = format!("          path: {}", scalar(&w.artifact_directory));
            let projected = format!(
                "          path: ${{{{ steps.production.outputs.upload_paths || '{directory}' }}}}"
            );
            body = body.replacen(&path, &projected, 1);
        }
        let step = format!(
            "      - name: Bind original unit artifact production\n        id: production\n        shell: bash\n        run: |\n          {command}\n"
        );
        body = body.replacen(
            "      - name: Preserve actual check evidence",
            &format!("{step}      - name: Preserve actual check evidence"),
            1,
        );
        body = format!(
            "    outputs:\n      production: ${{{{ steps.production.outputs.production }}}}\n{body}"
        );
    }
    // Scoped checks obtain missing endpoints on demand. Full admission retains
    // its existing history acquisition for the branch/fork judge contract.
    let checkout = if c.schema == units::FULL_SCHEMA {
        "          fetch-depth: 0\n          filter: blob:none\n"
    } else {
        "          fetch-depth: 2\n          filter: blob:none\n"
    };
    body = body.replacen("          fetch-depth: 0\n", checkout, 1);
    body = super::cache::project(
        c.persistent_cache.as_ref(),
        &key,
        body,
        "          persist-credentials: true\n",
        "Bootstrap registered tools",
        "Canonical harness check",
        None,
        None,
        Some("Preserve actual check evidence"),
    )?;
    if let Some(startup) = c.job_gating.startup.as_ref() {
        let before = if c
            .persistent_cache
            .as_ref()
            .is_some_and(|cache| cache.jobs.contains_key(&key))
        {
            "Prepare registered caches"
        } else {
            "Bootstrap registered tools"
        };
        body = super::startup::consumer(startup, &key, body, before)?;
    }
    let body = install_components(&c.job_gating, &key, body)?;
    Ok(format!("  {key}:\n{body}"))
}
#[cfg(not(verus_keep_ghost))]
const STANDALONE_EVENT: &str = "github.event_name == 'workflow_dispatch' || (github.event_name == 'push' && github.event.created == true)";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a938d70900bfae89ddd6711d6a10c7c1aa77c01daa98d0ee33bb83c17dcb517 Formats the detector step from detector_upload and renders registered units with standalone_push and verified job conditions.
pub(crate) fn render(c: &units::Config, path: &str) -> Result<BTreeMap<String, String>, String> {
    let g = &c.job_gating;
    let aggregate_scope = c.scope(None);
    let standalone = c.standalone_profile.is_some();
    let prefix = super::render_header(
        &c.collection,
        (!standalone).then_some(&aggregate_scope),
        true,
        MARKER,
    );
    let mut standalone_event = STANDALONE_EVENT.to_string();
    let development_pushes = standalone_push(
        standalone,
        c.full_contexts
            .as_ref()
            .is_some_and(|ctx| ctx.worktree_origin.is_some()),
        c.collection.push_baselines.len(),
    );
    if development_pushes {
        let branches: Vec<_> = c
            .collection
            .push_baselines
            .iter()
            .map(|rule| {
                format!(
                    "startsWith(github.ref, '{}')",
                    rule.ref_prefix.replace('\'', "''")
                )
            })
            .collect();
        standalone_event.push_str(&format!(
            " || (github.event_name == 'push' && ({}))",
            branches.join(" || ")
        ));
    }
    let event_condition = c.collection.event_condition();
    let detector_condition = if standalone {
        format!("    if: ${{{{ {event_condition} && !({standalone_event}) }}}}\n")
    } else if event_condition != "github.event.deleted != true" {
        format!("    if: ${{{{ {event_condition} }}}}\n")
    } else {
        String::new()
    };
    // Replace superseded PR work, while each push keeps its complete before/after
    // obligation. Grouping pushes by branch would discard queued DELTAs.
    let group = scalar(&format!(
        "chrono-ci:{}:${{{{ github.event_name }}}}:${{{{ github.event.pull_request.number || github.run_id }}}}",
        c.collection.workflow_path
    ));
    let prefix = format!(
        "{prefix}concurrency:\n  group: {group}\n  cancel-in-progress: ${{{{ github.event_name == 'pull_request' }}}}\n"
    );
    let bootstrap = g
        .detector
        .bootstrap
        .iter()
        .map(|s| shell(s))
        .collect::<Vec<_>>()
        .join(" ");
    let sparse = g
        .detector
        .sparse_checkout
        .iter()
        .map(|s| format!("            {s}\n"))
        .collect::<String>();
    let mut outputs = "      detection: ${{ steps.detect.outputs.detection }}\n".to_string();
    if let Some(output) = c.standalone_detection_output() {
        outputs.push_str(&format!(
            "      {output}: ${{{{ steps.detect.outputs.{output} }}}}\n"
        ));
    }
    if g.startup.is_some() {
        outputs.push_str("      startup_binding: ${{ steps.chrono_startup.outputs.binding }}\n      startup_artifact: ${{ steps.chrono_startup_upload.outputs.artifact-id }}\n");
    }
    for id in c.units.keys() {
        let job = job_id(id);
        outputs.push_str(&format!(
            "      {job}: ${{{{ steps.detect.outputs.{job} }}}}\n"
        ));
    }
    let bootstrap_environment = if g.detector.bootstrap_github_token {
        "        env:\n          GH_TOKEN: ${{ github.token }}\n"
    } else {
        ""
    };
    let origin_environment = if c
        .full_contexts
        .as_ref()
        .is_some_and(|contexts| contexts.worktree_origin.is_some())
    {
        "          GH_TOKEN: ${{ github.token }}\n"
    } else {
        ""
    };
    let mut text = format!(
        r#"{prefix}jobs:
  detect:
{detector_condition}    name: Detect registered DELTA
    runs-on: {runner}
    timeout-minutes: {timeout}
    outputs:
{outputs}    steps:
      - name: Acquire declared detector source
        uses: {checkout}
        with:
          ref: ${{{{ github.sha }}}}
          fetch-depth: {detector_depth}
          filter: blob:none
          sparse-checkout-cone-mode: false
          sparse-checkout: |
{sparse}          persist-credentials: true
      - name: Bootstrap registered detector tools
        shell: bash
{bootstrap_environment}        run: |
          {bootstrap}
      - name: Detect required units from fixed Git endpoints
        id: detect
        shell: bash
        env:
{origin_environment}          CHRONO_WORKFLOW_REVISION: ${{{{ github.workflow_sha }}}}
        run: |
          {generator} detect --host-root . --config {config} --github-output "$GITHUB_OUTPUT"
"#,
        detector_depth = 2,
        runner = scalar(&g.detector.runs_on),
        timeout = g.detector.timeout_minutes,
        checkout = c.collection.checkout_action,
        generator = shell(&c.collection.generator),
        config = shell(path)
    );
    if let Some(startup) = &g.startup {
        text = super::startup::producer(c, startup, text)?;
    }
    text = super::cache::project(
        c.persistent_cache.as_ref(),
        "detect",
        text,
        "          persist-credentials: true\n",
        "Bootstrap registered detector tools",
        "Detect required units from fixed Git endpoints",
        Some("detect"),
        g.startup.as_ref().map(|_| "chrono_startup"),
        None,
    )?;
    text = install_components(g, "detect", text)?;
    if let Some((directory, retention)) = detector_upload(
        g.detector.evidence_directory.as_deref(),
        g.evidence_retention_days,
    ) {
        text.push_str(&format!("      - name: Preserve detector evidence\n        if: ${{{{ always() }}}}\n        uses: {}\n        with:\n          name: chrono-detector-evidence-${{{{ github.run_id }}}}-${{{{ github.run_attempt }}}}\n          path: {}\n          if-no-files-found: error\n{}", c.collection.upload_artifact_action, scalar(directory), super::artifact_hidden_files(c.collection.include_hidden_files)));
        text.push_str(&retention);
    }
    let unit_fragments = (|| {
        for id in c.units.keys() {
            text.push_str(&job(c, path, Some(id))?);
        }
        Ok::<_, String>(text)
    })();
    let text = finish_workflow(
        unit_fragments,
        c.standalone_profile.as_deref(),
        |mut body| {
            body.push_str(&job(c, path, None)?);
            Ok(body)
        },
        |mut text, profile| {
            let mut w = c.collection.clone();
            w.check_config = profile.to_owned();
            let body = super::render_job(&w, path, None, "chrono-standalone", false, None)?;
            let body = if c.generated_template_baseline {
                body.replace(
                    "          CHRONO_CHECK_SOURCE: ci\n",
                    "          CHRONO_CHECK_SOURCE: ci\n          GH_TOKEN: ${{ github.token }}\n",
                )
            } else {
                body
            };
            let body = install_components(g, "aggregate", body)?;
            let condition =
                format!("    if: ${{{{ {event_condition} && ({standalone_event}) }}}}\n");
            text.push_str("  standalone:\n");
            text.push_str(&body.replacen(
                "    if: ${{ github.event.deleted != true }}\n",
                &condition,
                1,
            ));
            Ok(text)
        },
    )?;
    Ok(BTreeMap::from([(c.collection.workflow_path.clone(), text)]))
}

#[cfg(verus_keep_ghost)]
use super::full_profile as full;
#[cfg(not(verus_keep_ghost))]
use crate::full;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize, PartialEq), serde(deny_unknown_fields))]
pub struct Detection {
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub worktree_observation: Option<full::OriginObservation>,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub input_original: Option<Original>,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "BTreeMap::is_empty"))]
    pub shared_blobs: BTreeMap<String, u64>,
    pub schema: String,
    pub repository: String,
    pub run_id: u64,
    pub run_attempt: u64,
    pub event: String,
    pub event_sha256: String,
    pub workflow_source_revision: String,
    pub workflow_sha256: String,
    pub provider_sha256: String,
    pub check_config_sha256: String,
    pub initial: bool,
    pub base: Option<String>,
    pub candidate: String,
    pub event_head: String,
    pub source: String,
    pub changed_paths_count: usize,
    pub required_units: Vec<String>,
    pub selection_sha256: String,
}

/// A full context without a worktree source does not request publication.
pub(crate) fn publication<T>(event:&str, origin:Option<Option<&T>>) -> (required:bool)
    ensures required == (event@ == "pull_request"@ && origin is Some && origin.unwrap() is Some),
{
    policy::needs_pull_publication(event, matches!(origin,Some(Some(_))))
}

pub(crate) open spec fn members(names:Set<Seq<char>>, required:Seq<String>) -> bool {
    forall|i:int| 0 <= i < required.len() ==> names.contains(#[trigger] required[i]@)
}

/// Both the producer and consumer require registered units. Only the consumer
/// checks the order of the received names.
pub(crate) fn registered_units<V>(units:&BTreeMap<String,V>, required:&[String]) -> (ok:bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
    ensures ok == members(super::selected_jobs::key_texts(units@), required@),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let ghost names = super::selected_jobs::key_texts(units@);
    let mut i = 0;
    while i < required.len()
        invariant names == super::selected_jobs::key_texts(units@), i <= required.len(), vstd::laws_cmp::obeys_cmp::<String>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(), vstd::std_specs::btree::btree_map_inv(units),
            forall|j:int| 0 <= j < i ==> names.contains(#[trigger] required@[j]@),
        decreases required.len()-i,
    {
        let found = units.contains_key(&required[i]);
        assert(found == names.contains(required@[i as int]@));
        if !found { return false; }
        i += 1;
    }
    true
}

pub(crate) open spec fn ordered_at(rows:Seq<String>,i:int) -> bool
    recommends 0 < i < rows.len(),
{
    full::after_time(vstd::utf8::encode_utf8(rows[i]@),vstd::utf8::encode_utf8(rows[i-1]@))
}

pub(crate) fn strict_units(required:&[String]) -> (ok:bool)
    ensures ok == (forall|i:int| 0 < i < required.len() ==> #[trigger] ordered_at(required@,i)),
{
    let mut i = 1;
    while i < required.len()
        invariant 1 <= i, i <= required.len() + 1,
            forall|j:int| 0 < j < i ==> #[trigger] ordered_at(required@,j),
        decreases required.len()-i,
    {
        if !full::later(required[i].as_str(),required[i-1].as_str()) {
            assert(!ordered_at(required@,i as int));
            return false;
        }
        i += 1;
    }
    true
}

/// Keep the first observation error. A valid detection may come from an
/// earlier attempt of the same run, never an unnumbered or later one.
pub(crate) fn detector_run<R:FnOnce(&str)->Result<String,String>,N:Fn(&str)->Result<u64,String>>(
    d:&Detection, publication:bool, read:R, number:N,
) -> (out:Result<bool,String>)
    requires d.schema@ == "chrono-ci-detection/v2"@ && d.worktree_observation.is_some() == publication
            ==> (read.requires(("GITHUB_REPOSITORY",)) &&
                ((exists|repo:String| #[trigger] read.ensures(("GITHUB_REPOSITORY",),Ok(repo)) &&
                    repo@ == d.repository@) ==> (number.requires(("GITHUB_RUN_ID",)) &&
                    (d.run_attempt > 0 && number.ensures(("GITHUB_RUN_ID",),Ok(d.run_id))
                        ==> number.requires(("GITHUB_RUN_ATTEMPT",)))))),
    ensures if d.schema@ != "chrono-ci-detection/v2"@ || d.worktree_observation.is_some() != publication {
        out == Ok::<_,String>(false)
    } else {
        (out matches Err(e) && read.ensures(("GITHUB_REPOSITORY",),Err(e))) ||
        (exists|repo:String| #[trigger] read.ensures(("GITHUB_REPOSITORY",),Ok(repo)) &&
            if repo@ != d.repository@ { out == Ok::<_,String>(false) } else {
                (out matches Err(e) && number.ensures(("GITHUB_RUN_ID",),Err(e))) ||
                (exists|id:u64| #[trigger] number.ensures(("GITHUB_RUN_ID",),Ok(id)) &&
                    if id != d.run_id || d.run_attempt == 0 { out == Ok::<_,String>(false) } else {
                        (out matches Err(e) && number.ensures(("GITHUB_RUN_ATTEMPT",),Err(e))) ||
                        (exists|now:u64| #[trigger] number.ensures(("GITHUB_RUN_ATTEMPT",),Ok(now))
                            && out == Ok::<_,String>(d.run_attempt <= now))
                    })
            })
    },
{
    Ok(d.schema.as_str() == "chrono-ci-detection/v2"
        && d.worktree_observation.is_some() == publication
        && d.repository.as_str() == read("GITHUB_REPOSITORY")?.as_str()
        && d.run_id == number("GITHUB_RUN_ID")?
        && d.run_attempt != 0
        && d.run_attempt <= number("GITHUB_RUN_ATTEMPT")?)
}

#[verifier::prophetic]
pub(crate) open spec fn read_matches<F:Fn(&str)->Result<String,String>>(
    read:F, path:&str, expected:&String,
) -> bool {
    exists|s:String| #[trigger] read.ensures((path,),Ok(s)) && s@ == expected@
}

#[verifier::prophetic]
pub(crate) open spec fn read_stopped<F:Fn(&str)->Result<String,String>>(
    read:F, path:&str, expected:&String, out:Result<bool,String>,
) -> bool {
    (out matches Err(e) && read.ensures((path,),Err(e))) ||
    (out == Ok::<_,String>(false) && exists|s:String| #[trigger] read.ensures((path,),Ok(s)) && s@ != expected@)
}

/// Compare each live file only after all earlier checks agree.
pub(crate) fn detector_files<F:Fn(&str)->Result<String,String>>(
    d:&Detection, provider:&str, config:&str, workflow:&str, read:F,
) -> (out:Result<bool,String>)
    requires read.requires((provider,)),
        read_matches(read,provider,&d.provider_sha256) ==> read.requires((config,)),
        read_matches(read,provider,&d.provider_sha256) && read_matches(read,config,&d.check_config_sha256)
            ==> read.requires((workflow,)),
    ensures ({
        let p = read_matches(read,provider,&d.provider_sha256);
        let c = read_matches(read,config,&d.check_config_sha256);
        if out == Ok::<_,String>(true) { p && c && read_matches(read,workflow,&d.workflow_sha256) }
        else {
            read_stopped(read,provider,&d.provider_sha256,out)
                || p && read_stopped(read,config,&d.check_config_sha256,out)
                || p && c && read_stopped(read,workflow,&d.workflow_sha256,out)
        }
    }),
{
    Ok(d.provider_sha256.as_str() == read(provider)?.as_str()
        && d.check_config_sha256.as_str() == read(config)?.as_str()
        && d.workflow_sha256.as_str() == read(workflow)?.as_str())
}

pub(crate) open spec fn detector_endpoints(d:&Detection) -> bool {
    &&& policy::object_id(vstd::utf8::encode_utf8(d.candidate@))
    &&& policy::object_id(vstd::utf8::encode_utf8(d.event_head@))
    &&& policy::object_id(vstd::utf8::encode_utf8(d.workflow_source_revision@))
    &&& match d.base {
        None => d.initial,
        Some(b) => !d.initial && policy::object_id(vstd::utf8::encode_utf8(b@)),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn source_agrees<H:FnOnce()->Result<String,String>>(
    d:&Detection, heads:Option<(&str,&str)>, revision:&str, hash:H,
) -> bool {
    &&& exists|s:String| #[trigger] hash.ensures((),Ok(s)) && s@ == d.event_sha256@
    &&& d.workflow_source_revision@ == revision@
    &&& heads matches Some((h,c)) && h@ == d.event_head@ && c@ == d.candidate@
}

pub(crate) open spec fn detected_units<V>(d:&Detection, units:Map<String,V>) -> bool {
    &&& members(super::selected_jobs::key_texts(units), d.required_units@)
    &&& forall|i:int| 0 < i < d.required_units.len() ==> #[trigger] ordered_at(d.required_units@,i)
}

/// Consume the decoded receipt in order. No later read can replace an
/// earlier mismatch, and only the checked receipt can reach original evidence.
pub(crate) fn checked_detection<'a,'b,V,R,H,F,O>(
    d:&'a Detection, event:&str, after:Option<&'b str>, head:Option<&'b str>, revision:&'b str,
    units:&BTreeMap<String,V>, run:R, hash:H, files:F, original:O,
) -> (out:Result<(),String>)
    where R:FnOnce(&'a Detection)->Result<bool,String>, H:FnOnce()->Result<String,String>,
        F:FnOnce(&'a Detection)->Result<bool,String>, O:FnOnce(&'a Detection)->Result<(),String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        observed_heads(event,after,head,revision).is_some() ==> (run.requires((d,)) &&
            (run.ensures((d,),Ok(true)) && d.event@ == event@ ==> (hash.requires(()) &&
                (source_agrees(d,observed_heads(event,after,head,revision),revision,hash)
                    ==> (files.requires((d,)) && (files.ensures((d,),Ok(true))
                        && detected_units(d,units@) && detector_endpoints(d) ==> original.requires((d,)))))))),
    ensures ({
        let heads = observed_heads(event,after,head,revision);
        let mismatch = out matches Err(e) &&
            e@ == "detector repository/run/attempt/event/source/profile binding mismatch"@;
        if heads is None {
            out matches Err(e) && e@ == "gated native event has no candidate"@
        } else {
            ||| out matches Err(e) && run.ensures((d,),Err(e))
            ||| run.ensures((d,),Ok(false)) && mismatch
            ||| run.ensures((d,),Ok(true)) && (if d.event@ != event@ { mismatch } else {
                ||| out matches Err(e) && hash.ensures((),Err(e))
                ||| (exists|s:String| #[trigger] hash.ensures((),Ok(s)) &&
                    (s@ != d.event_sha256@ || d.workflow_source_revision@ != revision@
                        || d.candidate@ != heads.unwrap().1@ || d.event_head@ != heads.unwrap().0@)) && mismatch
                ||| source_agrees(d,heads,revision,hash) && (
                    (out matches Err(e) && files.ensures((d,),Err(e))) ||
                    (files.ensures((d,),Ok(false)) && mismatch) ||
                    (files.ensures((d,),Ok(true)) && if !detected_units(d,units@) { mismatch }
                        else if !detector_endpoints(d) {
                            out matches Err(e) && e@ == "invalid detector endpoints"@
                        } else { original.ensures((d,),out) }))
            })
        }
    }),
{
    let Some((event_head,candidate)) = event_inputs(event,after,head,revision) else {
        return Err("gated native event has no candidate".to_owned());
    };
    if !run(d)?
        || d.event.as_str() != event
        || d.event_sha256.as_str() != hash()?.as_str()
        || d.workflow_source_revision.as_str() != revision
        || d.candidate.as_str() != candidate
        || d.event_head.as_str() != event_head
        || !files(d)?
        || !registered_units(units, &d.required_units)
        || !strict_units(&d.required_units)
    {
        return Err("detector repository/run/attempt/event/source/profile binding mismatch".to_owned());
    }
    let base = match &d.base { Some(b) => Some(b.as_str()), None => None };
    if !endpoints(d.candidate.as_str(),d.event_head.as_str(),d.workflow_source_revision.as_str(),base,d.initial) {
        return Err("invalid detector endpoints".to_owned());
    }
    original(d)
}

/// The OS supplies the value or a read error. Empty UTF-8 values remain present.
pub(crate) fn binding<E>(key:&str, value:Result<String,E>) -> (out:Result<String,String>)
    ensures match value {
        Ok(s) => out == Ok::<_,String>(s),
        Err(_) => out matches Err(e) && e@ == "missing native job binding "@ + key@,
    },
{
    match value {
        Ok(text) => Ok(text),
        Err(_) => Err("missing native job binding ".to_owned().concat(key)),
    }
}

pub(crate) fn binding_number<P:FnOnce(String)->Option<u64>>(
    key:&str, value:Result<String,String>, parse:P,
) -> (out:Result<u64,String>)
    requires value is Ok ==> parse.requires((value.unwrap(),)),
    ensures match value {
        Err(e) => out == Err::<u64,_>(e),
        Ok(text) => exists|n:Option<u64>| #[trigger] parse.ensures((text,),n) &&
            if n is Some && n.unwrap() > 0 { out == Ok::<_,String>(n.unwrap()) }
            else { out matches Err(e) && e@ == "invalid native job binding "@ + key@ },
    },
{
    let text = value?;
    let n = parse(text);
    assert(parse.ensures((text,),n));
    if let Some(id) = n {
        if id > 0 { return Ok(id); }
    }
    Err("invalid native job binding ".to_owned().concat(key))
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize, PartialEq), serde(deny_unknown_fields))]
pub struct NativeRun {
    pub repository: String,
    pub run_id: u64,
    pub run_attempt: u64,
    pub job: String,
}

pub(crate) open spec fn expected_job(unit: Option<&str>) -> Seq<char> {
    match unit {
        Some(name) => job_prefix(name.spec_bytes(),name.spec_bytes().len() as int),
        None => "aggregate"@,
    }
}

/// A wrong job must win over a missing repository. Read the attempt only
/// after a successful run ID, and return the same observations to the writer.
pub(crate) fn checked_run<R:Fn(&str)->Result<String,String>,N:Fn(&str)->Result<u64,String>>(
    unit:Option<&str>, read:R, number:N,
) -> (out:Result<NativeRun,String>)
    requires read.requires(("GITHUB_JOB",)),
        (exists|job:String| #[trigger] read.ensures(("GITHUB_JOB",),Ok(job))
            && job@ == expected_job(unit)) ==> (read.requires(("GITHUB_REPOSITORY",)) &&
                ((exists|repo:String| #[trigger] read.ensures(("GITHUB_REPOSITORY",),Ok(repo)))
                    ==> (number.requires(("GITHUB_RUN_ID",)) &&
                        ((exists|id:u64| #[trigger] number.ensures(("GITHUB_RUN_ID",),Ok(id)))
                            ==> number.requires(("GITHUB_RUN_ATTEMPT",)))))),
    ensures
        (out matches Err(e) && read.ensures(("GITHUB_JOB",),Err(e))) ||
        (exists|job:String| #[trigger] read.ensures(("GITHUB_JOB",),Ok(job)) &&
            if job@ != expected_job(unit) {
                out matches Err(e) && e@ == "native unit/aggregate job identity mismatch"@
            } else {
                (out matches Err(e) && read.ensures(("GITHUB_REPOSITORY",),Err(e))) ||
                (exists|repo:String| #[trigger] read.ensures(("GITHUB_REPOSITORY",),Ok(repo)) && (
                    (out matches Err(e) && number.ensures(("GITHUB_RUN_ID",),Err(e))) ||
                    (exists|id:u64| #[trigger] number.ensures(("GITHUB_RUN_ID",),Ok(id)) &&
                        match out {
                            Err(e) => number.ensures(("GITHUB_RUN_ATTEMPT",),Err(e)),
                            Ok(run) => run.job@ == job@ && run.repository == repo && run.run_id == id
                                && number.ensures(("GITHUB_RUN_ATTEMPT",),Ok(run.run_attempt)),
                        })))
            }),
{
    let job = match unit { Some(name) => job_id(name), None => "aggregate".to_owned() };
    let observed = read("GITHUB_JOB")?;
    if observed.as_str() != job.as_str() {
        return Err("native unit/aggregate job identity mismatch".to_owned());
    }
    let repository = read("GITHUB_REPOSITORY")?;
    let run_id = number("GITHUB_RUN_ID")?;
    let run_attempt = number("GITHUB_RUN_ATTEMPT")?;
    Ok(NativeRun { repository,run_id,run_attempt,job })
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary deda16ec5f77f2dcfee96a950646dcfd24e3cc5f4a3f2abe437050c35260e8fa Supplies the OS result for the requested key to binding.
pub(crate) fn env(key: &str) -> Result<String, String> {
    binding(key, std::env::var(key))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c4d899a674c742ccbed0db67c069e6d3641f1c762ab8259ef7ce531c2173ec5a Supplies env and Rust u64 parsing to binding_number, retaining its positive filter.
pub(crate) fn number(key: &str) -> Result<u64, String> {
    binding_number(key, env(key), |text| text.parse::<u64>().ok())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 98a897faf65d8a95549a40c12daf55f4b5c48ee6d1cb551aa155bf3e525914d8 Submits the verified schedule choice and fixed endpoints to the requirements program.
pub(crate) fn requirements(
    root: &Path,
    c: &units::Config,
    base: Option<String>,
    candidate: String,
    initial: bool,
) -> Result<Value, String> {
    let query = if schedule(c.schema == units::FULL_SCHEMA, initial, base.is_some())? {
        json!({"operation":"full-schedule","base":base,"candidate":candidate})
    } else {
        json!({"operation":"schedule","base":base,"candidate":candidate,"initial":initial})
    };
    super::requirements::request(root, c, query, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff03a7211ca76a8cfd709f7a3e9cc80051ac1f9ff534153018798debbc1aa565 Projects command_options and provides renderer_input and candidate_inputs reads, checks workflow revision and adjudicator DELTA, visits selected baselines and writes capture and preserve_detection outputs.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let (root, path, _, output) = command_options(args, false)?;
    let root = Path::new(root);
    let path = path.as_str();
    let Projection::Units(c) = load_projection(&no_symlink_parents(root, path)?)? else {
        return Err("detect requires registered unit provider".into());
    };
    detector_identity(&env("GITHUB_JOB")?)?;
    let event = env("GITHUB_EVENT_NAME")?;
    let payload =
        crate::codec::json(&fs::read(env("GITHUB_EVENT_PATH")?).map_err(|e| e.to_string())?)?;
    let revision = env("CHRONO_WORKFLOW_REVISION")?;
    let context = super::prepare_policy(
        root,
        &c.collection,
        &event,
        &payload,
        &revision,
        c.schema == units::FULL_SCHEMA,
    )?;
    let candidate = context["candidate"]
        .as_str()
        .ok_or("detector candidate missing")?;
    let facts = event_git::EventGit::new(root, &c.collection, candidate)?;
    units::verify_fixed(root, path, &c, |input| {
        renderer_input(candidate, &revision, input, |commit, path| {
            facts.blob(commit, path)
        })
    })?;
    units::candidate_inputs(
        candidate,
        path,
        &c.collection.check_config,
        &c.collection.workflow_path,
        units::CandidateInputs::Detector,
        |commit, input| facts.show(commit, input),
        |input| fs::read(root.join(input)).map_err(|e| e.to_string()),
    )?;
    facts.require_commit(&revision)?;
    let source = units::fixed_file(
        &revision,
        &c.collection.workflow_path,
        units::InputCheck::Revision,
        &|commit, input| facts.show(commit, input),
        &|input| fs::read(root.join(input)).map_err(|e| e.to_string()),
    )?;
    let repository = env("GITHUB_REPOSITORY")?;
    let mut standalone_source = None;
    if let Some(policy) = c.initial_publication_event(&event, &payload, &repository) {
        let base = context["base"]
            .as_str()
            .ok_or("initial publication base missing")?;
        if facts.parents(candidate)? == [base] {
            let baseline: units::Config = decode(&facts.blob(base, path)?)?;
            if baseline.initial_publication() == Some(policy) {
                standalone_source = crate::gather::first_publication(
                    root,
                    &c,
                    &facts,
                    &repository,
                    &payload,
                    base,
                    candidate,
                )?
                .map(|source| json!({"initial_publication":source}));
            }
        }
    }
    if standalone_source.is_none() {
        if let Some((target, development)) = c.promotion_branches(&event, &payload, &repository) {
            let base = context["base"].as_str().ok_or("promotion base missing")?;
            standalone_source = crate::gather::promotion(
                root,
                &c,
                &facts,
                &repository,
                &event,
                &payload,
                target,
                development,
                base,
                candidate,
            )?
            .map(|source| json!({"target":target,"development":development,"source":source}));
        }
    }
    if let Some(mut receipt) = standalone_source {
        let output_name = c
            .standalone_detection_output()
            .ok_or("missing standalone detector registration")?;
        let fields = receipt
            .as_object_mut()
            .ok_or("invalid standalone receipt")?;
        fields.insert("repository".into(), json!(repository));
        fields.insert("event_sha256".into(), json!(crate::value_digest(&payload)?));
        fields.insert("base".into(), context["base"].clone());
        fields.insert("candidate".into(), json!(candidate));
        fields.insert("workflow_source_revision".into(), json!(revision));
        fields.insert("run".into(), json!(number("GITHUB_RUN_ID")?));
        fields.insert("attempt".into(), json!(number("GITHUB_RUN_ATTEMPT")?));
        use std::io::Write;
        let mut file = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(output)
            .map_err(|e| e.to_string())?;
        writeln!(file, "{output_name}={receipt}").map_err(|e| e.to_string())?;
        facts.close()?;
        return Ok(format!("{receipt}\n"));
    }
    // Count complete immutable trees before obligation selection.
    // A rename contributes its deleted and added endpoint paths; nothing is truncated.
    let changed_paths = facts.changed_paths(context["base"].as_str(), candidate)?;
    let selected = requirements(
        root,
        &c,
        context["base"].as_str().map(str::to_owned),
        candidate.into(),
        context["initial"] == true,
    )?;
    let listed = selected["changed_paths"]
        .as_array()
        .map(|rows| rows.iter().map(Value::as_str).collect::<Vec<_>>());
    let count = agreed_delta(&changed_paths, listed.as_deref())?;
    let required: Vec<String> =
        serde_json::from_value(selected["required_units"].clone()).map_err(|e| e.to_string())?;
    if !registered_units(&c.units, &required) {
        return Err("detector selection not registered by provider".into());
    }
    let mut detection = Detection {
        worktree_observation: None,
        input_original: None,
        shared_blobs: BTreeMap::new(),
        schema: "chrono-ci-detection/v2".into(),
        repository,
        run_id: number("GITHUB_RUN_ID")?,
        run_attempt: number("GITHUB_RUN_ATTEMPT")?,
        event,
        event_sha256: crate::value_digest(&payload)?,
        workflow_source_revision: revision,
        workflow_sha256: sha256(source.as_bytes()),
        provider_sha256: file_identity(&root.join(path))?.0,
        check_config_sha256: file_identity(&root.join(&c.collection.check_config))?.0,
        initial: context["initial"] == true,
        base: context["base"].as_str().map(str::to_owned),
        candidate: candidate.into(),
        event_head: context["event_head"]
            .as_str()
            .ok_or("detector event head missing")?
            .into(),
        source: context["source"]
            .as_str()
            .ok_or("detector source missing")?
            .into(),
        changed_paths_count: count,
        required_units: required,
        selection_sha256: crate::value_digest(&selected["global_selected"])?,
    };
    if requires_publication(&c, &detection.event) {
        detection.worktree_observation = Some(crate::gather::pull_observation(
            root, &c, &detection, &payload,
        )?);
    }
    policy::visit((), detection.required_units.len(), |(), i| {
        let unit = &detection.required_units[i];
        if let Some(source) = c.baseline_unit_original(unit, detection.base.as_deref()) {
            crate::gather::qualify_baseline_unit(root, &c, &detection.repository, unit, source)?;
        }
        Ok::<_, String>(())
    })?;
    match capture(
        shared_unit(&c, &detection),
        needs_detector_inputs(&c, &detection),
    ) {
        Capture::Shared(unit) => {
            let (original, blobs) =
                crate::native_inputs::capture_detector_unit(root, &c, &context, Some(unit))?;
            detection.input_original = Some(original);
            detection.shared_blobs = blobs;
        }
        Capture::Detector => {
            detection.input_original =
                Some(crate::native_inputs::capture_detector(root, &c, &context)?)
        }
        Capture::None => {}
    }
    let raw = serde_json::to_string(&detection).map_err(|e| e.to_string())?;
    // A push with unit-owned inputs has neither a PR publication nor a detector
    // input bundle. Preserve its actual selection for the required upload.
    let preserve = preserve_detection(
        &detection.event,
        detection.input_original.is_some(),
        crate::native_inputs::registered_output(&c).is_some(),
    );
    use std::io::Write;
    deliver_detection(
        preserve,
        &raw,
        |raw| {
            let directory = c
                .job_gating
                .detector
                .evidence_directory
                .as_deref()
                .ok_or("missing push detector evidence directory")?;
            super::write_file(root, &format!("{directory}detection.json"), raw.as_bytes())
        },
        |raw| {
            let mut f = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(output)
                .map_err(|e| e.to_string())?;
            writeln!(f, "detection={raw}").map_err(|e| e.to_string())?;
            Ok(f)
        },
        |mut f| {
            for unit in c.units.keys() {
                writeln!(
                    f,
                    "{}={}",
                    job_id(unit),
                    detection.required_units.contains(unit)
                )
                .map_err(|e| e.to_string())?;
            }
            Ok(())
        },
    )?;
    Ok(serde_json::to_string(
        &json!({"detection":detection,"requirements":selected,"event_inputs":context}),
    )
    .map_err(|e| e.to_string())?
        + "\n")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 856b8b3f5cec255e8e0028c3db7d475955efdcac3c20f065279443a846b5b441 Projects the optional origin from the full context for publication.
fn requires_publication(c: &units::Config, event: &str) -> bool {
    publication(
        event,
        c.full_contexts
            .as_ref()
            .map(|ctx| ctx.worktree_origin.as_ref()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 98a7851f44e3415e10defe121e5989f6d270e7a29e10144f8fba3c6bdc3404ad Supplies JSON fields, detector_run, payload and detector_files observations and original evidence to checked_detection.
pub(crate) fn native_detection(
    root: &Path,
    path: &str,
    c: &units::Config,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    let d: Detection = decode(env(DETECTION_ENV)?.as_bytes())?;
    checked_detection(
        &d,
        event,
        payload["after"].as_str(),
        payload["pull_request"]["head"]["sha"].as_str(),
        revision,
        &c.units,
        |receipt| detector_run(receipt, requires_publication(c, event), env, number),
        || crate::value_digest(payload),
        |receipt| {
            detector_files(
                receipt,
                path,
                &c.collection.check_config,
                &c.collection.workflow_path,
                |name| Ok(file_identity(&root.join(name))?.0),
            )
        },
        |receipt| detector_input_original(c, receipt).map(|_| ()),
    )?;
    Ok(serde_json::to_value(d).map_err(|e| e.to_string())?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 85299ad423968cbf4b4615c7dfaccde9cdaecad19df81122c3dba27b42d5ccff Supplies the configured unit, fixed base, selected names and native baseline lookup to selected_shared_unit.
fn shared_unit<'a>(c: &'a units::Config, d: &Detection) -> Option<&'a str> {
    selected_shared_unit(
        c.job_gating.detector.shared_input_unit.as_deref(),
        d.base.as_deref(),
        &d.required_units,
        |unit, base| c.baseline_unit_original(unit, base).is_some(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0c32b7febc721d29e8999d872c2b28b730f3edcb4c5d8069c373b4dea3fe2d29 Supplies registered output presence and required count to detector_captures_inputs.
fn needs_detector_inputs(c: &units::Config, d: &Detection) -> bool {
    crate::native_inputs::detector_captures_inputs(
        crate::native_inputs::registered_output(c).is_some(),
        d.required_units.len(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary df2dc43c8db58ee64bff876b00fd4e6cc4769a81fe3b128d28a15e4626b9d7e1 Supplies the detector directory, original and blob table with the shared and zero-unit capture decisions.
pub(crate) fn detector_input_original<'a>(
    c: &units::Config,
    d: &'a Detection,
) -> Result<Option<&'a Original>, String> {
    bound_detector_input(
        shared_unit(c, d).is_some(),
        needs_detector_inputs(c, d),
        c.job_gating.detector.evidence_directory.as_deref(),
        d.input_original.as_ref(),
        &d.shared_blobs,
    )
    .map_err(str::to_owned)
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct Production {
    pub schema: String,
    pub native_run: NativeRun,
    pub artifact: String,
    pub context_sha256: String,
    pub report_sha256: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "BTreeSet::is_empty"))]
    pub shared_blobs: BTreeSet<String>,
}

/// A mismatched job cannot consult the report. Keep the selected report
/// path and shared set together, and bind each digest to its own input.
pub(crate) fn production_receipt<P,R,A,H,F>(matches:bool, run:NativeRun,
    lookup:R, name:A, context:&[u8], hash:H, identify:F) -> (out:Result<Production,String>)
    where R:FnOnce()->Result<(P,BTreeSet<String>),String>, A:FnOnce(&NativeRun)->String,
        H:FnOnce(&[u8])->String, F:FnOnce(&P)->Result<String,String>,
    requires forall|p:P,b:BTreeSet<String>| matches && #[trigger] lookup.ensures((),Ok((p,b)))
        ==> name.requires((&run,)) && hash.requires((context,)) && identify.requires((&p,)),
        matches ==> lookup.requires(()),
    ensures if !matches {
        out matches Err(e) && e@ == "original production identity differs from executing unit"@
    } else {
        (out matches Err(e) && lookup.ensures((),Err(e))) ||
        (exists|p:P,b:BTreeSet<String>| #[trigger] lookup.ensures((),Ok((p,b))) &&
            match out {
                Err(e) => identify.ensures((&p,),Err(e)),
                Ok(v) => v.schema@ == "chrono-ci-production/v1"@ && v.native_run == run &&
                    v.shared_blobs == b && name.ensures((&run,),v.artifact) &&
                    hash.ensures((context,),v.context_sha256) && identify.ensures((&p,),Ok(v.report_sha256)),
            })
    },
{
    if !matches { return Err("original production identity differs from executing unit".to_owned()); }
    let found = lookup();
    assert(lookup.ensures((),found));
    let (path,shared_blobs) = found?;
    let artifact = name(&run);
    let context_sha256 = hash(context);
    let report_sha256 = identify(&path)?;
    Ok(Production { schema:"chrono-ci-production/v1".to_owned(), native_run:run, artifact,
        context_sha256, report_sha256, shared_blobs })
}
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 30de1f0b7e98e98e4feb1259effc136bbb947930c29624ef77404500af6d5272 Supplies workflow, report iterator and file identities to scan_shared and writes output_parts to the job output.
pub(crate) fn production(args: &[String]) -> Result<String, String> {
    let (root, path, unit, output) = command_options(args, true)?;
    let root = Path::new(root);
    let path = path.as_str();
    let unit = unit.ok_or("production unit missing")?.as_str();
    let Projection::Units(c) = load_projection(&no_symlink_parents(root, path)?)? else {
        return Err("production requires units".into());
    };
    let units = units::profile(root, &c)?.units;
    let w = c.workflow(Some(unit))?;
    let context_raw =
        fs::read(no_symlink_parents(root, &w.context_path)?).map_err(|e| e.to_string())?;
    let context: Value = decode(&context_raw)?;
    let native_run = native_run(Some(unit))?;
    let production = production_receipt(
        context["native_run"] == json!(native_run),
        native_run,
        || {
            let report = units.get(unit).ok_or("production unit unregistered")?;
            let report_path = no_symlink_parents(root, &report.report_path)?;
            let shared_blobs = unit_exclusions(
                c.job_gating.detector.shared_input_unit.is_some(),
                || {
                    let detection: Detection = serde_json::from_value(context["detection"].clone())
                        .map_err(|e| e.to_string())?;
                    detector_input_original(&c, &detection)?;
                    Ok(detection.shared_blobs)
                },
                |declared| {
                    let raw = fs::read(&report_path).map_err(|e| e.to_string())?;
                    let result: Value = decode(&raw)?;
                    let rows = result["artifacts"]
                        .as_object()
                        .ok_or("unit artifacts missing")?;
                    scan_shared(
                        rows.values(),
                        rows.len(),
                        |mut values| {
                            let item = values.next().map(|row| super::native_inputs::Descriptor {
                                digest: row["sha256"].as_str(),
                                length: row["length"].as_u64(),
                                schema: row["schema"].as_str(),
                                storage: row["storage"].as_str(),
                            });
                            (values, item)
                        },
                        |row| {
                            shared_member(
                                row,
                                &w.artifact_directory,
                                |key| declared.get(key).copied(),
                                |path| file_identity(&no_symlink_parents(root, path)?),
                            )
                        },
                    )
                },
            )?;
            Ok((report_path, shared_blobs))
        },
        |run| format!("chrono-unit-{unit}-{}-{}", run.run_id, run.run_attempt),
        &context_raw,
        sha256,
        |path| Ok(file_identity(path)?.0),
    )?;
    let raw = serde_json::to_string(&production).map_err(|e| e.to_string())?;
    use std::io::Write;
    let mut output = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(output)
        .map_err(|e| e.to_string())?;
    send_output(
        &mut output,
        &production.shared_blobs,
        &w.artifact_directory,
        &raw,
        |out, line| {
            let (a, b, c, d) = output_parts(line);
            writeln!(out, "{a}{b}{c}{d}").map_err(|e| e.to_string())?;
            Ok(out)
        },
    )?;
    Ok(raw + "\n")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a0c6b947cf88022c7ca1ae23c1a812896cdb35f2b6d82f7144db2f7e673a5f8a Supplies environment and positive number reads to checked_run.
pub(crate) fn native_run(unit: Option<&str>) -> Result<NativeRun, String> {
    checked_run(unit, env, number)
}

/// Native status is a necessary transport gate. The final check still judges originals.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d99d845d36a4ffd014098d9cf6e7f7ff74ae81e08b850e7469db0f399f34e413 Supplies JSON fields, decoded detection equality and the original binding to checked_aggregate using the fixed detection and registered unit table.
pub fn validate_statuses(c: &units::Config, d: &Detection, needs: &Value) -> Result<(), String> {
    let detect = &needs["detect"];
    let outputs = &detect["outputs"];
    checked_aggregate(
        detect["result"].as_str(),
        outputs["detection"].as_str(),
        |raw| Ok(decode::<Detection>(raw.as_bytes())? == *d),
        || detector_input_original(c, d).map(|_| ()),
        &c.units,
        &d.required_units,
        |job| (outputs[job].as_str(), needs[job]["result"].as_str()),
    )
}
