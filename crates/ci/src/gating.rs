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

pub fn installable(count:usize,registered:bool) -> (valid:bool)
    ensures valid == (!registered || count == 1),
{
    !registered || count == 1
}

pub fn preserve_detection(event:&str,original:bool,registered:bool) -> (keep:bool)
    ensures keep == (event@ == "push"@ && !original && registered),
{
    event == "push" && registered && !original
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

pub fn event_inputs<'a>(event:&str,after:Option<&'a str>,head:Option<&'a str>,revision:&'a str)
    -> (pair:Option<(&'a str,&'a str)>)
    ensures pair == if event@ == "push"@ {
        match after { Some(a) => Some((a,a)),None => None }
    } else if event@ == "pull_request"@ {
        match head { Some(h) => Some((h,revision)),None => None }
    } else { None },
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
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;

#[cfg(not(verus_keep_ghost))]
pub const SCHEMA: &str = "chrono-job-gating/v1";
#[cfg(not(verus_keep_ghost))]
pub(crate) const MARKER: &str = "# chrono-ci: owned github-job-gating/v1\n";
#[cfg(not(verus_keep_ghost))]
pub const DETECTION_ENV: &str = "CHRONO_CI_DETECTION";
#[cfg(not(verus_keep_ghost))]
pub const NEEDS_ENV: &str = "CHRONO_CI_NEEDS";

/// 已由 needs 确认成功的依赖，继续核对所选原生执行的终态。
#[cfg(not(verus_keep_ghost))]
// verus-boundary bb4a818e2acb9fcd2d97266155ae5b88971b4ff2018291b62835c1aec41ae1cb Projects list and detail JSON into native_job_state and native_job_binding, reading details only on ReadDetail.
pub fn completed_native_job(
    listed: &Value,
    mut read: impl FnMut(u64) -> Result<Value, String>,
) -> Result<Value, String> {
    let failed = || "latest native execution did not uniquely succeed".to_string();
    use crate::verified_literals::{self as policy, NativeJobState};
    let id = match policy::native_job_state(
        listed["status"].as_str(),
        listed["conclusion"].as_str(),
        listed.get("conclusion").map(Value::is_null),
        listed["id"].as_u64(),
    ) {
        NativeJobState::Succeeded => return Ok(listed.clone()),
        NativeJobState::ReadDetail { id } => id,
        NativeJobState::Rejected => return Err(failed()),
    };
    let detail = read(id)?;
    // JSON is decoded/encoded by the fixed Serde interface. Preserve missing
    // separately from a present null, and compare the complete original fields.
    let fields = ["id", "run_id", "run_attempt", "head_sha", "name"]
        .map(|field| -> Result<_, String> {
            Ok((
                detail
                    .get(field)
                    .map(serde_json::to_vec)
                    .transpose()
                    .map_err(|e| e.to_string())?,
                listed
                    .get(field)
                    .map(serde_json::to_vec)
                    .transpose()
                    .map_err(|e| e.to_string())?,
            ))
        })
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let observed = fields
        .iter()
        .map(|(a, b)| (a.as_deref(), b.as_deref()))
        .collect::<Vec<_>>();
    if !policy::native_job_binding(&observed)
        || !matches!(
            policy::native_job_state(
                detail["status"].as_str(),
                detail["conclusion"].as_str(),
                detail.get("conclusion").map(Value::is_null),
                detail["id"].as_u64(),
            ),
            NativeJobState::Succeeded
        )
    {
        return Err(failed());
    }
    Ok(detail)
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
// verus-boundary 60c780a3d2cbe21e559b3b50bc38799a9366f40e84077330d5943fdc8a83b715 Reads workflow registration and path sets for share_allowed, component_registered and literal path checks.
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
        relative_path(action)?;
        let registered = component_registered(
            job,
            c.units.keys().any(|unit| job_id(unit) == *job),
            g.detector.sparse_checkout.iter().any(|path| {
                let path = path.trim_end_matches('/');
                action == path
                    || action
                        .strip_prefix(path)
                        .is_some_and(|rest| rest.starts_with('/'))
            }),
            policy::identifier(action.as_bytes(), true),
            action.ends_with('/'),
        );
        match registered {
            Component::UnknownJob => {
                return Err(format!("component action names unregistered job {job}"));
            }
            Component::InvalidPath => {
                return Err(format!(
                    "component action must be a literal checkout directory: {action}"
                ));
            }
            Component::OutsideCheckout => {
                return Err(format!(
                    "detector checkout does not include component action {action}"
                ));
            }
            Component::Accepted => {}
        }
    }
    if let Some(startup) = &g.startup {
        super::startup::validate(c, startup)?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ac5e09b64af4c230e785029bcacecc1a0811e076d7d531776c4cfad1e761496e Projects the registered directory into YAML after installable checks the checkout anchor.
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
    let action = match action.strip_prefix("$/") {
        Some(path) => format!("$/{path}"),
        None => format!("./{action}"),
    };
    let step = format!(
        "{checkout}      - name: Install registered Chrono components\n        uses: {action}\n",
    );
    Ok(body.replacen(checkout, &step, 1))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3654e4d3a74690cee2937f922fb8a8e4e5fefc9675ebc6591d91e852e5c73098 Supplies the rendered upload fragments to unit_uploads after unit_evidence_retention and formats job dependencies.
fn job(c: &units::Config, path: &str, unit: Option<&str>) -> Result<String, String> {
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
    let condition = if let Some(unit) = unit {
        format!(
            "    needs: detect\n    if: ${{{{ needs.detect.outputs.{} == 'true' }}}}\n",
            job_id(unit)
        )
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
    let detection = match (unit, c.standalone_detection_output()) {
        (None, Some(output)) => {
            format!("needs.detect.outputs.{output} || needs.detect.outputs.detection")
        }
        _ => "needs.detect.outputs.detection".into(),
    };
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
        &unit.map(job_id).unwrap_or("aggregate".into()),
        body,
        "          persist-credentials: true\n",
        "Bootstrap registered tools",
        "Canonical harness check",
        None,
        None,
        Some("Preserve actual check evidence"),
    )?;
    if let Some(startup) = c.job_gating.startup.as_ref() {
        let job = unit.map(job_id).unwrap_or("aggregate".into());
        let before = if c
            .persistent_cache
            .as_ref()
            .is_some_and(|cache| cache.jobs.contains_key(&job))
        {
            "Prepare registered caches"
        } else {
            "Bootstrap registered tools"
        };
        body = super::startup::consumer(startup, &job, body, before)?;
    }
    let key = unit.map(job_id).unwrap_or("aggregate".into());
    let body = install_components(&c.job_gating, &key, body)?;
    Ok(format!("  {key}:\n{body}"))
}
#[cfg(not(verus_keep_ghost))]
const STANDALONE_EVENT: &str = "github.event_name == 'workflow_dispatch' || (github.event_name == 'push' && github.event.created == true)";

#[cfg(not(verus_keep_ghost))]
// verus-boundary ba5826616bb2ca70a0249ad87e1f0b13292ecb539654920746c2dc0aaff7aa41 Formats the detector step from detector_upload and renders registered units with standalone_push and verified job conditions.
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
    for id in c.units.keys() {
        text.push_str(&job(c, path, Some(id))?);
    }
    text.push_str(&job(c, path, None)?);
    if standalone {
        let mut w = c.collection.clone();
        w.check_config = c.standalone_profile.clone().unwrap();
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
        let condition = format!("    if: ${{{{ {event_condition} && ({standalone_event}) }}}}\n");
        text.push_str("  standalone:\n");
        text.push_str(&body.replacen(
            "    if: ${{ github.event.deleted != true }}\n",
            &condition,
            1,
        ));
    }
    Ok(BTreeMap::from([(c.collection.workflow_path.clone(), text)]))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Detection {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub worktree_observation: Option<crate::full::OriginObservation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub input_original: Option<crate::preparation::Original>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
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
#[cfg(not(verus_keep_ghost))]
// verus-boundary 78046d735650d28a7ebfb0888e1cc8337b70ac3dd45e5d17bc7f8c59b3cefade Reads a named environment binding and maps OS errors.
pub(crate) fn env(key: &str) -> Result<String, String> {
    std::env::var(key).map_err(|_| format!("missing native job binding {key}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 03d659b41f043ee8341b181badf6c576d926b24b4aaf74c672967df41ea52945 Parses a positive integer from the GitHub job environment.
pub(crate) fn number(key: &str) -> Result<u64, String> {
    env(key)?
        .parse::<u64>()
        .ok()
        .filter(|n| *n > 0)
        .ok_or_else(|| format!("invalid native job binding {key}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 82960bf09dece73e5532cd4b333072e13c3abdb6b40af6c76e052d807173de0f Submits the verified schedule choice and fixed endpoints to the requirements program.
pub(crate) fn requirements(
    root: &Path,
    c: &units::Config,
    base: Option<String>,
    candidate: String,
    initial: bool,
) -> Result<Value, String> {
    let query = if schedule(c.schema == units::FULL_SCHEMA, initial, base.is_some())? {
        json!({"operation":"full-schedule","base":base.ok_or("full scheduling base missing")?,"candidate":candidate})
    } else {
        json!({"operation":"schedule","base":base,"candidate":candidate,"initial":initial})
    };
    super::requirements::request(root, c, query, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 11eb77a7a884aeb4eba4a392d563235e6b7b91c38a857025df08589c8f7635ee Provides renderer_input and candidate_inputs reads, checks workflow revision and adjudicator DELTA, visits selected baselines and writes capture and preserve_detection outputs.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let mut opts = BTreeMap::new();
    if args.len() != 7 {
        return Err("detect requires fixed host-root, config and github-output".into());
    }
    for pair in args[1..].chunks_exact(2) {
        if !declared_option(
            &pair[0],
            false,
            opts.insert(pair[0].as_str(), pair[1].as_str()).is_some(),
        ) {
            return Err("unknown/duplicate detector option".into());
        }
    }
    let root = Path::new(
        *opts
            .get("--host-root")
            .ok_or("detector host-root missing")?,
    );
    let path = *opts.get("--config").ok_or("detector config missing")?;
    let output = *opts
        .get("--github-output")
        .ok_or("detector github-output missing")?;
    let Projection::Units(c) = load_projection(&no_symlink_parents(root, path)?)? else {
        return Err("detect requires registered unit provider".into());
    };
    if env("GITHUB_JOB")? != "detect" {
        return Err("detector job identity mismatch".into());
    }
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
    let count = changed_paths.len();
    let selected = requirements(
        root,
        &c,
        context["base"].as_str().map(str::to_owned),
        candidate.into(),
        context["initial"] == true,
    )?;
    if selected["changed_paths"] != json!(changed_paths) {
        return Err("selection owner changed paths disagree with complete Git DELTA".into());
    }
    let required: Vec<String> =
        serde_json::from_value(selected["required_units"].clone()).map_err(|e| e.to_string())?;
    if required.iter().any(|u| !c.units.contains_key(u)) {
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
    if preserve_detection(
        &detection.event,
        detection.input_original.is_some(),
        crate::native_inputs::registered_output(&c).is_some(),
    ) {
        let directory = c
            .job_gating
            .detector
            .evidence_directory
            .as_deref()
            .ok_or("missing push detector evidence directory")?;
        super::write_file(root, &format!("{directory}detection.json"), raw.as_bytes())?;
    }
    use std::io::Write;
    let mut f = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(output)
        .map_err(|e| e.to_string())?;
    writeln!(f, "detection={raw}").map_err(|e| e.to_string())?;
    for unit in c.units.keys() {
        writeln!(
            f,
            "{}={}",
            job_id(unit),
            detection.required_units.contains(unit)
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(serde_json::to_string(
        &json!({"detection":detection,"requirements":selected,"event_inputs":context}),
    )
    .map_err(|e| e.to_string())?
        + "\n")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f10c84a1ef3b0f36ce3fd395b3b60271977562c97748d392965b9128e53c9970 Supplies the native worktree origin setting to needs_pull_publication.
fn requires_publication(c: &units::Config, event: &str) -> bool {
    crate::verified_literals::needs_pull_publication(
        event,
        c.full_contexts
            .as_ref()
            .is_some_and(|ctx| ctx.worktree_origin.is_some()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 21cbd299d9d5e1d072378537094d75b61983d8609c35c83f3c6e3d2917ba0314 Reads the native event, run and file identities for event_inputs and endpoints, retaining the detector's original binding.
pub(crate) fn native_detection(
    root: &Path,
    path: &str,
    c: &units::Config,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    let d: Detection = decode(env(DETECTION_ENV)?.as_bytes())?;
    let (event_head, candidate) = event_inputs(
        event,
        payload["after"].as_str(),
        payload["pull_request"]["head"]["sha"].as_str(),
        revision,
    )
    .ok_or("gated native event has no candidate")?;
    if d.schema != "chrono-ci-detection/v2"
        || d.worktree_observation.is_some() != requires_publication(c, event)
        || d.repository != env("GITHUB_REPOSITORY")?
        || d.run_id != number("GITHUB_RUN_ID")?
        || d.run_attempt == 0
        || d.run_attempt > number("GITHUB_RUN_ATTEMPT")?
        || d.event != event
        || d.event_sha256 != crate::value_digest(payload)?
        || d.workflow_source_revision != revision
        || d.candidate != candidate
        || d.event_head != event_head
        || d.provider_sha256 != file_identity(&root.join(path))?.0
        || d.check_config_sha256 != file_identity(&root.join(&c.collection.check_config))?.0
        || d.workflow_sha256 != file_identity(&root.join(&c.collection.workflow_path))?.0
        || d.required_units.iter().any(|u| !c.units.contains_key(u))
        || d.required_units.windows(2).any(|w| w[0] >= w[1])
    {
        return Err("detector repository/run/attempt/event/source/profile binding mismatch".into());
    }
    if !endpoints(
        &d.candidate,
        &d.event_head,
        &d.workflow_source_revision,
        d.base.as_deref(),
        d.initial,
    ) {
        return Err("invalid detector endpoints".into());
    }
    detector_input_original(c, &d)?;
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

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct NativeRun {
    pub repository: String,
    pub run_id: u64,
    pub run_attempt: u64,
    pub job: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Production {
    pub schema: String,
    pub native_run: NativeRun,
    pub artifact: String,
    pub context_sha256: String,
    pub report_sha256: String,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub shared_blobs: BTreeSet<String>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b6b65811af40bd14e8c1c9c01d47a7abf1b586fc73520c32e14727c504c17256 Reads original report metadata for share_blob and writes the serialized unit binding to the GitHub output file.
pub(crate) fn production(args: &[String]) -> Result<String, String> {
    if args.len() != 9 {
        return Err("production requires host-root, config, unit and github-output".into());
    }
    let mut opts = BTreeMap::new();
    for pair in args[1..].chunks_exact(2) {
        if !declared_option(
            &pair[0],
            true,
            opts.insert(pair[0].as_str(), pair[1].as_str()).is_some(),
        ) {
            return Err("unknown/duplicate production option".into());
        }
    }
    let root = Path::new(*opts.get("--host-root").ok_or("production root missing")?);
    let path = *opts.get("--config").ok_or("production config missing")?;
    let unit = *opts.get("--unit").ok_or("production unit missing")?;
    let Projection::Units(c) = load_projection(&no_symlink_parents(root, path)?)? else {
        return Err("production requires units".into());
    };
    let units = units::profile(root, &c)?.units;
    let w = c.workflow(Some(unit))?;
    let context_raw =
        fs::read(no_symlink_parents(root, &w.context_path)?).map_err(|e| e.to_string())?;
    let context: Value = decode(&context_raw)?;
    let native_run = native_run(Some(unit))?;
    if context["native_run"] != json!(native_run) {
        return Err("original production identity differs from executing unit".into());
    }
    let report = units.get(unit).ok_or("production unit unregistered")?;
    let report_path = no_symlink_parents(root, &report.report_path)?;
    let mut shared_blobs = BTreeSet::new();
    if c.job_gating.detector.shared_input_unit.is_some() {
        let detection: Detection =
            serde_json::from_value(context["detection"].clone()).map_err(|e| e.to_string())?;
        detector_input_original(&c, &detection)?;
        if !detection.shared_blobs.is_empty() {
            let raw = fs::read(&report_path).map_err(|e| e.to_string())?;
            let result: Value = decode(&raw)?;
            for descriptor in result["artifacts"]
                .as_object()
                .ok_or("unit artifacts missing")?
                .values()
            {
                let Some(digest) = descriptor["sha256"].as_str() else {
                    continue;
                };
                let Some(length) = detection.shared_blobs.get(digest) else {
                    continue;
                };
                let storage = format!("{}blobs/{digest}", w.artifact_directory);
                if share_blob(
                    descriptor["storage"] == storage,
                    descriptor["length"].as_u64(),
                    *length,
                    descriptor["schema"] == "chrono-retained-blob/v1",
                    || {
                        Ok::<_, String>(
                            file_identity(&no_symlink_parents(root, &storage)?)?
                                == (digest.to_owned(), *length),
                        )
                    },
                )? {
                    shared_blobs.insert(digest.to_owned());
                }
            }
        }
    }
    let production = Production {
        shared_blobs,
        schema: "chrono-ci-production/v1".into(),
        artifact: format!(
            "chrono-unit-{unit}-{}-{}",
            native_run.run_id, native_run.run_attempt
        ),
        native_run,
        context_sha256: sha256(&context_raw),
        report_sha256: file_identity(&report_path)?.0,
    };
    let raw = serde_json::to_string(&production).map_err(|e| e.to_string())?;
    use std::io::Write;
    let mut output = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(
            *opts
                .get("--github-output")
                .ok_or("production output missing")?,
        )
        .map_err(|e| e.to_string())?;
    if !production.shared_blobs.is_empty() {
        writeln!(
            output,
            "upload_paths<<CHRONO_SHARED_INPUTS\n{}",
            w.artifact_directory
        )
        .map_err(|e| e.to_string())?;
        for digest in &production.shared_blobs {
            writeln!(output, "!{}blobs/{digest}", w.artifact_directory)
                .map_err(|e| e.to_string())?;
        }
        writeln!(output, "CHRONO_SHARED_INPUTS").map_err(|e| e.to_string())?;
    }
    writeln!(output, "production={raw}").map_err(|e| e.to_string())?;
    Ok(raw + "\n")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7f2b0e2a8f25e4065eb194237a2708e916037a8b11776ed004df13b2e12bd403 Reads the current run ID and attempt with the expected job environment.
pub(crate) fn native_run(unit: Option<&str>) -> Result<NativeRun, String> {
    let job = unit.map(job_id).unwrap_or("aggregate".into());
    if env("GITHUB_JOB")? != job {
        return Err("native unit/aggregate job identity mismatch".into());
    }
    Ok(NativeRun {
        repository: env("GITHUB_REPOSITORY")?,
        run_id: number("GITHUB_RUN_ID")?,
        run_attempt: number("GITHUB_RUN_ATTEMPT")?,
        job,
    })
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
