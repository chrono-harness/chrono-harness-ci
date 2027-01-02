#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
fn git_stop_before_fetch(oid:&str,error:String) {
    use super::policy::event_inputs::{ensure_available,after_check};
    let no_fetch = |_:&str,_:bool| -> Result<String,String> requires false, { Ok(String::new()) };
    let no_read = |_:&str| -> Result<bool,String> requires false, { Ok(true) };
    let cached = ensure_available(oid,true,Ok(true),no_fetch,no_read);
    assert(cached is Ok);
    let refused = ensure_available(oid,false,Err(error),no_fetch,no_read);
    assert(refused == Err::<(),String>(error));
    let blocked = after_check(oid,refused,no_read);
    assert(blocked == Err::<bool,String>(error));
    let repeated = ensure_available(oid,false,Ok(true),no_fetch,
        |s:&str| -> (r:Result<bool,String>) requires s == oid, ensures r == Ok::<_,String>(false),
            { Ok(false) });
    assert(repeated matches Err(e) && e@ == "full CI fixed commit remains missing"@);
}

fn git_same_commit(oid:&str,shallow:bool,error:String) {
    use super::policy::event_inputs::ensure_available;
    let failed = ensure_available(oid,shallow,Ok(false),
        |s:&str,b:bool| -> (r:Result<String,String>) requires s == oid && b == shallow,
            ensures r == Err::<String,_>(error), { Err(error.clone()) },
        |_:&str| -> Result<bool,String> requires false, { Ok(true) });
    assert(failed == Err::<(),String>(error));
    let fetch = |s:&str,b:bool| -> (r:Result<String,String>) requires s == oid && b == shallow,
        ensures r is Ok, { Ok(String::new()) };
    let refused = ensure_available(oid,shallow,Ok(false),fetch,
        |s:&str| -> (r:Result<bool,String>) requires s == oid,
            ensures r == Err::<bool,_>(error), { Err(error.clone()) });
    assert(refused == Err::<(),String>(error));
    let missing = ensure_available(oid,shallow,Ok(false),fetch,
        |s:&str| -> (r:Result<bool,String>) requires s == oid,
            ensures r == Ok::<_,String>(false), { Ok(false) });
    if shallow { assert(missing matches Err(e) && e@ == "fetched commit remains missing"@); }
    else { assert(missing matches Err(e) && e@ == "full CI fixed commit remains missing"@); }
    let found = ensure_available(oid,shallow,Ok(false),fetch,
        |s:&str| -> (r:Result<bool,String>) requires s == oid,
            ensures r == Ok::<_,String>(true), { Ok(true) });
    assert(found is Ok);
}

fn git_remote(oid:&str, reference:&str, other:&str, original:String)
    requires super::policy::object_id(oid.spec_bytes()), reference@ != other@,
{
    use super::policy::event_inputs::{after_check,checked_base,identity};
    let same = identity(oid,oid);
    let resolved = after_check(oid,same,
        |s:&str| -> (r:Result<String,String>) requires s == oid,
            ensures r matches Ok(v) && v@ == oid@, { Ok(s.to_owned()) });
    assert(resolved matches Ok(s) && s@ == oid@);
    let different = identity(reference,other);
    assert(different matches Err(e) && e@ == "commit identity mismatch"@);
    let fields = [oid,reference];
    let wrong = checked_base(&fields,other,|_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(wrong matches Err(e) && e@ == "missing or ambiguous remote baseline ref: "@ + other@);
    let missing = checked_base(&fields,reference,
        |s:&str| -> (r:Result<(),String>) requires s == oid,
            ensures r == Err::<(),_>(original), { Err(original.clone()) });
    assert(missing == Err::<String,String>(original));
    let accepted = checked_base(&fields,reference,
        |s:&str| -> (r:Result<(),String>) requires s == oid, ensures r is Ok, { Ok(()) });
    assert(accepted matches Ok(base) && base@ == oid@);
}

fn git_observation(original:String,detail:String) {
    use super::policy::event_inputs::failure_fields;
    let (first,key,bytes) = failure_fields(original.clone(),Ok(17u8),
        |_:String| -> u8 requires false, { 0 });
    assert(first == original && key@ == "git_facts"@ && bytes == 17);
    let (message,field,error) = failure_fields(original,Err(detail),
        |e:String| -> (s:String) requires e == detail, ensures s == detail, { e });
    assert(message == original && field@ == "observation_error"@ && error == detail);
}

fn schedule_before_serialization(initial:bool,base:bool) {
    use super::policy::gating::schedule;
    let ordinary = schedule(false,initial,base);
    assert(ordinary == Ok::<bool,&str>(false));
    let full = schedule(true,initial,base);
    if initial {
        assert(full matches Err(e) && e@ == "full scheduling requires DELTA endpoints; full initial inventory is a separate contract"@);
    } else if !base {
        assert(full matches Err(e) && e@ == "full scheduling base missing"@);
    } else {
        assert(full == Ok::<bool,&str>(true));
    }
}


fn command_values(args:&[String])
    requires args.len() == 9, args@[1]@ == "--github-output"@, args@[3]@ == "--unit"@,
        args@[5]@ == "--config"@, args@[7]@ == "--host-root"@,
{
    use super::policy::gating::command_options;
    let actual = command_options(args,true);
    assert(actual == Ok::<_,&str>((&args@[8],&args@[6],Some(&args@[4]),&args@[2])));
    let too_many = command_options(args,false);
    assert(too_many matches Err(e) && e@ == "detect requires fixed host-root, config and github-output"@);
}

fn detector_names(args:&[String])
    requires args.len() == 7, args@[1]@ == "--config"@, args@[3]@ == "--github-output"@,
{
    let actual = super::policy::gating::command_options(args,false);
    if args[5].as_str() == "--host-root" {
        assert(actual == Ok::<_,&str>((&args@[6],&args@[2],None,&args@[4])));
    } else {
        assert(actual matches Err(e) && e@ == "unknown/duplicate detector option"@);
    }
}

fn incomplete_unit_records()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    use super::policy::{gating::scan_shared,native_inputs::Descriptor};
    let select = |_:Descriptor<'static>| -> (r:Result<Option<&'static str>,String>)
        ensures r == Ok::<_,String>(None), { Ok(None) };
    let extra = scan_shared(0u8,0,
        |s:u8| -> (r:(u8,Option<Descriptor<'static>>)) ensures r.1 is Some, {
            (s,Some(Descriptor{digest:None,length:None,storage:None,schema:None}))
        },select);
    assert(extra matches Err(e) && e@ == "unit artifacts missing"@);
    let empty = |s:u8| -> (r:(u8,Option<Descriptor<'static>>)) ensures r.1 is None, { (s,None) };
    let short = scan_shared(0u8,1,empty,select);
    proof {
        use super::policy::gating::{scan_end,exclusion_advanced,exclusion_step};
        let (t,s,item) = choose|t:Seq<(u8,Set<Seq<char>>)>,s:u8,item:Option<Descriptor<'static>>|
            #[trigger] scan_end(0u8,1,empty,select,t,s,item,short);
        if t.len() == 2 {
            assert(exclusion_advanced(empty,select,t[0],t[1]));
            let (row,key) = choose|row:Descriptor<'static>,key:Option<&'static str>|
                #[trigger] exclusion_step(empty,select,t[0],t[1],row,key);
            assert(empty.ensures((t[0].0,),(t[1].0,Some(row))));
            assert(false);
        }
        assert(item is None);
    }
    assert(short matches Err(e) && e@ == "unit artifacts missing"@);
}

fn exclusion_line(key:&String) {
    use super::policy::gating::{OutputLine,output_parts};
    let (a,b,c,d) = output_parts(OutputLine::Exclude("u/",key));
    proof {
        reveal_strlit("!"); reveal_strlit("u/"); reveal_strlit("blobs/"); reveal_strlit("!u/blobs/");
        assert("!"@ + "u/"@ + "blobs/"@ =~= "!u/blobs/"@);
    }
    assert(a@ + b@ + c@ + d@ == "!u/blobs/"@ + key@);
}

fn endpoint_precedence(error:String) {
    use super::policy::native_inputs::{stage_endpoints,detector_blob,staged_link};
    let stopped = stage_endpoints(1u8,"old","new",(Some("old"),Some(2u8)),(None,None),
        |s:u8,t:u8| -> (r:Result<u8,String>) ensures r == Err::<u8,_>(error), { Err(error.clone()) });
    assert(stopped == Err::<u8,_>(error));
    let staged = stage_endpoints(0u8,"old","new",(Some("old"),Some(2u8)),(Some("new"),Some(3u8)),
        |s:u8,t:u8| -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(if s == 0 && t == 2 { 4u8 }
            else if s == 4 && t == 3 { 9u8 } else { 0u8 }), {
            Ok(if s == 0 && t == 2 { 4 } else if s == 4 && t == 3 { 9 } else { 0 })
        });
    assert(staged == Ok::<u8,String>(9));
    let absent = detector_blob(true,None,None,None);
    assert(absent == Ok::<_,&str>(None));
    let invalid = detector_blob(false,None,None,None);
    assert(invalid matches Err(e) && e@ == "E_NATIVE_INPUTS: invalid detector blob digest"@);
    let refused = staged_link(false,"x",1,
        || -> Result<(String,u64),String> requires false, { Err(String::new()) });
    assert(refused == Ok::<bool,String>(false));
}

fn archive_read_order() {
    use super::policy::native_inputs::{archive_sources,archive_member,Descriptor,archive_snapshot,archive_input};
    let none = archive_sources(None,
        |_:u64| -> Result<std::collections::BTreeMap<String,u8>,String> requires false, { Err(String::new()) });
    assert(none matches Ok(m) && m@.len() == 0);
    let row = Descriptor{digest:None,length:None,storage:None,schema:None};
    let bad = archive_member(row,"dir/","pair");
    assert(bad matches Err(e) && e@ == "invalid protected baseline member digest"@);
    let never = || -> Result<bool,String> requires false, { Ok(true) };
    let empty = archive_snapshot(Some(""),false,None,false,never,never);
    proof { reveal_strlit(""); }
    assert(empty matches Err(e) && e@ == "current unit platform selection missing"@);
    proof { reveal_strlit("arm"); }
    let before = archive_snapshot(Some("arm"),true,Some("other"),true,never,never);
    assert(before matches Err(e) && e@ == "protected baseline snapshot commit or effective profile differs"@);
    let changed = archive_snapshot(Some("arm"),true,Some("arm"),true,
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true), { Ok(true) },
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) });
    assert(changed matches Err(e) && e@ == "protected unit pair differs from its original candidate capture"@);
    let missing = archive_input(false,None,None,None,|_:&str,_:&str| -> bool requires false, { false });
    assert(missing matches Err(e) && e@ == "missing protected baseline blob"@);
}

fn restored_once<'a>(seen:&mut std::collections::BTreeSet<&'a str>,name:&'a str)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), vstd::std_specs::btree::btree_set_inv(old(seen)),
        !old(seen).deep_view().contains(name@),
{
    use super::policy::native_inputs::{copy_fallback,retain_once};
    let first = retain_once(seen,name,
        |key:&str| -> (r:Result<(),String>) requires key == name, ensures r is Ok, { Ok(()) });
    assert(first is Ok);
    let again = retain_once(seen,name,|_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(again is Ok);
    let link = copy_fallback(false,4u8,|| -> Result<(),u8> requires false, { Ok(()) });
    assert(link == Err::<(),u8>(4));
    let copy = copy_fallback(true,4u8,|| -> (r:Result<(),u8>) ensures r == Err::<(),u8>(9), { Err(9) });
    assert(copy == Err::<(),u8>(9));
}

fn carried_detail(attempt:u64) {
    use super::policy::{NativeJobState, gating::{confirmed_job, job_fields}};
    let fields = job_fields();
    assert(fields[0]@ == "id"@ && fields[1]@ == "run_id"@ && fields[2]@ == "run_attempt"@
        && fields[3]@ == "head_sha"@ && fields[4]@ == "name"@);
    let got = confirmed_job(NativeJobState::ReadDetail{id:93},
        || -> u64 requires false, { 0 },
        |id:u64| -> (r:Result<u64,String>) requires id == 93,
            ensures r == Ok::<_,String>(attempt), { Ok(attempt) },
        |d:&u64| -> (r:Result<bool,String>) requires *d == attempt,
            ensures r == Ok::<_,String>(attempt == 2), { Ok(*d == 2) },
        |d:&u64| -> (s:NativeJobState) requires *d == 2,
            ensures s is Succeeded, { NativeJobState::Succeeded });
    if attempt == 2 { assert(got == Ok::<u64,String>(2)); }
    else { assert(got matches Err(e) && e@ == "latest native execution did not uniquely succeed"@); }
}

fn job_short_circuits() {
    use super::policy::{NativeJobState, gating::confirmed_job};
    let keep = || -> (n:u64) ensures n == 31, { 31 };
    let never = |_:u64| -> Result<u64,String> requires false, { Ok(0) };
    let compare = |_:&u64| -> Result<bool,String> requires false, { Ok(true) };
    let status = |_:&u64| -> NativeJobState requires false, { NativeJobState::Succeeded };
    let carried = confirmed_job(NativeJobState::Succeeded,keep,never,compare,status);
    assert(carried == Ok::<u64,String>(31));
    let stop = || -> u64 requires false, { 0 };
    let failed = confirmed_job(NativeJobState::Rejected,stop,never,compare,status);
    assert(failed matches Err(e) && e@ == "latest native execution did not uniquely succeed"@);
    let original = confirmed_job(NativeJobState::ReadDetail{id:53},stop,
        |id:u64| -> (r:Result<u64,String>) requires id == 53,
            ensures r matches Err(e) && e@ == "read"@, { Err("read".to_owned()) },compare,status);
    assert(original matches Err(e) && e@ == "read"@);
    let read = |id:u64| -> (r:Result<u64,String>) ensures r == Ok::<_,String>(id), { Ok(id) };
    let bad = confirmed_job(NativeJobState::ReadDetail{id:53},stop,read,
        |d:&u64| -> (r:Result<bool,String>) requires *d == 53,
            ensures r matches Err(e) && e@ == "encode"@, { Err("encode".to_owned()) },status);
    assert(bad matches Err(e) && e@ == "encode"@);
    let pending = confirmed_job(NativeJobState::ReadDetail{id:53},stop,read,
        |_:&u64| -> (r:Result<bool,String>) ensures r == Ok::<_,String>(true), { Ok(true) },
        |d:&u64| -> (s:NativeJobState) requires *d == 53, ensures s is ReadDetail,
        { NativeJobState::ReadDetail{id:*d} });
    assert(pending is Err);
}

fn original_output(run:super::policy::gating::NativeRun, raw:&[u8], shared:std::collections::BTreeSet<String>) {
    use super::policy::gating::{production_receipt,NativeRun};
    let result = production_receipt(true,run,
        || -> (r:Result<(u8,std::collections::BTreeSet<String>),String>)
            ensures r == Ok::<_,String>((9u8,shared)), { Ok((9,shared)) },
        |job:&NativeRun| -> (s:String) requires *job == run, ensures s@ == "upload"@, { "upload".to_owned() },
        raw, |b:&[u8]| -> (s:String) requires b == raw, ensures s@ == "context"@, { "context".to_owned() },
        |p:&u8| -> (r:Result<String,String>) requires *p == 9,
            ensures r matches Ok(s) && s@ == "report"@, { Ok("report".to_owned()) });
    assert(result matches Ok(v) && v.native_run == run && v.shared_blobs == shared &&
        v.schema@ == "chrono-ci-production/v1"@ && v.artifact@ == "upload"@ &&
        v.context_sha256@ == "context"@ && v.report_sha256@ == "report"@);
}

fn production_stops(run:super::policy::gating::NativeRun, raw:&[u8], same:bool) {
    use super::policy::gating::{production_receipt,NativeRun};
    let bad = production_receipt(same,run,
        || -> (r:Result<(u8,std::collections::BTreeSet<String>),String>) requires same,
            ensures r matches Err(e) && e@ == "missing"@, { Err("missing".to_owned()) },
        |_:&NativeRun| -> String requires false, { String::new() },raw,
        |_:&[u8]| -> String requires false, { String::new() },
        |_:&u8| -> Result<String,String> requires false, { Err(String::new()) });
    assert(bad matches Err(e) && e@ == if same { "missing"@ }
        else { "original production identity differs from executing unit"@ });
}

fn archived_read() {
    use super::policy::native_inputs::{archived_copy,manifest_directory};
    let absent = manifest_directory(None);
    let wrong = manifest_directory(Some("other"));
    let right = manifest_directory(Some("d/"));
    proof {
        reveal_strlit("other"); reveal_strlit("d/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("other") && vstd::string::is_ascii("d/"));
        assert("other".spec_bytes().len() == 5 && "other".spec_bytes()[4] == 114);
        assert("d/".spec_bytes().len() == 2 && "d/".spec_bytes()[1] == 47);
    }
    assert(absent is Err && wrong is Err);
    assert(right matches Ok(s) && s@ == "d/"@);
    let shared = archived_copy("item","d",2,Some(4u8),
        || -> Result<u8,String> requires false, { Ok(1) },
        |p:&u8| -> (r:Result<(String,u64),String>) requires *p == 4,
            ensures r matches Err(e) && e@ == "archive"@, { Err("archive".to_owned()) });
    assert(shared matches Err(e) && e@ == "archive"@);
    let local = archived_copy("item","d",2,None,
        || -> (r:Result<u8,String>) ensures r == Ok::<_,String>(1), { Ok(1) },
        |p:&u8| -> (r:Result<(String,u64),String>) requires *p == 1,
            ensures r matches Ok((hash,n)) && hash@ == "d"@ && n == 2, { Ok(("d".to_owned(),2)) });
    assert(local == Ok::<_,String>(1));
}

fn first_stream_failure() {
    use super::policy::files::{copy_stream,transferred};
    let step = |s:u8,n:u64| -> (r:Result<(u8,Option<u64>),String>)
        ensures if s == 0 && n == 0 { r == Ok::<_,String>((1u8,Some(65536u64))) }
            else { r matches Err(e) && e@ == "second read"@ },
    {
        if s == 0 && n == 0 { Ok((1,Some(65536))) } else { Err("second read".to_owned()) }
    };
    let got = copy_stream(0u8,step);
    proof {
        let trace = choose|trace:Seq<(u8,u64)>| transferred(0u8,step,trace) && match got {
            Err(e) => step.ensures(trace.last(),Err(e)),
            Ok((end,n)) => trace.last().1 == n && step.ensures(trace.last(),Ok((end,None))),
        };
        assert(got matches Err(e) && e@ == "second read"@);
    }
}

fn detector_and_archive_order() {
    use super::policy::native_inputs::{stage_input,baseline_detector,baseline_report};
    let unread = || -> Result<(u8,String,u64),String> requires false, { Err(String::new()) };
    let unused = |_:u8| -> Result<(),String> requires false, { Ok(()) };
    let duplicate = stage_input("item","d",3,Some(true),unread,unused);
    assert(duplicate == Ok::<_,String>(false));
    let conflict = stage_input("item","d",3,Some(false),unread,unused);
    assert(conflict matches Err(e) && e@ == "E_NATIVE_INPUTS: conflicting detector blob "@ + "item"@);
    let different = stage_input("item","d",3,None,
        || -> (r:Result<(u8,String,u64),String>) ensures r matches Ok((_,hash,n)) && hash@ == "d"@ && n == 2,
            { Ok((4,"d".to_owned(),2)) },unused);
    assert(different matches Err(e) && e@ == "E_NATIVE_INPUTS: detector blob differs from pair: "@ + "item"@);
    let no_read = || -> Result<u8,String> requires false, { Ok(1) };
    let wrong = baseline_detector(Some(4),Some(2),4,1,true,Some("push"),true,true,no_read);
    assert(wrong matches Err(e) && e@ == "protected baseline detector run identity differs"@);
    let event = baseline_report(true,true,true,false,true,no_read,
        |_:&u8| -> (bool,Option<&str>) requires false, { (false,None) });
    assert(event matches Err(e) && e@ == "protected baseline artifact event or unit differs"@);
    let failed = baseline_report(true,true,true,true,true,
        || -> (r:Result<u8,String>) ensures r == Ok::<_,String>(5), { Ok(5) },
        |v:&u8| -> (f:(bool,Option<&str>)) requires *v == 5,
            ensures f.0 && (f.1 matches Some(s) && s@ == "fail"@), { (true,Some("fail")) });
    assert(failed matches Err(e) && e@ == "protected baseline unit report lacks a successful candidate"@);
}

fn production_exclusions() {
    use super::policy::gating::{unit_exclusions,shared_member};
    use super::policy::native_inputs::Descriptor;
    use std::collections::{BTreeSet,BTreeMap};
    let disabled = unit_exclusions(false,
        || -> Result<BTreeMap<String,u64>,String> requires false, { Err(String::new()) },
        |_:BTreeMap<String,u64>| -> Result<BTreeSet<String>,String> requires false, { Err(String::new()) });
    assert(disabled matches Ok(keys) && keys@.len() == 0);
    proof {
        reveal_strlit("abc"); reveal_strlit("d/"); reveal_strlit("blobs/"); reveal_strlit("d/blobs/abc");
        assert("d/"@ + "blobs/"@ + "abc"@ =~= "d/blobs/abc"@);
    }
    let row = Descriptor{digest:Some("abc"),storage:Some("d/blobs/abc"),
        length:Some(4),schema:Some("chrono-retained-blob/v1")};
    let found = shared_member(row,"d/",
        |k:&str| -> (n:Option<u64>) requires k@ == "abc"@, ensures n == Some(4), { Some(4) },
        |p:&str| -> (r:Result<(String,u64),String>) ensures r matches Ok((hash,n)) &&
            hash@ == "abc"@ && n == 4, { Ok(("abc".to_owned(),4)) });
    assert(found matches Ok(Some(s)) && s@ == "abc"@);
}

fn record_boundaries(shared:&std::collections::BTreeSet<String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(shared),
{
    use super::policy::gating::{OutputLine,send_output};
    let writer = |s:(),line:OutputLine| -> (r:Result<(),String>)
        ensures (line is Begin ==> (r matches Err(e) && e@ == "header"@)),
            (line is Receipt ==> (r matches Err(e) && e@ == "report"@)),
    {
        match line {
            OutputLine::Begin(_) => Err("header".to_owned()),
            OutputLine::Receipt(_) => Err("report".to_owned()),
            _ => Ok(()),
        }
    };
    let result = send_output((),shared,"dir/","raw",writer);
    assert(result matches Err(e) && e@ == if shared@.len() == 0 { "report"@ } else { "header"@ });
}

fn short_last_block(bytes:&[u8], n:usize)
    requires n < bytes.len(), n > 0,
{
    let count = super::policy::files::transfer_read(1,bytes,n,
        |p:&[u8]| -> (r:Result<(),String>) requires p@ == bytes@.take(n as int),
            ensures r.is_ok(), { Ok(()) },
        |p:&[u8]| -> () requires p@ == bytes@.take(n as int), {});
    assert(count matches Ok(Some(total)) && total == 1+n);
}

fn stream_delivery(raw:&[u8], total:u64) {
    use super::policy::files::transfer_block;
    let next = transfer_block(total,raw,
        |b:&[u8]| -> (r:Result<(),String>) requires b == raw && b.len() != 0,
            ensures r == Ok::<_,String>(()), { Ok(()) },
        |b:&[u8]| -> () requires b == raw && b.len() != 0, {});
    if raw.len() == 0 { assert(next == Ok::<_,String>(None)); }
    else if raw.len() as u64 > u64::MAX - total { assert(next matches Err(e) && e@ == "stream size overflow"@); }
    else { assert(next matches Ok(Some(n)) && n - total == raw.len()); }
    let failed = transfer_block(total,raw,
        |b:&[u8]| -> (r:Result<(),String>) requires b == raw && b.len() != 0,
            ensures r matches Err(e) && e@ == "write"@, { Err("write".to_owned()) },
        |_:&[u8]| -> () requires false, {});
    if raw.len() > 0 { assert(failed matches Err(e) && e@ == "write"@); }
}

fn regular_file_path(path:Result<bool,String>, descriptor:Result<bool,String>, original:Result<u64,String>) {
    use super::policy::files::regular_input;
    let result = regular_input(path,
        || -> (r:Result<u64,String>) requires path == Ok::<_,String>(true),
            ensures r == Ok::<u64,String>(17), { Ok(17) },
        |f:&u64| -> (r:Result<bool,String>) requires *f == 17,
            ensures r == descriptor, { descriptor },
        |f:u64| -> (r:Result<u64,String>) requires f == 17 && descriptor == Ok::<_,String>(true),
            ensures r == original, { original },
        || -> (p:String) requires path == Ok::<_,String>(false) || descriptor == Ok::<_,String>(false),
            ensures p@ == "event"@, { "event".to_owned() });
    assert(match path {
        Err(e) => result == Err::<u64,_>(e),
        Ok(false) => result matches Err(e) && e@ == "not a regular input file: "@ + "event"@,
        Ok(true) => match descriptor {
            Err(e) => result == Err::<u64,_>(e),
            Ok(false) => result matches Err(e) && e@ == "not a regular input file: "@ + "event"@,
            Ok(true) => result == original,
        },
    });
}

fn missing_and_invalid_binding(key:&str, value:String) {
    use super::policy::gating::{binding,binding_number};
    let empty = binding::<()>(key,Ok("".to_owned()));
    assert(empty matches Ok(s) && s@ == ""@);
    let absent = binding(key,Err(()));
    let missing = binding_number(key,absent,
        |_:String| -> Option<u64> requires false, { None });
    assert(missing matches Err(e) && e@ == "missing native job binding "@ + key@);
    let zero = binding_number(key,Ok(value),
        |s:String| -> (n:Option<u64>) requires s == value, ensures n == Some(0u64), { Some(0) });
    assert(zero matches Err(e) && e@ == "invalid native job binding "@ + key@);
    let max = binding_number(key,Ok("+18446744073709551615".to_owned()),
        |s:String| -> (n:Option<u64>) requires s@ == "+18446744073709551615"@,
            ensures n == Some(u64::MAX), { Some(u64::MAX) });
    assert(max == Ok::<_,String>(u64::MAX));
}

fn job_before_repository() {
    use super::policy::gating::checked_run;
    let wrong = checked_run(None,
        |k:&str| -> (out:Result<String,String>) requires k@ == "GITHUB_JOB"@,
            ensures out matches Ok(job) && job@ == "unit_ci"@, { Ok("unit_ci".to_owned()) },
        |_:&str| -> Result<u64,String> requires false, { Ok(0) });
    assert(wrong matches Err(e) && e@ == "native unit/aggregate job identity mismatch"@);
}

fn aggregate_identity() {
    use super::policy::gating::checked_run;
    let got = checked_run(None,
        |k:&str| -> (s:Result<String,String>) requires k@ == "GITHUB_JOB"@ || k@ == "GITHUB_REPOSITORY"@,
            ensures s matches Ok(text) && text@ == if k@ == "GITHUB_JOB"@ { "aggregate"@ } else { "owner/repo"@ },
        { if k == "GITHUB_JOB" { Ok("aggregate".to_owned()) } else { Ok("owner/repo".to_owned()) } },
        |k:&str| -> (id:Result<u64,String>) requires k@ == "GITHUB_RUN_ID"@ || k@ == "GITHUB_RUN_ATTEMPT"@,
            ensures id == Ok::<u64,String>(if k@ == "GITHUB_RUN_ID"@ { 41 } else { 2 }),
        { if k == "GITHUB_RUN_ID" { Ok(41) } else { Ok(2) } });
    assert(got matches Ok(run) && run.job@ == "aggregate"@ && run.repository@ == "owner/repo"@
        && run.run_id == 41 && run.run_attempt == 2);
}

fn publication_requires_origin() {
    use super::policy::gating::publication;
    let absent = publication::<u8>("pull_request",None);
    let configured = publication::<u8>("pull_request",Some(None));
    let active = publication("pull_request",Some(Some(&1u8)));
    let push = publication("push",Some(Some(&1u8)));
    assert(!absent && !configured && active && !push);
}

fn original_attempt(d:&super::policy::gating::Detection)
    requires d.schema@ == "chrono-ci-detection/v2"@, d.worktree_observation is None,
        d.repository@ == "owner/repo"@, d.run_id == 41,
{
    use super::policy::gating::detector_run;
    let active = detector_run(d,false,
        |k:&str| -> (s:Result<String,String>) requires k@ == "GITHUB_REPOSITORY"@,
            ensures s matches Ok(t) && t@ == "owner/repo"@, { Ok("owner/repo".to_owned()) },
        |k:&str| -> (n:Result<u64,String>) requires k@ == "GITHUB_RUN_ID"@ ||
                (d.run_attempt != 0 && k@ == "GITHUB_RUN_ATTEMPT"@),
            ensures n == Ok::<u64,String>(if k@ == "GITHUB_RUN_ID"@ { 41 } else { 2 }),
        { if k == "GITHUB_RUN_ID" { Ok(41) } else { Ok(2) } });
    assert(active == Ok::<_,String>(d.run_attempt == 1 || d.run_attempt == 2));
}

fn wrong_origin_precedes_repository(d:&super::policy::gating::Detection)
    requires d.worktree_observation is None,
{
    let refused = super::policy::gating::detector_run(d,true,
        |_:&str| -> Result<String,String> requires false, { Ok(String::new()) },
        |_:&str| -> Result<u64,String> requires false, { Ok(0) });
    assert(refused == Ok::<_,String>(false));
}

fn profile_before_workflow(d:&super::policy::gating::Detection)
    requires d.provider_sha256@ == "fixed"@,
{
    let verdict = super::policy::gating::detector_files(d,"provider","profile","workflow",
        |p:&str| -> (r:Result<String,String>) requires p@ == "provider"@ || p@ == "profile"@,
            ensures if p@ == "provider"@ { r matches Ok(s) && s@ == "fixed"@ }
            else { r matches Err(e) && e@ == "read profile"@ },
            { if p == "provider" { Ok("fixed".to_owned()) } else { Err("read profile".to_owned()) } });
    assert(verdict matches Err(e) && e@ == "read profile"@);
}

fn adjacent_unit_names(required:&[String], a:&str, b:&str)
    requires required.len() == 2, required@[0]@ == a@, required@[1]@ == b@,
        a.spec_bytes().len() == b.spec_bytes().len() == 1,
{
    use super::policy::gating::{strict_units,ordered_at};
    let ok = strict_units(required);
    proof {
        if b.spec_bytes()[0] > a.spec_bytes()[0] {
            assert(ordered_at(required@,1));
            assert(ok);
        } else {
            assert(!ordered_at(required@,1));
            assert(!ok);
        }
    }
}

fn absent_pull_head(d:&super::policy::gating::Detection, units:&std::collections::BTreeMap<String,u8>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
{
    use super::policy::gating::{checked_detection, Detection};
    let never = |_:&Detection| -> Result<bool,String> requires false, { Ok(true) };
    let got = checked_detection(d,"pull_request",Some("push"),None,"revision",units,never,
        || -> Result<String,String> requires false, { Ok(String::new()) },never,
        |_:&Detection| -> Result<(),String> requires false, { Ok(()) });
    assert(got matches Err(e) && e@ == "gated native event has no candidate"@);
}

fn original_is_last(d:&super::policy::gating::Detection, units:&std::collections::BTreeMap<String,u8>,
    head:&str, response:Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        d.event@ == "push"@, d.candidate@ == head@, d.workflow_source_revision@ == head@,
        d.event_head@ == head@, d.required_units.len() == 0, d.event_sha256@ == "fixed"@,
        d.initial, d.base is None, super::policy::object_id(head.spec_bytes()),
{
    use super::policy::gating::{checked_detection, Detection};
    let pass = |row:&Detection| -> (r:Result<bool,String>) requires row == d,
        ensures r == Ok::<_,String>(true), { Ok(true) };
    let got = checked_detection(d,"push",Some(head),None,head,units,pass,
        || -> (s:Result<String,String>) ensures s matches Ok(t) && t@ == "fixed"@, { Ok("fixed".to_owned()) },
        pass,|row:&Detection| -> (r:Result<(),String>) requires row == d, ensures r == response, { response });
    assert(got == response);
}

fn mismatch_stops_before_payload(d:&super::policy::gating::Detection, units:&std::collections::BTreeMap<String,u8>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
{
    use super::policy::gating::{checked_detection, Detection};
    let got = checked_detection(d,"push",Some("head"),None,"head",units,
        |row:&Detection| -> (r:Result<bool,String>) requires row == d,
            ensures r == Ok::<_,String>(false), { Ok(false) },
        || -> Result<String,String> requires false, { Ok(String::new()) },
        |_:&Detection| -> Result<bool,String> requires false, { Ok(true) },
        |_:&Detection| -> Result<(),String> requires false, { Ok(()) });
    assert(got matches Err(e) && e@ == "detector repository/run/attempt/event/source/profile binding mismatch"@);
}

fn exact_context(path:&str, digest:&str, semantic:&str, raw:&[u8], other:&str, receipt:Result<u8,String>)
    requires other@ != path@, other@ != digest@, other@ != semantic@,
{
    use super::policy::check_inputs::unit_context;
    let correct = (Some(path),Some(digest),Some(semantic));
    let retained = unit_context(correct,path,digest,semantic,raw,
        |input:&[u8]| -> (r:Result<u8,String>) requires input@ == raw@,
            ensures r == receipt, { receipt });
    assert(retained == receipt);
    let never = |_:&[u8]| -> Result<u8,String> requires false, { Ok(0) };
    let moved = unit_context(correct,other,digest,semantic,raw,never);
    let changed = unit_context(correct,path,other,semantic,raw,never);
    let decoded = unit_context(correct,path,digest,other,raw,never);
    let missing = unit_context((Some(path),None,Some(semantic)),path,digest,semantic,raw,never);
    assert(moved is Err && changed is Err && decoded is Err);
    assert(missing matches Err(e) && e@ == "full context differs from prepared unit or collection input"@);
}

fn separate_revisions(head:&str, revision:&str, path:&str, data:&Vec<u8>, other:&Vec<u8>)
    requires head@ != revision@,
{
    use super::policy::gating::renderer_input;
    let same = renderer_input(head,head,path,
        |c:&str,p:&str| -> (r:Result<Vec<u8>,String>) requires c == head && p == path,
            ensures r matches Ok(v) && v@ == data@, { Ok(data.clone()) });
    assert(same matches Ok(v) && v@ == data@);
    let first = renderer_input(head,revision,path,
        |c:&str,p:&str| -> (r:Result<Vec<u8>,String>) requires c == head && p == path,
            ensures r matches Err(e) && e@ == "first"@, { Err("first".to_owned()) });
    assert(first matches Err(e) && e@ == "first"@);
    let compare = renderer_input(head,revision,path,
        |c:&str,p:&str| -> (r:Result<Vec<u8>,String>) requires (c == head || c == revision) && p == path,
            ensures r matches Ok(v) && v@ == (if c == head { data@ } else { other@ }),
            { if c == head { Ok(data.clone()) } else { Ok(other.clone()) } });
    assert(if data@ == other@ { compare matches Ok(v) && v@ == data@ }
        else { compare matches Err(e) && e@ == "detector workflow revision differs from candidate lock: "@ + path@ });
    let failed = renderer_input(head,revision,path,
        |c:&str,p:&str| -> (r:Result<Vec<u8>,String>) requires (c == head || c == revision) && p == path,
            ensures if c == head { r is Ok } else { r matches Err(e) && e@ == "revision"@ },
            { if c == head { Ok(data.clone()) } else { Err("revision".to_owned()) } });
    assert(failed matches Err(e) && e@ == "revision"@);
}

fn native_request_fields(profile:&str, host:&str, other:&str)
    requires other@ != profile@, other@ != host@,
{
    use super::policy::check_inputs::unit_request;
    let schema = "chrono-github-ci/v4";
    let request = unit_request(schema,profile,Some(host),profile,host);
    assert(request is Ok);
    let missing = unit_request(schema,profile,None,profile,host);
    assert(missing matches Err(e) && e@ == "native short source/profile/facts binding mismatch"@);
    let request = unit_request(schema,profile,Some(host),other,host);
    assert(request is Err);
    let request = unit_request(schema,profile,Some(host),profile,other);
    assert(request is Err);
    proof { reveal_strlit("chrono-github-ci/v4"); reveal_strlit("chrono-github-ci/v3"); }
    let request = unit_request("chrono-github-ci/v3",profile,Some(host),profile,host);
    assert(request is Err);
}

fn fixed_read_failures(head:&str, input:&str) {
    use super::policy::units::{fixed_file,InputCheck};
    let first = fixed_file(head,input,InputCheck::Detector,
        &|c:&str,p:&str| -> (r:Result<String,String>) requires c == head && p == input,
            ensures r matches Err(e) && e@ == "git"@, { Err("git".to_owned()) },
        &|_:&str| -> Result<Vec<u8>,String> requires false, { Ok(Vec::new()) });
    assert(first matches Err(e) && e@ == "git"@);
    let second = fixed_file(head,input,InputCheck::Provider,
        &|_:&str,_:&str| -> (r:Result<String,String>) ensures r is Ok, { Ok(String::new()) },
        &|p:&str| -> (r:Result<Vec<u8>,String>) requires p == input,
            ensures r matches Err(e) && e@ == "checkout"@, { Err("checkout".to_owned()) });
    assert(second matches Err(e) && e@ == "checkout"@);
}

fn revision_source(revision:&str, path:&str, text:&str, bytes:&Vec<u8>) {
    use super::policy::units::{fixed_file,InputCheck};
    let out = fixed_file(revision,path,InputCheck::Revision,
        &|c:&str,p:&str| -> (r:Result<String,String>) requires c == revision && p == path,
            ensures r matches Ok(s) && s@ == text@, { Ok(text.to_owned()) },
        &|p:&str| -> (r:Result<Vec<u8>,String>) requires p == path,
            ensures r matches Ok(v) && v@ == bytes@, { Ok(bytes.clone()) });
    proof {
        if text.spec_bytes() == bytes@ {
            assert(out matches Ok(source) && source@ == text@);
        } else {
            assert(out matches Err(e) && e@ == "detector executed a different workflow source"@);
        }
    }
}

fn candidate_first_error(candidate:&str) {
    use super::policy::units::{candidate_inputs,CandidateInputs};
    let git = |c:&str,p:&str| -> (r:Result<String,String>)
        requires c == candidate && p@ == "provider"@,
        ensures r matches Err(e) && e@ == p@,
        { Err(p.to_owned()) };
    let out = candidate_inputs(candidate,"provider","profile","workflow",CandidateInputs::Job(Some("lock")),
        git,|_:&str| -> Result<Vec<u8>,String> requires false, { Ok(Vec::new()) });
    assert(out matches Err(e) && e@ == "provider"@);
}

fn locked_and_unlocked_jobs(candidate:&str) {
    use super::policy::units::{candidate_inputs,CandidateInputs};
    proof {
        reveal_strlit(""); reveal_strlit("p"); reveal_strlit("c"); reveal_strlit("w"); reveal_strlit("l");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && "".spec_bytes().len() == 0);
    }
    let git = |c:&str,p:&str| -> (r:Result<String,String>) requires c == candidate,
        ensures if p@ == "l"@ { r matches Err(e) && e@ == "lock"@ }
            else { r matches Ok(text) && text@ == ""@ },
        { if p == "l" { Err("lock".to_owned()) } else { Ok("".to_owned()) } };
    let read = |p:&str| -> (r:Result<Vec<u8>,String>) requires p@ != "l"@,
        ensures r matches Ok(b) && b@ == vstd::utf8::encode_utf8(""@),
        {
            proof { assert(vstd::utf8::encode_utf8(""@) =~= Seq::<u8>::empty()); }
            Ok(Vec::new())
        };
    let locked = candidate_inputs(candidate,"p","c","w",CandidateInputs::Job(Some("l")),git,read);
    assert(locked matches Err(e) && e@ == "lock"@);
    let unlocked = candidate_inputs(candidate,"p","c","w",CandidateInputs::Job(None),git,read);
    assert(unlocked is Ok);
    let detector = candidate_inputs(candidate,"p","c","w",CandidateInputs::Detector,git,read);
    assert(detector is Ok);
}

fn confirmed_pins(error:String, id:u8, observed:Result<u8,String>) {
    use super::policy::units::job_pins;
    let no_full = || -> Result<u8,String> requires false, { Ok(0) };
    let no_judge = |_:u8| -> Result<u8,String> requires false, { Ok(0) };
    let aborted = job_pins(Err(error),Some(id),no_judge,no_full);
    assert(aborted == Err::<u8,String>(error));
    let one = job_pins(Ok(()),Some(id),|j:u8| -> (r:Result<u8,String>) requires j == id,
        ensures r == Ok::<u8,String>(id), { Ok(j) },no_full);
    assert(one == Ok::<u8,String>(id));
    let full = job_pins(Ok(()),None,no_judge,
        || -> (r:Result<u8,String>) ensures r == observed, { observed });
    assert(full == observed);
}

fn context_scope<'a>(unit:&str, collection:&'a String, target:&'a String) {
    use super::policy::units::context_path;
    let all = context_path(None,collection,|_:&str| -> &'a String requires false, { target });
    assert(all == collection);
    let path = context_path(Some(unit),collection,|id:&str| -> (r:&'a String)
        requires id == unit, ensures r == target, { target });
    assert(path == target);
}

fn round_dispatch(base:&str, candidate:&str, reply:Result<u8,String>) {
    use super::policy::units::automatic_round;
    proof { reveal_strlit("push"); reveal_strlit("pull_request"); reveal_strlit("other"); }
    let no_push = |_:&str,_:&str| -> u8 requires false, { 0 };
    let no_pull = |_:&str,_:&str| -> Result<u8,String> requires false, { Ok(0) };
    let absent = automatic_round("other",None,candidate,no_push,no_pull);
    assert(absent matches Err(e) && e@ == "full automatic round requires a base"@);
    let unsupported = automatic_round("other",Some(base),candidate,no_push,no_pull);
    assert(unsupported matches Err(e) && e@ == "unsupported automatic context event"@);
    let push = automatic_round("push",Some(base),candidate,
        |b:&str,c:&str| -> (r:u8) requires b == base && c == candidate, ensures r == 7, { 7 },no_pull);
    assert(push == Ok::<u8,String>(7));
    let pull = automatic_round("pull_request",Some(base),candidate,no_push,
        |b:&str,c:&str| -> (r:Result<u8,String>) requires b == base && c == candidate,
            ensures r == reply, { reply });
    assert(pull == reply);
}

fn context_failure(path:&str, raw:Vec<u8>, error:String) {
    use super::policy::units::context_bytes;
    let no_read = |_:&str| -> Result<Vec<u8>,String> requires false, { Ok(Vec::new()) };
    let stopped = context_bytes(path,Err("render".to_owned()),
        |_:&str,_:Vec<u8>| -> Result<(),String> requires false, { Ok(()) },no_read);
    assert(stopped matches Err(e) && e@ == "render"@);
    let failed = context_bytes(path,Ok(Some(raw)),
        |p:&str,v:Vec<u8>| -> (r:Result<(),String>) requires p == path && v == raw,
            ensures r == Err::<(),String>(error), { Err(error) },no_read);
    assert(failed == Err::<_,String>(error));
}

fn context_readback(path:&str, raw:Vec<u8>, actual:Result<Vec<u8>,String>) {
    use super::policy::units::context_bytes;
    let read = |p:&str| -> (r:Result<Vec<u8>,String>) requires p == path, ensures r == actual, { actual };
    let out = context_bytes(path,Ok(Some(raw)),
        |p:&str,v:Vec<u8>| -> (r:Result<(),String>) requires p == path && v == raw,
            ensures r is Ok, { Ok(()) },read);
    assert(out == actual);
    let direct = context_bytes(path,Ok(None),
        |_:&str,_:Vec<u8>| -> Result<(),String> requires false, { Ok(()) },
        |p:&str| -> (r:Result<Vec<u8>,String>) requires p == path, ensures r is Err, { Err(String::new()) });
    assert(direct is Err);
}

fn oversize_before_destination(expected:&str)
    requires expected.spec_bytes().len() == 500_001,
{
    use super::policy::single_projection::{check_output,OutputRead};
    let path = ".github/workflows/";
    let out = check_output(path,expected,"owned",
        |_:&str| -> OutputRead requires false, { Ok(Ok(None)) },
        |p:&str,n:usize| -> (r:String) requires p@ == path@ && n == 500_001,
            ensures r@ == "size"@, { "size".to_owned() });
    assert(out matches Err(e) && e@ == "size"@);
    // The same byte count is legal for an action outside workflows.
    proof {
        reveal_strlit("action.yml"); reveal_strlit(".github/workflows/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("action.yml") && vstd::string::is_ascii(".github/workflows/"));
        assert("action.yml".spec_bytes().len() < ".github/workflows/".spec_bytes().len());
    }
    let action = check_output("action.yml",expected,"owned",
        |p:&str| -> (r:OutputRead) requires p@ == "action.yml"@,
            ensures r matches Ok(Ok(None)), { Ok(Ok(None)) },
        |_:&str,_:usize| -> String requires false, { String::new() });
    assert(action == Ok::<bool,String>(false));
}

fn destination_observations(error:String) {
    use super::policy::single_projection::{check_output,OutputRead};
    proof {
        reveal_strlit(""); reveal_strlit("owned");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("owned"));
        assert("".spec_bytes().len() == 0 && "owned".spec_bytes().len() == 5);
    }
    let limit = |_:&str,_:usize| -> String requires false, { String::new() };
    let io = check_output("wf","","owned",
        |p:&str| -> (r:OutputRead) requires p@ == "wf"@, ensures r == Err::<_,String>(error),
            { Err(error) },limit);
    assert(io == Err::<bool,String>(error));
    let missing = check_output("wf","","owned",
        |_:&str| -> (r:OutputRead) ensures r matches Ok(Ok(None)), { Ok(Ok(None)) },limit);
    assert(missing == Ok::<bool,String>(false));
    let invalid = check_output("wf","","owned",
        |_:&str| -> (r:OutputRead) ensures r matches Ok(Err(_)), { Ok(Err(())) },limit);
    assert(invalid matches Err(e) && e@ == "owned output is not UTF-8"@);
    let manual = check_output("wf","","owned",
        |_:&str| -> (r:OutputRead) ensures r matches Ok(Ok(Some(s))) && s@ == ""@,
            { Ok(Ok(Some("".to_owned()))) },limit);
    assert(manual matches Err(e) && e@ == "unowned workflow collision: "@ + "wf"@);
}

fn projection_routes() {
    use super::policy::single_projection::projection_kind;
    proof {
        reveal_strlit("chrono-github-units/v1"); reveal_strlit("chrono-github-units/v2");
        reveal_strlit("chrono-github-release/v1"); reveal_strlit("chrono-github-release/v2");
        reveal_strlit("chrono-github-cache-actions/v1"); reveal_strlit("chrono-github-full-ci/v2");
        reveal_strlit("chrono-github-release/v3");
    }
    let units = projection_kind(Some("chrono-github-units/v1"));
    let multi = projection_kind(Some("chrono-github-units/v2"));
    let release = projection_kind(Some("chrono-github-release/v1"));
    let delivery = projection_kind(Some("chrono-github-release/v2"));
    let cache = projection_kind(Some("chrono-github-cache-actions/v1"));
    let full = projection_kind(Some("chrono-github-full-ci/v2"));
    let other = projection_kind(Some("chrono-github-release/v3"));
    let absent = projection_kind(None);
    assert(units is Units && multi is Units && release is Release && delivery is Release);
    assert(cache is CacheAction && full is Full && other is Check && absent is Check);
}

fn release_keys() {
    use super::policy::release_projection::{dependency_fields,no_dependencies};
    let v1 = Some("chrono-github-release/v1");
    let root = 0u8;
    let jobs = [1u8,2u8];
    proof {
        reveal_strlit("chrono-github-release/v1"); reveal_strlit("chrono-github-release/v2");
    }
    let rows:&[u8] = &jobs;
    let read = |_:&u8| -> (v:&[u8]) ensures v == rows, { rows };
    let skip = |_:&u8| -> &[u8] requires false, { rows };
    let present = |row:&u8,key:&str| -> (seen:bool)
        ensures seen == (*row == 2 && key@ == "needs"@),
        { *row == 2 && str::eq(key,"needs") };
    let later = dependency_fields(v1,&root,present,read);
    proof {
        assert(rows@[1] == 2);
        assert(!present.ensures((&rows@[1],"needs"),false));
        assert(!no_dependencies(&rows@[1],present));
    }
    assert(later matches Err(e) && e@ == "release dependency fields require v2"@);
    let top = dependency_fields(v1,&root,
        |row:&u8,key:&str| -> (seen:bool)
            ensures seen == (*row == 0 && key@ == "download_artifact_action"@),
            { *row == 0 && str::eq(key,"download_artifact_action") },skip);
    assert(top is Err);
    let clean = dependency_fields(v1,&root,
        |_:&u8,_:&str| -> (seen:bool) ensures !seen, { false },read);
    assert(clean is Ok);
    let v2 = dependency_fields(Some("chrono-github-release/v2"),&root,
        |_:&u8,_:&str| -> bool requires false, { true },skip);
    assert(v2 is Ok);
}

fn single_workflow_modes(path:&str,data:&[u8],full:bool,same:bool) {
    use super::policy::single_projection::{Generation,publish_generation};
    let kind = if full { Generation::Full } else { Generation::Release };
    let result = publish_generation(kind,true,path,data,same,
        |_:&str,_:&[u8]| -> Result<(),String> requires false, { Ok(()) });
    if same { assert(result == Ok::<bool,String>(false)); }
    else if full { assert(result matches Err(e) && e@ == "generated full CI workflow drift: "@ + path@); }
    else { assert(result matches Err(e) && e@ == "generated release workflow drift: "@ + path@); }
    let kind = if full { Generation::Full } else { Generation::Release };
    let changed = publish_generation(kind,false,path,data,same,
        |p:&str,b:&[u8]| -> (r:Result<(),String>)
            requires !same && p == path && b == data, ensures r is Ok, { Ok(()) });
    assert(changed == Ok::<bool,String>(!same));
}

fn render_sequence(profile:String,cache:String,reply:Result<u8,String>) {
    use super::policy::units::checked_render;
    let stopped = checked_render(Err::<u8,_>(profile),
        || -> Result<(),String> requires false, { Ok(()) },
        || -> Result<u8,String> requires false, { Ok(0) });
    assert(stopped == Err::<u8,String>(profile));
    let refused = checked_render(Ok(1u8),
        || -> (r:Result<(),String>) ensures r == Err::<(),String>(cache), { Err(cache) },
        || -> Result<u8,String> requires false, { Ok(0) });
    assert(refused == Err::<u8,String>(cache));
    let rendered = checked_render(Ok(1u8),
        || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) },
        || -> (r:Result<u8,String>) ensures r == reply, { reply });
    assert(rendered == reply);
}

fn fixed_reader_verifies(error:String) {
    use super::policy::units::{fixed_projection,WorkflowOutput};
    let out = fixed_projection(|verify:bool| -> (r:Result<Vec<WorkflowOutput>,String>)
        requires verify, ensures r == Err::<_,String>(error), { Err(error) });
    assert(out == Err::<(),String>(error));
    let pass = fixed_projection(|verify:bool| -> (r:Result<Vec<WorkflowOutput>,String>)
        requires verify, ensures r is Ok, { Ok(Vec::new()) });
    assert(pass is Ok);
}

fn queue_after_inspection(path:String,bytes:String,verify:bool,prior:Vec<(String,String)>,
    observed:Result<bool,String>) {
    use super::policy::units::{queue_output,WorkflowOutput};
    let row = (path,bytes);
    let out = queue_output(prior,Some(row),verify,
        |item:&WorkflowOutput| -> (r:Result<bool,String>)
            requires *item == row, ensures r == observed, { observed });
    assert(match observed {
        Err(e) => out == Err::<_,String>(e),
        Ok(true) => out == Ok::<_,String>(prior),
        Ok(false) if verify => out matches Err(e) && e@ == "generated unit workflow drift: "@ + path@,
        Ok(false) => out matches Ok(rows) && rows@ == prior@.push((path,bytes)),
    });
}

fn stopped_before_write(error:String) {
    use super::policy::units::{queue_output,publish_outputs,WorkflowOutput};
    let absent = queue_output(Vec::new(),None,false,
        |_:&WorkflowOutput| -> Result<bool,String> requires false, { Ok(false) });
    let no_write = |_:&WorkflowOutput| -> Result<(),String> requires false, { Ok(()) };
    let missing = publish_outputs(absent,no_write);
    assert(missing matches Err(e) && e@ == "projection output missing"@);
    let stopped = publish_outputs(Err(error),no_write);
    assert(stopped == Err::<bool,String>(error));
    let unchanged = publish_outputs(Ok(Vec::new()),no_write);
    assert(unchanged == Ok::<bool,String>(false));
}

fn first_write_error() {
    use super::policy::units::{publish_outputs,WorkflowOutput,wrote};
    proof { reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("c"); }
    let rows = vec![("a".to_owned(),String::new()), ("b".to_owned(),String::new()),
        ("c".to_owned(),String::new())];
    let write = |row:&WorkflowOutput| -> (r:Result<(),String>)
        ensures if row.0@ == "a"@ { r is Ok } else { r matches Err(e) && e@ == row.0@ },
        { if str::eq(row.0.as_str(),"a") { Ok(()) } else { Err(row.0.clone()) } };
    let out = publish_outputs(Ok(rows),write);
    assert(!wrote(rows@[1],write));
    assert(out matches Err(e) && e@ == "b"@);
}

fn complete_write(row:(String,String)) {
    use super::policy::units::{publish_outputs,WorkflowOutput};
    let out = publish_outputs(Ok(vec![row]),|item:&WorkflowOutput| -> (r:Result<(),String>)
        requires *item == row, ensures r is Ok, { Ok(()) });
    assert(out == Ok::<bool,String>(true));
}

fn no_event_after_upload_error(error:String, selection:&super::policy::profile_selection::Selection,
    gather:&super::policy::units::Gather) {
    let out = super::policy::check_inputs::unit_event(Err::<u8,_>(error),selection,gather,
        || -> Result<(),String> requires false, { Ok(()) },
        || -> Result<u8,String> requires false, { Ok(0) },
        |_:Option<&str>| -> Result<u8,String> requires false, { Ok(0) });
    assert(out is Err && out->Err_0 == error);
}

fn aggregate_input_errors(raw:String, error:String) {
    use super::policy::check_inputs::aggregate_ready;
    let absent = aggregate_ready(None,
        |_:&str| -> Result<u8,String> requires false, { Ok(0) },
        |_:&u8| -> Option<&str> requires false, { None });
    assert(absent matches Err(e) && e@ == "aggregate needs missing"@);
    let invalid = aggregate_ready(Some(raw),
        |s:&str| -> (out:Result<u8,String>) requires s@ == raw@, ensures out == Err::<u8,String>(error),
            { Err(error) },
        |_:&u8| -> Option<&str> requires false, { None });
    assert(invalid == Err::<(),String>(error));
}

fn aggregate_result(status:Option<&'static str>) {
    let ready = super::policy::check_inputs::aggregate_ready(Some("needs".to_owned()),
        |s:&str| -> (out:Result<u8,String>) requires s@ == "needs"@, ensures out == Ok::<u8,String>(7),
            { Ok(7) },
        |v:&u8| -> (out:Option<&str>) requires *v == 7, ensures out == status, { status });
    assert(match status {
        Some(s) if s@ == "success"@ => ready is Ok,
        _ => ready matches Err(e) && e@ == "change detection did not succeed"@,
    });
}

fn stopped_collection(gather:&super::policy::units::Gather, error:String) {
    use super::policy::profile_selection::Selection;
    let out = super::policy::check_inputs::unit_event(Ok(1u8),&Selection::Collect,gather,
        || -> (r:Result<(),String>) ensures r == Err::<(),String>(error), { Err(error) },
        || -> Result<u8,String> requires false, { Ok(0) },
        |_:Option<&str>| -> Result<u8,String> requires false, { Ok(0) });
    assert(out is Err && out->Err_0 == error);
}

fn bare_check_event(gather:&super::policy::units::Gather, reply:Result<u8,String>) {
    use super::policy::{profile_selection::Selection, units::{Scope,bare_event}};
    let out = super::policy::check_inputs::unit_event(Ok(9u8),&Selection::All,gather,
        || -> Result<(),String> requires false, { Ok(()) },
        || -> (r:Result<u8,String>) ensures r == reply, {
            bare_event(|id:Option<&str>,scope:Option<Scope>| -> (r:Result<u8,String>)
                requires id is None && scope is None, ensures r == reply, { reply })
        },
        |_:Option<&str>| -> Result<u8,String> requires false, { Ok(0) });
    assert(match reply {
        Ok(v) => out == Ok::<_,String>((9u8,v,None)),
        Err(e) => out is Err && out->Err_0 == e,
    });
}

fn collection_event(gather:&super::policy::units::Gather, reply:Result<u8,String>) {
    use super::policy::{profile_selection::Selection, units::{Scope,job_event}};
    let out = super::policy::check_inputs::unit_event(Ok(7u8),&Selection::Collect,gather,
        || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) },
        || -> Result<u8,String> requires false, { Ok(0) },
        |id:Option<&str>| -> (r:Result<u8,String>) requires id is None, ensures r == reply, {
            job_event(id,gather,|key:Option<&str>,scope:Option<Scope>| -> (r:Result<u8,String>)
                requires key is None, scope matches Some(Scope::Collect{manifest:m}) && m@ == gather.manifest_path@,
                ensures r == reply, { reply })
        });
    assert(match reply {
        Ok(v) => out matches Ok((7,value,Some(Scope::Collect{manifest:m}))) &&
            value == v && m@ == gather.manifest_path@,
        Err(e) => out is Err && out->Err_0 == e,
    });
}

fn single_unit_event(gather:&super::policy::units::Gather, unit:String, reply:Result<u8,String>) {
    use super::policy::{profile_selection::Selection, units::{Scope,job_event}};
    let selection = Selection::Unit{unit};
    let out = super::policy::check_inputs::unit_event(Ok(3u8),&selection,gather,
        || -> Result<(),String> requires false, { Ok(()) },
        || -> Result<u8,String> requires false, { Ok(0) },
        |id:Option<&str>| -> (r:Result<u8,String>) requires id matches Some(s) && s@ == unit@,
            ensures r == reply, {
            job_event(id,gather,|key:Option<&str>,scope:Option<Scope>| -> (r:Result<u8,String>)
                requires key matches Some(s) && s@ == unit@,
                    scope matches Some(Scope::Unit{unit:name}) && name@ == unit@,
                ensures r == reply, { reply })
        });
    assert(match reply {
        Ok(v) => out matches Ok((3,value,Some(Scope::Unit{unit:name}))) &&
            value == v && name@ == unit@,
        Err(e) => out is Err && out->Err_0 == e,
    });
}

fn publication_stops_retention(selection:&super::policy::profile_selection::Selection,error:String) {
    let result = super::policy::check_inputs::published_event(Err(error),selection,
        || -> bool requires false, { true },
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(result == Err::<bool,String>(error));
}

fn collection_after_publication(registered:bool) {
    use super::policy::{profile_selection::Selection, check_inputs::published_event};
    let bare = published_event(Ok(()),&Selection::All,
        || -> (r:bool) ensures r == registered, { registered },
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(if registered {
        bare matches Err(e) && e@ == "native retained inputs require a unit or collection scope"@
    } else { bare == Ok::<bool,String>(false) });
    let collect = published_event(Ok(()),&Selection::Collect, || registered,
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(collect == Ok::<bool,String>(true));
}

fn capture_after_publication(registered:bool,unit:String,reply:Result<(),String>) {
    use super::policy::{profile_selection::Selection, check_inputs::published_event};
    let result = published_event(Ok(()),&Selection::Unit{unit},
        || -> (r:bool) ensures r == registered, { registered },
        |id:&str| -> (r:Result<(),String>) requires registered && id@ == unit@,
            ensures r == reply, { reply });
    assert(match reply {
        Err(e) if registered => result == Err::<bool,String>(e),
        _ => result == Ok::<bool,String>(false),
    });
}

fn selected_workflow(
    rows:&std::collections::BTreeMap<String,super::policy::units::Workflow>,
    key:&String, id:&str, other:&str,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(rows),
        vstd::std_specs::btree::borrowed_key_ordering_matches::<String,str>(),
        vstd::laws_cmp::obeys_cmp::<&str>(),
        rows@.dom() == set![*key], id@ == key@, other@ != id@,
{
    use super::policy::units::apply_workflow;
    let mut name = "collection".to_owned();
    let mut runs = "macos".to_owned();
    let mut timeout = 45u32;
    let mut steps = vec!["base".to_owned()];
    let mut context = "event".to_owned();
    let mut dir = "reports".to_owned();
    let all = apply_workflow(rows,None,&mut name,&mut runs,&mut timeout,&mut steps,&mut context,&mut dir);
    assert(all is Ok);
    let miss = apply_workflow(rows,Some(other),&mut name,&mut runs,&mut timeout,&mut steps,&mut context,&mut dir);
    assert(miss matches Err(e) && e@ == "unregistered workflow unit"@);
    assert(name@ == "collection"@ && runs@ == "macos"@ && timeout == 45);
    assert(steps.len() == 1 && steps@[0]@ == "base"@ && context@ == "event"@ && dir@ == "reports"@);
    let hit = apply_workflow(rows,Some(id),&mut name,&mut runs,&mut timeout,&mut steps,&mut context,&mut dir);
    proof {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert(rows@.contains_key(*key));
        assert(super::policy::selected_jobs::key_texts(rows@).contains(key@));
        assert(super::policy::selected_jobs::key_texts(rows@).contains(id@));
        assert(hit is Ok);
        let job = rows@[*key];
        assert(name@ == job.name@ && runs@ == job.runs_on@ && timeout == job.timeout_minutes);
        assert(steps.deep_view() == job.bootstrap.deep_view());
        assert(context@ == job.context_path@ && dir@ == job.artifact_directory@);
    }
}

fn declared_job_scope(id:&str, gather:&super::policy::units::Gather) {
    use super::policy::units::Scope;
    let unit = Scope::for_job(Some(id),gather);
    let collect = Scope::for_job(None,gather);
    assert(unit matches Scope::Unit{unit:u} && u@ == id@);
    assert(collect matches Scope::Collect{manifest:m} && m@ == gather.manifest_path@);
    let one = Scope::short_argv(&Some(unit));
    let all = Scope::short_argv(&Some(collect));
    assert(one.len() == 2 && one@[0]@ == "--unit"@ && one@[1]@ == id@);
    assert(all.len() == 1 && all@[0]@ == "--collect"@);
}

fn lookup_before_upload(error:String, source:&str, digest:&str, dir:&str) {
    use super::policy::check_inputs::unit_upload;
    let missing = unit_upload(Err::<u8,_>(error),Some((source,digest,dir)),source,
        || -> String requires false, { String::new() },
        |_:&u8| -> &str requires false, { "" });
    assert(missing == Err::<u8,_>(error));
    let absent = unit_upload(Ok(1u8),None,source,
        || -> String requires false, { String::new() },
        |_:&u8| -> &str requires false, { "" });
    assert(absent matches Err(e) && e@ == "unit producer/upload contract mismatch"@);
}

fn binding_order(source:&str, digest:&str, dir:&str, job:u8) {
    use super::policy::check_inputs::unit_upload;
    let bound = unit_upload(Ok(job),Some((source,digest,dir)),"provider",
        || -> (s:String) requires source@ == "provider"@, ensures s@ == "bytes"@,
            { "bytes".to_owned() },
        |v:&u8| -> (s:&str) requires *v == job && source@ == "provider"@ && digest@ == "bytes"@,
            ensures s@ == "unit/"@, { "unit/" });
    if source == "provider" && digest == "bytes" && dir == "unit/" {
        assert(bound == Ok::<_,String>(job));
    } else {
        assert(bound matches Err(e) && e@ == "unit producer/upload contract mismatch"@);
    }
}

fn tool_fields_must_coincide() {
    use super::policy::full_profile::has_tool;
    let split = [(Some("git"),Some("other")), (Some("other"),Some("program"))];
    let joined = [(None,None), (Some("git"),Some("program"))];
    let bad = has_tool(&split,"git","program");
    let good = has_tool(&joined,"git","program");
    assert(!bad);
    assert(good);
}

fn retained_error_precedes_later_writes<'a>(observed:&'a u8,stdout:&'a [u8],stderr:&'a [u8],failed:bool)
    requires stdout.len() == 1, stderr.len() == 2,
{
    use super::policy::native_inputs::deliver_command;
    let evaluate = |p:&u8,x:Option<u8>| -> (v:(Result<(),String>,&'a [u8],&'a [u8]))
        requires p == observed, x == Some(8u8),
        ensures v.1 == stdout && v.2 == stderr,
            if failed { v.0 matches Err(e) && e@ == "exit"@ } else { v.0 is Ok },
        { (if failed { Err("exit".to_owned()) } else { Ok(()) },stdout,stderr) };
    let write = |_:&str,data:&[u8]| -> (r:Result<(),String>)
        ensures if data.len() == 1 { r is Ok } else if data.len() == 2 {
            r matches Err(e) && e@ == "stderr"@
        } else { r matches Err(e) && e@ == "report"@ },
        {
            if data.len() == 1 { Ok(()) }
            else if data.len() == 2 { Err("stderr".to_owned()) }
            else { Err("report".to_owned()) }
        };
    let outcome = deliver_command(Ok(observed),&[],Some(8u8),"dir/","capture",evaluate,write,
        |_:&u8,_:&str,_:&str| -> Result<Vec<u8>,String> { Ok(Vec::new()) },
        |_:&[String],_:&String| -> Result<Vec<u8>,String> { Ok(Vec::new()) });
    if failed {
        assert(outcome matches Err(e) && e@ == "E_NATIVE_INPUTS: "@ + "capture"@ + ": "@
            + "exit"@ + "; receipt: "@ + "stderr"@);
    } else {
        assert(outcome matches Err(e) && e@ == "stderr"@);
    }
}

fn observation_error_keeps_argv_and_first_error(args:&[String],first:&String,refused:bool) {
    use super::policy::native_inputs::deliver_command;
    let encode = |argv:&[String],e:&String| -> (r:Result<Vec<u8>,String>)
        requires argv == args, e == first,
        ensures r matches Ok(v) && v.len() == 0,
        { Ok(Vec::new()) };
    let write = |file:&str,data:&[u8]| -> (r:Result<(),String>)
        requires file@ == "dir/"@ + "capture"@ + ".json"@,
        ensures if refused && data.len() == 0 { r matches Err(e) && e@ == "write"@ } else { r is Ok },
        { if refused && data.len() == 0 { Err("write".to_owned()) } else { Ok(()) } };
    let outcome = deliver_command(Err(first),args,None,"dir/","capture",
        |_:&u8,_:Option<u8>| -> (Result<(),String>,&[u8],&[u8]) { (Ok(()),b"",b"") },
        write, |_:&u8,_:&str,_:&str| -> Result<Vec<u8>,String> { Ok(Vec::new()) },encode);
    if refused {
        assert(outcome matches Err(e) && e@ == first@ + "; "@ + "capture"@ + " receipt: "@ + "write"@);
    } else {
        assert(outcome matches Err(e) && e@ == "E_NATIVE_INPUTS: "@ + "capture"@ + ": "@
            + first@ + "; receipt "@ + ("dir/"@ + "capture"@ + ".json"@));
    }
}

fn bad_configuration_before_decode(path:&str) {
    use super::policy::full_profile::fixed_config;
    let read = |_:&str| -> (r:Result<Vec<u8>,String>)
        ensures r matches Ok(v) && v.len() == 0, { Ok(Vec::new()) };
    let hash = |v:&Vec<u8>| -> (h:String)
        ensures v.len() == 0 ==> h@ == "actual"@, { "actual".to_string() };
    let decode = |_:&Vec<u8>| -> (r:Result<(),String>)
        ensures r matches Err(e) && e@ == "parse"@, { Err("parse".to_string()) };
    let r = fixed_config(path,Some("declared"),read,hash,decode);
    assert(r matches Err(e) && e@ == "native unit configuration digest differs from its fixed candidate"@);
}

fn duplicate_platform_path(entry:&str,platform:&str) {
    use super::policy::full_profile::*;
    let rows = vec![Some("cfg"),None,Some("cfg")];
    let s = Selection { fields:Some(4),schema:Some("chrono-registry-selection/v1"),
        path:Some(entry),platform:Some(platform),config:Some("cfg") };
    let valid = |_:&str| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let out = select_policy(true,entry,platform,Some("cfg"),Some("chrono-git-configs/v3"),
        false,None,Some(&rows),s,true,true,Some("cfg"),valid);
    proof { reveal_with_fuel(path_count,4); }
    assert(out matches Err(e) && e@ == "native base input selector differs from its platform"@);
}

fn original_pair_stops_on_base_error(sha:&str)
    requires super::policy::full_profile::identity_digest(Some(sha)),
{
    use super::policy::full_profile::*;
    let check = |s:u8,base:bool,oid:&str,entry:&str,platform:&str,snapshot:&u8|
        -> (r:Result<u8,String>)
        ensures if s == 0 && base && oid@ == "before"@ && entry@ == "root"@
            && platform@ == "linux"@ && *snapshot == 1 {
            r matches Err(e) && e@ == "base read"@
        } else { r matches Err(e) && e@ == "wrong endpoint"@ },
        {
            if s == 0 && base && oid == "before" && entry == "root" && platform == "linux" && *snapshot == 1 {
                Err("base read".to_string())
            } else { Err("wrong endpoint".to_string()) }
        };
    let a = Endpoint {oid:"before",snapshot:&1u8,commit:Some("before"),entry:Some("root")};
    let b = Endpoint {oid:"after",snapshot:&2u8,commit:None,entry:None};
    let out = check_pair(Some("linux"),Some(sha),"root",a,b,0u8,check);
    assert(out matches Err(e) && e@ == "base read"@);
}

fn candidate_policy_uses_its_own_commit() {
    use super::policy::full_profile::policy_digest;
    let read = |oid:&str,path:&str| -> (r:Result<u8,String>)
        ensures r == Ok::<u8,String>(if oid@ == "tip"@ && path@ == "selected"@ { 5u8 } else { 2u8 }),
        { Ok(if oid == "tip" && path == "selected" { 5u8 } else { 2u8 }) };
    let version = |p:&u8| -> (ok:bool) ensures ok == (*p == 5), { *p == 5 };
    let hash = |p:&u8| -> (r:Result<String,String>)
        ensures r matches Ok(s) && s@ == if *p == 5 { "five"@ } else { "other"@ },
        { Ok(if *p == 5 { "five" } else { "other" }.to_string()) };
    let out = policy_digest(false,"tip",2u8,Some("selected"),Some("five"),read,version,hash);
    assert(out is Ok);
}

fn full_judge_shape_before_set_and_fields<'a>(rows:&Vec<super::policy::full_profile::Judge<'a,u8>>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), rows.len() == 2,
        rows[0].version, rows[1].id is None,
{
    let out = super::policy::full_profile::judge_ids(Some(rows),false);
    assert(out matches Err(e) && e@ == "full judge ID"@);
}

fn full_judge_late_digest<'a>(rows:&Vec<super::policy::full_profile::Judge<'a,u8>>)
    requires vstd::laws_cmp::obeys_cmp::<&str>(), rows.len() == 7,
        forall|i:int| 0 <= i < 7 ==> #[trigger] rows[i].id is Some,
        super::policy::full_profile::seven(super::policy::full_profile::members(rows@,7)),
        rows[6].sha is None,
{
    use super::policy::full_profile::*;
    let out = judge_ids(Some(rows),true);
    assert(!valid_pin(rows[6],true));
    assert(out matches Err(e) && e@ == "full judge observation lacks digest"@);
}

fn full_judge_order_tail<'a>(first:&[(&'a str,&'a u8)],second:&[(&'a str,&'a u8)])
    requires first.len() == 7, second.len() == 7, first[6].0@ != second[6].0@,
{
    let same = super::policy::full_profile::same_order(first,second);
    assert(!same);
}

fn full_judge_stop_after_second<'a>(rows:&[(&'a str,&'a u8)])
    requires rows.len() == 3, *rows[0].1 == 1, *rows[1].1 == 2, *rows[2].1 == 3,
{
    use super::policy::full_profile::*;
    let bind = |s:u8,row:&u8| -> (res:Result<(u8,String),String>)
        ensures if s == 0 && *row == 1 { res matches Ok((next,_)) && next == 1 }
            else if s == 1 && *row == 2 { res matches Err(e) && e@ == "filemap"@ }
            else { res matches Err(e) && e@ == "wrong row"@ },
        {
            if s == 0 && *row == 1 { Ok((1,String::new())) }
            else if s == 1 && *row == 2 { Err("filemap".to_string()) }
            else { Err("wrong row".to_string()) }
        };
    let close = |_:u8| -> (r:Result<(),String>)
        ensures r matches Err(e) && e@ == "close"@, { Err("close".to_string()) };
    let out = bind_pins(0u8,rows,bind,close);
    proof {
        let (states,pins) = choose|states:Seq<u8>,pins:Seq<(&str,String)>|
            #[trigger] delivered(0u8,rows@,bind,states,pins)
            && if pins.len() < rows.len() {
                out matches Err(e) && bind.ensures((states.last(),rows@[pins.len() as int].1),Err(e))
            } else {
                match out {
                    Err(e) => close.ensures((states.last(),),Err(e)),
                    Ok(actual) => (exists|u:()| #[trigger] close.ensures((states.last(),),Ok(u))) && actual@ == pins,
                }
            };
        assert(delivered(0u8,rows@,bind,states,pins));
        if pins.len() > 0 {
            assert(pinned(states[0],rows@[0],bind,states[1],pins[0]));
            assert(states[1] == 1);
        }
        if pins.len() > 1 {
            assert(pinned(states[1],rows@[1],bind,states[2],pins[1]));
            assert(false);
        }
        assert(out matches Err(e) && e@ == "filemap"@);
    }
}

fn scoped_invalid_oid_stops_git(candidate:&str) {
    use super::policy::scoped::endpoints;
    proof {
        reveal_strlit("");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && "".spec_bytes().len() == 0);
    }
    let result = endpoints("",candidate,"7",
        |_:&str| -> Result<String,String> requires false, { Ok(String::new()) });
    assert(result matches Err(e) && e@ == "invalid scoped CI endpoint or run"@);
}

fn scoped_git_first_error(base:&str, candidate:&str)
    requires super::policy::object_id(base.spec_bytes()), super::policy::object_id(candidate.spec_bytes()),
        base@ != "HEAD"@,
{
    use super::policy::scoped::endpoints;
    let result = endpoints(base,candidate,"",
        |rev:&str| -> (r:Result<String,String>)
            requires rev@ == "HEAD"@ || rev == base,
            ensures if rev@ == "HEAD"@ { r matches Ok(v) && v@ == candidate@ }
                else { r matches Err(e) && e@ == "absent"@ },
        { if rev == "HEAD" { Ok(candidate.to_string()) } else { Err("absent".to_string()) } });
    assert(result matches Err(e) && e@ == "absent"@);
}

fn scoped_registration_prefix() {
    use super::policy::scoped::registration;
    proof {
        reveal_strlit("ci"); reveal_strlit("probe"); reveal_strlit("");
        reveal_strlit(".chrono-harness/state/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("ci") && vstd::string::is_ascii(""));
        assert("ci".spec_bytes() =~= seq![99u8,105]);
        assert forall|i:int| 0 <= i < 2 implies
            super::policy::identifier_byte(#[trigger] "ci".spec_bytes()[i],false) by {
            assert(i == 0 || i == 1);
        }
        assert(vstd::string::is_ascii(".chrono-harness/state/"));
        let s = ".chrono-harness/state/".spec_bytes();
        assert(s.take(s.len() as int) =~= s);
    }
    let valid = registration("ci","probe",".chrono-harness/state/");
    let other = registration("ci","probe","");
    let no_operation = registration("ci","",".chrono-harness/state/check");
    assert(valid.is_ok() && other.is_err() && no_operation.is_err());
}

fn scoped_declared_only(unit:&str, selected:bool, dir:&str, env:std::collections::BTreeMap<String,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(&env),
{
    use super::policy::scoped::plan_inputs;
    let result = plan_inputs(unit,selected,dir,env,&[],
        |_:&String| -> Option<String> requires false, { None });
    assert(result matches Ok(p) && p.environment@ == env@ && p.report_path@ == dir@ + "/check.json"@
        && (if selected { p.names@ == seq![unit] } else { p.names@.len() == 0 }));
}

fn scoped_missing_stops_read(keys:&[String], env:std::collections::BTreeMap<String,String>)
    requires keys.len() > 0, vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(&env),
{
    use super::policy::scoped::{plan_inputs,inherited_prefix,inherited_step};
    let read = |key:&String| -> (r:Option<String>)
        requires *key == keys[0], ensures r is None, { None };
    assert forall|j:int,t:Seq<Map<String,String>>| j < keys.len()
        && #[trigger] inherited_prefix(env@,keys,read,j,t) implies read.requires((&keys[j],)) by {
        if j > 0 {
            assert(inherited_prefix(env@,keys,read,j,t));
            assert(inherited_step(&keys[0],read,t[0],t[1]));
        }
    }
    let result = plan_inputs("ci",true,"dir",env,keys,read);
    assert(result matches Err(e) && e@ == "missing inherited variable "@ + keys[0]@);
}

fn scoped_inherited_value(keys:&[String])
    requires keys.len() == 1, vstd::laws_cmp::obeys_cmp::<String>(),
{
    use super::policy::scoped::{plan_inputs,planned,inherited_step};
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    let env = std::collections::BTreeMap::<String,String>::new();
    let read = |key:&String| -> (r:Option<String>)
        requires *key == keys[0], ensures r matches Some(s) && s@ == key@, { Some(key.clone()) };
    let result = plan_inputs("ci",true,"dir",env,keys,read);
    proof {
        let (end,trace) = choose|j:int,t:Seq<Map<String,String>>|
            planned("ci",true,"dir",env@,keys,read,j,t,result);
        assert(end == 1);
        assert(inherited_step(&keys[0],read,trace[0],trace[1]));
        let (k,v) = choose|k:String,v:String| k@ == keys[0]@
            && #[trigger] read.ensures((&keys[0],),Some(v))
            && trace[1] == #[trigger] trace[0].insert(k,v);
        assert(v@ == keys[0]@);
        assert(trace[1].contains_key(k) && trace[1][k] == v);
        assert(result matches Ok(p) && exists|key:String|
            #[trigger] p.environment@.contains_key(key) && key@ == keys[0]@
                && p.environment@[key]@ == keys[0]@);
    }
}

fn scoped_evidence_keeps_bytes(name:&str, value:u64, raw:Vec<u8>, result:Result<(),String>) {
    use super::policy::scoped::write_evidence;
    let ghost bytes = raw;
    let ghost expected = result;
    let written = write_evidence(name,&value,
        |v:&u64| -> (r:Result<Vec<u8>,String>) requires *v == value, ensures r == Ok::<_,String>(bytes),
            { Ok(raw) },
        |file:&str,data:Vec<u8>| -> (r:Result<(),String>)
            requires file == name, data == bytes, ensures r == expected,
            { result });
    assert(written == expected);
}

fn scoped_encode_failure_stops_write(error:String) {
    use super::policy::scoped::write_evidence;
    let ghost original = error;
    let written = write_evidence("plan.json",&1u8,
        |_:&u8| -> (r:Result<Vec<u8>,String>) ensures r == Err::<Vec<u8>,_>(original), { Err(error) },
        |_:&str,_:Vec<u8>| -> Result<(),String> requires false, { Ok(()) });
    assert(written == Err::<(),String>(original));
}

fn scoped_non_unique_stops_read(rows:&[u8])
    requires rows.len() != 1,
{
    use super::policy::scoped::{replay_exit,Process};
    let out = replay_exit(Some(rows),"op",
        |_:&u8| -> Option<Process> requires false, { None },
        |_:&u8| -> Result<(bool,bool),String> requires false, { Ok((true,true)) });
    assert(out matches Err(e) && e@ == "expected exactly one executed operation"@);
}

fn scoped_replays_same_row(rows:&[u64], exit:i64, replay:Result<(bool,bool),String>)
    requires rows.len() == 1,
{
    use super::policy::scoped::{replay_exit,Process};
    let ghost expected = replay;
    let result = replay_exit(Some(rows),"op",
        |r:&u64| -> (out:Option<Process>)
            requires *r == rows[0],
            ensures out matches Some(p) && p.exit == exit && p.passed == (exit == 0)
                && p.failed == (exit != 0) && p.diagnostics_clear && p.unblocked
                && (p.operation matches Some(s) && s@ == "op"@),
        { Some(Process {exit,passed:exit == 0,failed:exit != 0,diagnostics_clear:true,
            unblocked:true,operation:Some("op")}) },
        |r:&u64| -> (out:Result<(bool,bool),String>)
            requires *r == rows[0], ensures out == expected, { replay });
    assert(match expected {
        Err(e) => result == Err::<i64,String>(e),
        Ok((true,true)) => result == Ok::<i64,String>(exit),
        _ => result matches Err(e) && e@ == "scoped receipt differs from the plan"@,
    });
}

fn scoped_native_comparison(selected:bool, empty:bool, status:&str) {
    use super::policy::scoped::compare_unit;
    let result = compare_unit(selected,status,"other","ci",
        || -> (r:Result<i64,String>) requires selected, ensures r == Ok::<i64,String>(19), { Ok(19) },
        || -> (r:(bool,bool)) requires !selected, ensures r == (true,empty), { (true,empty) });
    assert(result.is_ok() == if selected { status@ == "failure"@ }
        else { empty && status@ == "skipped"@ });
    assert(!selected && !empty ==> (result matches Err(e) && e@ == "unselected plan is not empty"@));
}

fn wait_error_precedes_input<F:FnOnce()->String>(error:String) {
    use super::policy::session_completion::command_reply;
    let result = command_reply::<u8,F,_>(Err(error),Err("send".to_string()),
        |_:Vec<u8>| -> Result<u8,String> requires false, { Ok(0) });
    assert(result == Err::<u8,String>(error));
}

fn command_error_precedes_input(success:bool, error:String, raw:Vec<u8>) {
    use super::policy::session_completion::command_reply;
    let result = command_reply(Ok((success,raw,|| -> (s:String)
        requires !success, ensures s@ == "exit"@, { "exit".to_string() })),
        Err(error), |_:Vec<u8>| -> Result<u8,String> requires false, { Ok(0) });
    assert(success ==> result == Err::<u8,String>(error));
    assert(!success ==> (result matches Err(s) && s@ == "exit"@));
}

fn command_delivers_exact_reply(raw:Vec<u8>, result:Result<u8,String>) {
    use super::policy::session_completion::command_reply;
    let ghost expected = raw;
    let ghost original = result;
    let value = command_reply(Ok((true,raw,|| -> String requires false, { String::new() })), Ok(()),
        |bytes:Vec<u8>| -> (out:Result<u8,String>)
            requires bytes == expected,
            ensures out == original,
        { result });
    assert(value == original);
}


fn query_reports_the_first_error(input:u64, refused:bool, closed:bool) {
    use super::policy::session_completion::query_once;
    let call = |s:u8, request:u64| -> (r:(u8,Result<u64,String>))
        requires s == 1, request == input,
        ensures r.0 == 2, refused ==> (r.1 matches Err(e) && e@ == "reply"@),
            !refused ==> r.1 == Ok::<u64,String>(input),
        { (2u8, if refused { Err("reply".to_owned()) } else { Ok(request) }) };
    let close = |s:u8| -> (r:Result<(),String>)
        requires !refused, s == 2,
        ensures closed ==> r == Ok::<(),String>(()),
            !closed ==> (r matches Err(e) && e@ == "close"@),
        { if closed { Ok(()) } else { Err("close".to_owned()) } };
    let got = query_once(Ok(1u8),input,call,close);
    assert(refused ==> (got matches Err(e) && e@ == "reply"@));
    assert(!refused && !closed ==> (got matches Err(e) && e@ == "close"@));
    assert(!refused && closed ==> got == Ok::<u64,String>(input));
    let unopened = query_once(Err("open".to_owned()),input,
        |s:u8,_:u64| -> (u8,Result<u64,String>) requires false, { (s,Ok(0)) },
        |_:u8| -> Result<(),String> requires false, { Ok(()) });
    assert(unopened matches Err(e) && e@ == "open"@);
}

fn io_fault_or_partial_line_stops_before_decoding(sent:bool, failed:bool) {
    use super::policy::session_completion::read_reply;
    let got = read_reply(if sent { Ok(()) } else { Err("send".to_owned()) },
        |delimiter:u8| -> (r:Result<Vec<u8>,String>)
            requires sent, delimiter == 10,
            ensures failed ==> (r matches Err(e) && e@ == "read"@),
                !failed ==> (r matches Ok(line) && line@ == seq![125u8]),
        {
            let mut bytes = Vec::new();
            bytes.push(125u8);
            if failed { Err("read".to_owned()) } else { Ok(bytes) }
        },
        |_:Vec<u8>| -> Result<Result<u8,String>,String> requires false, { Ok(Ok(0)) });
    assert(!sent ==> (got matches Err(e) && e@ == "send"@));
    assert(sent && failed ==> (got matches Err(e) && e@ == "read"@));
    assert(sent && !failed ==> (got matches Err(e) && e@ == "E_PROTOCOL: incomplete runner response"@));
}

fn complete_reply_preserves_bytes_and_error_source(malformed:bool, refused:bool, value:u8) {
    use super::policy::session_completion::read_reply;
    let got = read_reply(Ok(()),
        |delimiter:u8| -> (r:Result<Vec<u8>,String>)
            requires delimiter == 10,
            ensures r matches Ok(line) && line@.len() == 2 && line@[0] == value && line@[1] == 10u8,
        {
            let mut bytes = Vec::new();
            bytes.push(value);
            bytes.push(delimiter);
            Ok(bytes)
        },
        |line:Vec<u8>| -> (r:Result<Result<u8,String>,String>)
            requires line@.len() == 2 && line@[0] == value && line@[1] == 10u8,
            ensures malformed ==> (r matches Err(e) && e@ == "json"@),
                !malformed && refused ==> (r matches Ok(Err(e)) && e@ == "denied"@),
                !malformed && !refused ==> r == Ok::<Result<u8,String>,String>(Ok(value)),
        {
            if malformed { Err("json".to_owned()) }
            else if refused { Ok(Err("denied".to_owned())) }
            else { Ok(Ok(line[0])) }
        });
    proof { reveal_strlit("E_PROTOCOL: "); reveal_strlit("json"); reveal_strlit("E_PROTOCOL: json"); }
    assert("E_PROTOCOL: "@ + "json"@ =~= "E_PROTOCOL: json"@);
    assert(malformed ==> (got matches Err(e) && e@ == "E_PROTOCOL: json"@));
    assert(!malformed && refused ==> (got matches Err(e) && e@ == "denied"@));
    assert(!malformed && !refused ==> got == Ok::<u8,String>(value));
}

fn wait_precedes_status<F:FnOnce()->String>(error:String, success:bool) {
    use super::policy::session_completion::close_result;
    let failed = close_result::<F>(Err(error));
    assert(failed == Err::<(),String>(error));
    let status = close_result(Ok((success, || -> (s:String)
        requires !success,
        ensures s@ == "abnormal exit"@,
        { "abnormal exit".to_owned() })));
    assert(success ==> status == Ok::<(),String>(()));
    assert(!success ==> (status matches Err(e) && e@ == "abnormal exit"@));
}

fn empty_manifest_cannot_satisfy_a_nonempty_request(
    expected:&std::collections::BTreeMap<String,u64>, dir:&str, prefix:&str,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(expected),
        expected@.dom().len() > 0,
{
    use super::policy::native_inputs::{detector_files, Descriptor, scan_result};
    let project = || -> (out:Option<Vec<Descriptor>>)
        ensures out.is_some() && out.unwrap()@.len() == 0,
    { Some(Vec::new()) };
    let read = |_:String| -> Result<(bool,String,u64),String> { Err("unexpected read".to_owned()) };
    let got = detector_files(expected,Some(dir),Some(prefix),project,read);
    proof {
        let (items,trace,end) = choose|items:Vec<Descriptor>,trace:Seq<Map<String,bool>>,end:int|
            #[trigger] project.ensures((),Some(items))
            && #[trigger] scan_result(expected@,dir,prefix,items@,read,trace,end,got);
        assert(end == 0 && trace[0] == Map::empty());
        let k = expected@.dom().choose();
        assert(!expected@.dom().is_empty());
        assert(expected@.contains_key(k));
        broadcast use vstd::set::Set::lemma_map_contains;
        assert(super::policy::selected_jobs::key_texts(expected@).contains(k@));
        assert(!super::policy::selected_jobs::key_texts(trace[0]).contains(k@));
    }
    assert(got matches Err(e) && e@ == "shared detector manifest is incomplete"@);
}

fn download_precedes_missing_upload_and_table(expected:&std::collections::BTreeMap<String,u64>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(expected),
{
    use super::policy::native_inputs::{detector_files, Descriptor};
    let got = detector_files(expected,None,None,
        || -> Option<Vec<Descriptor>> { None },
        |_:String| -> Result<(bool,String,u64),String> { Err(String::new()) });
    assert(expected@.dom().len() == 0 ==> got.is_ok() && got.unwrap()@ == Map::empty());
    assert(expected@.dom().len() > 0 ==> (got matches Err(e) && e@ == "missing detector download directory"@));
}

fn earlier_link_error_wins_over_a_malformed_tail(
    files:&std::collections::BTreeMap<String,u64>, key:&String, dir:&str, reason:&str,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(files),
        files@.contains_key(*key),
{
    use super::policy::native_inputs::{restore_batch,restored_prefix,link_passed,restored};
    let link = |_:&u64, _:String, _:String, _:&str| -> (out:Result<(),String>)
        ensures out matches Err(e) && e@ == reason@,
    { Err(reason.to_owned()) };
    let mut rows = Vec::new();
    rows.push(Some(key.as_str()));
    rows.push(None);
    let out = restore_batch(files,dir,Some(Some(rows)),link);
    proof {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert(super::policy::selected_jobs::key_texts(files@).contains(key@));
        let end = choose|end:int| #[trigger] restored_prefix(files@,dir,rows@,link,end,out);
        if end > 0 {
            assert(link_passed(files@,dir,rows@[0],link));
            let r = choose|r:Result<(),String>| #[trigger] restored(files@,dir,rows@[0],link,r) && r.is_ok();
            assert(false);
        }
        assert(end == 0 && out.is_err());
        assert(restored(files@,dir,rows@[0],link,out));
    }
    assert(out matches Err(e) && e@ == reason@);
}


fn collection_reads_only_the_registered_pair(path:&str, message:&str) {
    use super::policy::native_inputs::captured_pair;
    let capture = |p:&str| -> (r:Result<(),String>)
        ensures r.is_ok() == (p@ == path@),
            r.is_err() ==> r.unwrap_err()@ == message@,
        { if str::eq(p,path) { Ok(()) } else { Err(message.to_owned()) } };
    let read = |p:&str| -> (r:Result<Vec<u8>,String>)
        requires p@ == path@,
        ensures r matches Err(e) && e@ == "read"@,
        { Err("read".to_owned()) };
    let actual = captured_pair(Some(path),capture,read);
    assert(actual matches Err(e) && e@ == "read"@);
}

fn missing_or_failed_pair_reports_the_first_error(path:&str, message:&str) {
    use super::policy::native_inputs::captured_pair;
    let missing = captured_pair(None,
        |_:&str| -> Result<(),String> { Ok(()) },
        |_:&str| -> Result<Vec<u8>,String> { Ok(Vec::new()) });
    assert(missing matches Err(e) && e@ == "native inputs not registered"@);
    let failed = captured_pair(Some(path),
        |_:&str| -> (r:Result<(),String>) ensures r matches Err(e) && e@ == message@,
            { Err(message.to_owned()) },
        |_:&str| -> Result<Vec<u8>,String> { Ok(Vec::new()) });
    assert(failed matches Err(e) && e@ == message@);
}

fn collection_keeps_first_failure(pair:&[u8], refused:bool, closed:bool) {
    use super::policy::native_inputs::retain_collection;
    let save = |s:u8, _dir:String, _key:&str, bytes:&[u8]| -> (r:(u8,Result<usize,String>))
        ensures r.0 == s && (r.1.is_err() == refused),
            refused ==> (r.1 matches Err(e) && e@ == "refused"@),
            !refused ==> r.1 == Ok::<usize,String>(bytes.len()),
        { (s, if refused { Err("refused".to_owned()) } else { Ok(bytes.len()) }) };
    let close = |s:u8| -> (r:Result<(),String>)
        ensures r.is_ok() == (closed && s == 9),
            r.is_err() ==> r.unwrap_err()@ == "close"@,
        { if closed && s == 9 { Ok(()) } else { Err("close".to_owned()) } };
    let result = retain_collection(Ok(9u8),"out/",pair,save,close);
    assert(refused ==> (result matches Err(e) && e@ == "refused"@));
    assert(!refused && !closed ==> (result matches Err(e) && e@ == "close"@));
    assert(!refused && closed ==> result == Ok::<usize,String>(pair.len()));
}

fn original_requires_valid_text(dir:&str, prefix:&str, text:&str, message:&str) {
    use super::policy::profile_selection::retain_text;
    let invalid = retain_text(dir,prefix,Err(message.to_owned()),
        |_:&str,_:&str,_:&str| -> Result<(),String> { Ok(()) });
    assert(invalid matches Err(e) && e@ == message@);
    let valid = retain_text(dir,prefix,Ok(text),
        |d:&str,p:&str,t:&str| -> (r:Result<(),String>)
            requires d@ == dir@, p@ == prefix@, t@ == text@,
            ensures r matches Err(e) && e@ == "storage"@,
            { Err("storage".to_owned()) });
    assert(valid matches Err(e) && e@ == "storage"@);
}

fn composition_source_identity() {
    use super::policy::native_inputs::{needs_source_jobs, collection_job};
    let empty = needs_source_jobs(0);
    let single = needs_source_jobs(1);
    let multiple = needs_source_jobs(2);
    assert(empty is Err && single == Ok::<bool,&str>(false) && multiple == Ok::<bool,&str>(true));
    let missing = collection_job(None, &[false, true]);
    let blank = collection_job(Some(""), &[true, true]);
    let first = collection_job(Some("aggregate"), &[false, true]);
    let last = collection_job(Some("aggregate"), &[true, false]);
    let all = collection_job(Some("aggregate"), &[true, true]);
    assert(missing is Err && missing->Err_0@ == "E_NATIVE_INPUTS: collection job identity missing"@);
    assert(blank is Err && first is Err && last is Err);
    assert(last->Err_0@ == "E_NATIVE_INPUTS: multi-unit composition requires all source jobs"@);
    assert(all is Ok && all.unwrap()@ == "aggregate"@);
}

fn composition_output_identity() {
    use super::policy::{native_inputs::composition_receipt, text_is};
    let same = text_is(Some("original"), "original");
    let changed = text_is(Some("source"), "output");
    let absent = text_is(None, "original");
    let valid = composition_receipt(true, true, true, true, same);
    let schema = composition_receipt(absent, true, true, true, true);
    let base = composition_receipt(true, changed, true, true, true);
    let candidate = composition_receipt(true, true, changed, true, true);
    let path = composition_receipt(true, true, true, changed, true);
    let digest = composition_receipt(true, true, true, true, changed);
    assert(valid && !schema && !base && !candidate && !path && !digest);
}

fn credential_service(version:u64, cfg:&u8, keys:std::collections::BTreeSet<String>)
    requires version == 4 || version == 5,
{
    use super::policy::native_inputs::credential_names;
    let call = |service:&str, op:&str, config:&u8| -> (r:Result<std::collections::BTreeSet<String>,String>)
        requires service@ == "judge-evidence-v1"@, op@ == "credential-environment"@, config == cfg,
        ensures r == Ok::<_,String>(keys),
        { Ok(keys) };
    let names = credential_names(Some(version),cfg,call);
    assert(names == Ok::<_,String>(keys));
}

fn no_credential_session(version:Option<u64>, cfg:&u8)
    requires version != Some(4), version != Some(5),
{
    let names = super::policy::native_inputs::credential_names(version,cfg,
        |_:&str,_:&str,_:&u8| -> Result<std::collections::BTreeSet<String>,String>
            requires false, { Err("unreachable".to_owned()) });
    assert(names matches Ok(keys) && keys@ == Set::<String>::empty());
}

fn git_first_declaration<'a>(tools:&'a [(Option<&'a str>,Option<&'a str>)])
    requires tools.len() >= 3, tools[0].0 == None,
        tools[1].0 == Some("git"), tools[2] == (Some("git"),Some("fallback")),
{
    use super::policy::native_inputs::{git_program,misses,selected_program};
    let row = |t:&(Option<&'a str>,Option<&'a str>)| -> (r:(Option<&'a str>,Option<&'a str>))
        ensures r == *t, { *t };
    let selected = git_program(Some("git"),Some(tools),row);
    proof {
        let i = choose|i:int| #[trigger] selected_program(tools,"git",row,i,selected);
        if i > 1 {
            assert(misses(&tools[1],"git",row));
            assert(false);
        }
        assert(i == 1);
    }
    match tools[1].1 {
        None => assert(selected matches Err(e) && e@ == "native input Git program not registered"@),
        Some(path) => assert(selected == Ok::<_,&str>(path)),
    }
}

fn parent_error_precedes_creation(error:String, dir:u8) {
    use super::policy::native_inputs::create_parent;
    let refused = create_parent(Err(error),|_:u8| -> Result<(),String> requires false, { Ok(()) });
    assert(refused == Err::<(),String>(error));
    let absent = create_parent(Ok(None),|_:u8| -> Result<(),String> requires false, { Ok(()) });
    assert(absent matches Err(e) && e@ == "native input output parent missing"@);
    let made = create_parent(Ok(Some(dir)),|d:u8| -> (r:Result<(),String>)
        requires d == dir, ensures r matches Err(e) && e@ == "mkdir"@,
        { Err("mkdir".to_owned()) });
    assert(made matches Err(e) && e@ == "mkdir"@);
}

fn output_order(pair_failed:bool,snapshot_failed:bool) {
    proof {
        reveal_strlit("pair"); reveal_strlit("dir/");
        reveal_strlit("native-candidate-inputs.json"); reveal_strlit("dir/native-candidate-inputs.json");
        assert("dir/native-candidate-inputs.json"@ =~= "dir/"@ + "native-candidate-inputs.json"@);
    }
    let make = |path:&str| -> (r:Result<(),String>)
        requires path@ == "pair"@ || (!pair_failed && path@ == "dir/native-candidate-inputs.json"@),
        ensures if path@ == "pair"@ {
            if pair_failed { r matches Err(e) && e@ == "pair refused"@ } else { r is Ok }
        } else if snapshot_failed { r matches Err(e) && e@ == "snapshot refused"@ } else { r is Ok },
        {
            if str::eq(path,"pair") {
                if pair_failed { Err("pair refused".to_owned()) } else { Ok(()) }
            } else if snapshot_failed { Err("snapshot refused".to_owned()) } else { Ok(()) }
        };
    let result = super::policy::native_inputs::prepare_outputs("pair","dir/",make);
    if pair_failed {
        assert(result matches Err(e) && e@ == "pair refused"@);
    } else if snapshot_failed {
        assert(result matches Err(e) && e@ == "snapshot refused"@);
    } else {
        assert(result matches Ok(p) && p@ == "dir/native-candidate-inputs.json"@);
    }
}

fn fixed_capture_ids<'a>(base:&'a str, candidate:&'a str)
    requires super::policy::object_id(base.spec_bytes()), super::policy::object_id(candidate.spec_bytes()),
{
    use super::policy::native_inputs::fixed_endpoints;
    let both = fixed_endpoints(None, None);
    let second = fixed_endpoints(Some(base), None);
    let good = fixed_endpoints(Some(base), Some(candidate));
    assert(both matches Err(e) && e@ == "E_NATIVE_INPUTS: fixed base missing"@);
    assert(second matches Err(e) && e@ == "E_NATIVE_INPUTS: fixed candidate missing"@);
    assert(good == Ok::<_,&str>((base,candidate)));
}

fn capture_baseline_keeps_the_requested_unit_and_base() {
    use super::policy::native_inputs::capture_baseline;
    let unselected = capture_baseline(None, "base",
        |_: &str, _: &str| -> (out: Option<u8>) requires false, { None });
    assert(unselected is None);
    let exact = capture_baseline(Some("unit"), "base",
        |unit: &str, base: &str| -> (out: Option<u8>)
            requires unit@ == "unit"@ && base@ == "base"@,
            ensures out == Some(8),
        { Some(8) });
    assert(exact matches Some((id, value)) && id@ == "unit"@ && value == 8);
}

fn restore_refusal_precedes_all_fresh_capture(failure: String) {
    use super::policy::native_inputs::use_baseline;
    let result = use_baseline(Some(("ci", 5u8)),
        |unit: &str, record: u8| -> (out: Result<(), String>)
            requires unit@ == "ci"@, record == 5,
            ensures out == Err::<(), _>(failure),
        { Err(failure) },
        || -> (out: Result<(), String>) requires false, { Ok(()) });
    assert(result == Err::<(), _>(failure));
}

fn unit_originals(config:&str,base:&str,head:&str,file:&str,unit:&str,root:&str) {
    use super::policy::native_inputs::{Producer,capture_args};
    let candidate = capture_args(config,base,head,file,Producer::Unit(unit),None);
    let scoped = capture_args(config,base,head,file,Producer::Detector(Some(unit)),Some((root,true)));
    let migrated = capture_args(config,base,head,file,Producer::Unit(unit),Some((root,false)));
    assert(candidate@ == seq!["capture","--host-root",".","--config",config,"--commit",head,
        "--output",file,"--unit",unit]);
    assert(scoped@ == seq!["capture","--host-root",".","--config",config,"--commit",base,
        "--output",file,"--unit",unit,"--base",base,"--candidate",head,"--candidate-root",root]);
    assert(migrated@ == seq!["capture","--host-root",".","--config",config,"--commit",base,
        "--output",file,"--base",base,"--candidate",head,"--candidate-root",root]);
}

fn delta_originals(config:&str,base:&str,head:&str,file:&str,root:&str) {
    use super::policy::native_inputs::{Producer,capture_args};
    let detector = capture_args(config,base,head,file,Producer::Detector(None),Some((root,false)));
    let collection = capture_args(config,base,head,file,Producer::Collection,None);
    assert(detector@ == seq!["capture-delta","--host-root",".","--config",config,"--commit",base,
        "--output",file,"--base",base,"--candidate",head,"--candidate-root",root]);
    assert(collection@ == seq!["capture-delta","--host-root",".","--config",config,"--commit",head,
        "--output",file,"--base",base,"--candidate",head,"--scope","collection"]);
}

fn native_retained_inputs_scope() {
    let plain = super::policy::native_inputs::baseline_endpoints(false, "base", "candidate");
    let delta = super::policy::native_inputs::baseline_endpoints(true, "base", "candidate");
    assert(plain == Some(("base", "candidate")) && delta.is_none());
    let registered = super::policy::native_inputs::baseline_capture_scope("setup", true);
    let migration = super::policy::native_inputs::baseline_capture_scope("setup", false);
    assert(registered.is_some() && migration.is_none());
    let missing = super::policy::native_inputs::native_collection_has_sources(0);
    let ready = super::policy::native_inputs::native_collection_has_sources(1);
    assert(!missing && ready);
    let detector = super::policy::native_inputs::detector_captures_inputs(true, 0);
    let units = super::policy::native_inputs::detector_captures_inputs(true, 1);
    let unregistered = super::policy::native_inputs::detector_captures_inputs(false, 0);
    assert(detector && !units && !unregistered);
}

}

#[cfg(not(verus_keep_ghost))]
fn main() {
    native::run();
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use chrono_ci::native_inputs::{
        capture_collection, capture_detector, capture_detector_unit, capture_unit,
        compose_collection, composition_source, detector_composition_source,
    };
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        env, fs,
        io::{BufRead, Read, Seek, Write},
        os::unix::fs::symlink,
        path::Path,
        process::{Command, Stdio},
    };

    const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const CANDIDATE: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const PAIR: &str = ".chrono-harness/state/inputs/pair.json";
    const UNIT_OUT: &str = ".chrono-harness/state/ci/preparation";
    const AGGREGATE_OUT: &str = ".chrono-harness/state/collection/preparation";
    const RECEIPT: &str =
        ".chrono-harness/state/collection/preparation/native-input-composition.json";
    const SOURCES: &str = ".chrono-harness/state/collection/preparation/native-input-sources.json";
    const MANIFEST_CHANGED: &str =
        "E_NATIVE_INPUTS: detector manifest differs from original output";
    const DETECTOR: &str = ".chrono-harness/state/detector/";
    const BASE_TOOL: &[u8] = b"old registered binary";
    const NEW_TOOL: &[u8] = b"new registered binary";
    const CARGO: &str = ".chrono-harness/bin/cargo";
    const RUSTC: &str = ".chrono-harness/bin/rustc";
    const TOOL: &str = ".chrono-harness/bin/judge";

    const BLOB: &[u8] = b"same installed judge at both endpoints";
    const PROVIDER: &str = ".chrono-harness/ci/units.json";
    const PROFILE: &str = ".chrono-harness/ci/check.json";
    const LOCAL_MANIFEST: &str = ".chrono-harness/state/collection/manifest.json";
    const LOCAL_UNIT_REPORT: &str = ".chrono-harness/state/ci/check.json";
    const LOCAL_CONTEXT: &str = ".chrono-harness/state/collection/worktree-context.json";
    const LOCAL_REPORT_BYTES: u64 = 123456;
    const PREPARE: &str = ".chrono-harness/ci/prepare-build";
    const FACTS: &str = ".chrono-harness/config.json";
    const WORKFLOW: &str = ".github/workflows/check.yml";
    const LOCK: &str = ".github/workflows/actions.lock";
    const REPOSITORY: &str = "example/project";
    const RUN_ID: u64 = 41;
    const DETECTOR_ARTIFACT: &str = "chrono-detector-evidence-41-1";
    const DETECTOR_READ_LIMIT: u64 = 123456;

    fn snapshot(commit: &str) -> Value {
        let sha = digest(BLOB);
        json!({"commit":commit,"files":{
            "judge":{"blob":format!(".chrono-harness/state/inputs/blobs/{sha}"),"sha256":sha,"length":BLOB.len()},
            "optional":{"absent":true}
        }})
    }

    fn digest(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn publish(path: &Path, bytes: &[u8]) {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    fn release_target() -> &'static str {
        if cfg!(target_os = "macos") {
            "aarch64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        }
    }

    fn frame(kind: u8, bytes: &[u8]) {
        let mut out = std::io::stdout().lock();
        out.write_all(&[kind]).unwrap();
        out.write_all(&(bytes.len() as u64).to_be_bytes()).unwrap();
        out.write_all(bytes).unwrap();
    }

    const INVENTORY_LISTING: &[u8] =
        b"one: test\n1 test, 0 benchmarks\n\ntwo, 0 benchmarks: test\n1 test, 0 benchmarks\n";
    const INVENTORY_BINARIES: &[u8] = concat!(
        "     Running tests/alpha.rs (target/alpha-deadbeef)\n",
        "     Running tests/beta.rs (target/beta-00ae)\n",
    )
    .as_bytes();
    const INVENTORY_REVERSED_BINARIES: &[u8] = concat!(
        "     Running tests/beta.rs (target/beta-00ae)\n",
        "     Running tests/alpha.rs (target/alpha-deadbeef)\n",
    )
    .as_bytes();

    fn inventory_listing() {
        let no_follow =
            std::io::Error::from_raw_os_error(rustix::io::Errno::LOOP.raw_os_error()).to_string();
        for (case, error) in [
            ("tool", Some("inventory string field missing")),
            ("argv", Some("inventory string field missing")),
            ("operation", Some("inventory string field missing")),
            ("operation-write-refused", Some("write refused")),
            ("stderr-order", Some("listing binaries differ:")),
            ("malformed-cargo-row", Some("malformed listing executable")),
            (
                "stdout-before-binaries",
                Some("invalid utf-8 sequence of 1 bytes from index 1"),
            ),
            (
                "stdout-before-stderr",
                Some("invalid utf-8 sequence of 1 bytes from index 1"),
            ),
            (
                "stderr-before-lookup",
                Some("invalid utf-8 sequence of 1 bytes from index 0"),
            ),
            ("duplicate", Some("malformed/duplicate libtest listing")),
            ("short-suite", Some("incomplete libtest listing")),
            ("unfinished-tests", Some("incomplete libtest listing")),
            ("missing-suite", Some("incomplete libtest listing")),
            (
                "unexpected-row",
                Some("unexpected libtest listing:   unexpected row \t"),
            ),
            (
                "overflowing-count",
                Some("unexpected libtest listing: 1 test, 184467440737095516160 benchmarks"),
            ),
            ("capture", Some("failed listing: all: read error")),
            (
                "partial",
                Some("failed listing: all: incomplete observed command streams"),
            ),
            ("nonzero", Some("failed listing: all exit 23")),
            ("bad-path", Some("symlink path is not allowed:")),
            ("reserved-link", Some(no_follow.as_str())),
            ("managed", None),
            ("project-among-neighbors", None),
            ("missing-project", Some("inventory group binding drift")),
            ("duplicate-project", Some("inventory group binding drift")),
            ("project-group-drift", Some("inventory group binding drift")),
            (
                "not-adopted",
                Some("inventory retention policy disappeared"),
            ),
            (
                "complete-refused",
                Some(
                    "failed listing: all exit 23; inventory publication: complete refused; report_directory=reports-owned",
                ),
            ),
            (
                "retain-refused",
                Some("inventory publication: retain refused; report_directory=reports-owned"),
            ),
            (
                "ignored-nonzero",
                Some("failed listing: all-ignored exit 23"),
            ),
            (
                "ignored-member",
                Some("ignored tests cannot establish complete coverage"),
            ),
            ("group-omission", Some("inventory omission/addition:")),
            ("report-refused", Some("inventory report refused")),
            ("refused", Some("write refused")),
            ("receipt-refused", Some("receipt refused")),
            ("separator", None),
            ("fractional-timeout", None),
            ("listing-frames", None),
            ("group-binary-order", None),
            ("valid", None),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            let runner = root.join(".chrono-harness/bin/chrono-harness");
            fs::create_dir_all(runner.parent().unwrap()).unwrap();
            symlink(env::current_exe().unwrap(), runner).unwrap();
            publish(&root.join("inventory-stub"), b"inventory listing fixture");
            let mut all = json!({
                "tool":"cargo","operation":"list.all","argv":["inventory-all", ""]
            });
            match case {
                "tool" => all["tool"] = Value::Null,
                "argv" => all["argv"][1] = json!(0),
                "separator" => all["argv"] = json!(["inventory-all", "--", "--exact", ""]),
                "operation" | "operation-write-refused" => {
                    all.as_object_mut().unwrap().remove("operation");
                }
                _ => {}
            };
            let mut projects = json!({"projects":[{"id":"ci","test_groups":{"main":"group"},
                "actions":{"all":all,"group":{"tool":"cargo","operation":"list.group","argv":["inventory-group",""]}}}]});
            if case == "separator" {
                projects["projects"][0]["actions"]["group"]["argv"] =
                    json!(["inventory-group", "--quiet"]);
            }
            let rejects_project = matches!(
                case,
                "missing-project" | "duplicate-project" | "project-group-drift"
            );
            if rejects_project || case == "project-among-neighbors" {
                let rows = projects["projects"].as_array_mut().unwrap();
                let mut project = rows.pop().unwrap();
                rows.push(json!({"id":"other","test_groups":{"main":"group"}}));
                if case != "missing-project" {
                    if case == "project-group-drift" {
                        project["test_groups"] = Value::Null;
                    }
                    rows.push(project.clone());
                }
                rows.extend([
                    json!({}),
                    json!({"id":null}),
                    Value::Null,
                    json!({"id":7}),
                    json!({"id":""}),
                ]);
                if case == "duplicate-project" {
                    project["test_groups"] = Value::Null;
                    rows.push(project);
                }
            }
            let mut config = json!({
                "schema":"chrono-workflow-inventory/v1","projects":"projects.json","project":"ci",
                "unfiltered_action":"all","groups":{"main":"group"},
                "binaries":{"all":["alpha","beta"],"group":["alpha","beta"]},
                "tools":{"cargo":"./inventory-stub"},"report_directory":"reports",
                "timeout_seconds":if case == "fractional-timeout" { 1.25 } else { 2.0 },
                "output_limit_bytes":8192
            });
            if case == "stderr-before-lookup" {
                config["binaries"].as_object_mut().unwrap().remove("all");
            }
            if case == "group-binary-order" {
                config["binaries"]["group"] = json!(["beta", "alpha"]);
            }
            publish(&root.join("projects.json"), projects.to_string().as_bytes());
            publish(&root.join("inventory.json"), config.to_string().as_bytes());
            let managed = matches!(
                case,
                "managed"
                    | "refused"
                    | "operation-write-refused"
                    | "receipt-refused"
                    | "bad-path"
                    | "reserved-link"
                    | "group-omission"
                    | "report-refused"
                    | "not-adopted"
                    | "complete-refused"
                    | "retain-refused"
            );
            let directory = if managed { "reports-owned" } else { "reports" };
            let reports = root.join(directory);
            if case == "bad-path" {
                fs::create_dir(&reports).unwrap();
                symlink(root.join("never-written"), reports.join("all.stdout")).unwrap();
            }
            let output = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .env_clear()
                .env("MOCK_CASE", "inventory")
                .env("INVENTORY_CASE", case)
                .args(["test-inventory", "--host-root"])
                .arg(root)
                .args(["--config", "inventory.json"])
                .output()
                .unwrap();
            if managed && case != "not-adopted" {
                let actions = fs::read_to_string(root.join("writes")).unwrap_or_default();
                assert_eq!(
                    actions,
                    match case {
                        "bad-path" => "",
                        "reserved-link" => "all.stdout\n",
                        "refused" | "operation-write-refused" => "all.stdout\nall.stderr\n",
                        "receipt-refused" | "complete-refused" => {
                            "all.stdout\nall.stderr\nreceipts.json\n"
                        }
                        "group-omission" => concat!(
                            "all.stdout\nall.stderr\nreceipts.json\n",
                            "all-ignored.stdout\nall-ignored.stderr\nreceipts.json\n",
                            "group.stdout\ngroup.stderr\nreceipts.json\n",
                        ),
                        _ => concat!(
                            "all.stdout\nall.stderr\nreceipts.json\n",
                            "all-ignored.stdout\nall-ignored.stderr\nreceipts.json\n",
                            "group.stdout\ngroup.stderr\nreceipts.json\ninventory.json\n",
                        ),
                    },
                    "{case}"
                );
                assert!(!root.join("never-written").exists());
                if case == "reserved-link" {
                    assert!(root.join("reserved-link").is_symlink());
                    assert!(!reports.join("all.stdout").exists());
                }
                assert!(!root.join("reports").exists());
                let sealed = root.join("sealed");
                if case == "complete-refused" {
                    assert!(!sealed.exists());
                } else {
                    assert_eq!(
                        fs::read_to_string(sealed).unwrap(),
                        if error.is_none() || case == "retain-refused" {
                            "passed"
                        } else {
                            "failed"
                        }
                    );
                }
                if matches!(case, "managed" | "retain-refused") {
                    assert_eq!(
                        fs::read_to_string(root.join("inventory-storage")).unwrap(),
                        concat!(
                            "accepts\ncreate\n",
                            "reserve-write\nreserve-write\nreserve-write\n",
                            "reserve-write\nreserve-write\nreserve-write\n",
                            "reserve-write\nreserve-write\nreserve-write\n",
                            "reserve-write\ncomplete\nretain-diagnostic\n",
                        )
                    );
                }
            }
            if rejects_project {
                assert!(!root.join("inventory-storage").exists());
                assert!(!root.join("listing-calls").exists());
                assert!(!reports.exists());
            }
            match case {
                "not-adopted" => {
                    assert_eq!(
                        fs::read(root.join("inventory-storage")).unwrap(),
                        b"accepts\ncreate\n"
                    );
                    assert!(!root.join("listing-calls").exists());
                    assert!(!root.join("writes").exists());
                    assert!(!reports.exists());
                }
                "complete-refused" | "retain-refused" => {
                    let listing_calls = fs::read(root.join("listing-calls")).unwrap();
                    let receipts: Vec<Value> =
                        serde_json::from_slice(&fs::read(reports.join("receipts.json")).unwrap())
                            .unwrap();
                    if case == "complete-refused" {
                        assert_eq!(
                            fs::read_to_string(root.join("inventory-storage")).unwrap(),
                            "accepts\ncreate\nreserve-write\nreserve-write\nreserve-write\ncomplete\n"
                        );
                        assert_eq!(listing_calls, b"inventory-all\n");
                        assert_eq!(receipts.len(), 1);
                        assert_eq!(receipts[0]["exit_code"], 23);
                        assert_eq!(receipts[0]["stdout"], "reports-owned/all.stdout");
                        assert_eq!(receipts[0]["stderr"], "reports-owned/all.stderr");
                        assert_eq!(fs::read(reports.join("all.stdout")).unwrap(), b"\xff");
                        assert_eq!(fs::read(reports.join("all.stderr")).unwrap(), b"\xfe");
                    } else {
                        assert_eq!(
                            listing_calls,
                            b"inventory-all\ninventory-all\ninventory-group\n"
                        );
                        let report: Value = serde_json::from_slice(
                            &fs::read(reports.join("inventory.json")).unwrap(),
                        )
                        .unwrap();
                        assert_eq!(report["receipts"], json!(receipts));
                        assert_eq!(receipts.len(), 3);
                        assert_eq!(
                            report["complete"],
                            json!(["alpha::one", "beta::two, 0 benchmarks"])
                        );
                        assert_eq!(report["groups"]["main"], report["complete"]);
                    }
                }
                _ => {}
            }
            if case == "operation" {
                assert_eq!(
                    fs::read(reports.join("all.stdout")).unwrap(),
                    INVENTORY_LISTING
                );
                assert_eq!(
                    fs::read(reports.join("all.stderr")).unwrap(),
                    INVENTORY_BINARIES
                );
                assert!(!reports.join("receipts.json").exists());
                assert_eq!(
                    fs::read(root.join("listing-calls")).unwrap(),
                    b"inventory-all\n"
                );
            }
            if case == "operation-write-refused" {
                assert_eq!(
                    fs::read(reports.join("all.stdout")).unwrap(),
                    INVENTORY_LISTING
                );
                assert!(!reports.join("all.stderr").exists());
                assert!(!reports.join("receipts.json").exists());
                assert_eq!(
                    fs::read(root.join("listing-calls")).unwrap(),
                    b"inventory-all\n"
                );
            }
            if case == "receipt-refused" {
                assert_eq!(fs::read(reports.join("all.stdout")).unwrap(), b"\xff");
                assert_eq!(fs::read(reports.join("all.stderr")).unwrap(), b"\xfe");
                assert!(!reports.join("receipts.json").exists());
                assert_eq!(
                    fs::read(root.join("listing-calls")).unwrap(),
                    b"inventory-all\n"
                );
            }
            let retained_failure: Option<(&[u8], &[u8], i32)> = match case {
                "capture" | "partial" | "nonzero" => Some((b"\xff", b"\xfe", 23)),
                "stdout-before-binaries" => Some((b"x\xff", INVENTORY_REVERSED_BINARIES, 0)),
                "stdout-before-stderr" => Some((b"x\xff", b"\xfe", 0)),
                "stderr-before-lookup" => Some((b"unexpected row\n", b"\xfe", 0)),
                _ => None,
            };
            if let Some((expected_stdout, expected_stderr, exit)) = retained_failure {
                let bytes = fs::read(reports.join("all.stdout")).unwrap();
                let err = fs::read(reports.join("all.stderr")).unwrap();
                assert_eq!(bytes, expected_stdout);
                assert_eq!(err, expected_stderr);
                let rows: Vec<Value> =
                    serde_json::from_slice(&fs::read(reports.join("receipts.json")).unwrap())
                        .unwrap();
                assert_eq!(rows.len(), 1);
                let row = &rows[0];
                assert_eq!(row["action"], "all");
                assert_eq!(row["operation"], "list.all");
                assert_eq!(row["stdout"], "reports/all.stdout");
                assert_eq!(row["stderr"], "reports/all.stderr");
                assert_eq!(row["stdout_sha256"], digest(&bytes));
                assert_eq!(row["stderr_sha256"], digest(&err));
                assert_eq!(row["exit_code"], exit);
                assert_eq!(
                    row["stdout_complete"],
                    !matches!(case, "capture" | "partial")
                );
                assert_eq!(row["stderr_complete"], true);
                assert_eq!(
                    row["error"],
                    if case == "capture" {
                        json!("read error")
                    } else {
                        Value::Null
                    }
                );
                assert!(!reports.join("all-ignored.stdout").exists());
                assert!(!reports.join("group.stdout").exists());
                assert_eq!(
                    fs::read(root.join("listing-calls")).unwrap(),
                    b"inventory-all\n"
                );
            }
            if matches!(
                case,
                "unfinished-tests"
                    | "missing-suite"
                    | "unexpected-row"
                    | "malformed-cargo-row"
                    | "overflowing-count"
            ) {
                assert_eq!(
                    fs::read(root.join("listing-calls")).unwrap(),
                    b"inventory-all\n",
                    "{case}"
                );
            }
            if matches!(
                case,
                "ignored-nonzero" | "ignored-member" | "group-omission" | "report-refused"
            ) {
                let count = if case == "ignored-nonzero" { 2 } else { 3 };
                let calls = if count == 2 {
                    b"inventory-all\ninventory-all\n".as_slice()
                } else {
                    b"inventory-all\ninventory-all\ninventory-group\n".as_slice()
                };
                assert_eq!(fs::read(root.join("listing-calls")).unwrap(), calls);
                let rows: Vec<Value> =
                    serde_json::from_slice(&fs::read(reports.join("receipts.json")).unwrap())
                        .unwrap();
                assert_eq!(rows.len(), count);
                for (index, (action, label)) in
                    [("all", "all"), ("all", "all-ignored"), ("group", "group")]
                        .into_iter()
                        .take(count)
                        .enumerate()
                {
                    let row = &rows[index];
                    assert_eq!(row["action"], action);
                    assert_eq!(row["operation"], format!("list.{action}"));
                    for stream in ["stdout", "stderr"] {
                        let path = format!("{directory}/{label}.{stream}");
                        let digest_key = format!("{stream}_sha256");
                        assert_eq!(row[stream], path);
                        assert_eq!(
                            row[digest_key.as_str()],
                            digest(&fs::read(root.join(path)).unwrap())
                        );
                    }
                }
                if case == "ignored-nonzero" {
                    assert_eq!(rows[1]["exit_code"], 23);
                    assert_eq!(
                        fs::read(reports.join("all-ignored.stdout")).unwrap(),
                        b"\xff"
                    );
                    assert_eq!(
                        fs::read(reports.join("all-ignored.stderr")).unwrap(),
                        b"\xfe"
                    );
                    assert!(!reports.join("group.stdout").exists());
                }
            }
            if let Some(expected) = error {
                let error = String::from_utf8(output.stderr).unwrap();
                assert_eq!(output.status.code(), Some(1), "{case}: {error}");
                assert!(output.stdout.is_empty(), "{case}");
                if rejects_project
                    || matches!(
                        case,
                        "not-adopted"
                            | "complete-refused"
                            | "retain-refused"
                            | "unfinished-tests"
                            | "missing-suite"
                            | "unexpected-row"
                            | "malformed-cargo-row"
                            | "overflowing-count"
                            | "ignored-member"
                    )
                {
                    assert_eq!(error, format!("E_CI: {expected}\n"), "{case}");
                } else {
                    assert!(
                        error.starts_with(&format!("E_CI: {expected}")),
                        "{case}: {error}"
                    );
                }
                assert_eq!(
                    reports.join("inventory.json").exists(),
                    case == "retain-refused",
                    "{case}"
                );
                assert_eq!(
                    reports.join("all.stderr").exists(),
                    !rejects_project
                        && !matches!(
                            case,
                            "tool"
                                | "argv"
                                | "refused"
                                | "operation-write-refused"
                                | "bad-path"
                                | "reserved-link"
                                | "not-adopted"
                        ),
                    "{case}"
                );
                if case == "refused" {
                    assert!(reports.join("all.stdout").is_file());
                    assert!(!reports.join("receipts.json").exists());
                }
            } else {
                assert!(output.status.success(), "{:?}", output);
                assert!(output.stderr.is_empty(), "{:?}", output.stderr);
                if case == "project-among-neighbors" {
                    assert_eq!(
                        fs::read(root.join("listing-calls")).unwrap(),
                        b"inventory-all\ninventory-all\ninventory-group\n"
                    );
                }
                let report: Value =
                    serde_json::from_slice(&fs::read(reports.join("inventory.json")).unwrap())
                        .unwrap();
                let summary: Value = serde_json::from_slice(&output.stdout).unwrap();
                assert_eq!(summary["complete"], 2);
                assert_eq!(summary["groups"], json!({"main":2}));
                if managed {
                    assert_eq!(summary["report_directory"], directory);
                } else {
                    assert!(summary.get("report_directory").is_none());
                    assert_eq!(
                        fs::read(root.join("inventory-storage")).unwrap(),
                        b"accepts\n"
                    );
                }
                assert_eq!(
                    report["config_sha256"],
                    digest(config.to_string().as_bytes())
                );
                assert_eq!(
                    report["projects_sha256"],
                    digest(projects.to_string().as_bytes())
                );
                assert_eq!(
                    report["receipts"][0]["stdout"],
                    format!("{directory}/all.stdout")
                );
                assert_eq!(
                    report["complete"],
                    json!(["alpha::one", "beta::two, 0 benchmarks"])
                );
                assert_eq!(report["groups"]["main"], report["complete"]);
                if case == "separator" {
                    let rows: Vec<Value> =
                        serde_json::from_slice(&fs::read(reports.join("receipts.json")).unwrap())
                            .unwrap();
                    assert_eq!(report["receipts"], json!(rows));
                    assert_eq!(rows.len(), 3);
                    assert_eq!(
                        rows[0]["argv"],
                        json!([
                            "./inventory-stub",
                            "inventory-all",
                            "--",
                            "--exact",
                            "",
                            "--list"
                        ])
                    );
                    assert_eq!(
                        rows[1]["argv"],
                        json!([
                            "./inventory-stub",
                            "inventory-all",
                            "--",
                            "--exact",
                            "",
                            "--ignored",
                            "--list"
                        ])
                    );
                    assert_eq!(
                        rows[2]["argv"],
                        json!([
                            "./inventory-stub",
                            "inventory-group",
                            "--quiet",
                            "--",
                            "--list"
                        ])
                    );
                    assert_eq!(rows[1]["stdout"], "reports/all-ignored.stdout");
                    assert_eq!(rows[1]["stderr"], "reports/all-ignored.stderr");
                } else {
                    assert_eq!(report["receipts"][1]["argv"][3], "--");
                    assert_eq!(report["receipts"][1]["argv"][4], "--ignored");
                    assert_eq!(report["receipts"][1]["argv"][5], "--list");
                }
            }
        }
    }

    fn runner_lookup() {
        for (case, expected) in [
            ("both", "local"),
            ("local-only", "local"),
            ("absent", "search"),
            ("directory", "search"),
            ("dangling", "search"),
            ("missing", "executable not found: chrono-harness"),
        ] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path().canonicalize().unwrap();
            let local = root.join(".chrono-harness/bin");
            let search = root.join("search");
            fs::create_dir_all(&local).unwrap();
            fs::create_dir(&search).unwrap();
            fs::write(search.join("gh"), b"lookup fixture").unwrap();
            let exe = env::current_exe().unwrap();
            let runner = local.join("chrono-harness");
            match case {
                "both" | "local-only" => symlink(&exe, runner).unwrap(),
                "directory" => fs::create_dir(runner).unwrap(),
                "dangling" => symlink("missing", runner).unwrap(),
                _ => {}
            }
            if !matches!(case, "local-only" | "missing") {
                symlink(&exe, search.join("chrono-harness")).unwrap();
            }
            let mut child = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(&root)
                .env_clear()
                .env("PATH", &search)
                .env("MOCK_CASE", "lookup")
                .arg("trace-run-v1")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            serde_json::to_writer(
                child.stdin.take().unwrap(),
                &json!({"repository":"o/r","run_id":7,"attempt":1}),
            )
            .unwrap();
            let output = child.wait_with_output().unwrap();
            assert_eq!(output.status.code(), Some(0), "{case}");
            assert!(output.stderr.is_empty(), "{case}");
            let report: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(report["status"], "transport", "{case}");
            assert_eq!(
                report["diagnostics"],
                json!([{"kind":"transport",
                "detail":format!("runs/7/artifacts?per_page=100: {expected}")}]),
                "{case}"
            );
            assert_eq!(report["units"], json!([]));
            assert!(report["collection"].is_null());
            let calls = root.join("calls");
            if case == "missing" {
                assert!(!calls.exists());
            } else {
                assert_eq!(fs::read_to_string(calls).unwrap(), format!("{expected}\n"));
            }
        }
    }

    fn trace_replies() {
        for (case, expected) in [
            ("gh-exit", "gh exited 23: denied\u{fffd}\n"),
            ("gh-failure", "read error"),
            ("gh-short", "incomplete observed command streams"),
            ("runner-exit", "judge-evidence-v1 exited 23"),
            ("runner-failure", "read error"),
            ("runner-short", "incomplete observed command streams"),
            ("runner-invalid", "expected value at line 1 column 1"),
            ("runner-shape", "runner rejected process-trace"),
            ("runner-reject", "runner rejected process-trace"),
            ("success", ""),
            ("file", ""),
            ("oversize", "trace request exceeds 64 KiB"),
        ] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path().canonicalize().unwrap();
            let bin = root.join(".chrono-harness/bin");
            fs::create_dir_all(&bin).unwrap();
            symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
            for name in ["gh", "chrono-harness"] {
                fs::write(root.join(name), name).unwrap();
            }
            let mut request = serde_json::to_vec(
                &json!({"repository":"o/r","run_id":7,"attempt":1,"failure_id":"é"}),
            )
            .unwrap();
            request.resize(65536 + usize::from(case == "oversize"), b' ');
            let mut environment = std::collections::BTreeMap::new();
            let link = (case == "file").then(|| {
                let call =
                    chrono_bulk::Exchange::new("trace-run-v1", &request, 80, 80, 65536, 65536)
                        .unwrap();
                call.configure(&mut environment);
                call
            });
            let mut child = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(&root)
                .env_clear()
                .envs(environment)
                .env("PATH", &root)
                .env("TMPDIR", &root)
                .env("MOCK_CASE", "trace")
                .env("TRACE_REPLY", case)
                .arg("trace-run-v1")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let wire = link
                .as_ref()
                .map_or(request.as_slice(), |call| call.input(&request));
            child.stdin.take().unwrap().write_all(wire).unwrap();
            let output = child.wait_with_output().unwrap();
            let calls = root.join("calls");
            if case == "oversize" {
                assert_eq!(output.status.code(), Some(1));
                assert_eq!(output.stderr, format!("E_CI: {expected}\n").as_bytes());
                assert!(output.stdout.is_empty() && !calls.exists());
                continue;
            }
            assert_eq!(output.status.code(), Some(0), "{case}");
            assert!(output.stderr.is_empty(), "{case}");
            let body = if let Some(call) = link {
                assert_eq!(output.stdout.len(), 80);
                call.finish(output.stdout).unwrap()
            } else {
                output.stdout
            };
            let report: Value = serde_json::from_slice(&body).unwrap();
            if case.starts_with("gh-") {
                assert_eq!(report["status"], "transport", "{case}");
                assert_eq!(
                    report["diagnostics"],
                    json!([{"kind":"transport",
                    "detail":format!("runs/7/artifacts?per_page=100: {expected}")}]),
                    "{case}"
                );
                assert!(report["collection"].is_null());
                assert_eq!(fs::read_to_string(calls).unwrap(), "api\n");
            } else {
                assert_eq!(report["status"], "missing", "{case}");
                assert_eq!(
                    report["diagnostics"],
                    json!([{"kind":"missing","detail":"gather.json#/result"}])
                );
                let op = &report["units"][0]["operations"][0];
                assert_eq!(op["exit_code"], 9);
                let process = if matches!(case, "success" | "file") {
                    json!({"state":"observed","child_pid":42})
                } else {
                    json!({"state":"unknown","gap":expected})
                };
                assert_eq!(op["process"], process, "{case}");
                assert_eq!(
                    fs::read_to_string(calls).unwrap(),
                    "api\nrun\nrun\njudge-evidence-v1\n"
                );
            }
        }
    }

    fn trace_observation(args: &[String], request: &Value, input: &mut impl BufRead) -> Vec<u8> {
        let command = &request["command"];
        let root = env::current_dir().unwrap();
        let project = args[0] == "judge-evidence-v1";
        let (program, seconds, limit) = if project {
            ("chrono-harness", 60, 65536)
        } else {
            ("gh", 300, 16777216)
        };
        assert_eq!(command["program"], json!(root.join(program)));
        assert_eq!(request["expected_sha256"], digest(program.as_bytes()));
        assert_eq!(request["timeout"], json!({"secs":seconds,"nanos":0}));
        assert_eq!(command["timeout_seconds"], seconds);
        assert_eq!(command["output_limit_bytes"], limit);
        let mut raw = Vec::new();
        input.read_to_end(&mut raw).unwrap();
        if !project {
            assert!(command["env"].get(chrono_bulk::ENV).is_none());
            assert!(raw.is_empty());
        } else {
            let peer = chrono_bulk::Receiver::parse(
                "judge-evidence-v1",
                command["env"][chrono_bulk::ENV].as_str().unwrap(),
                128 * 1024 * 1024,
                chrono_bulk::MAX_BYTES,
            )
            .unwrap();
            raw = peer.read(raw.as_slice()).unwrap();
        }
        let mut calls = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open("calls")
            .unwrap();
        writeln!(calls, "{}", args[0]).unwrap();
        let collection = "chrono-collection-7-1";
        let unit = "chrono-unit-ci-7-1";
        match args[0].as_str() {
            "api" => {
                assert_eq!(
                    args,
                    [
                        "api",
                        "repos/o/r/actions/runs/7/artifacts?per_page=100",
                        "--paginate",
                        "--slurp"
                    ]
                );
                serde_json::to_vec(&json!([{"artifacts":[
                    {"name":collection,"workflow_run":{"id":7},"id":1,"expired":false},
                    {"name":unit,"workflow_run":{"id":7},"id":2,"expired":false}
                ]}]))
                .unwrap()
            }
            "run" => {
                assert_eq!(args.len(), 9);
                assert_eq!(
                    args[..6],
                    ["run", "download", "7", "--repo", "o/r", "--name"]
                );
                assert_eq!(args[7], "--dir");
                let dir = Path::new(&args[8]);
                assert_eq!(dir.parent(), Some(root.as_path()));
                if args[6] == collection {
                    publish(&dir.join("gather.json"), br#"{"schema":"chrono-ci-gather/v1","repository":"o/r","error":"unit ci: unavailable"}"#);
                } else {
                    assert_eq!(args[6], unit);
                    let data = serde_json::to_vec(
                        &json!({"action":{"operation":"é"},"process":{"exit_code":9}}),
                    )
                    .unwrap();
                    publish(
                        &dir.join(format!("preparation/acquisition-{}.json", digest(&data))),
                        &data,
                    );
                }
                vec![]
            }
            "judge-evidence-v1" => {
                assert_eq!(args, ["judge-evidence-v1"]);
                assert_eq!(raw.last(), Some(&b'\n'));
                assert_eq!(
                    serde_json::from_slice::<Value>(&raw).unwrap(),
                    json!({"operation":"process-trace","process":{"exit_code":9}})
                );
                br#"{"Ok":{"state":"observed","child_pid":42}}"#.to_vec()
            }
            _ => panic!("unexpected trace command"),
        }
    }

    const FIRST: &str = "cccccccccccccccccccccccccccccccccccccccc";
    const FORK: &str = "dddddddddddddddddddddddddddddddddddddddd";
    const HEAD: &str = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
    const START: &str = "2026-12-03T08:25:00Z";

    const TEMPLATE_PROFILE: &str = ".chrono-harness/ci/template.json";
    const COLLECTION: &str = ".chrono-harness/state/collection/";

    fn template_step(step: &str) {
        let mut log = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open("template-steps")
            .unwrap();
        writeln!(log, "{step}").unwrap();
    }

    fn template_git(args: &[String]) {
        assert_eq!(env::var("GIT_OPTIONAL_LOCKS").unwrap(), "0");
        assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
        let case = fs::read_to_string("template-case").unwrap();
        let fail = |reason: &str| -> ! {
            eprintln!("{reason}");
            std::process::exit(9);
        };
        if args[0] == "fetch" {
            assert_eq!(
                args,
                [
                    "fetch",
                    "--no-write-fetch-head",
                    "--no-tags",
                    "--no-recurse-submodules",
                    "--depth=1",
                    "https://github.com/books/template.git",
                    BASE
                ]
            );
            template_step("fetch");
            if case == "fetch-error" {
                fail("fetch refused");
            }
            fs::write("template-fetched", BASE).unwrap();
        } else if args == ["rev-parse", "--verify", &format!("{CANDIDATE}^{{tree}}")] {
            template_step("candidate");
            if case == "candidate-error" {
                fail("candidate unavailable");
            }
            println!("  {HEAD}\r");
        } else {
            assert_eq!(args, ["rev-parse", "--verify", &format!("{BASE}^{{tree}}")]);
            template_step("tree");
            if case == "tree-error" {
                fail("source unreadable");
            }
            println!("{}\t", if case == "mismatch" { FORK } else { HEAD });
        }
    }

    fn template_reply(args: &[String], case: &str) -> Vec<u8> {
        let response = match args[1].as_str() {
            "repositories/1" => {
                assert_eq!(args.len(), 2);
                template_step("repository");
                let mut dest = json!({"id":1,"full_name":REPOSITORY,"default_branch":"dev",
                    "created_at":"2026-12-06T16:59:47Z"});
                if case != "absent" {
                    dest["template_repository"] =
                        json!({"id":2,"full_name":"books/template","default_branch":"main"});
                }
                match case {
                    "self-template" => dest["template_repository"] = json!({"id":1}),
                    "wrong-destination" => {
                        dest["id"] = json!(3);
                        dest["template_repository"] = Value::Null;
                    }
                    "dot-name" => dest["template_repository"]["full_name"] = json!("books/.."),
                    "same-second" => dest["created_at"] = json!("2026-12-06T16:59:53Z"),
                    _ => {}
                }
                dest
            }
            "--method" if args[3] == "repos/example/project/activity" => {
                template_step("birth");
                assert_eq!(
                    args,
                    [
                        "api",
                        "--method",
                        "GET",
                        "repos/example/project/activity",
                        "-f",
                        "ref=refs/heads/dev",
                        "-f",
                        "direction=desc",
                        "-f",
                        "activity_type=branch_creation",
                        "-f",
                        "per_page=2"
                    ]
                );
                let mut birth = json!({"id":10,"ref":"refs/heads/dev","timestamp":"2026-12-06T16:59:53Z",
                    "activity_type":"branch_creation","before":"0".repeat(40),"after":CANDIDATE});
                match case {
                    "bad-birth" => birth = json!({"activity_type":"push"}),
                    "early-birth" => birth["timestamp"] = json!("2026-12-06T16:59:46Z"),
                    _ => {}
                }
                json!([birth])
            }
            "--method" if args[3] == "repos/books/template/activity" => {
                template_step("history");
                assert_eq!(
                    args,
                    [
                        "api",
                        "--method",
                        "GET",
                        "repos/books/template/activity",
                        "-f",
                        "ref=refs/heads/main",
                        "-f",
                        "direction=desc",
                        "-f",
                        "per_page=100",
                        "--include"
                    ]
                );
                let time = if case == "changed" {
                    "2026-12-06T16:59:49Z"
                } else {
                    "2026-12-06T16:29:25Z"
                };
                let rows = json!([{"id":9,"ref":"refs/heads/main","timestamp":time,"after":BASE}]);
                return format!("HTTP/2.0 200 OK\r\n\r\n{rows}").into_bytes();
            }
            "--method" => {
                template_step("run");
                assert_eq!(
                    args,
                    [
                        "api",
                        "--method",
                        "GET",
                        "repositories/2/actions/workflows/check.yml/runs",
                        "-f",
                        "event=push",
                        "-f",
                        "branch=main",
                        "-f",
                        &format!("head_sha={BASE}"),
                        "-f",
                        "per_page=1"
                    ]
                );
                let mut run = json!({"id":12,"run_attempt":1,"repository":{"id":2},"head_repository":{"id":2},
                    "event":"push","head_branch":"main","path":WORKFLOW,"status":"completed","conclusion":"success",
                    "head_sha":BASE,"head_commit":{"id":BASE,"tree_id":HEAD}});
                match case {
                    "wrong-commit" => run["head_commit"]["id"] = json!(FORK),
                    "no-runs" => return b"{}".to_vec(),
                    "run-id" => run = json!({"id":0}),
                    "attempt" => run = json!({"id":12,"run_attempt":0}),
                    "two-runs" => {
                        return serde_json::to_vec(&json!({"workflow_runs":[{},run]})).unwrap();
                    }
                    "later-attempt" => run["run_attempt"] = json!(7),
                    _ => {}
                }
                json!({"workflow_runs":[run]})
            }
            _ => {
                template_step("jobs");
                let attempt = if case == "later-attempt" { 7 } else { 1 };
                assert_eq!(
                    args,
                    [
                        "api",
                        &format!(
                            "repositories/2/actions/runs/12/attempts/{attempt}/jobs?per_page=100"
                        ),
                        "--paginate",
                        "--slurp"
                    ]
                );
                let check = json!({"name":"Canonical harness check","status":"completed","conclusion":"success"});
                let mut job = json!({"id":14,"run_id":12,"run_attempt":attempt,"head_sha":BASE,"name":"check",
                    "status":"completed","conclusion":"success",
                    "steps":[check]});
                match case {
                    "duplicate-step" => job["steps"] = json!([check, {}, check]),
                    "no-steps" => job["steps"] = Value::Null,
                    "wrong-job" => job = json!({"name":"other"}),
                    "running-step" => job["steps"][0]["status"] = json!("in_progress"),
                    "later-attempt" => job["steps"] = json!([{},check,{"name":"Post"}]),
                    _ => {}
                }
                json!([{"jobs":[job]}])
            }
        };
        serde_json::to_vec(&response).unwrap()
    }

    fn pull_reply(args: &[String], rewritten: bool) -> Vec<u8> {
        let row = match args[1].as_str() {
            "repos/example/project/actions/runs/41/attempts/1" => {
                assert_eq!(args.len(), 2);
                json!({"id":41,"run_attempt":1,"head_sha":HEAD,"event":"pull_request","path":WORKFLOW,
                    "repository":{"full_name":REPOSITORY},"head_repository":{"full_name":REPOSITORY},
                    "head_branch":"feat/x","run_started_at":START})
            }
            "--method" => {
                assert_eq!(&args[2..5], ["GET", "repos/example/project/activity", "-f"]);
                if args[5] == "ref=refs/heads/dev" {
                    assert_eq!(
                        &args[6..],
                        ["-f", "direction=desc", "-f", "per_page=100", "--include"]
                    );
                    let prior = json!([{"id":8,"ref":"refs/heads/dev","after":BASE,"timestamp":"2026-12-03T08:00:00Z"}]);
                    return format!("HTTP/2.0 200 OK\r\n\r\n{prior}").into_bytes();
                }
                assert_eq!(
                    &args[5..],
                    [
                        "ref=refs/heads/feat/x",
                        "-f",
                        "direction=desc",
                        "-f",
                        "activity_type=branch_creation",
                        "-f",
                        "per_page=2"
                    ]
                );
                json!([{"id":9,"activity_type":"branch_creation","ref":"refs/heads/feat/x",
                    "timestamp":"2026-12-03T08:23:23Z","before":"0".repeat(40),"after":FIRST}])
            }
            path => {
                assert_eq!(args.len(), 4);
                assert_eq!(args[2], "--jq");
                let endpoint = |a, b| format!("repos/example/project/compare/{a}...{b}?per_page=1");
                if path == endpoint(BASE, FIRST) {
                    assert_eq!(
                        args[3],
                        "{base:.base_commit.sha,fork:.merge_base_commit.sha}"
                    );
                    json!({"base":BASE,"fork":FORK})
                } else {
                    assert_eq!(
                        args[3],
                        "{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}"
                    );
                    if path == endpoint(FIRST, HEAD) {
                        if rewritten {
                            json!({"base":FIRST,"merge_base":FORK,"status":"diverged"})
                        } else {
                            json!({"base":FIRST,"merge_base":FIRST,"status":"ahead"})
                        }
                    } else if rewritten {
                        assert_eq!(path, endpoint(FORK, HEAD));
                        json!({"base":FORK,"merge_base":BASE,"status":"behind"})
                    } else {
                        assert!(path == endpoint(FORK, FIRST) || path == endpoint(FORK, BASE));
                        json!({"base":FORK,"merge_base":FORK,"status":"ahead"})
                    }
                }
            }
        };
        serde_json::to_vec(&row).unwrap()
    }

    fn promotion_reply(args: &[String], unrelated: bool) -> Vec<u8> {
        let path = args[1].as_str();
        let row = if path == format!("repos/{REPOSITORY}/compare/{BASE}...{CANDIDATE}?per_page=1") {
            assert_eq!(
                &args[2..],
                [
                    "--jq",
                    "{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}"
                ]
            );
            if unrelated {
                json!({"base":BASE,"merge_base":FORK,"status":"diverged"})
            } else {
                json!({"base":BASE,"merge_base":BASE,"status":"ahead"})
            }
        } else {
            assert!(!unrelated);
            assert_eq!(&args[2..], ["--paginate", "--slurp"]);
            if path
                == format!(
                    "repos/{REPOSITORY}/actions/workflows/check.yml/runs?branch=main&event=push&head_sha={CANDIDATE}&per_page=100"
                )
            {
                json!([{"total_count":1,"workflow_runs":[{"id":38,"run_attempt":2,
                    "repository":{"full_name":REPOSITORY},"head_repository":{"full_name":REPOSITORY},
                    "head_sha":CANDIDATE,"head_branch":"main","path":WORKFLOW,"event":"push",
                    "status":"completed","conclusion":"success"}]}])
            } else {
                assert_eq!(
                    path,
                    format!("repos/{REPOSITORY}/actions/runs/38/jobs?filter=all&per_page=100")
                );
                json!([{"jobs":[{"id":302,"name":"check","run_id":38,"run_attempt":2,
                    "head_sha":CANDIDATE,"status":"completed","conclusion":"success"}]}])
            }
        };
        serde_json::to_vec(&row).unwrap()
    }

    const UPLOAD: &str = "chrono-unit-ci-41-1";
    const DOWNLOADED: &str = ".chrono-harness/state/collection/downloads/gather-fixture/ci/41/1/";
    const SECOND_UPLOAD: &str = "chrono-unit-zz-41-2";
    const FIRST_MULTI: &str =
        ".chrono-harness/state/collection/downloads/gather-fixture-ci/ci/41/1/";
    const SECOND_DOWNLOADED: &str =
        ".chrono-harness/state/collection/downloads/gather-fixture-zz/zz/41/2/";
    const GATHER_REPORT: &str = ".chrono-harness/state/collection/gather.json";

    fn multi_transfer(case: &str) -> bool {
        matches!(case, "multi-report" | "multi-context" | "multi-producer")
    }

    fn retry_case(case: &str) -> bool {
        matches!(case, "retry-success" | "retry-denied" | "retry-exhausted")
    }

    // Attempt 3 aggregates a carried job listed at 2, produced and uploaded at 1.
    fn transfer_reply(args: &[String], case: &str) -> Vec<u8> {
        let run = format!("repos/{REPOSITORY}/actions/runs/41");
        let job = json!({"id":93,"run_id":41,"run_attempt":2,"head_sha":CANDIDATE,
            "name":"CI / proofs and consumers","status":"completed","conclusion":"success"});
        let second = json!({"id":94,"run_id":41,"run_attempt":3,"head_sha":CANDIDATE,
            "name":"Second native unit","status":"completed","conclusion":"success"});
        let response = if args == ["api", &run] {
            json!({"id":41,"run_attempt":3,"head_sha":CANDIDATE,"event":"push",
                "status":"in_progress","path":WORKFLOW,"repository":{"full_name":REPOSITORY}})
        } else if args
            == [
                "api",
                &format!("{run}/jobs?filter=all&per_page=50"),
                "--paginate",
                "--slurp",
            ]
        {
            let detector = json!({"id":91,"run_id":41,"run_attempt":1,"head_sha":CANDIDATE,
                "name":"Detect registered DELTA","status":"completed","conclusion":"success"});
            let mut prior = job.clone();
            prior["run_attempt"] = json!(1);
            prior["id"] = json!(89);
            let mut listed = job;
            listed["status"] = json!("in_progress");
            listed["conclusion"] = Value::Null;
            if case == "missing" {
                listed.as_object_mut().unwrap().remove("conclusion");
            }
            if multi_transfer(case) {
                let mut selected = second.clone();
                selected["status"] = json!("in_progress");
                selected["conclusion"] = Value::Null;
                json!([{"jobs":[selected, listed, detector]},{"jobs":[prior]}])
            } else {
                json!([{"jobs":[listed,detector]},{"jobs":[prior]}])
            }
        } else if args == ["api", "repos/example/project/actions/jobs/93"] {
            let mut detail = job;
            if matches!(case, "stale" | "first") {
                detail["run_attempt"] = json!(1);
            }
            detail
        } else if args == ["api", "repos/example/project/actions/jobs/94"] && multi_transfer(case) {
            second
        } else if args
            == [
                "api",
                &format!("{run}/artifacts?per_page=100"),
                "--paginate",
                "--slurp",
            ]
        {
            let first = json!({"id":92,"name":UPLOAD,"expired":false,
                "workflow_run":{"id":41,"head_sha":CANDIDATE},
                "archive_download_url":"https://api.github.com/repos/example/project/actions/artifacts/92/zip"});
            if multi_transfer(case) {
                json!([{"artifacts":[{"id":95,"name":SECOND_UPLOAD,"expired":false,
                    "workflow_run":{"id":41,"head_sha":CANDIDATE},
                    "archive_download_url":"https://api.github.com/repos/example/project/actions/artifacts/95/zip"}]},
                    {"artifacts":[first]}])
            } else {
                json!([{"artifacts":[first]}])
            }
        } else if args[0] == "run" {
            assert_eq!(args.len(), 9);
            let second = multi_transfer(case) && args[6] == SECOND_UPLOAD;
            assert_eq!(
                &args[..8],
                [
                    "run",
                    "download",
                    "41",
                    "--repo",
                    REPOSITORY,
                    "--name",
                    if second { SECOND_UPLOAD } else { UPLOAD },
                    "--dir"
                ]
            );
            let path = Path::new(&args[8]);
            if retry_case(case) {
                assert_eq!(
                    path,
                    env::current_dir()
                        .unwrap()
                        .join(DOWNLOADED)
                        .join("attempt-2")
                );
            } else {
                let expected = if second {
                    SECOND_DOWNLOADED
                } else if multi_transfer(case) {
                    FIRST_MULTI
                } else {
                    DOWNLOADED
                };
                assert!(path.ends_with(expected), "{path:?}");
            }
            for member in ["event.json", "check.json"] {
                let source = if second {
                    ".chrono-harness/state/zz"
                } else {
                    ".chrono-harness/state/ci"
                };
                let mut bytes = fs::read(Path::new(source).join(member)).unwrap();
                if (matches!(
                    case,
                    "context" | "adoption-false" | "reference-refused" | "settle-refused"
                ) && member == "event.json")
                    || (case == "report" && member == "check.json")
                    || (second
                        && matches!(
                            (case, member),
                            ("multi-context", "event.json") | ("multi-report", "check.json")
                        ))
                {
                    bytes.push(b'\n');
                }
                publish(&path.join(member), &bytes);
                if case == "context" || second && case == "multi-context" {
                    break;
                } // A missing report must not mask the context error.
            }
            return Vec::new();
        } else {
            assert_eq!(
                args,
                [
                    "api",
                    &format!("repos/{REPOSITORY}/contents/{WORKFLOW}?ref={CANDIDATE}"),
                    "--header",
                    "Accept: application/vnd.github.raw"
                ]
            );
            return fs::read(WORKFLOW).unwrap();
        };
        serde_json::to_vec(&response).unwrap()
    }

    fn transfer(root: &Path, command: impl Fn(&str) -> Command, mut request: Value, case: &str) {
        let context_path = root.join(".chrono-harness/state/ci/event.json");
        let raw_event = fs::read(&context_path).unwrap();
        // Preserve the exact spelling across the 64 KiB read boundary, including a short last block.
        let mut context = vec![b' '; 65536];
        context.extend_from_slice(raw_event.trim_ascii_end());
        fs::write(&context_path, &context).unwrap();
        let mut report =
            serde_json::to_vec(&json!({"artifacts":{(PAIR):{"sha256":digest(b"unit pair")}}}))
                .unwrap();
        report.resize(65537, b' ');
        publish(&root.join(".chrono-harness/state/ci/check.json"), &report);
        let output = command("unit_ci")
            .args([
                "production",
                "--host-root",
                ".",
                "--config",
                PROVIDER,
                "--unit",
                "ci",
                "--github-output",
                "job-output",
            ])
            .output()
            .unwrap();
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{output:?}"
        );
        let line = fs::read_to_string(root.join("job-output")).unwrap();
        assert_eq!(
            line.strip_prefix("production=").unwrap().as_bytes(),
            output.stdout
        );
        let mut receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["context_sha256"], digest(&context));
        assert_eq!(receipt["report_sha256"], digest(&report));
        assert_eq!(receipt["artifact"], UPLOAD);
        let production = match case {
            "first" => "{".to_string(),
            "future" => {
                receipt["native_run"]["run_attempt"] = json!(3);
                receipt["artifact"] = json!("chrono-unit-ci-41-3");
                receipt.to_string()
            }
            _ => line
                .strip_prefix("production=")
                .unwrap()
                .trim_end()
                .to_string(),
        };
        let detected = fs::read_to_string(root.join("detector-output")).unwrap();
        let (detected, last) = if multi_transfer(case) {
            (detected.strip_suffix("unit_zz=true\n").unwrap(), true)
        } else {
            (detected.as_str(), false)
        };
        let detection = detected
            .strip_prefix("detection=")
            .unwrap()
            .strip_suffix("\nunit_ci=true\n")
            .unwrap();
        let mut needs = json!({"detect":{"result":"success","outputs":{"detection":detection,"unit_ci":"true"}},
            "unit_ci":{"result":"success","outputs":{"production":production}}});
        if multi_transfer(case) {
            assert!(last);
            let mut second: Value = serde_json::from_slice(&raw_event).unwrap();
            second["native_run"]["job"] = json!("unit_zz");
            second["native_run"]["run_attempt"] = json!(2);
            second["canonical_argv"][3] = json!("zz");
            second["scope"]["unit"] = json!("zz");
            publish(
                &root.join(".chrono-harness/state/zz/event.json"),
                second.to_string().as_bytes(),
            );
            publish(
                &root.join(".chrono-harness/state/zz/check.json"),
                b"{\"artifacts\":{}}",
            );
            let output = command("unit_zz")
                .env("GITHUB_RUN_ATTEMPT", "2")
                .args([
                    "production",
                    "--host-root",
                    ".",
                    "--config",
                    PROVIDER,
                    "--unit",
                    "zz",
                    "--github-output",
                    "second-job-output",
                ])
                .output()
                .unwrap();
            assert!(
                output.status.success() && output.stderr.is_empty(),
                "{output:?}"
            );
            let mut receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(receipt["artifact"], SECOND_UPLOAD);
            if case == "multi-producer" {
                receipt["native_run"]["job"] = json!("unit_ci");
            }
            needs["detect"]["outputs"]["unit_zz"] = json!("true");
            needs["unit_zz"] =
                json!({"result":"success","outputs":{"production":receipt.to_string()}});
        }
        request["selection"] = json!({"kind":"collect"});
        request["native_artifacts"]["directory"] = json!(".chrono-harness/state/collection/");
        let raw = serde_json::to_vec(&request).unwrap();
        publish(&root.join("expected-request"), &raw);
        fs::write(root.join("transfer-case"), case).unwrap();
        if case.starts_with("descriptor-") {
            publish(&root.join("transfer-descriptors"), case.as_bytes());
        }
        let mut stdin = tempfile::tempfile().unwrap();
        stdin.write_all(&raw).unwrap();
        stdin.rewind().unwrap();
        let mut aggregate = command("aggregate");
        if case.starts_with("descriptor-") {
            use std::os::unix::ffi::OsStringExt;
            let inherited = match case {
                "descriptor-empty-prefix" => std::ffi::OsString::new(),
                "descriptor-nonutf-prefix" => std::ffi::OsString::from_vec(vec![255]),
                _ => std::ffi::OsString::from("2"),
            };
            aggregate.env("CHRONO_PROCESS_FDS", inherited);
        }
        let result = aggregate
            .env("GITHUB_RUN_ATTEMPT", "3")
            .env("CHRONO_CI_NEEDS", needs.to_string())
            .env("CHRONO_CI_DETECTION", detection)
            .args([
                "check-inputs",
                "--config",
                PROVIDER,
                "--event-env",
                "GITHUB_EVENT_NAME",
                "--payload-env",
                "GITHUB_EVENT_PATH",
                "--revision-env",
                "CHRONO_WORKFLOW_REVISION",
                "--repository-env",
                "GITHUB_REPOSITORY",
            ])
            .stdin(Stdio::from(stdin))
            .output()
            .unwrap();
        let diagnostic = String::from_utf8(result.stderr).unwrap();
        if case == "transport-missing" {
            assert_eq!(result.status.code(), Some(1));
            assert_eq!(diagnostic, "E_CI: executable not found: gh\n");
            assert!(result.stdout.is_empty());
            assert!(!root.join(GATHER_REPORT).exists());
            assert!(!root.join("transport-binding-called").exists());
            return;
        }
        if matches!(
            case,
            "descriptor-short"
                | "descriptor-truncated"
                | "descriptor-overflow"
                | "descriptor-marker"
        ) {
            let expected = match case {
                "descriptor-short" => "incomplete retained descriptor transfer",
                "descriptor-overflow" => "invalid retained descriptor count",
                _ => "invalid retained descriptor transfer",
            };
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            assert!(diagnostic.contains(expected), "{case}: {diagnostic}");
            assert_eq!(fs::read(root.join("descriptor-offsets")).unwrap(), b"0\n");
            assert!(!root.join("received-descriptors").exists());
            assert!(
                !root
                    .join(".chrono-harness/state/collection/manifest.json")
                    .exists()
            );
            return;
        }
        if case == "descriptor-nonutf-prefix" {
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            assert_eq!(diagnostic, "E_CI: non-UTF8 ownership descriptors\n");
            assert_eq!(
                fs::read(root.join("descriptor-offsets")).unwrap(),
                b"0\n32\n"
            );
            assert!(!root.join("received-descriptors").exists());
            return;
        }
        let read = |path: &str| -> Value {
            let bytes = fs::read(root.join(path))
                .unwrap_or_else(|e| panic!("{case} {path}: {e} {diagnostic}"));
            serde_json::from_slice(&bytes).unwrap()
        };
        if matches!(
            case,
            "adoption-false" | "reference-refused" | "settle-refused"
        ) {
            let raw = fs::read_to_string(root.join("gather-storage")).unwrap();
            let calls: Vec<Value> = raw
                .lines()
                .map(|row| serde_json::from_str(row).unwrap())
                .collect();
            let kinds: Vec<_> = calls
                .iter()
                .map(|q| {
                    q["action"]["kind"]
                        .as_str()
                        .unwrap_or_else(|| q["operation"].as_str().unwrap())
                })
                .collect();
            let error = "unit ci artifact differs from original production output";
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            let reference = calls
                .iter()
                .find(|q| q["action"]["kind"] == "reference")
                .unwrap();
            let saved = reference["action"]["path"].as_str().unwrap();
            let original = read(saved);
            assert_eq!(original["error"], error);
            assert!(original["result"].is_null());
            assert_eq!(reference["action"]["slot"], GATHER_REPORT);
            assert_eq!(
                reference["action"]["inputs"],
                json!([".chrono-harness/state/collection/downloads/gather-fixture"])
            );
            assert!(
                !root
                    .join(".chrono-harness/state/collection/manifest.json")
                    .exists()
            );
            match case {
                "adoption-false" => {
                    assert_eq!(
                        kinds,
                        ["inventory", "retain-diagnostic", "reference", "settle"]
                    );
                    assert_eq!(calls[1]["action"]["path"], saved);
                    assert_eq!(
                        diagnostic,
                        format!("E_CI: {error}; original gather: {saved}\n")
                    );
                }
                "reference-refused" => {
                    assert_eq!(kinds, ["inventory", "reference"]);
                    assert!(!root.join(GATHER_REPORT).exists());
                    assert_eq!(diagnostic, "E_CI: storage rejected gather reference\n");
                }
                "settle-refused" => {
                    assert_eq!(kinds, ["inventory", "reference", "settle"]);
                    assert_eq!(calls[2]["action"]["path"], saved);
                    assert_eq!(calls[2]["action"]["slot"], GATHER_REPORT);
                    assert_eq!(read(GATHER_REPORT)["error"], error);
                    assert_eq!(diagnostic, "E_CI: storage rejected gather settle\n");
                }
                _ => unreachable!(),
            }
            return;
        }
        let gathered = read(GATHER_REPORT);
        let path = gathered["retained_report"].as_str().unwrap();
        let original = read(path);
        let processes = original["processes"].as_array().unwrap();
        let manifest = ".chrono-harness/state/collection/manifest.json";
        if multi_transfer(case) {
            let error = if case == "multi-producer" {
                "unit zz original producer binding invalid"
            } else {
                "unit zz artifact differs from original production output"
            };
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            assert_eq!(
                diagnostic,
                format!("E_CI: {error}; original gather: {path}\n")
            );
            assert_eq!(original["error"], error);
            assert!(original["result"].is_null());
            assert!(!root.join(manifest).exists());
            assert_eq!(
                processes[2]["argv"][1],
                "repos/example/project/actions/jobs/93"
            );
            assert_eq!(
                processes.get(3).map(|row| &row["argv"][1]),
                Some(&json!("repos/example/project/actions/jobs/94")),
                "{case}: {diagnostic}"
            );
            if case == "multi-producer" {
                assert_eq!(processes.len(), 4);
                assert!(!root.join(FIRST_MULTI).exists());
            } else {
                assert_eq!(
                    processes.len(),
                    8,
                    "only one artifact listing, first workflow read, then second download"
                );
                assert_eq!(
                    processes[4]["argv"][1],
                    "repos/example/project/actions/runs/41/artifacts?per_page=100"
                );
                assert_eq!(processes[5]["argv"][6], UPLOAD);
                assert_eq!(
                    processes[6]["argv"][1],
                    format!("repos/{REPOSITORY}/contents/{WORKFLOW}?ref={CANDIDATE}")
                );
                assert_eq!(processes[7]["argv"][6], SECOND_UPLOAD);
                assert_eq!(
                    fs::read(root.join(FIRST_MULTI).join("event.json")).unwrap(),
                    context
                );
                assert_eq!(
                    fs::read(root.join(FIRST_MULTI).join("check.json")).unwrap(),
                    report
                );
                assert_eq!(
                    root.join(SECOND_DOWNLOADED).join("check.json").exists(),
                    case == "multi-report"
                );
                let calls: Vec<Value> = fs::read_to_string(root.join("multi-retention"))
                    .unwrap()
                    .lines()
                    .map(|row| serde_json::from_str(row).unwrap())
                    .collect();
                assert_eq!(calls.len(), 2);
                assert_eq!(calls[0]["kind"], "reference");
                assert_eq!(calls[0]["path"], path);
                assert_eq!(
                    calls[0]["inputs"],
                    json!([
                        ".chrono-harness/state/collection/downloads/gather-fixture-ci",
                        ".chrono-harness/state/collection/downloads/gather-fixture-zz"
                    ])
                );
                assert_eq!(calls[1]["kind"], "settle");
                assert_eq!(calls[1]["path"], path);
            }
            return;
        }
        let rejected = "unit ci latest native execution did not uniquely succeed";
        let (count, error) = match case {
            "missing" => (2, rejected),
            "stale" | "first" => (3, rejected),
            "future" => (3, "unit ci original producer binding invalid"),
            "context" | "report" => (
                5,
                "unit ci artifact differs from original production output",
            ),
            "carried"
            | "descriptor-complete"
            | "descriptor-empty-prefix"
            | "managed-gather"
            | "transport-path" => (7, ""),
            "retry-success" => (8, ""),
            "retry-denied" => (
                5,
                "GitHub transport failed; original bounded process evidence retained",
            ),
            "retry-exhausted" => (
                6,
                "GitHub transport failed; original bounded process evidence retained",
            ),
            _ => unreachable!(),
        };
        assert_eq!(processes.len(), count, "{case}: {diagnostic}");
        if count >= 3 {
            assert_eq!(
                processes[2]["argv"],
                json!(["api", "repos/example/project/actions/jobs/93"])
            );
        }
        if count >= 5 {
            assert_eq!(processes[4]["argv"][5], "--name");
            assert_eq!(processes[4]["argv"][6], UPLOAD);
        }
        if retry_case(case) {
            let decisions: Vec<_> = processes.iter().filter_map(|p| p.get("download")).collect();
            let expected: &[(&str, Option<u16>)] = match case {
                "retry-success" => &[("retry", Some(503)), ("completed", None)],
                "retry-denied" => &[("failed", Some(403))],
                "retry-exhausted" => &[("retry", Some(503)), ("failed", Some(503))],
                _ => unreachable!(),
            };
            assert_eq!(decisions.len(), expected.len(), "{case}");
            for (i, (decision, (action, status))) in decisions.iter().zip(expected).enumerate() {
                assert_eq!(decision["attempt"], i + 1);
                assert_eq!(decision["http_status"], json!(status));
                assert_eq!(decision["action"], *action);
                assert_eq!(
                    decision["directory"],
                    format!("{DOWNLOADED}attempt-{}", i + 1)
                );
            }
            assert_eq!(processes[4]["stdout_bytes"], json!(b"short"));
            assert_eq!(
                processes[4]["stderr_bytes"],
                if case == "retry-denied" {
                    json!(b"HTTP 403: refused\n")
                } else {
                    json!(b"HTTP 503: unavailable\n")
                }
            );
            if case == "retry-success" {
                let wire = fs::read_to_string(root.join("transport-limits")).unwrap();
                let calls: Vec<Value> = wire
                    .lines()
                    .map(|row| serde_json::from_str(row).unwrap())
                    .collect();
                assert_eq!(calls.len(), processes.len());
                let cap = 8_388_608;
                let length = |row: &Value, stream: &str| row[stream].as_array().unwrap().len();
                let artifacts = length(&processes[3], "stdout_bytes");
                let next_out = artifacts + length(&processes[4], "stdout_bytes");
                let next_err =
                    length(&processes[3], "stderr_bytes") + length(&processes[4], "stderr_bytes");
                let last_out = next_out
                    + length(&processes[5], "stdout_bytes")
                    + length(&processes[6], "stdout_bytes");
                let last_err = next_err
                    + length(&processes[5], "stderr_bytes")
                    + length(&processes[6], "stderr_bytes");
                assert_ne!(next_out, next_err, "independent cumulative stream charges");
                let limits = calls
                    .iter()
                    .map(|row| row["limit"].as_u64().unwrap())
                    .collect::<Vec<_>>();
                assert_eq!(
                    limits,
                    [
                        cap,
                        cap,
                        cap,
                        cap,
                        cap - artifacts as u64,
                        cap - next_out.max(next_err) as u64,
                        cap - next_out.max(next_err) as u64,
                        cap - last_out.max(last_err) as u64
                    ],
                    "transport output limits"
                );
                for (index, row) in calls.iter().enumerate() {
                    assert_eq!(row["configured"], 60, "declared timeout");
                    let seconds = row["duration"]["secs"].as_u64().unwrap();
                    let nanos = row["duration"]["nanos"].as_u64().unwrap();
                    if index >= 3 {
                        assert!(seconds < 60, "bounded transport duration at {index}: {row}");
                    } else {
                        assert_eq!(
                            (seconds, nanos),
                            (60, 0),
                            "normal transport duration at {index}"
                        );
                    }
                }
            }
        }
        if !error.is_empty() {
            assert_eq!(result.status.code(), Some(1), "{case}");
            assert!(result.stdout.is_empty() && !root.join(manifest).exists());
            assert_eq!(gathered["error"], error);
            assert_eq!(original["error"], error);
            assert!(original["result"].is_null());
            assert_eq!(
                diagnostic,
                format!("E_CI: {error}; original gather: {path}\n")
            );
            return;
        }
        assert!(
            result.status.success() && diagnostic.is_empty(),
            "{diagnostic}"
        );
        if matches!(case, "descriptor-complete" | "descriptor-empty-prefix") {
            let offsets = fs::read_to_string(root.join("descriptor-offsets")).unwrap();
            let offsets: Vec<_> = offsets.lines().collect();
            assert!(!offsets.is_empty());
            assert!(offsets.chunks(2).all(|pair| pair == ["0", "32"]));
            assert!(root.join("received-descriptors").is_file());
        }
        if case == "managed-gather" {
            let sessions = fs::read_to_string(root.join("gather-sessions")).unwrap();
            let sessions: Vec<_> = sessions.lines().collect();
            assert_eq!(
                sessions.len(),
                1,
                "one live retained session across preparation and gather"
            );
            let raw = fs::read_to_string(root.join("gather-storage")).unwrap();
            let calls: Vec<Value> = raw
                .lines()
                .map(|row| serde_json::from_str(row).unwrap())
                .collect();
            assert_eq!(calls.len(), 2);
            let path = ".chrono-harness/state/collection/downloads/gather-fixture";
            assert_eq!(
                calls[0],
                json!({"kind":"create-member","path":path,"name":"ci/41/1"})
            );
            assert_eq!(calls[1]["kind"], "complete");
            assert_eq!(calls[1]["path"], path);
            assert_eq!(
                calls[1]["outcome"]["result"],
                DOWNLOADED.trim_end_matches('/')
            );
            assert!(calls[1]["outcome"]["error"].is_null());
        }
        verify_preparation(
            root,
            &request,
            &serde_json::from_slice(&result.stdout).unwrap(),
            true,
        );
        let accepted = &original["result"];
        assert_eq!(accepted["status"], "gathered-unjudged");
        assert_eq!(accepted["run_attempt"], 3);
        assert_eq!(
            accepted["units"],
            json!([{"unit":"ci","run":41,"attempt":1,"artifact":UPLOAD,
            "latest_job_attempt":2,"job_id":93,"conclusion":"success","report_sha256":digest(&report),
            "workflow_source_revision":CANDIDATE,"workflow_sha256":digest(&fs::read(root.join(WORKFLOW)).unwrap())}])
        );
        let reports = read(manifest)["reports"].clone();
        assert_eq!(reports.as_array().unwrap().len(), 1);
        let directory = if retry_case(case) {
            format!("{DOWNLOADED}attempt-2/")
        } else {
            DOWNLOADED.to_owned()
        };
        assert_eq!(reports[0]["path"], format!("{directory}check.json"));
        assert_eq!(reports[0]["sha256"], digest(&report));
        assert_eq!(
            fs::read(root.join(DOWNLOADED).join(if retry_case(case) {
                "attempt-2/event.json"
            } else {
                "event.json"
            }))
            .unwrap(),
            context
        );
        assert_eq!(
            fs::read(root.join(DOWNLOADED).join(if retry_case(case) {
                "attempt-2/check.json"
            } else {
                "check.json"
            }))
            .unwrap(),
            report
        );
    }

    fn mock_observed() {
        let mut input = std::io::stdin().lock();
        let mut line = String::new();
        input.read_line(&mut line).unwrap();
        let request: Value = serde_json::from_str(&line).unwrap();
        let command = &request["command"];
        let args: Vec<String> = serde_json::from_value(command["args"].clone()).unwrap();
        let env = command["env"].as_object().unwrap();
        for name in ["GH_TOKEN", "GITHUB_TOKEN", "OTHER_SECRET"] {
            assert!(!env.contains_key(name), "{name}");
        }
        let get = |key: &str| {
            let i = args.iter().position(|arg| arg == key).unwrap();
            args[i + 1].as_str()
        };
        let script = env["MOCK_CASE"].as_str().unwrap();
        if Path::new("transfer-descriptors").is_file() && args.first().is_some_and(|a| a == "api") {
            use std::os::unix::fs::FileExt;
            let case = fs::read_to_string("transfer-descriptors").unwrap();
            let descriptors = std::env::var("CHRONO_PROCESS_FDS").unwrap();
            let prefix = if case == "descriptor-empty-prefix" {
                ","
            } else {
                "2,"
            };
            let descriptors: Vec<_> = descriptors
                .strip_prefix(prefix)
                .unwrap()
                .split(',')
                .collect();
            assert_eq!(descriptors.len(), 33);
            let unique: std::collections::BTreeSet<_> = descriptors.iter().collect();
            assert_eq!(unique.len(), 33);
            // A pipe carrying a number alone would not make these file descriptors usable.
            assert!(
                descriptors
                    .iter()
                    .all(|fd| fs::metadata(format!("/dev/fd/{fd}")).is_ok())
            );
            for (position, fd) in descriptors.iter().enumerate() {
                let file = fs::File::open(format!("/dev/fd/{fd}")).unwrap();
                let mut value = [0];
                file.read_exact_at(&mut value, 0).unwrap();
                assert_eq!(usize::from(value[0]), position, "descriptor order");
            }
            publish(Path::new("received-descriptors"), b"33");
        }
        if script == "lookup" {
            let root = env::current_dir().unwrap();
            let exe = env::args().next().unwrap();
            assert_eq!(
                env::args().skip(1).collect::<Vec<_>>(),
                ["exec-with-descriptors-v1", &exe, "observed-command-v1"]
            );
            let source = if Path::new(&exe) == Path::new("./.chrono-harness/bin/chrono-harness") {
                "local"
            } else {
                assert_eq!(Path::new(&exe), root.join("search/chrono-harness"));
                "search"
            };
            assert_eq!(
                args,
                [
                    "api",
                    "repos/o/r/actions/runs/7/artifacts?per_page=100",
                    "--paginate",
                    "--slurp"
                ]
            );
            assert_eq!(command["program"], json!(root.join("search/gh")));
            assert_eq!(request["expected_sha256"], digest(b"lookup fixture"));
            assert_eq!(input.read(&mut [0]).unwrap(), 0);
            let mut calls = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open("calls")
                .unwrap();
            writeln!(calls, "{source}").unwrap();
            eprintln!("{source}");
            std::process::exit(2);
        }
        if matches!(args[0].as_str(), "capture" | "capture-delta") {
            let here = env::current_dir().unwrap();
            let baseline = here.ends_with("checkout");
            if !baseline && script == "ordinary" {
                assert!(Path::new(PAIR).parent().unwrap().is_dir());
                assert!(Path::new(UNIT_OUT).is_dir());
            }
            if matches!(
                script,
                "ordinary" | "migration" | "detector" | "detector-shared" | "collection"
            ) {
                let directory = match script {
                    "detector" | "detector-shared" => ".chrono-harness/state/detector/preparation",
                    "collection" => AGGREGATE_OUT,
                    _ => UNIT_OUT,
                };
                let snapshot = format!("{directory}/native-candidate-inputs.json");
                let delta = matches!(script, "detector" | "collection");
                let mut expected = vec![
                    if delta { "capture-delta" } else { "capture" },
                    "--host-root",
                    ".",
                    "--config",
                    PROFILE,
                    "--commit",
                    if baseline { BASE } else { CANDIDATE },
                    "--output",
                    if baseline {
                        ".chrono-harness/state/ci-base-inputs.json"
                    } else {
                        &snapshot
                    },
                ];
                if !delta && (!baseline || script == "ordinary") {
                    expected.extend(["--unit", "ci"]);
                }
                if baseline || delta {
                    expected.extend(["--base", BASE, "--candidate", CANDIDATE]);
                }
                if script == "collection" {
                    expected.extend(["--scope", "collection"]);
                }
                if baseline {
                    let candidate = here.ancestors().nth(4).unwrap();
                    expected.extend(["--candidate-root", candidate.to_str().unwrap()]);
                }
                assert_eq!(args, expected, "{script} capture in {}", here.display());
            }
            let count = |flag: &str| args.iter().filter(|v| *v == flag).count();
            assert_eq!(get("--host-root"), ".");
            assert_eq!(get("--commit"), if baseline { BASE } else { CANDIDATE });
            assert_eq!(count("--candidate-root"), usize::from(baseline));
            if baseline {
                let candidate = Path::new(get("--candidate-root"));
                assert!(candidate.is_absolute());
                assert!(Path::new(command["program"].as_str().unwrap()).starts_with(candidate));
                assert!(here.starts_with(candidate.join(".chrono-harness/state")));
            }
            let pair = baseline || args[0] == "capture-delta";
            for (key, oid) in [("--base", BASE), ("--candidate", CANDIDATE)] {
                assert_eq!(count(key), usize::from(pair));
                if pair {
                    assert_eq!(get(key), oid);
                }
            }
        }
        let (mut exit, mut stdout, mut stderr) =
            (0, b"process-output\n".as_slice(), b"".as_slice());
        let mut failure = None;
        let (mut out_done, mut err_done) = (true, true);
        let response;
        match args[0].as_str() {
            action @ ("inventory-all" | "inventory-group") if script == "inventory" => {
                let mut calls = fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open("listing-calls")
                    .unwrap();
                writeln!(calls, "{action}").unwrap();
                let program = env::current_dir().unwrap().join("./inventory-stub");
                assert_eq!(command["program"], json!(program));
                assert_eq!(
                    request["expected_sha256"],
                    digest(b"inventory listing fixture")
                );
                let fractional = env["INVENTORY_CASE"] == "fractional-timeout";
                let timeout = if fractional {
                    json!({"secs":1,"nanos":250000000})
                } else {
                    json!({"secs":2,"nanos":0})
                };
                assert_eq!(request["timeout"], timeout);
                assert_eq!(command["timeout_seconds"], 2);
                assert_eq!(command["output_limit_bytes"], 8192);
                assert_eq!(input.read(&mut [0]).unwrap(), 0);
                let ignored =
                    fs::read("listing-calls").unwrap() == b"inventory-all\ninventory-all\n";
                let expected = match (env["INVENTORY_CASE"].as_str(), action, ignored) {
                    (Some("separator"), "inventory-all", false) => {
                        vec![action, "--", "--exact", "", "--list"]
                    }
                    (Some("separator"), "inventory-all", true) => {
                        vec![action, "--", "--exact", "", "--ignored", "--list"]
                    }
                    (Some("separator"), "inventory-group", _) => {
                        vec![action, "--quiet", "--", "--list"]
                    }
                    (_, _, true) => vec![action, "", "--", "--ignored", "--list"],
                    _ => vec![action, "", "--", "--list"],
                };
                assert_eq!(args, expected);
                stderr = INVENTORY_BINARIES;
                stdout = if ignored {
                    if env["INVENTORY_CASE"] == "ignored-nonzero" {
                        exit = 23;
                        stderr = b"\xfe";
                        b"\xff"
                    } else if env["INVENTORY_CASE"] == "ignored-member" {
                        b"one: test\n1 test, 0 benchmarks\n0 tests, 0 benchmarks\n"
                    } else {
                        b"0 tests, 0 benchmarks\n\n0 tests, 0 benchmarks\n"
                    }
                } else {
                    match env["INVENTORY_CASE"].as_str().unwrap() {
                        kind @ ("capture" | "partial" | "nonzero" | "receipt-refused"
                        | "complete-refused") => {
                            exit = 23;
                            out_done = matches!(kind, "nonzero" | "complete-refused");
                            failure = (kind == "capture").then_some("read error");
                            stderr = b"\xfe";
                            b"\xff"
                        }
                        "stderr-order" => {
                            stderr = INVENTORY_REVERSED_BINARIES;
                            b"unexpected row\n"
                        }
                        "malformed-cargo-row" => {
                            stderr = b"     Running tests/beta.rs (target/beta-00ae)\n\
                                       Running tests/alpha.rs (target/alpha-deadbeef\n";
                            b"unexpected row\n"
                        }
                        "stdout-before-binaries" => {
                            stderr = INVENTORY_REVERSED_BINARIES;
                            b"x\xff"
                        }
                        "stdout-before-stderr" => {
                            stderr = b"\xfe";
                            b"x\xff"
                        }
                        "stderr-before-lookup" => {
                            stderr = b"\xfe";
                            b"unexpected row\n"
                        }
                        "duplicate" => b"one: test\none: test\n2 tests, 0 benchmarks\n",
                        "short-suite" => b"one: test\n1 test, 0 benchmarks\ntwo: test\n",
                        "unfinished-tests" => {
                            b"one: test\n1 test, 0 benchmarks\ntwo: test\n1 test, 0 benchmarks\nleftover: test\n"
                        }
                        "missing-suite" => b"one: test\n1 test, 0 benchmarks\n",
                        "unexpected-row" => {
                            b"one: test\n1 test, 0 benchmarks\n  unexpected row \t\n1 test, 1 benchmark\n"
                        }
                        "overflowing-count" => b"one: test\n1 test, 184467440737095516160 benchmarks\n",
                        "listing-frames" => {
                            stderr = b"noise\r\n     Running tests/alpha.rs (legacy (target/alpha-deadbeef)\r\n\
                                       \r\n     Running tests/beta.rs (target/beta-00ae)";
                            b"one: test\r\n+01 tests, +0 benchmark\r\n\r\n\
                              two, 0 benchmarks: test\r\n1 test, 0 benchmarks"
                        }
                        "group-binary-order" if action == "inventory-group" => {
                            stderr = INVENTORY_REVERSED_BINARIES;
                            b"two, 0 benchmarks: test\n1 test, 0 benchmarks\none: test\n1 test, 0 benchmarks\n"
                        }
                        "group-omission" if action == "inventory-group" => {
                            b"one: test\n1 test, 0 benchmarks\n\n0 tests, 0 benchmarks\n"
                        }
                        _ => INVENTORY_LISTING,
                    }
                };
            }
            _ if script == "trace" => {
                response = trace_observation(&args, &request, &mut input);
                stdout = &response;
                match (args[0].as_str(), env["TRACE_REPLY"].as_str().unwrap()) {
                    ("api", "gh-exit") | ("judge-evidence-v1", "runner-exit") => {
                        exit = 23;
                        stderr = b"denied\xff\n";
                    }
                    ("api", "gh-failure") | ("judge-evidence-v1", "runner-failure") => {
                        exit = 23;
                        failure = Some("read error");
                        out_done = false;
                    }
                    // Consumer-only combinations: current Runner reports a failure too.
                    ("api", "gh-short") => out_done = false,
                    ("judge-evidence-v1", "runner-short") => err_done = false,
                    ("judge-evidence-v1", "runner-invalid") => stdout = b"!",
                    ("judge-evidence-v1", "runner-shape") => stdout = br#"{"Ok":[]}"#,
                    ("judge-evidence-v1", "runner-reject") => stdout = br#"{"Err":"denied"}"#,
                    _ => {}
                }
            }
            "requirements-v1" => {
                assert_eq!(args, ["requirements-v1"]);
                let offer = env[chrono_bulk::ENV].as_str().unwrap();
                assert_eq!(env["CHRONO_BULK_DATA_SHA256"], digest(offer.as_bytes()));
                let peer = chrono_bulk::Receiver::parse(
                    "requirements-v1",
                    offer,
                    1_048_576,
                    chrono_bulk::MAX_BYTES,
                )
                .unwrap();
                let raw = peer.read(&mut input).unwrap();
                if Path::new("local-collect").is_file() {
                    let expected = json!({"operation":"full-collect","context":LOCAL_CONTEXT,
                        "scope":{"kind":"collect","manifest":LOCAL_MANIFEST},
                        "base":BASE,"candidate":CANDIDATE,"profile":PROFILE});
                    assert_eq!(raw, serde_json::to_vec(&expected).unwrap());
                    publish(Path::new("local-collect-asked"), &raw);
                    response = serde_json::to_vec(&json!({"required_units":["ci"]})).unwrap();
                    stdout = &response;
                } else {
                    let expected = if Path::new("expected-schedule").is_file() {
                        let path = fs::read_to_string("expected-schedule").unwrap();
                        let executable = env::current_dir().unwrap().join(path);
                        assert_eq!(command["program"], json!(executable));
                        assert_eq!(
                            request["expected_sha256"],
                            digest(&fs::read(executable).unwrap())
                        );
                        json!({"operation":"schedule","base":BASE,"candidate":CANDIDATE,
                        "initial":false,"profile":PROFILE})
                    } else {
                        json!({"operation":"full-schedule","base":BASE,"candidate":CANDIDATE,"profile":PROFILE})
                    };
                    let query: Value = serde_json::from_slice(&raw).unwrap();
                    assert_eq!(query, expected);
                    assert_eq!(raw, serde_json::to_vec(&expected).unwrap());
                    let selected = if Path::new("multi-units").is_file() {
                        vec!["ci", "zz"]
                    } else if script.starts_with("prepare-") && script != "prepare-skip" {
                        vec!["test:ci"]
                    } else if script == "ordinary" {
                        vec!["ci"]
                    } else {
                        vec![]
                    };
                    let (units, paths) =
                        match fs::read_to_string("detector-selection").ok().as_deref() {
                            Some("paths") => (vec!["unknown"], json!(["other.rs"])),
                            Some("unit") => (vec!["unknown"], json!(["src/lib.rs"])),
                            _ => (selected, json!(["src/lib.rs"])),
                        };
                    response = serde_json::to_vec(&json!({"required_units":units,
                    "global_selected":units,"changed_paths":paths}))
                    .unwrap();
                    stdout = &response;
                }
            }
            "build-inputs" if script.starts_with("prepare-") => {
                assert_ne!(script, "prepare-skip");
                assert_ne!(script, "prepare-drift");
                assert_eq!(args, ["build-inputs"]);
                assert_eq!(
                    command["program"],
                    json!(env::current_dir().unwrap().join(PREPARE))
                );
                assert_eq!(request["expected_sha256"], digest(b"fixed preparation"));
                assert_eq!(input.read(&mut [0]).unwrap(), 0);
                publish(Path::new("preparation-called"), b"once");
                if script == "prepare-profile-drift" {
                    let mut bytes = fs::read(PROFILE).unwrap();
                    bytes.push(b'\n');
                    publish(Path::new(PROFILE), &bytes);
                }
                if script == "prepare-provider-drift" {
                    let mut bytes = fs::read(PROVIDER).unwrap();
                    bytes.push(b'\n');
                    publish(Path::new(PROVIDER), &bytes);
                }
                if script == "prepare-error" {
                    (exit, stdout, stderr) = (17, b"incomplete work\n", b"release unreadable\n");
                } else {
                    stdout = b"cache ready\n";
                }
            }
            "api" | "run" if Path::new("transfer-case").is_file() => {
                assert!(command["program"].as_str().unwrap().ends_with("/gh"));
                assert_eq!(input.read(&mut [0]).unwrap(), 0);
                let case = fs::read_to_string("transfer-case").unwrap();
                if matches!(case.as_str(), "transport-path" | "transport-missing") {
                    publish(Path::new("transport-binding-called"), b"launched");
                    assert_eq!(env["PATH"], "preferred");
                    assert_eq!(
                        command["program"],
                        json!(env::current_dir().unwrap().join("preferred/gh")),
                        "transport search path"
                    );
                    assert_eq!(request["expected_sha256"], digest(b"preferred transport"));
                }
                if case == "retry-success" {
                    let mut history = fs::OpenOptions::new()
                        .append(true)
                        .create(true)
                        .open("transport-limits")
                        .unwrap();
                    writeln!(history,"{}",json!({"duration":request["timeout"],
                        "limit":command["output_limit_bytes"],"configured":command["timeout_seconds"]})).unwrap();
                }
                if args[0] == "run"
                    && retry_case(&case)
                    && (Path::new(&args[8]).ends_with("attempt-1") || case == "retry-exhausted")
                {
                    assert_eq!(
                        &args[..8],
                        [
                            "run", "download", "41", "--repo", REPOSITORY, "--name", UPLOAD,
                            "--dir"
                        ]
                    );
                    let expected = if Path::new(&args[8]).ends_with("attempt-1") {
                        "attempt-1"
                    } else {
                        "attempt-2"
                    };
                    assert_eq!(
                        Path::new(&args[8]),
                        env::current_dir().unwrap().join(DOWNLOADED).join(expected)
                    );
                    exit = 17;
                    stdout = b"short";
                    stderr = if case == "retry-denied" {
                        b"HTTP 403: refused\n"
                    } else {
                        b"HTTP 503: unavailable\n"
                    };
                } else {
                    response = transfer_reply(&args, &case);
                    stdout = &response;
                }
            }
            "api" if env.contains_key("TEMPLATE") => {
                assert!(command["program"].as_str().unwrap().ends_with("/gh"));
                assert_eq!(input.read(&mut [0]).unwrap(), 0);
                response = template_reply(&args, env["TEMPLATE"].as_str().unwrap());
                stdout = &response;
            }
            "api" if env.contains_key("PROMOTION_HISTORY") => {
                assert!(command["program"].as_str().unwrap().ends_with("/gh"));
                assert_eq!(input.read(&mut [0]).unwrap(), 0);
                response = promotion_reply(&args, env["PROMOTION_HISTORY"] == "unrelated");
                stdout = &response;
            }
            "api" if env.contains_key("PULL_HISTORY") => {
                assert!(command["program"].as_str().unwrap().ends_with("/gh"));
                assert_eq!(input.read(&mut [0]).unwrap(), 0);
                response = pull_reply(&args, env["PULL_HISTORY"] == "rewritten");
                stdout = &response;
            }
            "api" => {
                assert!(command["program"].as_str().unwrap().ends_with("/gh"));
                let endpoint = format!("repos/{REPOSITORY}/actions/runs/{RUN_ID}");
                let fault = env.get("MOCK_GATHER").and_then(Value::as_str).unwrap_or("");
                let result = if args == ["api", &endpoint] {
                    // Keep the response decodable. Only the command receipt changes.
                    match fault {
                        "owner-error" => failure = Some("process timed out"),
                        "read-error" => {
                            out_done = false;
                            failure = Some("stdout read: interrupted");
                        }
                        // Consumer-only combinations. The current runner attaches a failure
                        // to a read error or a truncated stream.
                        "short-out" => out_done = false,
                        "short-err" => err_done = false,
                        "nonzero" | "combined" => {
                            exit = 1;
                            stderr = b"gh: Resource not accessible by integration (HTTP 403)\n";
                            if fault == "combined" {
                                err_done = false;
                                failure = Some("stderr read: interrupted");
                            }
                        }
                        _ => {}
                    }
                    let attempt = match fault {
                        "parent-attempt" | "newer-failure" => 2,
                        "detector-carried-read-refused" => 3,
                        _ => 1,
                    };
                    let repository = if fault == "parent-repo" {
                        "example/fork"
                    } else {
                        REPOSITORY
                    };
                    json!({"id":RUN_ID,"run_attempt":attempt,"head_sha":CANDIDATE,"event":"push",
                        "status":"in_progress","path":WORKFLOW,"repository":{"full_name":repository}})
                } else if args
                    == [
                        "api",
                        &format!("{endpoint}/jobs?filter=all&per_page=50"),
                        "--paginate",
                        "--slurp",
                    ]
                {
                    let detector = json!({"id":91,"run_id":RUN_ID,"run_attempt":1,"head_sha":CANDIDATE,
                        "name":"Detect registered DELTA","status":"completed","conclusion":"success"});
                    let mut other = detector.clone();
                    other["id"] = json!(90);
                    match fault {
                        "jobs-shape" => json!([{"jobs":[detector]},{}]),
                        "job-missing" => json!([{"jobs":[]}]),
                        "job-head" => {
                            other["head_sha"] = json!(BASE);
                            json!([{"jobs":[other]}])
                        }
                        _ => {
                            match fault {
                                "job-tie" => {}
                                "newer-failure" => {
                                    other["run_attempt"] = json!(2);
                                    other["conclusion"] = json!("failure");
                                }
                                _ => other["name"] = json!("An unrelated job"),
                            }
                            json!([{"total_count":2,"jobs":[other]},{"total_count":2,"jobs":[detector]}])
                        }
                    }
                } else if args
                    == [
                        "api",
                        &format!("{endpoint}/artifacts?per_page=100"),
                        "--paginate",
                        "--slurp",
                    ]
                {
                    let mut row = json!({"id":92,"name":DETECTOR_ARTIFACT,"expired":false,
                        "workflow_run":{"id":RUN_ID,"head_sha":CANDIDATE},
                        "archive_download_url":format!("https://api.github.com/repos/{REPOSITORY}/actions/artifacts/92/zip")});
                    match fault {
                        "duplicate" => json!([{"artifacts":[row]},{"artifacts":[row]}]),
                        "artifact-shape" => json!([{"artifacts":[row]},{}]),
                        _ => {
                            if matches!(fault, "expired" | "zero-id" | "url") {
                                row["archive_download_url"] = json!(format!(
                                    "https://api.github.com/repos/{REPOSITORY}/actions/artifacts/93/zip"
                                ));
                            }
                            if matches!(fault, "expired" | "zero-id") {
                                row["id"] = json!(0);
                            }
                            match fault {
                                "expired" => row["expired"] = json!(true),
                                "artifact-run" => row["workflow_run"]["id"] = json!(42),
                                "artifact-head" => row["workflow_run"]["head_sha"] = json!(BASE),
                                _ => {}
                            }
                            json!([{"artifacts":[{"name":false},row]}])
                        }
                    }
                } else {
                    panic!("unexpected GitHub API command: {args:?}");
                };
                response = serde_json::to_vec(&result).unwrap();
                stdout = &response;
            }
            "run" => {
                assert!(command["program"].as_str().unwrap().ends_with("/gh"));
                assert_eq!(
                    &args[..8],
                    [
                        "run",
                        "download",
                        "41",
                        "--repo",
                        REPOSITORY,
                        "--name",
                        DETECTOR_ARTIFACT,
                        "--dir"
                    ]
                );
                let member = "native-inputs/manifest.json";
                let mut bytes = fs::read(Path::new(DETECTOR).join(member)).unwrap();
                if env.get("MOCK_GATHER") == Some(&json!("changed-manifest")) {
                    // Equivalent JSON, different original.
                    bytes.push(b'\n');
                }
                publish(&Path::new(&args[8]).join(member), &bytes);
            }
            "capture" => {
                assert!(
                    !script.starts_with("detector") || script == "detector-shared",
                    "detector must use DELTA capture"
                );
                let scoped = args.iter().any(|arg| arg == "--unit");
                let commit = get("--commit");
                assert!(matches!(commit, BASE | CANDIDATE));
                assert_eq!(
                    scoped,
                    commit == CANDIDATE
                        || script == "ordinary"
                        || script.starts_with("native-cargo-")
                        || script.starts_with("release-")
                );
                if script.starts_with("archive-") {
                    assert_eq!(commit, CANDIDATE, "archived compiler must remain data");
                }
                if scoped {
                    assert_eq!(get("--unit"), "ci");
                }
                if script.starts_with("archive-") {
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(&json!({"commit":CANDIDATE,
                        "selection":{"platform":"macos-aarch64"}}))
                        .unwrap(),
                    );
                } else if script.starts_with("release-") {
                    assert!(!args.iter().any(|arg| arg == "--release-toolchains"));
                    if commit == BASE {
                        for tool in [CARGO, RUSTC, ".chrono-harness/bin/verus"] {
                            assert!(fs::symlink_metadata(tool).is_err());
                        }
                    }
                    publish(Path::new(get("--output")), commit.as_bytes());
                } else if script.starts_with("native-cargo-") {
                    assert!(!Path::new(CARGO).exists());
                    if commit == BASE && script == "native-cargo-required" {
                        (exit, stdout, stderr) = (2, b"", b"missing selected archive-cargo");
                    } else {
                        publish(Path::new(get("--output")), commit.as_bytes());
                    }
                } else if script.starts_with("tool-") {
                    if commit == BASE {
                        assert!(fs::symlink_metadata(TOOL).is_err());
                    } else {
                        assert_eq!(fs::read(TOOL).unwrap(), NEW_TOOL);
                    }
                    publish(Path::new(get("--output")), commit.as_bytes());
                } else if script == "detector-shared" {
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(&snapshot(commit)).unwrap(),
                    );
                } else if matches!(
                    script,
                    "capture-failure"
                        | "capture-overlap"
                        | "capture-incomplete"
                        | "capture-both-stdout"
                        | "capture-both-stderr"
                        | "capture-both-json"
                ) {
                    assert_eq!(commit, CANDIDATE);
                    (exit, stdout, stderr) =
                        (2, b"original output\n", b"missing registered input\n");
                    if matches!(script, "capture-overlap" | "capture-incomplete") {
                        err_done = false;
                        if script == "capture-overlap" {
                            failure = Some("stderr read: interrupted");
                        }
                    }
                } else {
                    publish(Path::new(get("--output")), commit.as_bytes());
                }
            }
            "capture-delta" => {
                assert!(script.starts_with("detector") || script.starts_with("collection"));
                if script.starts_with("collection") {
                    assert_eq!(get("--scope"), "collection");
                }
                assert!(env.get("BASE_SECRET").is_none());
                assert_eq!(get("--base"), BASE);
                assert_eq!(get("--candidate"), CANDIDATE);
                assert_eq!(get("--config"), ".chrono-harness/ci/check.json");
                assert_eq!(get("--host-root"), ".");
                assert!(args.iter().all(|arg| arg != "--unit"));
                let commit = get("--commit");
                assert_eq!(
                    commit,
                    if std::env::current_dir().unwrap().ends_with("checkout") {
                        BASE
                    } else {
                        CANDIDATE
                    }
                );
                if script == "detector-install-mismatch" && commit == BASE {
                    (exit, stdout, stderr) =
                        (2, b"base original output\n", b"installed digest differs\n");
                } else {
                    publish(
                        Path::new(get("--output")),
                        &serde_json::to_vec(&snapshot(commit)).unwrap(),
                    );
                }
            }
            "-c" => {
                assert_eq!(
                    &args[..5],
                    [
                        "-c",
                        "core.hooksPath=/dev/null",
                        "worktree",
                        "add",
                        "--detach"
                    ]
                );
                assert_eq!(args[6], BASE);
                assert!(env.get(chrono_bulk::ENV).is_none());
                if script == "checkout-both" {
                    (exit, stdout, stderr) = (19, b"git\0out", b"checkout\xff \r\n");
                }
                fs::create_dir(&args[5]).unwrap();
            }
            "--disable" => panic!("fresh baseline capture must not download historical installers"),
            "pair" => {
                let base = Path::new(get("--base-root")).join(get("--base-snapshot"));
                if script.starts_with("detector") || script.starts_with("collection") {
                    for (path, commit) in [
                        (base, BASE),
                        (Path::new(get("--candidate-snapshot")).into(), CANDIDATE),
                    ] {
                        assert_eq!(
                            serde_json::from_slice::<Value>(&fs::read(path).unwrap()).unwrap(),
                            snapshot(commit)
                        );
                    }
                    let path = snapshot(BASE)["files"]["judge"]["blob"]
                        .as_str()
                        .unwrap()
                        .to_owned();
                    publish(
                        Path::new(&path),
                        if script == "detector-corrupt" {
                            b"wrong bytes"
                        } else {
                            BLOB
                        },
                    );
                    let bytes = if script == "collection-utf8" {
                        b"a\xffb".to_vec()
                    } else if script == "detector-endpoint" {
                        let mut candidate = snapshot(BASE);
                        candidate["files"] = Value::Null;
                        serde_json::to_vec(&json!({"base":snapshot(BASE),"candidate":candidate}))
                            .unwrap()
                    } else if script == "detector-conflict" {
                        let mut conflict = snapshot(CANDIDATE);
                        conflict["files"]["judge"]["length"] = json!(BLOB.len() + 1);
                        serde_json::to_vec(&json!({"base":snapshot(BASE),"candidate":conflict}))
                            .unwrap()
                    } else {
                        serde_json::to_vec(
                            &json!({"base":snapshot(BASE),"candidate":snapshot(CANDIDATE)}),
                        )
                        .unwrap()
                    };
                    publish(Path::new(get("--output")), &bytes);
                } else {
                    if script.starts_with("archive-") {
                        let snapshot: Value =
                            serde_json::from_slice(&fs::read(base).unwrap()).unwrap();
                        assert_eq!(snapshot["commit"], BASE);
                        let blob = snapshot["files"]["judge"]["blob"].as_str().unwrap();
                        assert_eq!(
                            fs::read(Path::new(get("--base-root")).join(blob)).unwrap(),
                            BLOB
                        );
                    } else {
                        assert_eq!(fs::read_to_string(base).unwrap(), BASE);
                    }
                    if script.starts_with("archive-") {
                        let value: Value =
                            serde_json::from_slice(&fs::read(get("--candidate-snapshot")).unwrap())
                                .unwrap();
                        assert_eq!(value["commit"], CANDIDATE);
                    } else {
                        assert_eq!(
                            fs::read_to_string(get("--candidate-snapshot")).unwrap(),
                            CANDIDATE
                        );
                    }
                    publish(Path::new(get("--output")), b"unit pair");
                    if Path::new("rewrite-context").exists() {
                        let path = ".chrono-harness/state/ci/full.json";
                        let mut raw = fs::read(path).unwrap();
                        raw.push(b'\n');
                        fs::write(path, raw).unwrap();
                    }
                }
            }
            "worktree" => {
                assert_eq!(&args[..3], ["worktree", "remove", "--force"]);
                fs::remove_dir_all(&args[3]).unwrap();
            }
            "compose" => {
                assert!(
                    command["program"]
                        .as_str()
                        .unwrap()
                        .ends_with("/chrono-inputs")
                );
                assert_eq!(
                    args,
                    [
                        "compose",
                        "--host-root",
                        ".",
                        "--config",
                        PROFILE,
                        "--base",
                        BASE,
                        "--candidate",
                        CANDIDATE,
                        "--manifest",
                        SOURCES,
                        "--output",
                        PAIR,
                        "--receipt",
                        RECEIPT
                    ]
                );
                let manifest: Value =
                    serde_json::from_slice(&fs::read(get("--manifest")).unwrap()).unwrap();
                assert_eq!(manifest["schema"], "chrono-input-composition/v1");
                if script == "detector" {
                    let detector_pair = Path::new(DETECTOR).join("native-inputs/pair.json");
                    assert_eq!(manifest["sources"][0]["pair"]["path"], json!(detector_pair));
                    assert_eq!(
                        manifest["sources"][0]["transport"]["source_directory"],
                        DETECTOR
                    );
                    assert_eq!(
                        manifest["sources"][0]["transport"]["directory"],
                        ".chrono-harness/state/collection/downloads/gather-fixture/detect/41/1/"
                    );
                    assert_eq!(
                        manifest["sources"][0]["pair"]["sha256"],
                        digest(&fs::read(detector_pair).unwrap())
                    );
                } else {
                    assert_eq!(manifest["sources"][0]["pair"]["path"], PAIR);
                    assert_eq!(
                        manifest["sources"][0]["transport"]["directory"],
                        if script == "ordinary" && Path::new("transfer-case").is_file() {
                            if retry_case(&fs::read_to_string("transfer-case").unwrap()) {
                                concat!(
                                    ".chrono-harness/state/collection/downloads/gather-fixture/ci/41/1/",
                                    "attempt-2/"
                                )
                            } else {
                                DOWNLOADED
                            }
                        } else {
                            ".chrono-harness/state/collection/downloads/ci/41/2/"
                        }
                    );
                    assert_eq!(
                        manifest["sources"][0]["artifacts"][PAIR]["sha256"],
                        digest(b"unit pair")
                    );
                }
                if script == "compose-jobs" {
                    assert_eq!(manifest["sources"].as_array().unwrap().len(), 2);
                    assert_eq!(manifest["collection_job"], "aggregate");
                    assert_eq!(
                        manifest["sources"][0]["unit_job"],
                        json!({"unit":"ci","job":"unit_ci"})
                    );
                    assert_eq!(
                        manifest["sources"][1]["unit_job"],
                        json!({"unit":"consumer","job":"unit_consumer"})
                    );
                } else {
                    assert!(manifest.get("collection_job").is_none());
                    assert_eq!(manifest["sources"].as_array().unwrap().len(), 1);
                    assert!(manifest["sources"][0].get("unit_job").is_none());
                }
                if script == "compose-failure" {
                    (exit, stdout, stderr) =
                        (2, b"", b"E_COMPOSE_ORIGINAL: missing original blob\n");
                } else {
                    publish(Path::new(get("--output")), b"composed pair");
                    let mut receipt = json!({
                        "schema":"chrono-input-composition-result/v1","base":BASE,"candidate":CANDIDATE,
                        "output":{"path":PAIR,"sha256":digest(b"composed pair")}
                    });
                    match script {
                        "compose-bad-schema" => {
                            receipt["schema"] = json!("chrono-input-composition/v1")
                        }
                        "compose-bad-base" => receipt["base"] = json!(CANDIDATE),
                        "compose-bad-candidate" => receipt["candidate"] = json!(BASE),
                        "compose-bad-path" => receipt["output"]["path"] = json!(SOURCES),
                        "compose-bad-digest" => {
                            receipt["output"]["sha256"] = json!(digest(b"unit pair"))
                        }
                        _ => {}
                    }
                    // Re-encoding the parsed receipt would lose these bytes.
                    let mut raw = serde_json::to_vec_pretty(&receipt).unwrap();
                    raw.push(b'\n');
                    publish(Path::new(get("--receipt")), &raw);
                }
            }
            other => panic!("unexpected mock command {other}"),
        }
        let mut handoff = Vec::new();
        if script.starts_with("snapshot-") && matches!(args[0].as_str(), "capture" | "pair") {
            let peer = chrono_bulk::Receiver::parse(
                &args[0],
                env[chrono_bulk::ENV].as_str().unwrap(),
                0,
                chrono_bulk::MAX_BYTES,
            )
            .unwrap();
            assert!(peer.read(&mut input).unwrap().is_empty());
            peer.write(&mut handoff, &[b'x'; 513]).unwrap();
            assert_eq!(handoff.len(), 80);
            if script == "snapshot-wrong" {
                handoff[16] ^= 1;
            }
            stdout = &handoff;
        }
        let wire =
            args[0] == "capture" && get("--commit") == CANDIDATE && script.starts_with("wire-");
        if wire {
            stdout = b"a\xffb";
            stderr = b"\0xyz";
            frame(b'O', &stdout[..1]);
            frame(b'E', &stderr[..2]);
            frame(b'O', &[]);
            frame(b'E', &stderr[2..]);
            frame(b'O', &stdout[1..]);
        } else {
            frame(b'O', stdout);
            frame(b'E', stderr);
        }
        let mut terminal = json!({
            "argv":args, "cwd":env::current_dir().unwrap(), "executable":command["program"],
            "sha256":request["expected_sha256"],"environment_digest":chrono_ci::value_digest(&command["env"]).unwrap(),
            "launcher_pid":std::process::id(),"child_pid":1,"exit_code":exit,"failure":failure,
            "stdout_complete":out_done,"stderr_complete":err_done,
            "stdout_size":stdout.len(),"stderr_size":stderr.len(),
            "stdout_sha256":digest(stdout),"stderr_sha256":digest(stderr)
        });
        if wire {
            match script {
                "wire-launcher" | "wire-both" => terminal["launcher_pid"] = json!(0),
                "wire-child" => terminal["child_pid"] = json!(0),
                "wire-digest" => terminal["sha256"] = json!(digest(b"other")),
                "wire-out-hash" => terminal["stdout_sha256"] = json!(digest(stderr)),
                "wire-err-hash" => terminal["stderr_sha256"] = json!(digest(stdout)),
                "wire-out-len" => terminal["stdout_size"] = json!(0),
                "wire-err-len" => terminal["stderr_size"] = json!(0),
                _ => {}
            }
        }
        let bytes = serde_json::to_vec(&terminal).unwrap();
        if wire
            && matches!(
                script,
                "wire-tail" | "wire-both" | "wire-exit" | "wire-tail-unsaved"
            )
        {
            let mut packet = vec![b'T'];
            packet.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
            packet.extend_from_slice(&bytes);
            packet.push(b'!');
            let mut out = std::io::stdout().lock();
            out.write_all(&packet).unwrap();
            out.flush().unwrap();
            if script == "wire-exit" {
                eprintln!("launcher failed  ");
                std::process::exit(37);
            }
        } else {
            frame(b'T', &bytes);
        }
    }

    fn archived_profile() -> Value {
        json!({"schema_version":4,"facts_git":{"tool":"git"},"tools":[{"id":"git","program":"git"}],
            "execution_units":{"units":{"ci":{"report_path":".chrono-harness/state/ci/check.json"}}}})
    }

    fn baseline_source(commit: &str) -> Value {
        json!({"commit":commit,"branch":"dev","run":4,"attempt":1,"artifact_id":9,
            "archive_sha256":digest(b"archive"),"download_action":format!("actions/download-artifact@{BASE}")})
    }

    fn archived_case(root: &Path, case: &str, config: &mut Value) {
        let directory = root.join("chrono-baseline-9");
        let repository = "example/project";
        config["full_contexts"]["worktree_origin"]["baseline_unit_originals"] =
            json!({"ci":baseline_source(BASE)});
        let blob = digest(BLOB);
        let mut original = snapshot(BASE);
        original["selection"] =
            json!({"platform":if case=="archive-platform" {"linux-x86_64"} else {"macos-aarch64"}});
        original["config_path"] = json!(".chrono-harness/ci/check.json");
        original["config_digest"] =
            json!(digest(&serde_json::to_vec(&archived_profile()).unwrap()));
        if case == "archive-profile" {
            original["config_digest"] = json!(digest(b"other platform"));
        }
        let pair = serde_json::to_vec(&json!({"base":{},"candidate":original})).unwrap();
        if case == "archive-capture" {
            original["commit"] = json!(CANDIDATE);
        }
        let pair_digest = digest(&pair);
        let record = |sha: &str, len: usize| {
            json!({"schema":"chrono-retained-blob/v1","length":len,"sha256":sha,
            "storage":format!(".chrono-harness/state/ci/blobs/{sha}")})
        };
        let logical = original["files"]["judge"]["blob"].as_str().unwrap();
        let report = json!({"candidate":BASE,"status":if case == "archive-shared-failed" {"fail"} else {"warn"},"artifacts":{
            (logical):record(&blob,BLOB.len()),(PAIR):record(&pair_digest,pair.len())}});
        let mut event = json!({"source":"push-before-after","candidate":BASE,"workflow_source_revision":BASE,
            "scope":{"kind":"unit","unit":"ci"},"native_run":{"repository":repository,"run_id":4,"run_attempt":
                if case == "archive-attempt" {2} else {1},"job":"unit_ci"}});
        let shared = case.starts_with("archive-shared");
        if shared {
            config["full_contexts"]["worktree_origin"]["baseline_unit_originals"]["ci"]["detector_artifact"] =
                json!({"artifact_id":10,"archive_sha256":digest(b"detector zip")});
            let dir = root.join("chrono-baseline-10/native-inputs");
            let manifest = serde_json::to_vec(&json!({"pair":PAIR,"artifacts":{
                (PAIR):record(&pair_digest,pair.len()),
                (logical):{"schema":"chrono-retained-blob/v1","length":BLOB.len(),"sha256":blob,
                  "storage":format!("{DETECTOR}native-inputs/blobs/{blob}")}
            }}))
            .unwrap();
            event["detection"] = json!({"repository":repository, "run_id":4,"run_attempt":1,
                "candidate":BASE,"event":"push","event_head":BASE,
                "input_original":{"path":format!("{DETECTOR}native-inputs/manifest.json"),"sha256":digest(&manifest)},
                "shared_blobs":{(blob.clone()):BLOB.len()}});
            if matches!(case, "archive-shared-attempt" | "archive-shared-failed") {
                event["detection"]["run_attempt"] = json!(2);
                event["detection"]["input_original"] = json!(null);
            }
            if case == "archive-shared-event" {
                event["detection"]["event"] = json!("pull_request");
                event["detection"]["input_original"] = Value::Null;
            }
            if case == "archive-shared-prefix" {
                event["detection"]["input_original"]["path"] =
                    json!(format!("{DETECTOR}othernative-inputs/manifest.json"));
            }
            if case == "archive-shared-extra" {
                event["detection"]["shared_blobs"][digest(b"unused")] = json!(6);
            }
            if case == "archive-shared-run" {
                event["detection"]["run_id"] = json!(5);
            }
            if case == "archive-shared-manifest" {
                event["detection"]["input_original"]["sha256"] = json!(digest(b"other manifest"));
            }
            publish(&dir.join("manifest.json"), &manifest);
            if case != "archive-shared-missing" {
                publish(
                    &dir.join("blobs").join(&blob),
                    if case == "archive-shared-corrupt" {
                        b"corrupt"
                    } else {
                        BLOB
                    },
                );
            }
        }
        for (name, data) in [
            ("event.json", event),
            ("check.json", report),
            ("preparation/native-candidate-inputs.json", original),
        ] {
            publish(&directory.join(name), &serde_json::to_vec(&data).unwrap());
        }
        publish(&directory.join(format!("blobs/{pair_digest}")), &pair);
        if !shared {
            publish(
                &directory.join(format!("blobs/{blob}")),
                if case == "archive-corrupt" {
                    b"corrupt"
                } else {
                    BLOB
                },
            );
        }
    }

    fn selected_config() {
        let path: String = serde_json::from_reader(std::io::stdin()).unwrap();
        if env::var("MOCK_CASE")
            .unwrap_or_default()
            .starts_with("prepare-")
        {
            assert_eq!(path, FACTS);
            println!(
                "{}",
                json!({"environment":{
                    "credential_environment":["GH_TOKEN","GITHUB_TOKEN","OTHER_SECRET"],
                    "inherit":["PATH","MOCK_CASE","GH_TOKEN","OTHER_SECRET"],"values":{}
                }})
            );
            return;
        }
        assert_eq!(path, ".chrono-harness/ci/check.json");
        if let Ok(mode) = fs::read_to_string("profile-reply") {
            let (unit_report, collection_report) = match mode.as_str() {
                "full-lexical" => (".chrono-harness/state/ci/../bad", LOCAL_CONTEXT),
                "full-collection" => (LOCAL_UNIT_REPORT, LOCAL_MANIFEST),
                "full-context" => (
                    ".chrono-harness/state/ci/full.json",
                    ".chrono-harness/state/collection/check.json",
                ),
                "full-ready" => (
                    LOCAL_UNIT_REPORT,
                    ".chrono-harness/state/collection/check.json",
                ),
                _ if mode.starts_with("full-") => panic!("read Full profile after {mode}"),
                _ => ("", ""),
            };
            if !unit_report.is_empty() {
                log_profile_request(&path);
                println!(
                    "{}",
                    json!({"execution_units":{
                        "units":{"ci":{"tests":["ci"],"report_path":unit_report}},
                        "report_path":collection_report
                    }})
                );
                return;
            }
        }
        if let Ok(case) = fs::read_to_string("config-reply") {
            let runner = env::current_dir()
                .unwrap()
                .join(".chrono-harness/bin/chrono-harness");
            assert_eq!(
                env::args().skip(1).collect::<Vec<_>>(),
                [
                    "exec-with-descriptors-v1",
                    runner.to_str().unwrap(),
                    "selected-host-config-v1"
                ]
            );
            if case == "bad" {
                println!("!");
                return;
            }
            println!(
                "{}",
                json!({"execution_units":{"units":{"ci":{"tests":["ci"],"report_path":".chrono-harness/state/ci/check.json"}},
                 "report_path":".chrono-harness/state/collection/check.json"}})
            );
            if case == "exit" {
                std::io::stderr()
                    .write_all(b"config refused\xff \n")
                    .unwrap();
                std::process::exit(23);
            }
            return;
        }
        println!("{}", configuration(false));
    }

    fn configuration(base: bool) -> Value {
        let mut cfg = json!({"schema_version":5,"facts_git":{"tool":"git"},"tools":[{"id":"git","program":"git"}]});
        if !base || env::var("MOCK_CASE").unwrap() == "ordinary" {
            cfg["execution_units"] = json!({"units":{"ci":{}}});
        }
        let case = env::var("MOCK_CASE").unwrap();
        if env::var_os("CHECK_INPUTS_FIXTURE").is_some() {
            cfg["registries"] = json!({"judges":".chrono-harness/judges.json"});
            let report_limit = if Path::new("local-collect").is_file() {
                LOCAL_REPORT_BYTES
            } else if Path::new("exact-detector-read").is_file() {
                DETECTOR_READ_LIMIT
            } else {
                1048576
            };
            cfg["execution_units"] = json!({"report_path":".chrono-harness/state/collection/check.json",
                "units":{"ci":{"tests":["ci"],"report_path":".chrono-harness/state/ci/check.json"}},
                "collection_limits":{"report_bytes":report_limit}});
            if Path::new("multi-units").is_file() {
                cfg["execution_units"]["units"]["zz"] =
                    json!({"tests":["zz"],"report_path":".chrono-harness/state/zz/check.json"});
            }
        }
        if case.starts_with("release-data-") {
            let version = if base { "1.95.0" } else { "1.99.1" };
            let verus = digest(if base { BASE_TOOL } else { NEW_TOOL });
            let rust = digest(if base && case == "release-data-mismatch" {
                NEW_TOOL
            } else {
                BLOB
            });
            cfg["execution_units"] = json!({"units":{"ci":{}}});
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"verus","program":".chrono-harness/bin/verus"}));
            cfg["environment"] = json!({"inputs":[
                {"id":"verus","relative_to_tool":"verus","location":"verus","presence":"present","sha256":verus},
                {"id":"verus-launcher","location":".chrono-harness/bin/verus","presence":"present","sha256":verus},
                {"id":"std","location":"lib/proof.rlib","presence":"present","sha256":rust,"length":BLOB.len(),"relative_to_sysroot":{"tool":"verus","toolchain":format!("{version}-{}",release_target()),"target":release_target()}}
            ]});
        }
        if case.starts_with("release-direct-") {
            let mut cargo = json!({"id":"cargo","location":CARGO,"presence":"present",
                "sha256":digest(if base { BASE_TOOL } else { NEW_TOOL })});
            if base && case == "release-direct-mismatch" {
                cargo["sha256"] = json!(digest(BLOB));
            }
            cfg["execution_units"] = json!({"units":{"ci":{}}});
            cfg["environment"] = json!({"inputs":[cargo]});
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"cargo","program":CARGO}));
            if case == "release-direct-both" {
                cfg["tools"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"id":"rustc","program":RUSTC}));
                cfg["environment"]["inputs"].as_array_mut().unwrap().push(
                    json!({"id":"rustc","location":RUSTC,"presence":"present","sha256":digest(if base { BLOB } else { NEW_TOOL })})
                );
            }
        }
        if case.starts_with("native-cargo-") {
            cfg["execution_units"] = json!({"units":{"ci":{}}});
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"cargo","program":CARGO}));
            cfg["environment"] = json!({"inputs":[{"id":"archive-cargo","location":CARGO,"presence":"present","sha256":digest(NEW_TOOL)}]});
        }
        if case.starts_with("tool-") {
            let baseline = base;
            let sha = digest(if baseline && case != "tool-unchanged" {
                BASE_TOOL
            } else {
                NEW_TOOL
            });
            cfg["tools"]
                .as_array_mut()
                .unwrap()
                .push(json!({"id":"registered-judge","program":TOOL}));
            cfg["environment"] = json!({"inputs":[{"id":"judge-bytes","location":TOOL,"presence":"present","sha256":sha}]});
        }
        if case.starts_with("archive-") {
            cfg = archived_profile();
        }
        if base
            && (case.starts_with("release-")
                || (case.starts_with("tool-") && case != "tool-unchanged"))
        {
            cfg["schema_version"] = json!(4);
        } else if !base || !case.starts_with("archive-") {
            cfg["schema_version"] = json!(5);
            if let Some(rows) = cfg
                .pointer_mut("/environment/inputs")
                .and_then(Value::as_array_mut)
            {
                for row in rows {
                    let fields = row.as_object_mut().unwrap();
                    fields.remove("sha256");
                    fields.remove("length");
                    if let Some(sysroot) = fields.get_mut("relative_to_sysroot") {
                        sysroot.as_object_mut().unwrap().remove("toolchain");
                    }
                }
            }
        }
        match case.as_str() {
            "keys-both" if base => cfg["schema_version"] = json!(4),
            "keys-skip" => {
                cfg["schema_version"] = json!(6);
                cfg["facts_git"] = Value::Null;
                cfg["tools"] = Value::Null;
            }
            "git-table" => cfg["tools"] = Value::Null,
            "git-first" => {
                cfg["tools"] = json!([
                    {"id":"unrelated","program":"git"},
                    {"id":"git"},
                    {"id":"git","program":"git"}
                ]);
            }
            _ => {}
        }
        cfg
    }

    fn send_descriptor_batch(offset: usize, scenario: &str) {
        use rustix::net::{SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg};
        use std::{io::IoSlice, mem::MaybeUninit, os::fd::AsFd};
        let count = match offset {
            0 => 32,
            32 => 1,
            _ => panic!("unexpected descriptor offset {offset}"),
        };
        let mut history = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open("descriptor-offsets")
            .unwrap();
        writeln!(history, "{offset}").unwrap();
        if scenario == "descriptor-overflow" {
            println!("{}", json!({"Ok":33}));
            // Offer an invalid transfer too. The announced count is the first error.
        }
        let sent = match scenario {
            "descriptor-short" => count - 1,
            "descriptor-truncated" => 40,
            "descriptor-complete"
            | "descriptor-marker"
            | "descriptor-overflow"
            | "descriptor-empty-prefix"
            | "descriptor-nonutf-prefix" => count,
            _ => panic!("unexpected descriptor case {scenario}"),
        };
        let files: Vec<_> = (0..sent)
            .map(|index| {
                let mut file = tempfile::tempfile().unwrap();
                file.write_all(&[u8::try_from(offset + index).unwrap()])
                    .unwrap();
                file
            })
            .collect();
        let fds: Vec<_> = files.iter().map(AsFd::as_fd).collect();
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(40))];
        let mut control = SendAncillaryBuffer::new(&mut space);
        assert!(control.push(SendAncillaryMessage::ScmRights(&fds)));
        let mut stdout = std::io::stdout().lock();
        if scenario != "descriptor-overflow" {
            writeln!(stdout, "{}", json!({"Ok":count})).unwrap();
        }
        stdout.flush().unwrap();
        let marker = if matches!(scenario, "descriptor-marker" | "descriptor-overflow") {
            2
        } else {
            1
        };
        let sent = sendmsg(
            std::io::stdin(),
            &[IoSlice::new(&[marker])],
            &mut control,
            SendFlags::empty(),
        );
        if scenario != "descriptor-overflow" {
            assert_eq!(sent.unwrap(), 1);
        }
    }

    fn shared_batch(root: &Path, source: &Value, downloaded: &str) {
        use chrono_ci::native_inputs::{restore_shared_files, shared_detector_files};
        use std::collections::BTreeMap;
        use std::os::unix::fs::MetadataExt;
        let a = digest(BLOB);
        let b = digest(b"second");
        let c = digest(b"third");
        let mut expected = BTreeMap::from([(a.clone(), BLOB.len() as u64), (b.clone(), 6)]);
        let read = |table: &BTreeMap<String, u64>, manifest: &Value| {
            shared_detector_files(root, table, manifest)
        };
        assert!(read(&BTreeMap::new(), &Value::Null).unwrap().is_empty());
        assert_eq!(
            read(&expected, source).unwrap_err(),
            "shared detector manifest is incomplete"
        );

        let mut manifest = source.clone();
        let row = |key: &str, size: u64| {
            json!({
                "sha256":key, "length":size, "schema":"chrono-retained-blob/v1",
                "storage":format!("{DETECTOR}native-inputs/blobs/{key}")
            })
        };
        // An unrelated storage for a known digest is not its detector original.
        manifest["artifacts"]["alias"] = row(&b, 7);
        manifest["artifacts"]["alias"]["storage"] = json!("other");
        manifest["artifacts"]["second"] = row(&b, 6);
        let second = root.join(downloaded).join(&b);
        publish(&second, b"SECOND");
        assert_eq!(
            read(&expected, &manifest).unwrap_err(),
            format!("shared detector original differs for {b}")
        );
        publish(&second, b"second");
        let mut bad = manifest.clone();
        bad["artifacts"]["z"] = row(&b, 7);
        assert_eq!(
            read(&expected, &bad).unwrap_err(),
            format!("detector descriptor differs for {b}")
        );
        bad["artifacts"]["z"] = row(&b, 6);
        bad["artifacts"]["z"]["schema"] = json!("other");
        assert_eq!(
            read(&expected, &bad).unwrap_err(),
            format!("detector descriptor differs for {b}")
        );
        bad["artifacts"]["z"] = json!({});
        assert_eq!(
            read(&expected, &bad).unwrap_err(),
            "missing detector digest"
        );
        manifest["artifacts"]["third"] = row(&c, 5);
        publish(&root.join(downloaded).join(&c), b"third");
        expected.insert(c.clone(), 5);
        let files = read(&expected, &manifest).unwrap();
        assert_eq!(files.len(), 3);
        let restore =
            |dest: &str, request: Value| restore_shared_files(root, dest, &request, &files);
        let dest = ".chrono-harness/state/collection/downloads/two/41/2";
        let dir = root.join(dest).join("blobs");
        restore(dest, json!({})).unwrap();
        restore(dest, json!({"shared_blobs":[]})).unwrap();
        assert_eq!(
            restore(dest, json!({"shared_blobs":null})).unwrap_err(),
            "invalid shared blob projection"
        );
        assert_eq!(
            restore(dest, json!({"shared_blobs":[false]})).unwrap_err(),
            "invalid shared blob digest"
        );
        assert!(!dir.exists());
        restore(dest, json!({"shared_blobs":[a,b]})).unwrap();
        assert_eq!(fs::read(dir.join(&a)).unwrap(), BLOB);
        assert_eq!(fs::read(dir.join(&b)).unwrap(), b"second");
        assert_eq!(
            fs::metadata(dir.join(&b)).unwrap().ino(),
            fs::metadata(&second).unwrap().ino()
        );
        assert!(!dir.join(&c).exists());

        let dest = ".chrono-harness/state/collection/downloads/conflict/41/2";
        let dir = root.join(dest).join("blobs");
        publish(&dir.join(&b), b"previous");
        let error = restore(dest, json!({"shared_blobs":[a,b,c]})).unwrap_err();
        assert!(
            error.starts_with(&format!("restore shared original {b}: ")),
            "{error}"
        );
        assert_eq!(fs::read(dir.join(&a)).unwrap(), BLOB);
        assert_eq!(fs::read(dir.join(&b)).unwrap(), b"previous");
        assert!(!dir.join(&c).exists());
        let error = restore(dest, json!({"shared_blobs":["missing",c]})).unwrap_err();
        assert_eq!(error, "unit depends on missing detector original missing");
        assert!(!dir.join(&c).exists());
        let error = restore(dest, json!({"shared_blobs":[c,c]})).unwrap_err();
        assert!(
            error.starts_with(&format!("restore shared original {c}: ")),
            "{error}"
        );
        assert_eq!(fs::read(dir.join(c)).unwrap(), b"third");
    }

    fn run_case(case: &str) {
        let root = env::current_dir().unwrap();
        let mut config: Value =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        config["full_contexts"] = json!({"worktree_origin":{"retained_inputs":PAIR},
        "collection":".chrono-harness/state/collection/full.json","units":{"ci":".chrono-harness/state/ci/full.json"}});
        config["job_gating"]["detector"]["evidence_directory"] = json!(DETECTOR);
        if case.starts_with("release-data-") {
            publish(Path::new(".chrono-harness/bin/verus"), NEW_TOOL);
        }
        if case.starts_with("release-direct-") {
            publish(Path::new(CARGO), NEW_TOOL);
            if case == "release-direct-both" {
                publish(Path::new(RUSTC), NEW_TOOL);
            }
        }
        if case.starts_with("tool-") {
            publish(Path::new(TOOL), NEW_TOOL);
        }
        if case.starts_with("archive-") {
            archived_case(&root, case, &mut config);
        }
        if matches!(case, "stale-base" | "other-unit") {
            let (unit, commit) = if case == "stale-base" {
                ("ci", CANDIDATE)
            } else {
                ("other", BASE)
            };
            config["full_contexts"]["worktree_origin"]["baseline_unit_originals"] =
                json!({(unit):baseline_source(commit)});
        }
        if case.starts_with("snapshot-") {
            config["gather"]["output_limit_bytes"] = json!(512);
        }
        let config = serde_json::from_value(config).unwrap();
        let context = json!({"base": BASE, "candidate": CANDIDATE, "native_run": {"repository":"example/project","job":"aggregate"}});
        let path = root.join(PAIR);
        let early = match case {
            "keys-close" => Some("judge-evidence-v1 exited exit status: 39"),
            "keys-both" => Some("credential query refused"),
            "keys-skip" => Some("native input Git tool not registered"),
            "git-table" => Some("native input tools missing"),
            "git-first" => Some("native input Git program not registered"),
            _ => None,
        };
        if let Some(expected) = early {
            let dir = root.join(UNIT_OUT);
            let error = capture_unit(&root, &config, "ci", &context).unwrap_err();
            assert_eq!(error, expected, "{case}");
            for step in ["capture-candidate-inputs", "checkout-base-inputs"] {
                assert_eq!(
                    dir.join(format!("{step}.json")).is_file(),
                    case == "keys-both",
                    "{case}"
                );
            }
            assert!(!dir.join("capture-base-inputs.json").exists());
            assert!(!path.exists());
            return;
        }
        if matches!(case, "pair-blocked" | "snapshot-blocked") {
            let dir = root.join(UNIT_OUT);
            let snapshot = dir.join("native-candidate-inputs.json");
            fs::create_dir_all(&dir).unwrap();
            symlink("missing-target", &snapshot).unwrap();
            let first = if case == "pair-blocked" {
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                symlink("missing-target", &path).unwrap();
                &path
            } else {
                &snapshot
            };
            let error = capture_unit(&root, &config, "ci", &context).unwrap_err();
            assert_eq!(
                error,
                format!("symlink path is not allowed: {}", first.display())
            );
            assert!(first.is_symlink() && snapshot.is_symlink());
            assert!(path.parent().unwrap().is_dir());
            assert!(!dir.join("capture-candidate-inputs.json").exists());
            assert!(!dir.join("missing-target").exists());
            return;
        }
        if case == "ordinary" {
            // A directory may open and fail the descriptor check with the same message.
            // A local socket cannot be opened as a file, so it distinguishes the first check.
            let _socket = std::os::unix::net::UnixDatagram::bind("socket").unwrap();
            assert_eq!(
                chrono_ci::units::installed_runner_sha256(&root, "socket").unwrap_err(),
                format!(
                    "not a regular input file: {}",
                    root.join("socket").display()
                )
            );
            for (invalid, expected) in [
                (json!({}), "E_NATIVE_INPUTS: fixed base missing"),
                (
                    json!({"base":"a", "candidate":false}),
                    "E_NATIVE_INPUTS: fixed base missing",
                ),
                (
                    json!({"base":"0".repeat(40), "candidate":CANDIDATE}),
                    "E_NATIVE_INPUTS: fixed base missing",
                ),
                (
                    json!({"base":BASE, "candidate":null}),
                    "E_NATIVE_INPUTS: fixed candidate missing",
                ),
                (
                    json!({"base":BASE, "candidate":"B".repeat(40)}),
                    "E_NATIVE_INPUTS: fixed candidate missing",
                ),
            ] {
                let error = capture_unit(&root, &config, "ci", &invalid).unwrap_err();
                assert_eq!(error, expected, "{invalid}");
                assert!(
                    !root
                        .join(UNIT_OUT)
                        .join("capture-candidate-inputs.json")
                        .exists()
                );
                assert!(!path.exists());
            }
        }
        if case == "checkout-both" {
            let dir = root.join(UNIT_OUT);
            fs::create_dir_all(&dir).unwrap();
            let blocked = dir.join("checkout-base-inputs.json");
            symlink("missing-target", &blocked).unwrap();
            let error = capture_unit(&root, &config, "ci", &context).unwrap_err();
            assert_eq!(
                error,
                format!(
                    "E_NATIVE_INPUTS: checkout-base-inputs: exited 19: checkout\u{fffd}; receipt: symlink path is not allowed: {}",
                    blocked.display()
                )
            );
            assert!(dir.join("capture-candidate-inputs.json").is_file());
            assert_eq!(
                fs::read(dir.join("checkout-base-inputs.stdout")).unwrap(),
                b"git\0out"
            );
            assert_eq!(
                fs::read(dir.join("checkout-base-inputs.stderr")).unwrap(),
                b"checkout\xff \r\n"
            );
            assert!(blocked.is_symlink());
            assert!(!dir.join("capture-base-inputs.json").exists());
            assert!(!path.exists());
            return;
        }
        if case.starts_with("capture-both-") || case.ends_with("-unsaved") {
            let dir = root.join(UNIT_OUT);
            fs::create_dir_all(&dir).unwrap();
            let file = |ext: &str| dir.join(format!("capture-candidate-inputs.{ext}"));
            let blocked = file(case.strip_prefix("capture-both-").unwrap_or("json"));
            symlink("missing-target", &blocked).unwrap();
            let error = capture_unit(&root, &config, "ci", &context).unwrap_err();
            let retention = format!("symlink path is not allowed: {}", blocked.display());
            let expected = match case {
                "wire-tail-unsaved" => format!(
                    "observed command stream identity differs; capture-candidate-inputs receipt: {retention}"
                ),
                "wire-good-unsaved" => retention,
                _ => format!(
                    "E_NATIVE_INPUTS: capture-candidate-inputs: exited 2: missing registered input; receipt: {retention}"
                ),
            };
            assert_eq!(error, expected);
            assert!(blocked.is_symlink());
            assert!(!dir.join("missing-target").exists());
            match case {
                "wire-tail-unsaved" | "capture-both-stdout" => {
                    assert!(!file("stdout").exists());
                    assert!(!file("stderr").exists());
                }
                "wire-good-unsaved" => {
                    assert_eq!(fs::read(file("stdout")).unwrap(), b"a\xffb");
                    assert_eq!(fs::read(file("stderr")).unwrap(), b"\0xyz");
                }
                _ => {
                    assert_eq!(fs::read(file("stdout")).unwrap(), b"original output\n");
                    if case == "capture-both-json" {
                        assert_eq!(
                            fs::read(file("stderr")).unwrap(),
                            b"missing registered input\n"
                        );
                    }
                }
            }
            assert!(!file("json").exists());
            assert!(!dir.join("checkout-base-inputs.json").exists());
            assert!(!path.exists());
            return;
        }
        if case.starts_with("snapshot-") {
            let result = capture_unit(&root, &config, "ci", &context);
            if case == "snapshot-ok" {
                assert!(result.is_ok(), "{result:?}");
            }
            let raw =
                fs::read(root.join(UNIT_OUT).join("capture-candidate-inputs.stdout")).unwrap();
            assert_eq!(raw.len(), 80);
            let receipt: Value = serde_json::from_slice(
                &fs::read(root.join(UNIT_OUT).join("capture-candidate-inputs.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(receipt["stdout"]["sha256"], digest(&raw));
            if case == "snapshot-wrong" {
                assert!(result.unwrap_err().contains("receipt mismatch"));
                assert!(!path.exists());
            } else {
                result.unwrap();
                assert_eq!(fs::read(path).unwrap(), b"unit pair");
            }
            return;
        }
        if case.starts_with("wire-") {
            let result = capture_unit(&root, &config, "ci", &context);
            let report = format!("{UNIT_OUT}/capture-candidate-inputs");
            let receipt: Value =
                serde_json::from_slice(&fs::read(format!("{report}.json")).unwrap()).unwrap();
            let argv = json!([
                "capture",
                "--host-root",
                ".",
                "--config",
                PROFILE,
                "--commit",
                CANDIDATE,
                "--output",
                format!("{UNIT_OUT}/native-candidate-inputs.json"),
                "--unit",
                "ci"
            ]);
            assert_eq!(receipt["argv"], argv);
            if case == "wire-good" {
                result.unwrap();
                assert_eq!(fs::read(path).unwrap(), b"unit pair");
                for (key, original) in [("stdout", b"a\xffb".as_slice()), ("stderr", b"\0xyz")] {
                    let file = format!("{report}.{key}");
                    assert_eq!(fs::read(&file).unwrap(), original);
                    assert_eq!(
                        receipt[key],
                        json!({"path":file, "complete":true,"sha256":digest(original)})
                    );
                }
            } else {
                let error = match case {
                    "wire-exit" => "launcher failed",
                    "wire-launcher" | "wire-child" | "wire-digest" => {
                        "observed process identity differs"
                    }
                    _ => "observed command stream identity differs",
                };
                assert_eq!(
                    result.unwrap_err(),
                    format!(
                        "E_NATIVE_INPUTS: capture-candidate-inputs: {error}; receipt {report}.json"
                    )
                );
                assert_eq!(receipt, json!({"argv":argv, "observation_error":error}));
                assert!(!Path::new(&format!("{report}.stdout")).exists());
                assert!(!Path::new(&format!("{report}.stderr")).exists());
                assert!(
                    !root
                        .join(UNIT_OUT)
                        .join("checkout-base-inputs.json")
                        .exists()
                );
                assert!(!path.exists());
            }
            return;
        }
        if case.starts_with("collection") {
            let result = capture_collection(&root, &config, &context);
            let pair = fs::read(path).unwrap();
            let receipt: Value = serde_json::from_slice(
                &fs::read(root.join(AGGREGATE_OUT).join("pair-native-inputs.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(receipt["exit_code"], 0);
            let history = fs::read_to_string("retention.log").unwrap();
            if case == "collection-utf8" {
                assert_eq!(pair, b"a\xffb");
                assert_eq!(history, "eof\n");
                assert_eq!(
                    result.unwrap_err(),
                    "invalid utf-8 sequence of 1 bytes from index 1"
                );
                return;
            }
            let expected =
                serde_json::to_vec(&json!({"base":snapshot(BASE),"candidate":snapshot(CANDIDATE)}))
                    .unwrap();
            assert_eq!(pair, expected);
            assert_eq!(history, "retain-original-text\neof\n");
            let stored = format!(
                "{AGGREGATE_OUT}/native-collection-inputs-{}.json",
                digest(&pair)
            );
            if case == "collection-refuse" {
                assert_eq!(result.unwrap_err(), "storage rejected collection");
                assert!(!Path::new(&stored).exists());
                return;
            }
            if case == "collection-close" {
                assert_eq!(fs::read(&stored).unwrap(), pair);
                assert_eq!(
                    result.unwrap_err(),
                    "retained-artifacts-v1 exited exit status: 37"
                );
                return;
            }
            let original = result.unwrap();
            assert_eq!(original.path, stored);
            assert_eq!(original.sha256, digest(&pair));
            assert!(
                root.join(&original.path)
                    .starts_with(root.join(AGGREGATE_OUT))
            );
            assert_eq!(fs::read(root.join(original.path)).unwrap(), pair);
            return;
        }
        if case.starts_with("detector") {
            let original = if case == "detector-shared" {
                let (original, blobs) =
                    capture_detector_unit(Path::new("."), &config, &context, Some("ci")).unwrap();
                assert_eq!(
                    blobs.into_iter().collect::<Vec<_>>(),
                    vec![(digest(BLOB), BLOB.len() as u64)]
                );
                Ok(original)
            } else {
                capture_detector(Path::new("."), &config, &context)
            };
            let manifest_path = root.join(DETECTOR).join("native-inputs/manifest.json");
            if !matches!(case, "detector" | "detector-shared") {
                let error = original.unwrap_err();
                assert!(!manifest_path.exists());
                if case == "detector-endpoint" {
                    assert_eq!(
                        error,
                        "E_NATIVE_INPUTS: detector pair has a different candidate"
                    );
                    return;
                }
                if case == "detector-conflict" {
                    assert_eq!(
                        error,
                        format!(
                            "E_NATIVE_INPUTS: conflicting detector blob .chrono-harness/state/inputs/blobs/{}",
                            digest(BLOB)
                        )
                    );
                    return;
                }
                if case == "detector-install-mismatch" {
                    assert!(error.contains("exited 2: installed digest differs"));
                    assert_eq!(
                        fs::read(
                            root.join(DETECTOR)
                                .join("preparation/capture-base-inputs.stdout")
                        )
                        .unwrap(),
                        b"base original output\n"
                    );
                } else {
                    assert!(error.contains("detector blob differs from pair"));
                }
                return;
            }
            let original = original.unwrap();
            let manifest = fs::read_to_string(manifest_path).unwrap();
            let transport = json!({"source_directory":DETECTOR,"directory":".chrono-harness/state/collection/downloads/detect/41/2/"});
            assert_eq!(original.sha256, digest(manifest.as_bytes()));
            assert_eq!(
                detector_composition_source(&original, "", &transport).unwrap_err(),
                MANIFEST_CHANGED
            );
            let mut other = original.clone();
            other.sha256 = digest(b"{}");
            assert_eq!(
                detector_composition_source(&other, "{}", &transport).unwrap_err(),
                "E_NATIVE_INPUTS: detector pair reference missing"
            );
            let source = detector_composition_source(&original, &manifest, &transport).unwrap();
            let artifacts = source["artifacts"].as_object().unwrap();
            assert_eq!(artifacts.len(), 2);
            assert_eq!(
                source["pair"]["path"],
                format!("{DETECTOR}native-inputs/pair.json")
            );
            assert_eq!(source["transport"], transport);
            let blob_path = format!("{DETECTOR}native-inputs/blobs/{}", digest(BLOB));
            assert_eq!(fs::read(root.join(&blob_path)).unwrap(), BLOB);
            assert_eq!(
                artifacts
                    .values()
                    .filter(|value| value["storage"] == blob_path)
                    .count(),
                1
            );
            if case == "detector-shared" {
                use chrono_ci::native_inputs::{restore_shared_files, shared_detector_files};
                let sha = digest(BLOB);
                let expected = std::collections::BTreeMap::from([(sha.clone(), BLOB.len() as u64)]);
                let downloaded =
                    ".chrono-harness/state/collection/downloads/detect/41/2/native-inputs/blobs";
                let source_file = root.join(downloaded).join(&sha);
                publish(&source_file, BLOB);
                shared_batch(&root, &source, downloaded);
                let files = shared_detector_files(&root, &expected, &source).unwrap();
                let projection = json!({"shared_blobs":[sha]});
                let directory = ".chrono-harness/state/collection/downloads/ci/41/2";
                restore_shared_files(&root, directory, &projection, &files).unwrap();
                assert_eq!(
                    fs::read(root.join(directory).join("blobs").join(&sha)).unwrap(),
                    BLOB
                );
                assert!(restore_shared_files(&root, directory, &projection, &files).is_err());
                assert!(
                    restore_shared_files(
                        &root,
                        directory,
                        &json!({"shared_blobs":["unknown"]}),
                        &files
                    )
                    .is_err()
                );
                publish(&source_file, b"changed");
                assert!(shared_detector_files(&root, &expected, &source).is_err());
                fs::remove_file(source_file).unwrap();
                assert!(shared_detector_files(&root, &expected, &source).is_err());
            }
            assert!(!path.exists());
            return;
        }
        if case.starts_with("archive-") {
            let result = capture_unit(&root, &config, "ci", &context);
            match case {
                "archive-good" | "archive-shared-good" | "archive-shared-extra" => {
                    result.unwrap();
                    assert_eq!(fs::read(path).unwrap(), b"unit pair");
                }
                "archive-shared-corrupt" => assert!(
                    result
                        .unwrap_err()
                        .contains("shared detector original differs")
                ),
                "archive-shared-missing" => assert!(result.is_err()),
                "archive-shared-manifest" => {
                    assert!(result.unwrap_err().contains("detector manifest differs"))
                }
                "archive-shared-prefix" => assert_eq!(
                    result.unwrap_err(),
                    "unexpected protected baseline detector manifest path"
                ),
                "archive-shared-failed" => assert_eq!(
                    result.unwrap_err(),
                    "protected baseline unit report lacks a successful candidate"
                ),
                "archive-capture" => {
                    assert_eq!(
                        result.unwrap_err(),
                        "protected unit pair differs from its original candidate capture"
                    );
                    assert!(!path.exists());
                }
                "archive-shared-event" | "archive-shared-attempt" => assert_eq!(
                    result.unwrap_err(),
                    "protected baseline detector run identity differs"
                ),
                "archive-shared-run" => assert!(
                    result
                        .unwrap_err()
                        .contains("detector run identity differs")
                ),
                "archive-attempt" => assert!(result.unwrap_err().contains("event or unit differs")),
                "archive-profile" | "archive-platform" => {
                    assert!(result.unwrap_err().contains("effective profile differs"))
                }
                "archive-corrupt" => assert!(result.unwrap_err().contains("baseline blob differs")),
                _ => unreachable!(),
            }
            return;
        }
        if case.starts_with("release-") {
            capture_unit(&root, &config, "ci", &context).unwrap();
            assert_eq!(fs::read(path).unwrap(), b"unit pair");
            return;
        }
        if case.starts_with("native-cargo-") {
            let result = capture_unit(&root, &config, "ci", &context);
            if case == "native-cargo-required" {
                assert!(
                    result
                        .unwrap_err()
                        .contains("exited 2: missing selected archive-cargo")
                );
                assert!(!path.exists());
            } else {
                result.unwrap();
                assert_eq!(fs::read(path).unwrap(), b"unit pair");
            }
            return;
        }
        if case.starts_with("tool-") {
            capture_unit(&root, &config, "ci", &context).unwrap();
            assert_eq!(fs::read(path).unwrap(), b"unit pair");
            assert_eq!(fs::read(TOOL).unwrap(), NEW_TOOL);
            return;
        }
        if matches!(
            case,
            "migration"
                | "ordinary"
                | "stale-base"
                | "other-unit"
                | "capture-failure"
                | "capture-overlap"
                | "capture-incomplete"
        ) {
            let result = capture_unit(&root, &config, "ci", &context);
            if case.starts_with("capture-") {
                let error = result.unwrap_err();
                let expected = match case {
                    "capture-overlap" => "stderr read: interrupted",
                    "capture-incomplete" => "incomplete observed command streams",
                    _ => "exited 2: missing registered input",
                };
                assert!(
                    error.contains(&format!("capture-candidate-inputs: {expected}; receipt ")),
                    "{error}"
                );
                assert_eq!(
                    fs::read(root.join(UNIT_OUT).join("capture-candidate-inputs.stdout")).unwrap(),
                    b"original output\n"
                );
                assert!(!path.exists());
            } else {
                result.unwrap();
                assert_eq!(fs::read(&path).unwrap(), b"unit pair");
                if matches!(case, "ordinary" | "stale-base" | "other-unit") {
                    let receipt: Value = serde_json::from_slice(
                        &fs::read(root.join(UNIT_OUT).join("capture-base-inputs.json")).unwrap(),
                    )
                    .unwrap();
                    assert_eq!(receipt["exit_code"], 0);
                    let args: Vec<String> =
                        serde_json::from_value(receipt["argv"].clone()).unwrap();
                    assert!(args.windows(2).any(|pair| pair == ["--commit", BASE]));
                    assert!(args.windows(2).any(|pair| pair == ["--unit", "ci"]));
                }
            }
            return;
        }
        let transport = json!({"source_directory":".chrono-harness/state/ci/","directory":".chrono-harness/state/collection/downloads/ci/41/2/"});
        for invalid in [json!({}), json!({"artifacts":{PAIR:{"sha256":"wrong"}}})] {
            assert!(composition_source(PAIR, &invalid, &transport).is_err());
        }
        let report = json!({"artifacts":{PAIR:{"sha256":digest(b"unit pair")}}});
        let source = composition_source(PAIR, &report, &transport).unwrap();
        if case == "compose" {
            let invalid = json!({"base": BASE, "candidate": 1});
            let error =
                compose_collection(&root, &config, &invalid, vec![source.clone()]).unwrap_err();
            assert_eq!(error, "E_NATIVE_INPUTS: fixed candidate missing");
            assert!(!root.join(SOURCES).exists());
        }
        assert!(
            compose_collection(&root, &config, &context, vec![])
                .unwrap_err()
                .contains("no original sources")
        );
        let mut context = context;
        let sources = if matches!(
            case,
            "compose-jobs"
                | "compose-missing-job"
                | "compose-no-collector"
                | "compose-empty-collector"
        ) {
            let mut first = source.clone();
            first["unit_job"] = json!({"unit":"ci","job":"unit_ci"});
            let mut second = source;
            if matches!(case, "compose-jobs" | "compose-empty-collector") {
                second["unit_job"] = json!({"unit":"consumer","job":"unit_consumer"});
            }
            if case == "compose-no-collector" {
                // Both identities are missing. The collector error must win.
                context["native_run"] = json!({});
            } else if case == "compose-empty-collector" {
                context["native_run"]["job"] = json!("");
            }
            vec![first, second]
        } else {
            let mut source = source;
            if case == "compose" {
                source["unit_job"] = json!({"unit":"ci","job":"unit_ci"});
            }
            vec![source]
        };
        let result = compose_collection(&root, &config, &context, sources);
        if matches!(
            case,
            "compose-missing-job" | "compose-no-collector" | "compose-empty-collector"
        ) {
            assert_eq!(
                result.unwrap_err(),
                if case == "compose-missing-job" {
                    "E_NATIVE_INPUTS: multi-unit composition requires all source jobs"
                } else {
                    "E_NATIVE_INPUTS: collection job identity missing"
                }
            );
            assert!(!root.join(SOURCES).exists());
            assert!(
                !root
                    .join(AGGREGATE_OUT)
                    .join("compose-native-inputs.json")
                    .exists()
            );
            return;
        }
        if case == "compose-failure" {
            assert!(
                result
                    .unwrap_err()
                    .contains("exited 2: E_COMPOSE_ORIGINAL: missing original blob")
            );
            assert_eq!(
                fs::read(
                    root.join(AGGREGATE_OUT)
                        .join("compose-native-inputs.stderr")
                )
                .unwrap(),
                b"E_COMPOSE_ORIGINAL: missing original blob\n"
            );
            assert!(!path.exists());
        } else if case.starts_with("compose-bad-") {
            assert_eq!(
                result.expect_err(case),
                "E_NATIVE_INPUTS: composition receipt does not identify the fixed output",
                "{case}"
            );
            assert!(root.join(RECEIPT).is_file());
            assert_eq!(fs::read(path).unwrap(), b"composed pair");
        } else {
            let original = result.unwrap();
            assert_eq!(original.path, RECEIPT);
            assert_eq!(
                original.sha256,
                digest(&fs::read(root.join(RECEIPT)).unwrap())
            );
            assert_eq!(fs::read(path).unwrap(), b"composed pair");
        }
    }

    fn cross_platform_judges() {
        use chrono_ci::full::verify_unit_judges;
        const ROOT: &str = ".chrono-harness/config.json";
        const CONFIG: &str = ".chrono-harness/linux.json";
        const JUDGES: &str = ".chrono-harness/linux-judges.json";
        let ids = [
            "registration",
            "filemap",
            "cost",
            "mixed",
            "routes",
            "projects",
            "workflow",
        ];
        let bindings = json!([
            {"id":"registration","after":[]},
            {"id":"filemap","after":["registration"]},
            {"id":"projects","after":["registration","filemap","routes"]},
            {"id":"routes","after":["registration","filemap"]},
            {"id":"cost","after":["registration","filemap"]},
            {"id":"mixed","after":["registration","filemap","cost"]},
            {"id":"workflow","after":["registration","filemap","projects","mixed","cost","routes"]}
        ]);
        let pins =
            |platform: &str| {
                json!(ids.map(
                    |id| json!({"id":id,"sha256":digest(format!("{platform}/{id}").as_bytes())})
                ))
            };
        let linux = pins("linux");
        let mac = pins("mac");
        let git = digest(b"linux-git");
        let historical = json!({"schema":"chrono-git-configs/v2","platforms":{
            "linux-x86_64":{"program":"/usr/bin/git","configurations":[{"sha256":git,"path":CONFIG}]}
        }});
        let selector =
            json!({"schema":"chrono-git-configs/v1","platforms":{"linux-x86_64":CONFIG}});
        let cfg = json!({"schema_version":5,"facts_git":{"tool":"git"},"tools":[{"id":"git","program":"/usr/bin/git"}],"registries":{"judges":JUDGES}});
        let bytes = |v: &Value| serde_json::to_vec(v).unwrap();
        let ctx = json!({"git_facts":{"selection":{"schema":"chrono-git-config-selection/v1",
            "platform":"linux-x86_64","path":ROOT,"sha256":digest(&bytes(&selector)),"config_path":CONFIG},
            "binding":{"program":"/usr/bin/git","sha256":git},"config_path":CONFIG,"config_sha256":digest(&bytes(&cfg))},
            "executables":{"judges":linux,"judge_sha256":digest(&bytes(&linux))}});
        let check = |context: &Value, collection: &Value, config_path: &str, registry: &Value| {
            verify_unit_judges(config_path, ROOT, context, collection, |path| match path {
                ROOT => Ok(bytes(&selector)),
                CONFIG => Ok(bytes(&cfg)),
                JUDGES => Ok(bytes(&json!({"schema_version":2,"judges":registry}))),
                _ => Err(format!("unregistered candidate blob {path}")),
            })
        };
        check(&ctx, &mac, CONFIG, &bindings).unwrap();
        // A matching ID and program must belong to one row. Preserve the
        // original order of reads even when a later input is also invalid.
        let inspect = |config: &Value,
                       registry: &Value,
                       context: &Value,
                       result: Result<(), &str>,
                       expected_paths: &[&str]| {
            let mut calls = Vec::new();
            let actual = verify_unit_judges(CONFIG, ROOT, context, &mac, |path| {
                calls.push(path.to_owned());
                match path {
                    ROOT => Ok(bytes(&selector)),
                    CONFIG => Ok(bytes(config)),
                    JUDGES => Ok(bytes(&json!({"schema_version":2,"judges":registry}))),
                    _ => Err(format!("unexpected candidate blob {path}")),
                }
            });
            assert_eq!(calls, expected_paths);
            assert_eq!(actual, result.map_err(str::to_owned));
        };
        let paths = [ROOT, CONFIG, JUDGES];
        let mut tools = cfg.clone();
        tools["tools"] = json!([{"id":"git","program":"/other"},
                                {"id":"other","program":"/usr/bin/git"}]);
        let mut observed = ctx.clone();
        observed["git_facts"]["config_sha256"] = json!(digest(&bytes(&tools)));
        let mismatch = "unit observations differ from the fixed platform configuration";
        inspect(&tools, &bindings, &observed, Err(mismatch), &paths);
        tools["tools"][1]["id"] = json!("git");
        observed["git_facts"]["config_sha256"] = json!(digest(&bytes(&tools)));
        inspect(&tools, &bindings, &observed, Ok(()), &paths);
        tools["facts_git"]["tool"] = Value::Null;
        inspect(
            &tools,
            &Value::Null,
            &observed,
            Err("native unit configuration digest differs from its fixed candidate"),
            &paths[..2],
        );
        observed["git_facts"]["config_sha256"] = json!(digest(&bytes(&tools)));
        inspect(
            &tools,
            &Value::Null,
            &observed,
            Err("full judge bindings must be an array"),
            &paths,
        );
        inspect(
            &tools,
            &bindings,
            &observed,
            Err("missing Git tool"),
            &paths,
        );
        let mut stale = ctx.clone();
        stale["executables"]["judges"][6]["sha256"] = Value::Null;
        stale["executables"]["judge_sha256"] = json!(git);
        inspect(
            &cfg,
            &bindings,
            &stale,
            Err("full judge observation lacks digest"),
            &paths,
        );
        stale["git_facts"]["selection"]["path"] = json!(CONFIG);
        inspect(
            &cfg,
            &bindings,
            &stale,
            Err("native unit selection differs from its registered judge_config"),
            &paths[..1],
        );
        stale["git_facts"]["binding"]["sha256"] = Value::Null;
        inspect(
            &cfg,
            &bindings,
            &stale,
            Err("unit Git executable digest missing"),
            &paths[..1],
        );
        stale["git_facts"]["selection"]["platform"] = Value::Null;
        inspect(
            &cfg,
            &bindings,
            &stale,
            Err("unit selection lacks platform"),
            &paths[..1],
        );
        for (path, error) in [
            (Value::Null, "unit judges registry"),
            (json!("../outside"), "invalid relative path: \"../outside\""),
        ] {
            let mut invalid = cfg.clone();
            invalid["registries"]["judges"] = path;
            let mut unit = ctx.clone();
            unit["git_facts"]["config_sha256"] = json!(digest(&bytes(&invalid)));
            inspect(&invalid, &bindings, &unit, Err(error), &paths[..2]);
        }
        // The selector and concrete configuration use file bytes, not the
        // normalized JSON that the pair and the judge array use.
        let mut exact = ctx.clone();
        let line = |v: &Value| [bytes(v), vec![b'\n']].concat();
        exact["git_facts"]["selection"]["sha256"] = json!(digest(&line(&selector)));
        exact["git_facts"]["config_sha256"] = json!(digest(&line(&cfg)));
        verify_unit_judges(CONFIG, ROOT, &exact, &mac, |path| match path {
            ROOT => Ok(line(&selector)),
            CONFIG => Ok(line(&cfg)),
            JUDGES => Ok(line(&json!({"schema_version":2,"judges":bindings}))),
            _ => Err(format!("unexpected candidate blob {path}")),
        })
        .unwrap();
        inspect(
            &cfg,
            &bindings,
            &exact,
            Err("native unit selection differs from its registered judge_config"),
            &paths[..1],
        );

        let mut short = Vec::new();
        assert_eq!(
            verify_unit_judges(CONFIG, ROOT, &ctx, &mac, |path| {
                short.push(path.to_owned());
                if path == ROOT {
                    Ok(bytes(&selector))
                } else {
                    Err("original config read".into())
                }
            })
            .unwrap_err(),
            "original config read"
        );
        assert_eq!(short, paths[..2]);

        let mut collection = mac.clone();
        collection.as_array_mut().unwrap().reverse();
        collection[6]["version"] = Value::Null;
        check(&ctx, &collection, CONFIG, &bindings).unwrap();
        collection[6]["sha256"] = json!("f".repeat(63) + "x");
        assert_eq!(
            check(&ctx, &collection, CONFIG, &bindings).unwrap_err(),
            "full judge observation lacks digest"
        );
        for (after, expected) in [
            (Value::Null, "missing judge predecessors"),
            (json!([0]), "invalid judge predecessor"),
            (
                json!(["filemap", "filemap", 0]),
                "duplicate judge predecessor",
            ),
            (
                json!(["filemap", "unknown"]),
                "missing judge predecessor or dependency cycle",
            ),
            (
                json!(["filemap", "workflow"]),
                "missing judge predecessor or dependency cycle",
            ),
        ] {
            let mut bad = bindings.clone();
            bad[4]["after"] = after;
            assert_eq!(check(&ctx, &mac, CONFIG, &bad).unwrap_err(), expected);
        }
        let mut bad = bindings.clone();
        bad[0]["after"] = json!(["absent"]);
        bad[6]["after"] = json!([false]);
        assert_eq!(
            check(&ctx, &mac, CONFIG, &bad).unwrap_err(),
            "invalid judge predecessor"
        );
        bad[6]["version"] = Value::Null;
        assert_eq!(
            check(&ctx, &mac, CONFIG, &bad).unwrap_err(),
            "v2 judge binding retains removed version or sha256"
        );
        bad[1]["id"] = json!("registration");
        assert_eq!(
            check(&ctx, &mac, CONFIG, &bad).unwrap_err(),
            "full provider requires all seven judge bindings"
        );
        bad[6]["id"] = Value::Null;
        assert_eq!(
            check(&ctx, &mac, CONFIG, &bad).unwrap_err(),
            "full judge ID"
        );
        assert_eq!(
            check(&ctx, &mac, CONFIG, &Value::Null).unwrap_err(),
            "full judge bindings must be an array"
        );
        let mut reversed = bindings.clone();
        reversed.as_array_mut().unwrap().reverse();
        check(&ctx, &mac, CONFIG, &reversed).unwrap();
        let mut reordered = ctx.clone();
        reordered["executables"]["judges"]
            .as_array_mut()
            .unwrap()
            .swap(2, 4);
        reordered["executables"]["judge_sha256"] =
            json!(digest(&bytes(&reordered["executables"]["judges"])));
        assert!(check(&reordered, &mac, CONFIG, &bindings).is_err());
        for after in [
            json!(["workflow"]),
            json!(["missing"]),
            json!(["filemap", "filemap"]),
        ] {
            let mut invalid = bindings.clone();
            invalid[4]["after"] = after;
            assert!(check(&ctx, &mac, CONFIG, &invalid).is_err());
        }
        assert!(check(&ctx, &mac, ".chrono-harness/workstation.json", &linux).is_err());
        assert!(check(&ctx, &mac, CONFIG, &mac).is_err());
        for (pointer, replacement) in [
            ("/git_facts/selection/platform", json!("macos-aarch64")),
            ("/git_facts/selection/sha256", json!(git)),
            ("/git_facts/binding/sha256", Value::Null),
            ("/git_facts/binding/program", json!("/other/git")),
            ("/git_facts/config_sha256", json!(git)),
            ("/executables/judges/0/id", json!("other")),
            ("/executables/judge_sha256", json!(git)),
        ] {
            let mut bad = ctx.clone();
            *bad.pointer_mut(pointer).unwrap() = replacement;
            assert!(check(&bad, &mac, CONFIG, &bindings).is_err(), "{pointer}");
        }
        for key in ["version", "sha256"] {
            let mut bad = bindings.clone();
            bad[0][key] = Value::Null;
            assert!(check(&ctx, &mac, CONFIG, &bad).is_err());
        }
        let old = json!({"schema_version":3});
        let expected = json!({"schema":"chrono-registry-selection/v1","path":ROOT,"platform":"linux-x86_64","config_path":CONFIG});
        let pair = json!({"base":{"commit":BASE,"config_path":ROOT,"config_digest":digest(&bytes(&old))},
            "candidate":{"commit":CANDIDATE,"config_path":ROOT,"effective_config_path":CONFIG,"selection":expected,"config_digest":digest(&bytes(&cfg))}});
        let validate = |pair: &Value| {
            chrono_ci::full::verify_native_pair(
                pair,
                ROOT,
                &ctx["git_facts"],
                BASE,
                CANDIDATE,
                |oid, path| match (oid, path) {
                    (BASE, ROOT) => Ok(bytes(&old)),
                    (CANDIDATE, ROOT) => Ok(bytes(&selector)),
                    (CANDIDATE, CONFIG) => Ok(bytes(&cfg)),
                    _ => Err("unregistered endpoint path".into()),
                },
            )
        };
        validate(&pair).unwrap();
        for (field, incorrect) in [
            ("commit", json!(BASE)),
            ("config_digest", json!(git)),
            ("effective_config_path", json!(ROOT)),
            ("selection", json!({"platform":"macos-aarch64"})),
        ] {
            let mut changed = pair.clone();
            changed["candidate"][field] = incorrect;
            assert!(validate(&changed).is_err(), "{field}");
        }
        let mut duplicate = linux.clone();
        duplicate.as_array_mut().unwrap().push(linux[0].clone());
        assert!(check(&ctx, &duplicate, CONFIG, &bindings).is_err());
        assert!(check(&ctx, &json!([]), CONFIG, &bindings).is_err());
        assert!(check(&ctx, &mac, CONFIG, &duplicate).is_err());

        let platform =
            json!({"schema":"chrono-git-configs/v1","platforms":{"linux-x86_64":CONFIG}});
        let mut observed = ctx.clone();
        observed["git_facts"]["selection"]["sha256"] = json!(digest(&bytes(&platform)));
        observed["git_facts"]["binding"] =
            json!({"program":"/usr/bin/git","sha256":digest(b"other build")});
        let verify = |context: &Value| {
            verify_unit_judges(CONFIG, ROOT, context, &mac, |path| match path {
                ROOT => Ok(bytes(&platform)),
                CONFIG => Ok(bytes(&cfg)),
                JUDGES => Ok(bytes(&json!({"schema_version":2,"judges":bindings}))),
                _ => Err(format!("unregistered candidate blob {path}")),
            })
        };
        verify(&observed).unwrap();
        for (pointer, replacement) in [
            ("/git_facts/selection/platform", json!("macos-aarch64")),
            ("/git_facts/selection/config_path", json!(ROOT)),
            ("/git_facts/binding/sha256", Value::Null),
            ("/git_facts/binding/program", Value::Null),
            ("/executables/judge_sha256", json!(git)),
        ] {
            let mut bad = observed.clone();
            *bad.pointer_mut(pointer).unwrap() = replacement;
            assert!(verify(&bad).is_err(), "{pointer}");
        }
        let mut migrated = pair.clone();
        migrated["base"] = migrated["candidate"].clone();
        migrated["base"]["commit"] = json!(BASE);
        for baseline in [&historical, &platform] {
            let validate = |inputs: &Value| {
                chrono_ci::full::verify_native_pair(
                    inputs,
                    ROOT,
                    &observed["git_facts"],
                    BASE,
                    CANDIDATE,
                    |oid, path| match (oid, path) {
                        (BASE, ROOT) => Ok(bytes(baseline)),
                        (CANDIDATE, ROOT) => Ok(bytes(&platform)),
                        (_, CONFIG) => Ok(bytes(&cfg)),
                        _ => Err("unregistered endpoint path".into()),
                    },
                )
            };
            validate(&migrated).unwrap();
            for role in ["base", "candidate"] {
                let mut bad = migrated.clone();
                bad[role]["selection"]["platform"] = json!("macos-aarch64");
                assert!(validate(&bad).is_err());
            }
        }
        // Identical relative paths at two different commits must not alias.
        let mut originals = migrated.clone();
        originals["base"]["config_digest"] = json!(digest(&bytes(&old)));
        let probe = |inputs: &Value,
                     baseline: &Value,
                     tip: &Value,
                     result: Result<(), &str>,
                     reads: &[(&str, &str)]| {
            let mut log = Vec::new();
            let actual = chrono_ci::full::verify_native_pair(
                inputs,
                ROOT,
                &ctx["git_facts"],
                BASE,
                CANDIDATE,
                |oid, path| {
                    log.push((oid.to_owned(), path.to_owned()));
                    match (oid, path) {
                        (BASE, ROOT) => Ok(bytes(baseline)),
                        (BASE, CONFIG) => Ok(bytes(&old)),
                        (CANDIDATE, ROOT) => Ok(bytes(tip)),
                        (CANDIDATE, CONFIG) => Ok(bytes(&cfg)),
                        _ => Err(format!("unexpected {oid} {path}")),
                    }
                },
            );
            assert_eq!(
                log.iter()
                    .map(|(o, p)| (o.as_str(), p.as_str()))
                    .collect::<Vec<_>>(),
                reads
            );
            assert_eq!(actual, result.map_err(str::to_owned));
        };
        let reads = [
            (BASE, ROOT),
            (BASE, CONFIG),
            (CANDIDATE, ROOT),
            (CANDIDATE, CONFIG),
        ];
        let mut list = historical.clone();
        list["schema"] = json!("chrono-git-configs/v3");
        list["platforms"]["linux-x86_64"]["configurations"] =
            json!([{"path":ROOT}, {"path":CONFIG}, {"path":CONFIG}]);
        probe(
            &originals,
            &list,
            &platform,
            Err("native base input selector differs from its platform"),
            &reads[..1],
        );
        list["platforms"]["linux-x86_64"]["configurations"] =
            json!([{"path":ROOT}, {"path":CONFIG}]);
        probe(&originals, &list, &platform, Ok(()), &reads);
        probe(
            &originals,
            &platform,
            &list,
            Err("native candidate input selector differs from its platform"),
            &reads[..3],
        );
        let mut wrong = originals.clone();
        wrong["candidate"]["commit"] = json!(BASE);
        wrong["base"]["config_digest"] = json!(git);
        probe(
            &wrong,
            &list,
            &platform,
            Err("native base input digest differs from its registered policy"),
            &reads[..2],
        );
        wrong["base"]["config_digest"] = originals["base"]["config_digest"].clone();
        probe(
            &wrong,
            &list,
            &platform,
            Err("native candidate input pair differs from its fixed endpoint"),
            &reads[..2],
        );
        wrong = originals.clone();
        wrong["base"]["selection"]["extra"] = json!(true);
        probe(
            &wrong,
            &list,
            &platform,
            Err("native base input selector differs from its platform"),
            &reads[..1],
        );
        wrong["base"]["effective_config_path"] = json!("../escape");
        probe(
            &wrong,
            &list,
            &platform,
            Err("invalid relative path: \"../escape\""),
            &reads[..1],
        );
        let mut direct = pair.clone();
        direct["base"]["selection"] = Value::Null;
        probe(
            &direct,
            &old,
            &platform,
            Err("unregistered native base input policy"),
            &reads[..1],
        );
        let mut wrong_tip = pair.clone();
        wrong_tip["candidate"] = json!({"commit": CANDIDATE, "config_path": ROOT,
                                       "config_digest": digest(&bytes(&old))});
        probe(
            &wrong_tip,
            &old,
            &old,
            Err("native candidate input digest differs from its registered policy"),
            &[(BASE, ROOT), (CANDIDATE, ROOT)],
        );
        let mut no_policies = list.clone();
        no_policies["platforms"]["linux-x86_64"]["configurations"] = Value::Null;
        probe(
            &originals,
            &no_policies,
            &platform,
            Err("native platform policies missing"),
            &reads[..1],
        );
        let mut calls = Vec::new();
        assert_eq!(
            chrono_ci::full::verify_native_pair(
                &originals,
                ROOT,
                &ctx["git_facts"],
                BASE,
                CANDIDATE,
                |oid, path| {
                    calls.push((oid.to_owned(), path.to_owned()));
                    if path == ROOT {
                        Ok(bytes(&list))
                    } else {
                        Err("original base read".into())
                    }
                },
            )
            .unwrap_err(),
            "original base read"
        );
        assert_eq!(
            calls,
            [
                (BASE.to_owned(), ROOT.to_owned()),
                (BASE.to_owned(), CONFIG.to_owned())
            ]
        );
    }

    // Exercise the public reader and its subprocess protocol with this Rust test
    // executable acting as the exact runner deployed below the host root.
    fn traced_report_runner() {
        if Path::new("closed-report-input").is_file() {
            use std::io::Read;
            use std::os::fd::FromRawFd;
            // This subprocess owns fd 0. Close its only read end before replying.
            let mut input = unsafe { fs::File::from_raw_fd(0) };
            let mut first = [0u8];
            input.read_exact(&mut first).unwrap();
            assert_eq!(first, *b"{");
            drop(input);
            fs::write("closed-report-input", b"read end closed").unwrap();
            println!(r#"{{"Err":"reply after closing request input"}}"#);
            return;
        }
        if Path::new("watch-runner").is_file() {
            fs::write("watch-runner", b"started").unwrap();
        }
        let raw = std::io::stdin().lock().lines().next().unwrap().unwrap();
        let retained = Path::new("ordered-reference").is_file();
        let complete_retained = Path::new("retained-flow").is_file();
        let retained_nondefault = Path::new("retained-nondefault").is_file();
        let request = serde_json::from_str::<Value>(&raw).unwrap();
        if complete_retained {
            let mut calls = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open("retained-requests")
                .unwrap();
            writeln!(calls, "{}", request["operation"].as_str().unwrap()).unwrap();
        }
        match request["operation"].as_str() {
            Some("scoped-check-profile") if request["path"].is_array() => {
                assert_eq!(
                    raw,
                    r#"{"operation": "scoped-check-profile", "path": ["a", "b"]}"#
                );
                println!("{}", json!({"Err":"observed array profile"}));
            }
            Some("scoped-check-profile") if request["path"].is_null() => {
                assert_eq!(
                    raw,
                    r#"{"operation": "scoped-check-profile", "path": null}"#
                );
                println!(
                    "{}",
                    json!({"Ok":{"report_path":".chrono-harness/state/check.json","retained_reference":false}})
                );
            }
            Some("scoped-check-profile") => {
                if Path::new("reject-profile-discovery").is_file() {
                    println!("{}", json!({"Err":"profile discovery refused"}));
                    return;
                }
                if Path::new("invalid-slot").is_file() {
                    println!(
                        "{}",
                        json!({"Ok":{"report_path":".chrono-harness/state/../bad"}})
                    );
                    return;
                }
                assert_eq!(
                    raw,
                    r#"{"operation": "scoped-check-profile", "path": "profile\u00e9.json"}"#
                );
                println!(
                    "{}",
                    json!({"Ok":{"report_path":".chrono-harness/state/check.json","retained_reference":retained},
                        "Err":"Ok must win, even when Err is present"})
                );
            }
            Some("read-bounded-text") => {
                if retained_nondefault {
                    let expected = r#"{"operation": "read-bounded-text", "path": ".chrono-harness/state/check.json", "limit": 5}"#;
                    if raw != expected {
                        println!(
                            "{}",
                            json!({"Err":format!("unexpected bounded request: {raw}")})
                        );
                        return;
                    }
                } else {
                    assert_eq!(
                        raw,
                        r#"{"operation": "read-bounded-text", "path": ".chrono-harness/state/check.json", "limit": 67108864}"#
                    );
                }
                if let Ok(mode) = fs::read_to_string("runner-reply") {
                    match mode.as_str() {
                        "exit" => {
                            println!("not json");
                            std::process::exit(7)
                        }
                        "utf8-both" => {
                            std::io::stdout().write_all(b"\xc3\xa9\xe2\x82A").unwrap();
                            std::io::stderr().write_all(b"\xff").unwrap();
                            std::process::exit(7)
                        }
                        "utf8-stderr" => {
                            std::io::stdout().write_all(b"{}").unwrap();
                            std::io::stderr().write_all(b"\xc3\xa9\xe2").unwrap();
                            std::process::exit(7)
                        }
                        "bom" => print!("\u{feff}{{\"Err\":\"decoded\"}}"),
                        "bom-inline" => println!("{}", json!({"Ok":"\u{feff}{}"})),
                        "double-bom" => print!("\u{feff}\u{feff}{{}}"),
                        "prefix" => std::io::stdout().write_all(b"\xef\xbb").unwrap(),
                        "integer" => print!(r#"{{"Err":-1234}}"#),
                        "quoted" => print!(r#"{{"Err":"-1234"}}"#),
                        "large" => print!("[{}]", "9".repeat(641)),
                        "encoding-first" => std::io::stdout().write_all(b"[1234,\xff]").unwrap(),
                        "missing" => println!("{{}}"),
                        "nested" => println!("{}", json!({"Err":{"key":[null,true,"x",{},[]]}})),
                        "nested-mixed" => println!(
                            "{}",
                            json!({"Err":{"key":[null,true,false,42,-1.25,"x",{},[]]}})
                        ),
                        "printable" => {
                            println!("{}", json!({"Err":["\u{1f} !~\u{7f}\u{80}é\u{1fae8}"]}))
                        }
                        "ok-null" => println!(r#"{{"Ok":null,"Err":"ignored"}}"#),
                        _ => panic!("unexpected reply fixture"),
                    }
                } else if retained {
                    let doc = r#"{"schema":"chrono-check-reference/v1","original":{"sha256":"abcd","path":".chrono-harness/state/original"}}"#;
                    println!("{}", json!({"Ok":doc}));
                } else if let Ok(inline) = fs::read_to_string("verdict-report.json") {
                    println!("{}", json!({"Ok":inline}));
                } else {
                    println!("{}", json!({"Err":"runner rejected report"}));
                }
            }
            Some("read-original") if complete_retained => {
                match request["original"]["path"].as_str() {
                    Some(".chrono-harness/state/original") => {
                        assert_eq!(
                            raw,
                            r#"{"operation": "read-original", "original": {"sha256": "abcd", "path": ".chrono-harness/state/original"}}"#
                        );
                        println!(
                            "{}",
                            json!({"Ok":fs::read_to_string("retained-flow").unwrap()})
                        );
                    }
                    Some(".chrono-harness/state/stdout") => {
                        let expected = r#"{"operation": "read-original", "original": {"sha256": "out", "path": ".chrono-harness/state/stdout"}}"#;
                        if retained_nondefault && raw != expected {
                            println!(
                                "{}",
                                json!({"Err":format!("unexpected stdout request: {raw}")})
                            );
                            return;
                        }
                        assert_eq!(raw, expected);
                        if Path::new("invalid-retained-response").is_file() {
                            println!("{}", json!({"Ok":"?"}));
                            return;
                        }
                        println!(
                            "{}",
                            json!({"Ok":r#"{"request_id":"request","status":"passed"}"#})
                        );
                    }
                    _ => panic!("unexpected retained read {raw}"),
                }
            }
            Some("verify-original") if complete_retained => {
                match request["original"]["path"].as_str() {
                    Some(".chrono-harness/state/stderr") => {
                        assert_eq!(
                            raw,
                            r#"{"operation": "verify-original", "original": {"sha256": "err", "path": ".chrono-harness/state/stderr"}}"#
                        );
                        if Path::new("reject-retained-stderr").is_file() {
                            println!("{}", json!({"Err":"retained stderr rejected"}));
                            return;
                        }
                    }
                    Some(".chrono-harness/state/launch") => {
                        assert_eq!(
                            raw,
                            r#"{"operation": "verify-original", "original": {"sha256": "start", "path": ".chrono-harness/state/launch"}}"#
                        );
                    }
                    _ => panic!("unexpected retained verification {raw}"),
                }
                println!("{}", json!({"Ok":null,"Err":"success with null must win"}));
            }
            Some("read-original") if retained => {
                assert_eq!(
                    raw,
                    r#"{"operation": "read-original", "original": {"sha256": "abcd", "path": ".chrono-harness/state/original"}}"#
                );
                println!("{}", json!({"Err":"observed ordered reference"}));
            }
            other => panic!("unexpected report operation {other:?}"),
        }
    }

    fn check_missing_verdict_tracebacks(root: &Path) {
        // These stdout/stderr expectations come from each original workflow
        // script. Normalize only the absolute directory containing that script.
        let directory = root.canonicalize().unwrap();
        let script = directory.join("reader.py");
        let output_path = root.join("verdict-output");
        let report_path = root.join("verdict-report.json");
        for (origin, version, color, section, key, expected) in [
            (
                "copier",
                "3.14.3",
                "color",
                "request",
                "request_id",
                "db3478fa3a558fdbe3d0200684e7cf450e510cd4f8b689c0db80795dfc95319e",
            ),
            (
                "registration",
                "3.12.16",
                "plain",
                "response",
                "status",
                "b5f025ebb11f0882833ec657da73bceae796bb02522b0f5d001aff192aa5a05e",
            ),
            (
                "copier",
                "3.9.6",
                "plain",
                "response",
                "status",
                "911b5aeb35af6cdcd54be8c4946388943ec7d3f90a681978ae48c2e6577acea9",
            ),
        ] {
            let mut report = json!({"schema":"chrono-check-report/v1",
                "request":{"base":"base","candidate":"candidate","request_id":"id"},
                "judge":{"exit_code":0,"failure":null,"owned_work_joined":true},
                "publication":{"exit_code":0}, "response":{"request_id":"id","status":"passed"}});
            report[section].as_object_mut().unwrap().remove(key);
            fs::write(&report_path, report.to_string()).unwrap();
            fs::write(&output_path, "").unwrap();
            let output = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", &output_path)
                .args([
                    "landed-report-python-trace",
                    origin,
                    script.to_str().unwrap(),
                    "/unused/pathlib.py",
                    version,
                    "1/4300/1000",
                    "/unused/os.py",
                    color,
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            let trace = String::from_utf8(output.stderr)
                .unwrap()
                .replace(directory.to_str().unwrap(), "/workflow");
            assert_eq!(
                digest(trace.as_bytes()),
                expected,
                "{origin} {version}: {trace}"
            );
            assert_eq!(
                fs::read(&output_path).unwrap(),
                b"paths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
            );
        }
        fs::remove_file(report_path).unwrap();
    }

    fn check_traced_report_boundary() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let bin = root.join(".chrono-harness/bin");
        fs::create_dir_all(&bin).unwrap();
        symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
        let config = root.join(".chrono-harness/config.json");
        let profile = r#"{"canonical_check":{"profile":"profileé.json"}}"#;
        fs::write(&config, profile).unwrap();
        fs::write(root.join("profileé.json"), r#"{"policy":{}}"#).unwrap();
        let run_with_limits = |target: &Path, settings: &str| {
            Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", target)
                .args([
                    "landed-report-python-trace",
                    "registration",
                    "/fixed/reader.py",
                    "/unused/pathlib.py",
                    "3.9.6",
                    settings,
                    "/unused/os.py",
                    "plain",
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap()
        };
        let run = |target: &Path| run_with_limits(target, "0");
        check_missing_verdict_tracebacks(root);
        let reject_profile = root.join("reject-profile-discovery");
        fs::write(&reject_profile, b"").unwrap();
        let absent_output = root.join("profile-refused-output");
        let refused = run(&absent_output);
        assert_eq!(refused.status.code(), Some(1));
        assert!(refused.stdout.is_empty());
        assert_eq!(
            String::from_utf8(refused.stderr).unwrap(),
            concat!(
                "Traceback (most recent call last):\n",
                "  File \"/fixed/reader.py\", line 95, in <module>\n",
                "    landed_report(*sys.argv[1:], paths=paths)\n",
                "  File \"/fixed/reader.py\", line 33, in landed_report\n",
                "    profile = read({\"operation\": \"scoped-check-profile\", \"path\": profile_path})\n",
                "  File \"/fixed/reader.py\", line 17, in runner_read\n",
                "    raise ValueError(reply[\"Err\"])\n",
                "ValueError: profile discovery refused\n",
            ),
        );
        assert!(!absent_output.exists());
        fs::remove_file(reject_profile).unwrap();
        let closed_input = root.join("closed-report-input");
        fs::write(&closed_input, b"").unwrap();
        fs::write(
            &config,
            json!({"canonical_check":{"profile":["x".repeat(1024 * 1024)]}}).to_string(),
        )
        .unwrap();
        let reply = run(&absent_output);
        assert_eq!(reply.status.code(), Some(1));
        assert!(reply.stdout.is_empty());
        let error = String::from_utf8(reply.stderr).unwrap();
        assert!(
            error.ends_with("ValueError: reply after closing request input\n"),
            "{error}"
        );
        assert_eq!(fs::read(&closed_input).unwrap(), b"read end closed");
        assert!(!absent_output.exists());
        fs::remove_file(closed_input).unwrap();
        fs::write(&config, profile).unwrap();
        let output = run(root);
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        let expected = format!(
            "Traceback (most recent call last):\n  File \"/fixed/reader.py\", line 95, in <module>\n    landed_report(*sys.argv[1:], paths=paths)\n  File \"/fixed/reader.py\", line 38, in landed_report\n    check = json.loads(read({{\"operation\": \"read-bounded-text\", \"path\": str(slot), \"limit\": limit}}))\n  File \"/fixed/reader.py\", line 17, in runner_read\n    raise ValueError(reply[\"Err\"])\nValueError: runner rejected report\n\nDuring handling of the above exception, another exception occurred:\n\nTraceback (most recent call last):\n  File \"/fixed/reader.py\", line 98, in <module>\n    with open(os.environ[\"GITHUB_OUTPUT\"], \"a\") as output:\nIsADirectoryError: [Errno 21] Is a directory: '{}'\n",
            root.display()
        );
        assert_eq!(String::from_utf8(output.stderr).unwrap(), expected);
        for (mode, error) in [
            ("exit", "non-zero exit status 7"),
            ("missing", "KeyError: 'Err'"),
            ("nested", "ValueError: {'key': [None, True, 'x', {}, []]}"),
            (
                "nested-mixed",
                "ValueError: {'key': [None, True, False, 42, -1.25, 'x', {}, []]}",
            ),
            ("printable", r"ValueError: ['\x1f !~\x7f\x80é\U0001fae8']"),
            ("ok-null", "expected a JSON string"),
        ] {
            fs::write(root.join("runner-reply"), mode).unwrap();
            let output = root.join("runner-output");
            fs::write(&output, "").unwrap();
            let reply = run(&output);
            assert_eq!(reply.status.code(), Some(1));
            assert!(reply.stdout.is_empty());
            let diagnostic = String::from_utf8(reply.stderr).unwrap();
            assert!(diagnostic.contains(error), "{mode}: {diagnostic}");
            assert_eq!(
                fs::read(output).unwrap(),
                b"paths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
            );
        }
        for (mode, limits, diagnostic) in [
            ("bom", "0", "ValueError: decoded"),
            ("bom-inline", "0", "KeyError: 'schema'"),
            (
                "double-bom",
                "0",
                "json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)",
            ),
            (
                "prefix",
                "0",
                "UnicodeDecodeError: 'utf-8' codec can't decode bytes in position 0-1: unexpected end of data",
            ),
            ("integer", "0/4", "ValueError: -1234"),
            (
                "integer",
                "0/3",
                "ValueError: Exceeds the limit (3 digits) for integer string conversion: value has 4 digits; use sys.set_int_max_str_digits() to increase the limit",
            ),
            ("quoted", "0/3", "ValueError: -1234"),
            (
                "large",
                "0/640",
                "ValueError: Exceeds the limit (640 digits) for integer string conversion: value has 641 digits; use sys.set_int_max_str_digits() to increase the limit",
            ),
            (
                "encoding-first",
                "0/3",
                "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 6: invalid start byte",
            ),
            ("integer", "0/0", "ValueError: -1234"),
            (
                "utf8-both",
                "0",
                "UnicodeDecodeError: 'utf-8' codec can't decode bytes in position 2-3: invalid continuation byte",
            ),
            (
                "utf8-stderr",
                "0",
                "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xe2 in position 2: unexpected end of data",
            ),
        ] {
            fs::write(root.join("runner-reply"), mode).unwrap();
            let output = root.join("runner-output");
            fs::write(&output, b"").unwrap();
            let reply = run_with_limits(&output, limits);
            assert_eq!(reply.status.code(), Some(1));
            assert!(reply.stdout.is_empty());
            let stderr = String::from_utf8(reply.stderr).unwrap();
            assert_eq!(stderr.lines().last(), Some(diagnostic), "{mode}: {stderr}");
            assert_eq!(
                fs::read(output).unwrap(),
                b"paths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
            );
        }
        fs::remove_file(root.join("runner-reply")).unwrap();
        fs::write(root.join("invalid-slot"), b"").unwrap();
        let absent = root.join("absent");
        for (origin, start, slot, path) in [("registration", 95, 34, 26), ("copier", 113, 40, 32)] {
            let invalid = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", &absent)
                .args([
                    "landed-report-python-trace",
                    origin,
                    "/fixed/reader.py",
                    "/unused/pathlib.py",
                    "3.9.6",
                    "0",
                    "/unused/os.py",
                    "plain",
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap();
            assert_eq!(invalid.status.code(), Some(1));
            assert!(invalid.stdout.is_empty());
            assert_eq!(
                String::from_utf8(invalid.stderr).unwrap(),
                format!(
                    "Traceback (most recent call last):\n  File \"/fixed/reader.py\", line {start}, in <module>\n    landed_report(*sys.argv[1:], paths=paths)\n  File \"/fixed/reader.py\", line {slot}, in landed_report\n    slot = artifact_path(profile[\"report_path\"])\n  File \"/fixed/reader.py\", line {path}, in artifact_path\n    raise ValueError(f\"invalid landed check artifact path: {{name}}\")\nValueError: invalid landed check artifact path: .chrono-harness/state/../bad\n"
                )
            );
            assert!(!absent.exists());
        }
        fs::remove_file(root.join("invalid-slot")).unwrap();
        // An escaped and an ordinary spelling can refer to the same field.
        // Keep the last raw value even when serde represents both as floats.
        let watched = root.join("watch-runner");
        fs::write(&watched, b"").unwrap();
        for (document, diagnostic) in [
            (&b"{\x80"[..], "byte 0x80 in position 1: invalid start byte"),
            (
                &b"\"\xc3\xa9\xe2A"[..],
                "byte 0xe2 in position 3: invalid continuation byte",
            ),
            (
                &b"\"\xc3\xa9\xe2\x82"[..],
                "bytes in position 3-4: unexpected end of data",
            ),
            (
                &b"\xef\xbb\xbf{\"longkey\":\xff"[..],
                "byte 0xff in position 11: invalid start byte",
            ),
        ] {
            fs::write(&config, document).unwrap();
            let result = run(&absent);
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            let stderr = String::from_utf8(result.stderr).unwrap();
            assert_eq!(
                stderr.lines().last(),
                Some(
                    format!("UnicodeDecodeError: 'utf-8' codec can't decode {diagnostic}").as_str()
                ),
                "{stderr}"
            );
            assert!(fs::read(&watched).unwrap().is_empty());
            assert!(!absent.exists());
        }
        for (document, error) in [
            (
                r#"{"canonical\u005fcheck":{},"unused":NaN,"canonical_check":false}"#,
                "TypeError: 'bool' object is not subscriptable",
            ),
            (
                r#"{"canonical_check":-0.0,"canonical\u005fcheck":-0}"#,
                "TypeError: 'int' object is not subscriptable",
            ),
            (
                r#"{"canonical\u005fcheck":-0,"canonical_check":-0.0}"#,
                "TypeError: 'float' object is not subscriptable",
            ),
        ] {
            fs::write(&config, document).unwrap();
            let result = run(&absent);
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            let diagnostic = String::from_utf8(result.stderr).unwrap();
            assert_eq!(diagnostic.lines().last(), Some(error), "{diagnostic}");
            assert!(fs::read(&watched).unwrap().is_empty());
            assert!(!absent.exists());
        }
        fs::remove_file(watched).unwrap();
        for (receiver, error) in [
            ("{}", "KeyError: 'profile'"),
            (
                "[]",
                "TypeError: list indices must be integers or slices, not str",
            ),
            (r#""text""#, "TypeError: string indices must be integers"),
            ("null", "TypeError: 'NoneType' object is not subscriptable"),
            ("true", "TypeError: 'bool' object is not subscriptable"),
            ("1.0", "TypeError: 'float' object is not subscriptable"),
            ("1", "TypeError: 'int' object is not subscriptable"),
        ] {
            fs::write(&config, format!(r#"{{"canonical_check":{receiver}}}"#)).unwrap();
            let result = run(&absent);
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            let diagnostic = String::from_utf8(result.stderr).unwrap();
            assert_eq!(diagnostic.lines().last(), Some(error), "{diagnostic}");
            assert!(!absent.exists());
        }
        fs::write(&config, profile).unwrap();
        let settings = root.join("profileé.json");
        for (policy, kind) in [
            ("[]", "list"),
            (r#""text""#, "str"),
            ("null", "NoneType"),
            ("true", "bool"),
            ("1.0", "float"),
            ("1", "int"),
        ] {
            fs::write(&settings, format!(r#"{{"policy":{policy}}}"#)).unwrap();
            let output = root.join("typed-policy-output");
            fs::write(&output, b"").unwrap();
            let result = run(&output);
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            let diagnostic = String::from_utf8(result.stderr).unwrap();
            let error = format!("AttributeError: '{kind}' object has no attribute 'get'");
            assert_eq!(
                diagnostic.lines().last(),
                Some(error.as_str()),
                "{diagnostic}"
            );
            assert_eq!(
                fs::read(&output).unwrap(),
                b"paths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
            );
        }
        fs::write(settings, r#"{"policy":{}}"#).unwrap();
        // Discovery receives the original value before the deferred path error.
        fs::write(&config, r#"{"canonical_check":{"profile":["a","b"]}}"#).unwrap();
        let array = run(&absent);
        assert_eq!(array.status.code(), Some(1));
        assert!(array.stdout.is_empty());
        let diagnostic = String::from_utf8(array.stderr).unwrap();
        assert!(
            diagnostic.contains("ValueError: observed array profile"),
            "{diagnostic}"
        );
        assert!(!absent.exists());
        fs::write(&config, profile).unwrap();
        fs::write(root.join("ordered-reference"), b"").unwrap();
        fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
        fs::write(root.join(".chrono-harness/state/original"), b"").unwrap();
        let target = root.join("output");
        fs::write(&target, b"previous=value\n").unwrap();
        let ordered = run(&target);
        assert_eq!(ordered.status.code(), Some(1));
        let diagnostic = String::from_utf8(ordered.stderr).unwrap();
        assert!(
            diagnostic.contains("ValueError: observed ordered reference"),
            "{diagnostic}"
        );
        let expected = b"previous=value\npaths<<LANDED_CHECK_PATHS\nhost/.chrono-harness/state\nhost/.chrono-harness/state/original\nLANDED_CHECK_PATHS\n";
        assert_eq!(fs::read(&target).unwrap(), expected);
        fs::write(
            root.join("retained-flow"),
            concat!(
                r#"{"schema":"chrono-check-report/v2","retained_report":".chrono-harness/state/original","#,
                r#""request":{"base":"base","candidate":"candidate","request_id":"request"},"#,
                r#""publication":{"slot":".chrono-harness/state/check.json","exit_code":0,"originals":[]},"#,
                r#""judge":{"exit_code":0,"failure":null,"owned_work_joined":true,"#,
                r#""stdout_complete":true,"stdout_sha256":"out","stdout_original":{"sha256":"out","path":".chrono-harness/state/stdout"},"#,
                r#""stderr_complete":true,"stderr_sha256":"err","stderr_original":{"sha256":"err","path":".chrono-harness/state/stderr"},"#,
                r#""launch_original":{"sha256":"start","path":".chrono-harness/state/launch"}}}"#,
            ),
        )
        .unwrap();
        for name in ["stdout", "stderr", "launch"] {
            fs::write(root.join(".chrono-harness/state").join(name), b"x").unwrap();
        }
        let requests = root.join("retained-requests");
        let output = root.join("retained-output");
        let prefix = concat!(
            "paths<<LANDED_CHECK_PATHS\n",
            "host/.chrono-harness/state\n",
            "host/.chrono-harness/state/original\n",
            "host/.chrono-harness/state/stdout\n",
            "host/.chrono-harness/state/stderr\n",
        );
        let calls = "scoped-check-profile\nread-bounded-text\nread-original\nread-original\nverify-original\n";
        let complete = run(&output);
        assert!(complete.status.success(), "{:?}", complete.stderr);
        assert!(complete.stdout.is_empty());
        assert_eq!(
            fs::read_to_string(&requests).unwrap(),
            format!("{calls}verify-original\n")
        );
        assert_eq!(
            fs::read_to_string(&output).unwrap(),
            format!("{prefix}host/.chrono-harness/state/launch\nLANDED_CHECK_PATHS\n")
        );
        let json_dir = root.join("json");
        fs::create_dir(&json_dir).unwrap();
        fs::write(
            json_dir.join("__init__.py"),
            b"def loads(s):\n    return _default_decoder.decode(s)\n",
        )
        .unwrap();
        fs::write(
            json_dir.join("decoder.py"),
            concat!(
                "def decode(s):\n",
                "    obj, end = self.raw_decode(s, idx=_w(s, 0).end())\n",
                "def raw_decode(s):\n",
                "    raise JSONDecodeError(\"Expecting value\", s, err.value) from None\n",
            ),
        )
        .unwrap();
        let invalid_response = root.join("invalid-retained-response");
        fs::write(&invalid_response, b"").unwrap();
        let response_output = root.join("invalid-retained-output");
        fs::write(&requests, b"").unwrap();
        let reply = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root)
            .env("GITHUB_OUTPUT", &response_output)
            .args([
                "landed-report-python-trace",
                "registration",
                "/fixed/reader.py",
                root.join("pathlib.py").to_str().unwrap(),
                "3.9.6",
                "0",
                "/unused/os.py",
                "plain",
                "base",
                "candidate",
            ])
            .output()
            .unwrap();
        assert_eq!(reply.status.code(), Some(1));
        assert!(reply.stdout.is_empty());
        let error = String::from_utf8(reply.stderr).unwrap();
        assert!(
            error.contains(concat!(
                "  File \"/fixed/reader.py\", line 73, in landed_report\n",
                "    response = json.loads(read_reference(ref, \"read-original\"))\n",
            )),
            "{error}",
        );
        assert!(
            error.ends_with(
                "json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)\n"
            ),
            "{error}"
        );
        assert_eq!(
            fs::read_to_string(&requests).unwrap(),
            "scoped-check-profile\nread-bounded-text\nread-original\nread-original\n",
        );
        assert_eq!(
            fs::read_to_string(response_output).unwrap(),
            concat!(
                "paths<<LANDED_CHECK_PATHS\n",
                "host/.chrono-harness/state\n",
                "host/.chrono-harness/state/original\n",
                "host/.chrono-harness/state/stdout\n",
                "LANDED_CHECK_PATHS\n",
            ),
        );
        fs::remove_file(invalid_response).unwrap();
        fs::write(&requests, b"").unwrap();
        fs::write(&output, b"").unwrap();
        fs::write(root.join("reject-retained-stderr"), b"").unwrap();
        let refused = run(&output);
        assert_eq!(refused.status.code(), Some(1));
        assert!(refused.stdout.is_empty());
        assert!(
            String::from_utf8(refused.stderr)
                .unwrap()
                .contains("ValueError: retained stderr rejected")
        );
        assert_eq!(fs::read_to_string(&requests).unwrap(), calls);
        assert_eq!(
            fs::read_to_string(&output).unwrap(),
            format!("{prefix}LANDED_CHECK_PATHS\n")
        );
        fs::remove_file(root.join("reject-retained-stderr")).unwrap();
        let retained_file = root.join("retained-flow");
        let original_report = fs::read_to_string(&retained_file).unwrap();
        let without_launch = original_report
            .strip_suffix(
                r#","launch_original":{"sha256":"start","path":".chrono-harness/state/launch"}}}"#,
            )
            .unwrap();
        let without_stdout = without_launch.replace(
            r#","stdout_original":{"sha256":"out","path":".chrono-harness/state/stdout"}"#,
            "",
        );
        let settings = root.join("profileé.json");
        fs::write(
            &settings,
            r#"{"policy":{"collection_limits":{"report_bytes":5}}}"#,
        )
        .unwrap();
        fs::write(root.join("retained-nondefault"), b"").unwrap();
        fs::write(root.join(".chrono-harness/state/original"), b"1").unwrap();
        for (label, document, expected_error, expected_calls, expected_paths) in [
            (
                "budget",
                original_report.clone(),
                Some("ValueError: landed report exceeds the registered byte limit"),
                "scoped-check-profile\nread-bounded-text\nread-original\nread-original\n",
                prefix.to_owned(),
            ),
            (
                "missing-launch",
                format!("{without_launch}}}}}"),
                None,
                calls,
                prefix.to_owned(),
            ),
            (
                "null-launch",
                format!("{without_launch},\"launch_original\":null}}}}"),
                None,
                calls,
                prefix.to_owned(),
            ),
            (
                "missing-stdout",
                format!("{without_stdout}}}}}"),
                Some("KeyError: 'stdout_original'"),
                "scoped-check-profile\nread-bounded-text\nread-original\n",
                concat!(
                    "paths<<LANDED_CHECK_PATHS\n",
                    "host/.chrono-harness/state\n",
                    "host/.chrono-harness/state/original\n",
                )
                .to_owned(),
            ),
        ] {
            fs::write(&requests, b"").unwrap();
            fs::write(&output, b"").unwrap();
            fs::write(&retained_file, document).unwrap();
            fs::write(root.join(".chrono-harness/state/stdout"), b"123").unwrap();
            let stderr_size: &[u8] = if label == "budget" { b"12" } else { b"1" };
            fs::write(root.join(".chrono-harness/state/stderr"), stderr_size).unwrap();
            let result = run(&output);
            let diagnostic = String::from_utf8(result.stderr).unwrap();
            assert_eq!(
                result.status.code(),
                Some(i32::from(expected_error.is_some())),
                "{label}: {diagnostic}"
            );
            assert_eq!(
                diagnostic.lines().last(),
                expected_error,
                "{label}: {diagnostic}"
            );
            assert!(result.stdout.is_empty(), "{label}");
            assert_eq!(
                fs::read_to_string(&requests).unwrap(),
                expected_calls,
                "{label}"
            );
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("{expected_paths}LANDED_CHECK_PATHS\n"),
                "{label}"
            );
        }
        fs::write(root.join(".chrono-harness/config.json"), b"{}").unwrap();
        let missing = run(&target);
        assert_eq!(missing.status.code(), Some(1));
        assert!(
            String::from_utf8(missing.stderr)
                .unwrap()
                .contains("KeyError: 'canonical_check'")
        );
        assert_eq!(fs::read(&target).unwrap(), expected);
    }

    fn check_configuration_trailing_comma() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let harness = root.join(".chrono-harness");
        let bin = harness.join("bin");
        fs::create_dir_all(&bin).unwrap();
        symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
        let config = harness.join("config.json");
        let watched = root.join("watch-runner");
        let output = root.join("output");
        let json = root.join("json");
        fs::create_dir(&json).unwrap();
        // The tracer reads source lines for traceback attribution. These
        // fixtures are never executed, and the expectations below are literal.
        fs::write(
            json.join("__init__.py"),
            "def loads(s):\n    return _default_decoder.decode(s)\n",
        )
        .unwrap();
        fs::write(
            json.join("decoder.py"),
            concat!(
                "def decode(s):\n",
                "    obj, end = self.raw_decode(s, idx=_w(s, 0).end())\n",
                "def raw_decode(s):\n",
                "    obj, end = self.scan_once(s, idx)\n",
                "    raise JSONDecodeError(\"Expecting value\", s, err.value) from None\n",
            ),
        )
        .unwrap();
        fs::write(&watched, b"").unwrap();

        let cases = [
            (
                "[\"é\", \n]",
                "Expecting value: line 2 column 1 (char 7)",
                "Illegal trailing comma before end of array: line 1 column 5 (char 4)",
            ),
            (
                "{\"k\":{\"é\":0,\t\r}}",
                "Expecting property name enclosed in double quotes: line 1 column 15 (char 14)",
                "Illegal trailing comma before end of object: line 1 column 12 (char 11)",
            ),
            (
                "[\"é\", }]",
                "Expecting value: line 1 column 7 (char 6)",
                "Expecting value: line 1 column 7 (char 6)",
            ),
        ];
        for (document, legacy, modern) in cases {
            fs::write(&config, document).unwrap();
            for (version, expected) in [("3.12.16", legacy), ("3.13.0", modern)] {
                let result = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                    .current_dir(root)
                    .env("GITHUB_OUTPUT", &output)
                    .args([
                        "landed-report-python-trace",
                        "registration",
                        "/fixed/reader.py",
                        root.join("pathlib.py").to_str().unwrap(),
                        version,
                        "0",
                        "/unused/os.py",
                        "plain",
                        "base",
                        "candidate",
                    ])
                    .output()
                    .unwrap();
                assert_eq!(result.status.code(), Some(1));
                assert!(result.stdout.is_empty());
                let stderr = String::from_utf8(result.stderr).unwrap();
                assert!(
                    stderr.contains("in loads\n") && stderr.contains("in raw_decode\n"),
                    "{version} {document:?}: {stderr}"
                );
                assert_eq!(
                    stderr.lines().last(),
                    Some(format!("json.decoder.JSONDecodeError: {expected}").as_str()),
                    "{version} {document:?}: {stderr}"
                );
                assert!(fs::read(&watched).unwrap().is_empty());
                assert!(!output.exists());
            }
        }
    }

    fn check_report_frame_sources() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let harness = root.join(".chrono-harness");
        let bin = harness.join("bin");
        fs::create_dir_all(&bin).unwrap();
        symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
        let config = harness.join("config.json");
        let profile = root.join("profileé.json");
        let json = root.join("json");
        fs::create_dir(&json).unwrap();
        fs::write(
            json.join("__init__.py"),
            concat!(
                "def unrelated(s):\n",
                "    return _default_decoder.decode(s)\n",
                "def loads(s):\n",
                "    return _default_decoder.decode(s)\n",
                "    return _default_decoder.decode(s)\n",
            ),
        )
        .unwrap();
        fs::write(
            json.join("decoder.py"),
            concat!(
                "def decode(s):\n",
                "    raise JSONDecodeError(\"Extra data\", s, end)\n",
                "    obj, end = self.raw_decode(s, idx=_w(s, 0).end())\n",
                "def raw_decode(s):\n",
                "    obj, end = self.scan_once(s, idx)\n",
                "    raise JSONDecodeError(\"Expecting value\", s, err.value) from None\n",
            ),
        )
        .unwrap();
        let pathlib = root.join("pathlib.py");
        fs::write(
            &pathlib,
            concat!(
                "def read_bytes(self):\n",
                "    with self.open(mode='rb') as f:\n",
                "        return f.read()\n",
                "def open(self, mode):\n",
                "    return io.open(self, 'é')\n",
            ),
        )
        .unwrap();
        let target = root.join("out");
        let run = |version: &str, ranges: &str| {
            let result = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root)
                .env("GITHUB_OUTPUT", &target)
                .args([
                    "landed-report-python-trace",
                    "registration",
                    "/fixed/reader.py",
                    pathlib.to_str().unwrap(),
                    version,
                    ranges,
                    "/unused/os.py",
                    "plain",
                    "base",
                    "candidate",
                ])
                .output()
                .unwrap();
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            String::from_utf8(result.stderr).unwrap()
        };
        fs::write(&config, b"?").unwrap();
        let trace = run("3.9.6", "0");
        assert!(
            trace.contains("line 31, in landed_report\n    host = json.loads("),
            "{trace}"
        );
        assert!(
            trace.contains(&format!(
                "  File \"{}\", line 4, in loads\n",
                json.join("__init__.py").display()
            )),
            "{trace}"
        );
        assert!(
            trace.contains("line 3, in decode\n") && trace.contains("line 6, in raw_decode\n"),
            "{trace}"
        );
        assert!(!trace.contains("line 2, in decode\n"), "{trace}");

        fs::write(
            &config,
            r#"{"canonical_check":{"profile":"profileé.json"}}"#,
        )
        .unwrap();
        fs::write(&profile, b"{} {}").unwrap();
        let trace = run("3.9.6", "0");
        assert!(
            trace.contains("line 36, in landed_report\n    settings = json.loads("),
            "{trace}"
        );
        assert!(trace.contains("line 2, in decode\n"), "{trace}");
        assert!(!trace.contains("in raw_decode"), "{trace}");
        fs::remove_file(&profile).unwrap();
        let trace = run("3.9.6", "0");
        assert!(
            trace.contains("line 36, in landed_report\n    settings = json.loads("),
            "{trace}"
        );
        assert!(
            trace.contains("line 2, in read_bytes\n") && trace.contains("line 5, in open\n"),
            "{trace}"
        );
        assert!(!trace.contains("in loads\n"), "{trace}");
        let trace = run("3.12.16", "1");
        assert!(
            trace.contains("    return io.open(self, 'é')\n           ^^^^^^^^^^^^^^^^^^^\n"),
            "{trace}"
        );

        fs::write(&config, r#"{"canonical_check":{"profile":null}}"#).unwrap();
        fs::write(
            &pathlib,
            concat!(
                "def __init__(self, *args):\n",
                "    super().__init__(*args)\n",
                "    raise TypeError(\n",
                "        'unrelated argument'\n",
                "    )\n",
                "    raise TypeError(\n",
                "        'argument should be a str'\n",
                "    )\n",
            ),
        )
        .unwrap();
        let trace = run("3.14.3", "1");
        assert!(
            trace.contains("line 2, in __init__\n") && trace.contains("line 6, in __init__\n"),
            "{trace}"
        );
        assert!(!trace.contains("line 3, in __init__\n"), "{trace}");
    }

    fn check_report_command_arguments() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let harness = root.join(".chrono-harness");
        fs::create_dir_all(harness.join("bin")).unwrap();
        let runner = ".chrono-harness/bin/report-runner";
        symlink(env::current_exe().unwrap(), root.join(runner)).unwrap();
        fs::write(
            harness.join("config.json"),
            r#"{"canonical_check":{"profile":".chrono-harness/config.json"},"policy":{}}"#,
        )
        .unwrap();
        fs::write(root.join("native-report-command"), b"").unwrap();
        let output = root.join("output");
        let result = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root)
            .env("GITHUB_OUTPUT", &output)
            .args([
                "landed-report",
                "different-base",
                "different-candidate",
                "--runner",
                runner,
                "--upload-prefix",
                "selected-host",
            ])
            .output()
            .unwrap();
        assert!(result.status.success(), "{:?}", result.stderr);
        assert!(result.stdout.is_empty());
        assert_eq!(
            fs::read_to_string(&output).unwrap(),
            "paths<<LANDED_CHECK_PATHS\nselected-host/.chrono-harness/state\nLANDED_CHECK_PATHS\n"
        );
    }

    fn protected_registration_qualifies_only_its_declared_default_baseline() {
        use chrono_ci::units::{BaselineUnitOriginal, ProtectedBaselineRegistration};
        let source: BaselineUnitOriginal = serde_json::from_value(json!({
            "commit": BASE, "branch": "main", "run": 17, "attempt": 1, "artifact_id": 18,
            "archive_sha256": digest(b"archive"),
            "download_action": format!("actions/download-artifact@{BASE}")
        }))
        .unwrap();
        let registration = ProtectedBaselineRegistration {
            branch: "dev".into(),
            commit: CANDIDATE.into(),
            path: ".chrono-harness/ci/main-baseline.json".into(),
        };
        let repository = "org/project";
        let workflow = ".github/workflows/check.yml";
        let declaration = json!({
            "schema":"chrono-ci-default-branch-baseline/v1","repository":repository,
            "workflow":workflow,"unit":"ci","branch":"main","commit":BASE,"run":17,
            "attempt":1,"artifact_id":18,"archive_sha256":digest(b"archive")
        });
        for case in [
            "accepted",
            "same-tip",
            "wrong-base",
            "bad-merge-base",
            "compare-error",
            "wrong-default",
            "foreign-repository",
            "unprotected",
            "detached",
            "wrong-unit",
            "wrong-digest",
            "missing",
        ] {
            let mut requests = Vec::new();
            let outcome = registration.qualify(|args| {
                requests.push(args.to_vec());
                let response = match args[1].as_str() {
                    "repos/org/project" => json!({
                        "id": if case == "foreign-repository" { 88 } else { 77 },
                        "default_branch": if case == "wrong-default" { "other" } else { "main" },
                    }),
                    "repos/org/project/branches/dev" => json!({
                        "name":"dev", "protected":case != "unprotected",
                        "commit":{"sha":if case == "same-tip" { CANDIDATE } else { BASE }},
                    }),
                    path if path.starts_with("repos/org/project/compare/") => {
                        assert_ne!(case, "same-tip");
                        assert_eq!(args, [
                            "api",
                            &format!("repos/org/project/compare/{CANDIDATE}...{BASE}?per_page=1"),
                            "--jq",
                            "{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}",
                        ]);
                        match case {
                            "compare-error" => return Err("original comparison failed".into()),
                            "wrong-base" => json!({"base":BASE,"merge_base":CANDIDATE,"status":"ahead"}),
                            "bad-merge-base" => json!({"base":CANDIDATE,"merge_base":"0","status":"behind"}),
                            "detached" => json!({"base":CANDIDATE,"merge_base":BASE,"status":"diverged"}),
                            _ => json!({"base":CANDIDATE,"merge_base":CANDIDATE,"status":"ahead"}),
                        }
                    }
                    "-H" => {
                        assert_eq!(args[2], "Accept: application/vnd.github.raw+json");
                        assert_eq!(args[3], format!("repos/org/project/contents/.chrono-harness/ci/main-baseline.json?ref={CANDIDATE}"));
                        if case == "missing" { return Err("file absent".into()); }
                        let mut value = declaration.clone();
                        if case == "wrong-unit" { value["unit"] = json!("other"); }
                        if case == "wrong-digest" { value["archive_sha256"] = json!(digest(b"other")); }
                        value
                    }
                    _ => panic!("unexpected transport request: {args:?}"),
                };
                Ok(serde_json::to_vec(&response).unwrap())
            }, repository, 77, workflow, "ci", &source);
            match case {
                "wrong-base" | "bad-merge-base" => assert_eq!(
                    outcome.unwrap_err(),
                    "invalid native Git history comparison",
                    "{case}"
                ),
                "detached" => assert_eq!(
                    outcome.unwrap_err(),
                    "baseline registration is outside authorized protected history"
                ),
                "compare-error" => assert_eq!(outcome.unwrap_err(), "original comparison failed"),
                _ => assert_eq!(
                    outcome.is_ok(),
                    matches!(case, "accepted" | "same-tip"),
                    "{case}: {outcome:?}"
                ),
            }
            let read_file = requests.iter().any(|args| args[1] == "-H");
            assert_eq!(
                read_file,
                matches!(
                    case,
                    "accepted" | "same-tip" | "wrong-unit" | "wrong-digest" | "missing"
                )
            );
        }

        // Keep a slash inside one branch name, but separate the components of a file path.
        let nested = ProtectedBaselineRegistration {
            branch: "release/v2+中".into(),
            commit: CANDIDATE.into(),
            path: "ci/a b/100%+é.json".into(),
        };
        let mut replies = [
            json!({"id":77, "default_branch":"main"}),
            json!({"name":nested.branch, "protected":true, "commit":{"sha":CANDIDATE}}),
            declaration,
        ]
        .into_iter();
        let mut calls = Vec::new();
        nested
            .qualify(
                |args| {
                    calls.push(args.to_vec());
                    Ok(serde_json::to_vec(&replies.next().unwrap()).unwrap())
                },
                repository,
                77,
                workflow,
                "ci",
                &source,
            )
            .unwrap();
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[0], ["api", "repos/org/project"]);
        assert_eq!(
            calls[1],
            ["api", "repos/org/project/branches/release%2Fv2%2B%E4%B8%AD"]
        );
        assert_eq!(
            calls[2],
            [
                "api",
                "-H",
                "Accept: application/vnd.github.raw+json",
                &format!(
                    "repos/org/project/contents/ci/a%20b/100%25%2B%C3%A9.json?ref={CANDIDATE}"
                ),
            ]
        );
    }

    const TRANSPORT_ERROR: &str =
        "GitHub transport failed; original bounded process evidence retained";

    #[derive(Clone, Copy)]
    enum PushCase {
        Scoped {
            program: &'static str,
            search: Option<&'static str>,
            requirements: Option<&'static str>,
            query: &'static str,
        },
        Git(&'static str),
        Transfer(&'static str),
        Identity(&'static str),
        Fixed(&'static str),
        Template(&'static str),
        Promotion(bool),
        PullWrite(bool),
        PullHistory(bool),
        Storage(&'static str),
        Judge(&'static str),
        BadUpload(&'static str),
        MissingUnit,
        DetectorDrift,
        DetectorAdmission(&'static str),
        DetectorWrite(&'static str),
        NativeEnvironment(&'static str),
        UnitDrift,
        BadCollectionUpload,
        Needs(Option<&'static str>, &'static str),
        Bare,
        UnitWithoutNeeds,
        Unit,
        Collect,
        Reject(&'static str, usize, &'static str),
        WrongBase,
        RewrittenContext,
    }

    fn registered_workflow() {
        let mut source: Value =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        let row = json!({
            "name":"Unit job", "runs_on":"ubuntu-24.04", "timeout_minutes":17,
            "bootstrap":["install","unit tools"],"context_path":".chrono-harness/state/ci/unit.json",
            "artifact_directory":".chrono-harness/state/ci/"
        });
        source["units"]["ci"] = row.clone();
        let mut expected = source["collection"].clone();
        expected
            .as_object_mut()
            .unwrap()
            .extend(row.as_object().unwrap().clone());
        let config: chrono_ci::units::Config = serde_json::from_value(source).unwrap();
        let job = config.workflow(Some("ci")).unwrap();
        assert_eq!(serde_json::to_value(job).unwrap(), expected);
        assert_eq!(
            serde_json::to_value(config.workflow(None).unwrap()).unwrap(),
            serde_json::to_value(&config.collection).unwrap()
        );
        let files = chrono_ci::units::render_from(&config, PROVIDER, |_| {
            Ok(include_bytes!("fixtures/github-actions.lock").to_vec())
        })
        .unwrap();
        let jobs = &files[".github/workflows/check.yml"];
        let (_, tail) = jobs.split_once("\n  unit_ci:\n").unwrap();
        let (unit, collect) = tail.split_once("\n  aggregate:\n").unwrap();
        assert!(unit.contains("    timeout-minutes: 17\n"));
        assert!(unit.contains(
            "    needs: detect\n    if: ${{ needs.detect.outputs.unit_ci == 'true' }}\n"
        ));
        assert!(unit.contains("    runs-on: \"ubuntu-24.04\"\n"));
        assert!(unit.contains("          'install' 'unit tools'\n"));
        assert!(unit.contains("'check' '--unit' 'ci'\n"));
        assert!(collect.contains("    timeout-minutes: 45\n"));
        assert!(collect.contains("    needs: [\"detect\",\"unit_ci\"]\n"));
        assert!(collect.contains("'check' '--collect'\n"));
    }

    fn verify_preparation(root: &Path, request: &Value, prepared: &Value, collect: bool) {
        let read = |file: &str| fs::read(root.join(file)).unwrap();
        let received: Value = serde_json::from_slice(&read("validated-result")).unwrap();
        assert_eq!(received["request"], *request);
        assert_eq!(received["result"], *prepared);
        assert_eq!(prepared["profile"], PROFILE);
        let originals = prepared["originals"].as_array().unwrap();
        let directory = request["native_artifacts"]["directory"].as_str().unwrap();
        let report = prepared["evidence"]["report_path"].as_str().unwrap();
        let report_bytes = read(report);
        let saved: Value = serde_json::from_slice(&report_bytes).unwrap();
        let scope = if collect {
            json!({"kind":"collect","manifest":".chrono-harness/state/collection/manifest.json"})
        } else {
            json!({"kind":"unit","unit":"ci"})
        };
        assert_eq!(prepared["scope"], scope);
        assert_eq!(saved["scope"], scope);
        let event = read(&format!("{directory}event.json"));
        assert_eq!(
            event,
            read(saved["context_original"]["path"].as_str().unwrap())
        );
        let event: Value = serde_json::from_slice(&event).unwrap();
        assert_eq!(event["scope"], scope);
        assert_eq!(event["canonical_argv"], saved["canonical_argv"]);
        if collect {
            let manifest = read(".chrono-harness/state/collection/manifest.json");
            assert_eq!(manifest, read(saved["manifest"]["path"].as_str().unwrap()));
        }
        let runner = ".chrono-harness/bin/chrono-harness";
        assert_eq!(
            saved["canonical_argv"],
            if collect {
                json!([runner, "check", "--collect"])
            } else {
                json!([runner, "check", "--unit", "ci"])
            }
        );
        let identity = |path: &str| json!({"path":path, "sha256":digest(&read(path))});
        let context = prepared["context"]["path"].as_str().unwrap();
        let mut expected = Vec::new();
        if collect {
            for field in ["gather", "manifest", "input_composition"] {
                expected.push(identity(saved[field]["path"].as_str().unwrap()));
                assert_eq!(expected.last().unwrap(), &saved[field]);
            }
        }
        for (prefix, path) in [
            (
                "native-context",
                saved["context_original"]["path"].as_str().unwrap(),
            ),
            ("native-payload", saved["payload"]["path"].as_str().unwrap()),
            ("full-context", context),
            ("ci-inputs", report),
        ] {
            let sha = digest(&read(path));
            assert_eq!(path, format!("{directory}preparation/{prefix}-{sha}.json"));
            expected.push(json!({"path":path,"sha256":sha}));
        }
        assert_eq!(originals, &expected);
    }

    fn check_generated_profiles() {
        const DEPENDENCY: &str = "release dependency fields require v2";
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let generate = |verify| chrono_ci::generate(root, PROVIDER, verify);
        let set =
            |value: &Value| publish(&root.join(PROVIDER), &serde_json::to_vec(value).unwrap());
        let mut release = json!({
            "schema":"chrono-github-release/v1","name":"release","workflow_path":WORKFLOW,
            "push_branches":["main"],"checkout_action":format!("actions/checkout@{BASE}"),
            "upload_artifact_action":format!("actions/upload-artifact@{CANDIDATE}"),
            "jobs":[{"id":"build","runs_on":"macos-15","timeout_minutes":1,
                "command":["offline"],"artifact_name":"pkg","artifact_directory":"out/"}]
        });
        let path = root.join(WORKFLOW);
        assert_eq!(
            chrono_ci::generate(root, "./release.json", true).unwrap_err(),
            "invalid relative path: \"./release.json\""
        );
        let first = json!({"schema":"chrono-github-release/v1","jobs":[{}, {"needs":[]}]});
        set(&first);
        assert_eq!(generate(true).unwrap_err(), DEPENDENCY);
        for (key, value) in [
            ("needs", json!([])),
            ("downloads", json!([])),
            ("always", json!(false)),
            ("dependency_metadata", Value::Null),
        ] {
            release["jobs"][0][key] = value;
            set(&release);
            assert_eq!(generate(false).unwrap_err(), DEPENDENCY, "{key}");
            release["jobs"][0].as_object_mut().unwrap().remove(key);
        }
        release["download_artifact_action"] = Value::Null;
        set(&release);
        assert_eq!(generate(false).unwrap_err(), DEPENDENCY);
        release
            .as_object_mut()
            .unwrap()
            .remove("download_artifact_action");
        let mut bad = release.clone();
        bad["name"] = json!("bad\nname");
        set(&bad);
        assert_eq!(
            generate(true).unwrap_err(),
            "release settings must be literal single-line values"
        );
        publish(
            &root.join("release.json"),
            &serde_json::to_vec(&release).unwrap(),
        );
        assert_eq!(
            chrono_ci::generate(root, "release.json", false).unwrap_err(),
            "release configuration must belong to .chrono-harness"
        );
        assert!(!path.exists());

        let mut next = release.clone();
        next["schema"] = json!("chrono-github-release/v2");
        next["download_artifact_action"] = json!(format!("actions/download-artifact@{BASE}"));
        next["jobs"][0]["needs"] = json!([]);
        let mut cached = next.clone();
        cached["persistent_cache"] = json!({
            "schema":"chrono-github-cache/v1","program":".chrono-harness/bin/cache",
            "config":".chrono-harness/cache.json","save_on_push_only":true,
            "restore_action":format!("actions/cache/restore@{BASE}"),
            "save_action":format!("actions/cache/save@{CANDIDATE}"),
            "jobs":{"build":{"need":"check","output_use":"compile","prepare":["offline"],
                "consumer":"build","caches":["cargo"]}}
        });
        publish(&root.join(".chrono-harness/cache.json"), b"{}");
        set(&cached);
        assert_eq!(
            generate(true).unwrap_err(),
            "native persistent cache needs the planner schema and explicit primary-checkout guard"
        );
        assert!(!path.exists());
        for (value, kind, step) in [
            (release, "release", "Run registered release command"),
            (next, "release", "Run registered release command"),
            (
                full_config(COLLECTION),
                "full CI",
                "Canonical full harness check",
            ),
        ] {
            set(&value);
            let drift = format!("generated {kind} workflow drift: {WORKFLOW}");
            assert_eq!(generate(true).unwrap_err(), drift);
            assert!(!path.exists());
            assert_eq!(generate(false), Ok(true));
            let original = fs::read_to_string(&path).unwrap();
            assert!(original.contains(step));
            if kind == "full CI" {
                assert!(original.starts_with(&format!(
                    "# chrono-ci: owned github-full-ci/v1\n# chrono-ci: full source \"{PROVIDER}\"\n"
                )));
                let foreign = original.replacen(PROVIDER, PROFILE, 1);
                fs::write(&path, &foreign).unwrap();
                assert_eq!(
                    generate(false).unwrap_err(),
                    format!("unowned workflow collision: {WORKFLOW}")
                );
                assert_eq!(fs::read_to_string(&path).unwrap(), foreign);
                fs::write(&path, &original).unwrap();
            } else {
                assert!(original.starts_with("# chrono-ci: owned github-release/v1\n"));
            }
            let v2 = value["schema"] == "chrono-github-release/v2";
            assert_eq!(original.contains("Bind original producing attempt"), v2);
            let busy = path.with_file_name(format!(".chrono-ci-{}.tmp", std::process::id()));
            fs::write(&busy, b"busy").unwrap();
            assert_eq!(generate(false), Ok(false));
            assert_eq!(generate(true), Ok(false));
            let altered = format!("{original}# local\n");
            fs::write(&path, &altered).unwrap();
            assert_eq!(generate(true).unwrap_err(), drift);
            assert_eq!(fs::read_to_string(&path).unwrap(), altered);
            assert_eq!(fs::read(&busy).unwrap(), b"busy");
            fs::remove_file(busy).unwrap();
            assert_eq!(generate(false), Ok(true));
            assert_eq!(fs::read_to_string(&path).unwrap(), original);
            fs::remove_file(&path).unwrap();
        }

        // Read the generated command independently of full::argv. The manifest
        // is a property of the collector, never an argument to the runner.
        for (scope, expected) in [
            (None, "'check'"),
            (
                Some(json!({"kind":"unit","unit":"ci"})),
                "'check' '--unit' 'ci'",
            ),
            (
                Some(json!({"kind":"collect","manifest":".chrono-harness/state/wire.json"})),
                "'check' '--collect'",
            ),
        ] {
            let mut full = full_config(COLLECTION);
            full["runner"] = json!("bin/ci's runner");
            if let Some(scope) = scope {
                full["scope"] = scope;
            }
            set(&full);
            generate(false).unwrap();
            let text = fs::read_to_string(&path).unwrap();
            let workflow: Value = serde_yaml_ng::from_str(&text).unwrap();
            let mut checks = workflow["jobs"]["check"]["steps"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|step| step["name"] == "Canonical full harness check");
            let check = checks.next().unwrap();
            assert_eq!(
                check["run"],
                format!("'bin/ci'\"'\"'s runner' {expected}\n")
            );
            assert!(checks.next().is_none());
        }
    }

    fn full_initialization_preflights_collection_and_preserves_adopted_config() {
        use std::os::unix::fs::symlink;

        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let adopted = root.join(".chrono-harness/ci/full.json");
        let source = root.join("full-source.json");
        let output = root.join(WORKFLOW);
        let linked = root.join(".chrono-harness/state/manifest-link");
        let manifest = ".chrono-harness/state/manifest-link/wire.json";
        let mut full = full_config(COLLECTION);
        let write_source = |value: &Value| publish(&source, &serde_json::to_vec(value).unwrap());
        fs::create_dir_all(linked.parent().unwrap()).unwrap();
        symlink(root, &linked).unwrap();
        full["scope"] = json!({"kind":"collect","manifest":manifest});
        write_source(&full);
        assert_eq!(
            chrono_ci::init(root, &source).unwrap_err(),
            format!("symlink path is not allowed: {}", linked.display())
        );
        assert!(!adopted.exists() && !output.exists());

        full["scope"] = json!({"kind":"unit","unit":"ci"});
        write_source(&full);
        publish(&output, b"# unowned\n");
        assert_eq!(
            chrono_ci::init(root, &source).unwrap_err(),
            format!("unowned workflow collision: {WORKFLOW}")
        );
        assert!(!adopted.exists());
        assert_eq!(fs::read(&output).unwrap(), b"# unowned\n");
        fs::remove_file(&output).unwrap();
        assert_eq!(chrono_ci::init(root, &source), Ok(true));
        let configured = fs::read(&adopted).unwrap();
        assert_eq!(serde_json::from_slice::<Value>(&configured).unwrap(), full);
        let workflow = fs::read(&output).unwrap();
        let rendered: Value = serde_yaml_ng::from_slice(&workflow).unwrap();
        let expected = "'.chrono-harness/bin/chrono-harness' 'check' '--unit' 'ci'\n";
        assert!(
            rendered["jobs"]["check"]["steps"]
                .as_array()
                .unwrap()
                .iter()
                .any(|step| step["name"] == "Canonical full harness check"
                    && step["run"] == expected)
        );

        full["scope"] = json!({"kind":"collect","manifest":manifest});
        write_source(&full);
        assert_eq!(chrono_ci::init(root, &source), Ok(false));
        assert_eq!(fs::read(&adopted).unwrap(), configured);
        assert_eq!(fs::read(&output).unwrap(), workflow);

        let path = ".chrono-harness/ci/full.json";
        let args = [
            "migrate",
            "--host-root",
            root.to_str().unwrap(),
            "--config",
            path,
            "--from",
            path,
        ]
        .map(str::to_owned);
        assert_eq!(
            chrono_ci::dispatch(&args).unwrap_err(),
            "migration supports current scoped standalone and unit sources; full/release contracts require their own explicit migration"
        );
        assert_eq!(fs::read(&adopted).unwrap(), configured);
        assert_eq!(fs::read(&output).unwrap(), workflow);
    }

    fn full_config(directory: &str) -> Value {
        let runner = ".chrono-harness/bin/chrono-harness";
        json!({
            "schema":"chrono-github-full-ci/v2","workflow_path":".github/workflows/check.yml",
            "name":"check","runs_on":"macos-15","timeout_minutes":15,
            "checkout_action":format!("actions/checkout@{BASE}"),
            "upload_artifact_action":format!("actions/upload-artifact@{CANDIDATE}"),
            "bootstrap":["setup"],"runner":runner,"check_config":PROFILE,
            "context_path":format!("{directory}context.json"),
            "preparation_path":format!("{directory}full.json"),"artifact_directory":directory,
        })
    }
    // Reply by position, never by accepting a production request as the oracle.
    // Record even unexpected calls so that the parent checks the terminal prefix.
    fn git_script() {
        let answers: Vec<Value> =
            serde_json::from_slice(&fs::read("git-replies").unwrap()).unwrap();
        let mut calls = fs::File::create("git-calls").unwrap();
        for (i, line) in std::io::stdin().lock().lines().enumerate() {
            writeln!(calls, "{}", line.unwrap()).unwrap();
            match answers.get(i) {
                Some(answer) => println!("{answer}"),
                None => println!(r#"{{"Err":"unexpected extra request"}}"#),
            }
        }
    }

    fn git_probe(case: &str, root: &Path, config: &[u8], command: impl Fn(&str) -> Command) {
        let full = case.starts_with("full-");
        let remote = case.starts_with("remote-");
        let integration = "refs/heads/integration/task";
        let short = "0".repeat(39);
        let short_error = format!("invalid full OID: {short}");
        let mut push = json!({"created":true,"before":"0".repeat(40),"after":CANDIDATE,
            "ref":"refs/heads/main","deleted":false,"repository":{"full_name":REPOSITORY}});
        match case {
            "remote-64" => {
                push["before"] = json!("0".repeat(64));
                push["repository"]["default_branch"] = json!("trunk");
            }
            "remote-default-empty" => push["repository"]["default_branch"] = json!(""),
            "remote-prefix" | "remote-update" | "remote-ref-error" => {
                push["ref"] = json!(integration);
                if case == "remote-update" {
                    push["created"] = json!(false);
                    push["before"] = json!(BASE);
                }
            }
            "push-short" => push["before"] = json!(short),
            "push-undeclared" => {
                push.as_object_mut().unwrap().remove("created");
            }
            "push-missing-ref" => push["ref"] = json!("refs/tags/main"),
            "push-deleted" => {
                push["deleted"] = json!(true);
                push["before"] = json!(short);
            }
            "push-invalid-candidate" => {
                push["after"] = json!(short);
                push["deleted"] = json!(true);
            }
            _ => {}
        }
        if remote || case.starts_with("push-") {
            publish(&root.join("push.json"), push.to_string().as_bytes());
        }
        let mut requests = Vec::new();
        let mut answers = Vec::new();
        let mut issue = |request: Value, reply: Value| {
            requests.push(request);
            answers.push(reply);
        };
        let yes = json!({"Ok":true});
        let no = json!({"Ok":false});
        let unit = json!({"Ok":null});
        let probe = |commit: &str| json!({"op":"commit-available","commit":commit});
        let fetch = |shallow| json!({"op":"fetch-commit","commit":BASE,"shallow":shallow});
        let resolve = |commit: &str| json!({"op":"resolve-commit","commit":commit});
        let check = |reference: &str| json!({"op":"check-reference","reference":reference});
        let head = json!({"op":"head"});
        let contents = if full {
            serde_json::to_vec(&full_config(COLLECTION)).unwrap()
        } else {
            config.to_vec()
        };
        let profile = if full { PROFILE } else { FACTS };
        let unbound = case == "push-unbound-config";
        issue(
            json!({"mode":"config","config":profile,"base":CANDIDATE,"candidate":CANDIDATE,
            "observe_failure":full}),
            json!({"Ok":{"bound":!unbound}}),
        );
        if unbound {
            publish(
                &root.join("git-replies"),
                &serde_json::to_vec(&answers).unwrap(),
            );
            let output = command("detect")
                .args([
                    "detect",
                    "--host-root",
                    ".",
                    "--config",
                    PROVIDER,
                    "--github-output",
                    "detector-output",
                ])
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(1));
            assert_eq!(output.stderr, b"E_CI: CI requires a full v3 facts_config\n");
            assert!(output.stdout.is_empty() && !root.join("detector-output").exists());
            let calls = fs::read_to_string(root.join("git-calls")).unwrap();
            let actual: Vec<Value> = calls
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(actual, requests);
            return;
        }
        issue(
            json!({"op":"verify-config","candidate":CANDIDATE}),
            unit.clone(),
        );
        issue(head.clone(), json!({"Ok":format!("{CANDIDATE}\n")}));
        let missing = "fetched commit remains missing";
        let unresolved = "missing or ambiguous remote baseline ref: refs/heads/dev";
        if case.starts_with("integration-") {
            let target = "refs/heads/integration/release/a";
            let mut cfg: chrono_ci::Config = serde_json::from_value(
                serde_json::from_slice::<Value>(config).unwrap()["collection"].clone(),
            )
            .unwrap();
            cfg.check_config = PROFILE.into();
            cfg.checkout_action = format!("actions/checkout@{BASE}");
            cfg.upload_artifact_action = format!("actions/upload-artifact@{CANDIDATE}");
            cfg.workflow_call_only = true;
            cfg.branch_creation_base_ref = ":default".into();
            cfg.push_branches.push("integration/**".into());
            cfg.pull_request_branches.push("integration/**".into());
            let (event, payload, source) = match case {
                "integration-create" => {
                    issue(check(target), unit.clone());
                    issue(check("refs/heads/dev"), unit);
                    issue(
                        json!({"op":"remote-reference","reference":"refs/heads/dev"}),
                        json!({"Ok":format!("{BASE}\trefs/heads/dev\n")}),
                    );
                    issue(probe(BASE), yes.clone());
                    issue(resolve(BASE), json!({"Ok":BASE}));
                    (
                        "push",
                        json!({"ref":target,"created":true,"before":"0".repeat(40),
                        "after":CANDIDATE,"repository":{"default_branch":"dev"}}),
                        "branch-creation-baseline-ref",
                    )
                }
                "integration-update" => (
                    "push",
                    json!({"ref":target,"created":false,
                    "before":BASE,"after":CANDIDATE}),
                    "push-before-after",
                ),
                "integration-pr" => {
                    issue(probe(CANDIDATE), yes.clone());
                    issue(resolve(CANDIDATE), json!({"Ok":CANDIDATE}));
                    issue(
                        json!({"op":"parents","commit":CANDIDATE}),
                        json!({"Ok":[BASE,HEAD]}),
                    );
                    (
                        "pull_request",
                        json!({"pull_request":{"head":{"ref":"feature/fix","sha":HEAD},
                        "base":{"ref":"integration/release/a"}}}),
                        "pr-workflow-merge-tree",
                    )
                }
                _ => unreachable!(),
            };
            for id in [CANDIDATE, BASE] {
                issue(probe(id), yes.clone());
                issue(resolve(id), json!({"Ok":id}));
            }
            issue(head, json!({"Ok":CANDIDATE}));
            issue(json!({"op":"observation"}), json!({"Ok":{}}));
            publish(
                &root.join("git-replies"),
                &serde_json::to_vec(&answers).unwrap(),
            );
            let prepared = chrono_ci::prepare(root, &cfg, event, &payload, CANDIDATE).unwrap();
            let calls = fs::read_to_string(root.join("git-calls")).unwrap();
            let actual: Vec<Value> = calls
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(actual, requests, "{case}");
            assert_eq!(prepared["initial"], false);
            assert_eq!(prepared["base"], BASE);
            assert_eq!(prepared["candidate"], CANDIDATE);
            assert_eq!(prepared["source"], source);
            return;
        }
        let error = if full {
            issue(
                json!({"op":"blob-bytes","commit":CANDIDATE,"path":PROVIDER}),
                json!({"Ok":contents}),
            );
            match case {
                "full-present" => {
                    issue(probe(BASE), yes.clone());
                    issue(probe(BASE), no.clone());
                    "full CI fixed commit remains missing"
                }
                "full-miss" | "full-observation" => {
                    issue(probe(BASE), no.clone());
                    issue(fetch(false), json!({"Ok":"done"}));
                    issue(probe(BASE), no.clone());
                    "full CI fixed commit remains missing"
                }
                "full-order" => {
                    issue(probe(BASE), no.clone());
                    issue(fetch(false), json!({"Ok":"done"}));
                    issue(probe(BASE), yes.clone());
                    issue(probe(CANDIDATE), yes.clone());
                    issue(probe(CANDIDATE), json!({"Err":"revision refused"}));
                    "revision refused"
                }
                _ => unreachable!(),
            }
        } else if case.starts_with("push-") {
            match case {
                "push-short" => short_error.as_str(),
                "push-undeclared" => "zero before without branch-creation event",
                "push-missing-ref" => "branch-creation event requires refs/heads/... ref",
                "push-deleted" | "push-invalid-candidate" => "branch deletion has no candidate",
                _ => unreachable!(),
            }
        } else if case == "remote-default-empty" {
            issue(check("refs/heads/main"), unit);
            "branch creation requires the event repository.default_branch"
        } else if case == "remote-ref-error" {
            issue(check(integration), json!({"Err":"event reference refused"}));
            "event reference refused"
        } else if matches!(case, "remote-prefix" | "remote-update") {
            issue(check(integration), unit);
            issue(
                check("refs/heads/stable"),
                json!({"Err":"configured baseline refused"}),
            );
            "configured baseline refused"
        } else if remote {
            let reference = if case == "remote-64" {
                "refs/heads/trunk"
            } else {
                "refs/heads/dev"
            };
            issue(check("refs/heads/main"), unit.clone());
            issue(
                json!({"op":"parents","commit":CANDIDATE}),
                json!({"Ok":[BASE]}),
            );
            if case == "remote-check" {
                issue(check(reference), json!({"Err":"invalid branch"}));
                "invalid branch"
            } else {
                issue(check(reference), unit);
                let lookup = json!({"op":"remote-reference","reference":reference});
                match case {
                    "remote-error" | "remote-64" => {
                        issue(lookup, json!({"Err":"lookup refused"}));
                        "lookup refused"
                    }
                    "remote-repeat" => {
                        issue(lookup, json!({"Ok":format!("{BASE}\t{reference}\n")}));
                        issue(probe(BASE), yes.clone());
                        issue(resolve(BASE), json!({"Ok":BASE}));
                        issue(probe(CANDIDATE), yes.clone());
                        issue(resolve(CANDIDATE), json!({"Ok":CANDIDATE}));
                        issue(probe(BASE), json!({"Err":"baseline changed"}));
                        "baseline changed"
                    }
                    "remote-valid" => {
                        issue(lookup, json!({"Ok":format!("{BASE}\t{reference}\n")}));
                        issue(probe(BASE), no.clone());
                        issue(fetch(true), json!({"Ok":"done"}));
                        issue(probe(BASE), no.clone());
                        missing
                    }
                    _ => {
                        let text = match case {
                            "remote-empty" => String::new(),
                            "remote-alias" => format!("{BASE} refs/heads/main"),
                            "remote-bad" => format!("bad {reference}"),
                            "remote-extra" => format!("{BASE} {reference}\n{FORK} {reference}"),
                            _ => unreachable!(),
                        };
                        issue(lookup, json!({"Ok":text}));
                        unresolved
                    }
                }
            }
        } else {
            issue(probe(CANDIDATE), yes.clone());
            issue(resolve(CANDIDATE), json!({"Ok":CANDIDATE}));
            match case {
                "probe-error" => {
                    issue(probe(BASE), json!({"Err":"wrong object type"}));
                    "wrong object type"
                }
                "bad-probe" => {
                    issue(probe(BASE), json!({"Ok":"false"}));
                    "E_PROTOCOL:"
                }
                "fetch-error" => {
                    issue(probe(BASE), no.clone());
                    issue(fetch(true), json!({"Err":"fetch refused"}));
                    "fetch refused"
                }
                _ => {
                    issue(probe(BASE), no.clone());
                    issue(fetch(true), json!({"Ok":"done"}));
                    match case {
                        "missing" | "observation" => {
                            issue(probe(BASE), no);
                            missing
                        }
                        "reprobe-error" => {
                            issue(probe(BASE), json!({"Err":"recheck refused"}));
                            "recheck refused"
                        }
                        "resolve-error" => {
                            issue(probe(BASE), yes);
                            issue(resolve(BASE), json!({"Err":"resolution refused"}));
                            "resolution refused"
                        }
                        "mismatch" => {
                            issue(probe(BASE), yes);
                            issue(resolve(BASE), json!({"Ok":FORK}));
                            "commit identity mismatch"
                        }
                        "resolved" => {
                            issue(probe(BASE), yes);
                            issue(resolve(BASE), json!({"Ok":format!("{BASE}\n")}));
                            issue(head, json!({"Ok":CANDIDATE}));
                            ""
                        }
                        _ => unreachable!(),
                    }
                }
            }
        };
        let observation = json!({"source":"original","processes":[{"id":42}]});
        issue(
            json!({"op":"observation"}),
            if matches!(case, "observation" | "full-observation") {
                json!({"Err":"evidence unavailable"})
            } else {
                json!({"Ok":observation})
            },
        );
        publish(
            &root.join("git-replies"),
            &serde_json::to_vec(&answers).unwrap(),
        );
        let output = if remote || full {
            let mut cmd = command("standalone");
            if full {
                cmd.env("GITHUB_EVENT_NAME", "workflow_dispatch");
                let context = json!({"schema_version":2,"run_kind":"delivery","base":BASE,"candidate":CANDIDATE});
                publish(
                    &root.join("push.json"),
                    json!({"inputs":{"context":context.to_string()}})
                        .to_string()
                        .as_bytes(),
                );
                publish(&root.join(PROVIDER), &contents);
            }
            all_inputs(
                root,
                &contents,
                if full { PROFILE } else { TEMPLATE_PROFILE },
                cmd,
            )
        } else {
            command("detect")
                .args([
                    "detect",
                    "--host-root",
                    ".",
                    "--config",
                    PROVIDER,
                    "--github-output",
                    "detector-output",
                ])
                .output()
                .unwrap()
        };
        let stderr = String::from_utf8(output.stderr).unwrap();
        if case == "push-invalid-candidate" {
            assert_eq!(output.status.code(), Some(1));
            assert_eq!(stderr, "E_CI: invalid full candidate OID\n");
            assert!(output.stdout.is_empty() && !root.join("git-calls").exists());
            assert!(!root.join("detector-output").exists());
            return;
        }
        let calls = fs::read_to_string(root.join("git-calls"))
            .unwrap_or_else(|e| panic!("{case}: {e}: {stderr}"));
        let actual: Vec<Value> = calls
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(actual, requests, "{case}: {stderr}");
        if error.is_empty() {
            assert!(output.status.success(), "{case}: {stderr}");
            let result: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(result["detection"]["base"], BASE);
            assert!(root.join("detector-output").is_file());
            return;
        }
        assert_eq!(output.status.code(), Some(1), "{case}: {stderr}");
        for path in [
            "validated-result",
            ".chrono-harness/state/collection/full.json",
            ".chrono-harness/state/collection/event.json",
        ] {
            assert!(!root.join(path).exists(), "{case}: unexpected {path}");
        }
        assert!(output.stdout.is_empty() && !root.join("detector-output").exists());
        let prefix = if full {
            "E_CI: E_FULL_CI_GIT: "
        } else {
            "E_CI: E_CI_GIT: "
        };
        let diag: Value = serde_json::from_str(
            stderr
                .strip_prefix(prefix)
                .unwrap_or_else(|| panic!("{case}: {stderr}")),
        )
        .unwrap();
        let message = if case == "bad-probe" {
            let message = diag["message"].as_str().unwrap();
            assert!(
                message.starts_with(error) && message.contains("boolean"),
                "{message}"
            );
            message
        } else {
            error
        };
        let expected = if matches!(case, "observation" | "full-observation") {
            json!({"message":message,"observation_error":"evidence unavailable"})
        } else {
            json!({"message":message,"git_facts":observation})
        };
        assert_eq!(diag, expected, "{case}");
    }

    fn check_short_inputs() {
        const CHECKOUT: &str = "expected pinned actions/checkout@full-commit";
        const UPLOAD: &str = "expected pinned actions/upload-artifact@full-commit";
        let host: chrono_ci::units::Config =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        let mut c = host.collection;
        c.checkout_action = format!("actions/checkout@{BASE}");
        c.upload_artifact_action = format!("actions/upload-artifact@{CANDIDATE}");
        let fixture = tempfile::tempdir().unwrap();
        let path = fixture.path().join(PROVIDER);
        let check = |input: &chrono_ci::Config, expected: &str| {
            publish(&path, &serde_json::to_vec(input).unwrap());
            assert_eq!(chrono_ci::load(&path).unwrap_err(), expected);
            // This public entry accepts an in-memory config without first calling load.
            assert_eq!(
                chrono_ci::prepare(fixture.path(), input, "push", &Value::Null, "").unwrap_err(),
                expected
            );
        };
        for checkout_action in [
            format!("actions/checkouT@{BASE}"),
            format!("actions/checkout@{}", "a".repeat(64)),
            format!("actions/checkout@@{BASE}"),
        ] {
            check(
                &chrono_ci::Config {
                    checkout_action,
                    ..c.clone()
                },
                CHECKOUT,
            );
        }
        let mut broken = c.clone();
        broken.schema.clear();
        broken.upload_artifact_action.clear();
        check(&broken, UPLOAD);
        broken.checkout_action.clear();
        check(&broken, CHECKOUT);
        broken = c.clone();
        broken.schema.clear();

        let mut raw = serde_json::to_vec(&c).unwrap();
        raw.push(b' ');
        for (replacement, failure) in [
            (None, None),
            (
                Some(serde_json::to_vec(&broken).unwrap()),
                Some("unsupported CI provider/schema"),
            ),
            (
                Some([&raw[..raw.len() - 1], b"\n"].concat()),
                Some("input producer configuration differs from candidate"),
            ),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path().canonicalize().unwrap();
            let bin = root.join(".chrono-harness/bin");
            fs::create_dir_all(&bin).unwrap();
            symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
            publish(&root.join(PROVIDER), &raw);
            publish(
                &root.join(WORKFLOW),
                chrono_ci::render(&c, PROVIDER).unwrap().as_bytes(),
            );
            publish(
                &root.join("push.json"),
                json!({"before":BASE,"after":CANDIDATE,
                    "ref":"refs/heads/dev","created":false,"deleted":false})
                .to_string()
                .as_bytes(),
            );
            if let Some(bytes) = replacement {
                publish(&root.join("replacement-config"), &bytes);
            }
            let mut command = Command::new(env::var_os("CHRONO_TEST_CI").unwrap());
            command
                .current_dir(&root)
                .env_clear()
                .env("PATH", bin)
                .env("CHECK_INPUTS_FIXTURE", "1")
                .env("MOCK_CASE", "ordinary")
                .env("GITHUB_EVENT_NAME", "push")
                .env("GITHUB_EVENT_PATH", "push.json")
                .env("GITHUB_REPOSITORY", REPOSITORY)
                .env("CHRONO_WORKFLOW_REVISION", CANDIDATE);
            let output = all_inputs(&root, &raw, PROFILE, command);
            if let Some(message) = failure {
                assert_eq!(output.status.code(), Some(1));
                assert!(output.stdout.is_empty());
                assert_eq!(output.stderr, format!("E_CI: {message}\n").as_bytes());
            } else {
                assert!(
                    output.status.success(),
                    "{}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let reply: Value = serde_json::from_slice(&output.stdout).unwrap();
                assert_eq!(reply["base"], BASE);
                assert_eq!(reply["candidate"], CANDIDATE);
                assert_eq!(reply["evidence"]["source"], "push-before-after");
            }
        }
    }

    fn all_inputs(
        root: &Path,
        config: &[u8],
        profile: &str,
        mut command: Command,
    ) -> std::process::Output {
        let request = json!({"schema":"chrono-check-input-request/v1","source":"ci","host_root":root,
            "host_config":FACTS,"effective_config":FACTS,"host_config_sha256":digest(b"{}"),
            "effective_config_sha256":digest(b"{}"),"profile":profile,"profile_sha256":digest(b"{}"),
            "selection":{"kind":"all"},"prepared":null,
            "native_artifacts":{"config_path":PROVIDER,"config_sha256":digest(config),"directory":COLLECTION}});
        let raw = serde_json::to_vec(&request).unwrap();
        publish(&root.join("expected-request"), &raw);
        let mut stdin = tempfile::tempfile().unwrap();
        stdin.write_all(&raw).unwrap();
        stdin.rewind().unwrap();
        command
            .args([
                "check-inputs",
                "--config",
                PROVIDER,
                "--event-env",
                "GITHUB_EVENT_NAME",
                "--payload-env",
                "GITHUB_EVENT_PATH",
                "--revision-env",
                "CHRONO_WORKFLOW_REVISION",
                "--repository-env",
                "GITHUB_REPOSITORY",
            ])
            .stdin(Stdio::from(stdin))
            .output()
            .unwrap()
    }

    fn local_collection_handoff() {
        for mode in ["ok", "bounded-refused", "paths-refused"] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path().canonicalize().unwrap();
            let bin = root.join(".chrono-harness/bin");
            fs::create_dir_all(&bin).unwrap();
            symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
            publish(&bin.join("chrono-judge-ci"), b"registered judge");
            publish(&root.join("local-collect"), mode.as_bytes());
            publish(&root.join(LOCAL_UNIT_REPORT), b"original unit report\n");
            let mut config: Value =
                serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
            config["schema"] = json!("chrono-github-units/v2");
            config["collection"]["include_hidden_files"] = json!(true);
            config["job_gating"]["detector"]["evidence_directory"] = json!(DETECTOR);
            config["requirements_program"] = json!(".chrono-harness/bin/chrono-judge-ci");
            config["full_contexts"] = json!({"worktree_origin":{"retained_inputs":PAIR},
                "collection":".chrono-harness/state/collection/full.json",
                "units":{"ci":".chrono-harness/state/ci/full.json"}});
            publish(&root.join(PROVIDER), &serde_json::to_vec(&config).unwrap());
            let judges: Vec<_> = [
                "registration",
                "filemap",
                "routes",
                "projects",
                "cost",
                "mixed",
                "workflow",
            ]
            .into_iter()
            .map(
                |id| json!({"id":id,"after":[],"executable":".chrono-harness/bin/chrono-judge-ci"}),
            )
            .collect();
            publish(
                &root.join(".chrono-harness/judges.json"),
                &serde_json::to_vec(&json!({"schema_version":2,"judges":judges})).unwrap(),
            );
            let context = json!({"schema_version":2,"run_kind":"delivery","operation":"validate.delta",
                "base":BASE,"dev_tip":BASE,"candidate":CANDIDATE});
            let context_bytes = serde_json::to_vec(&context).unwrap();
            publish(&root.join(LOCAL_CONTEXT), &context_bytes);
            publish(&root.join(FACTS), b"{}");
            publish(&root.join(PROFILE), b"{}");
            let previous = json!({"schema":"chrono-check-inputs/v1","request_sha256":digest(b"worktree"),
                "source":"local","profile":PROFILE,"base":BASE,"candidate":CANDIDATE,"initial":false,
                "context":{"path":LOCAL_CONTEXT,"raw":context_bytes,"sha256":digest(&context_bytes),
                    "semantic_digest":chrono_ci::value_digest(&context).unwrap()},
                "scope":{"kind":"collect","manifest":LOCAL_MANIFEST},
                "evidence":{"current_observation":{"source":"worktree"}},
                "originals":[{"path":LOCAL_CONTEXT,"sha256":digest(&context_bytes)}]});
            let request = json!({"schema":"chrono-check-input-request/v1","source":"local","host_root":root,
                "host_config":FACTS,"effective_config":FACTS,"host_config_sha256":digest(b"{}"),
                "effective_config_sha256":digest(b"{}"),"profile":PROFILE,"profile_sha256":digest(b"{}"),
                "selection":{"kind":"collect"},"native_artifacts":null,"prepared":previous});
            let raw = serde_json::to_vec(&request).unwrap();
            publish(&root.join("expected-request"), &raw);
            let mut stdin = tempfile::tempfile().unwrap();
            stdin.write_all(&raw).unwrap();
            stdin.rewind().unwrap();
            let result = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(&root)
                .env_clear()
                .env("PATH", &bin)
                .env("MOCK_CASE", "ordinary")
                .env("CHECK_INPUTS_FIXTURE", "1")
                .args(["check-inputs", "--config", PROVIDER])
                .stdin(Stdio::from(stdin))
                .output()
                .unwrap();
            let stderr = String::from_utf8(result.stderr).unwrap();
            assert!(
                root.join("local-collect-asked").exists(),
                "{mode}: {stderr}"
            );
            assert_eq!(
                fs::read_to_string(root.join("local-report-read")).unwrap_or_else(|error| panic!(
                    "{mode}: local report was not read: {error}; {stderr}"
                )),
                LOCAL_UNIT_REPORT
            );
            if mode != "ok" {
                assert_eq!(result.status.code(), Some(1), "{mode}: {stderr}");
                assert!(result.stdout.is_empty() && !root.join(LOCAL_MANIFEST).exists());
                assert_eq!(
                    root.join("local-paths-checked").exists(),
                    mode == "paths-refused"
                );
                assert!(!root.join("validated-result").exists());
                if mode == "bounded-refused" {
                    assert_eq!(
                        stderr,
                        format!(
                            "E_CI: missing/invalid registered unit report ci at {LOCAL_UNIT_REPORT}: local storage refused report\n"
                        )
                    );
                } else {
                    assert_eq!(stderr, "E_CI: local judge refused collection paths\n");
                }
                continue;
            }
            assert!(result.status.success(), "{stderr}");
            assert!(stderr.is_empty());
            let reply: Value = serde_json::from_slice(&result.stdout).unwrap();
            assert_eq!(reply["source"], "local");
            assert_eq!(reply["originals"][0], previous["originals"][0]);
            for field in ["base", "candidate", "scope", "context"] {
                assert_eq!(reply[field], previous[field], "{field}");
            }
            let report: Value = serde_json::from_slice(
                &fs::read(root.join(reply["evidence"]["report_path"].as_str().unwrap())).unwrap(),
            )
            .unwrap();
            assert_eq!(
                report["current_observation"],
                previous["evidence"]["current_observation"]
            );
            let bytes = fs::read(root.join(LOCAL_MANIFEST)).unwrap();
            let manifest: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(manifest["reports"][0]["unit"], "ci");
            assert_eq!(manifest["reports"][0]["path"], LOCAL_UNIT_REPORT);
            assert_eq!(
                manifest["reports"][0]["sha256"],
                digest(b"original unit report\n")
            );
            assert_eq!(report["manifest"], manifest);
            assert_eq!(report["manifest_sha256"], digest(&bytes));
            assert!(
                root.join("local-paths-checked").is_file()
                    && root.join("validated-result").is_file()
            );
        }
    }

    fn check_selected_preparation() {
        let base: chrono_ci::units::Config =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        let mut raw = serde_json::to_value(base.collection).unwrap();
        raw["checkout_action"] = json!(format!("actions/checkout@{BASE}"));
        raw["upload_artifact_action"] = json!(format!("actions/upload-artifact@{CANDIDATE}"));
        raw["selected_preparation"] =
            json!({"test":"test:ci","argv":[PREPARE,"build-inputs"],"timeout_seconds":30});
        let config: chrono_ci::Config = serde_json::from_value(raw.clone()).unwrap();
        let raw = serde_json::to_vec(&raw).unwrap();
        for case in [
            "prepare-skip",
            "prepare-hit",
            "prepare-error",
            "prepare-drift",
            "prepare-head-drift",
            "prepare-profile-drift",
            "prepare-provider-drift",
        ] {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path().canonicalize().unwrap();
            let bin = root.join(".chrono-harness/bin");
            fs::create_dir_all(&bin).unwrap();
            symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
            publish(&root.join(PROVIDER), &raw);
            publish(
                &root.join(WORKFLOW),
                chrono_ci::render(&config, PROVIDER).unwrap().as_bytes(),
            );
            let profile = json!({"schema":"chrono-ci-check/v3", "report_path":format!("{COLLECTION}check.json"),
                "judge":{"program":TOOL,"timeout_seconds":60,"output_limit_bytes":4096},
                "policy":{"units":{"ci":{"tests":["test:ci"],"report_path":".chrono-harness/state/ci/check.json"}}}});
            publish(&root.join(PROFILE), &serde_json::to_vec(&profile).unwrap());
            publish(&root.join(TOOL), b"fixed judge");
            publish(&root.join(PREPARE), b"fixed preparation");
            publish(&root.join("expected-schedule"), TOOL.as_bytes());
            publish(&root.join("push.json"), &serde_json::to_vec(&json!({
                "before":BASE,"after":CANDIDATE,"ref":"refs/heads/dev","created":false,"deleted":false
            })).unwrap());
            let mut command = Command::new(env::var_os("CHRONO_TEST_CI").unwrap());
            command
                .current_dir(&root)
                .env_clear()
                .env("PATH", bin)
                .env("CHECK_INPUTS_FIXTURE", "1")
                .env("MOCK_CASE", case)
                .env("GITHUB_EVENT_NAME", "push")
                .env("GITHUB_EVENT_PATH", "push.json")
                .env("GITHUB_REPOSITORY", REPOSITORY)
                .env("CHRONO_WORKFLOW_REVISION", CANDIDATE)
                .env("GH_TOKEN", "fixture-credential")
                .env("OTHER_SECRET", "another-credential");
            let output = all_inputs(&root, &raw, PROFILE, command);
            let called = root.join("preparation-called").is_file();
            let stderr = String::from_utf8(output.stderr).unwrap();
            assert_eq!(
                called,
                !matches!(case, "prepare-skip" | "prepare-drift"),
                "{case}: {stderr}"
            );
            if case != "prepare-hit" && case != "prepare-skip" {
                assert_eq!(output.status.code(), Some(1), "{case}: {stderr}");
                assert!(output.stdout.is_empty());
                if case == "prepare-error" {
                    assert!(
                        stderr.contains("selected preparation exited 17; original: "),
                        "{stderr}"
                    );
                    let path = stderr.trim_end().split("original: ").nth(1).unwrap();
                    let receipt: Value =
                        serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap();
                    assert_eq!(receipt["process"]["exit_code"], 17);
                    assert_eq!(receipt["process"]["stderr"], json!(b"release unreadable\n"));
                } else {
                    let error = match case {
                        "prepare-drift" => "selected preparation executable differs from candidate",
                        "prepare-head-drift" => "selected preparation changed the checkout",
                        "prepare-profile-drift" => "selected preparation changed bound inputs",
                        "prepare-provider-drift" => {
                            "selected preparation changed its provider configuration"
                        }
                        _ => unreachable!(),
                    };
                    assert!(stderr.contains(error), "{stderr}");
                }
            } else {
                assert!(output.status.success(), "{case}: {stderr}");
                let reply: Value = serde_json::from_slice(&output.stdout).unwrap();
                assert_eq!(reply["base"], BASE);
                assert_eq!(reply["candidate"], CANDIDATE);
                let original = reply["originals"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|original| {
                        original["path"]
                            .as_str()
                            .unwrap()
                            .contains("/selected-preparation-")
                    })
                    .unwrap();
                let receipt: Value = serde_json::from_slice(
                    &fs::read(root.join(original["path"].as_str().unwrap())).unwrap(),
                )
                .unwrap();
                let report: Value = serde_json::from_slice(
                    &fs::read(root.join(reply["evidence"]["report_path"].as_str().unwrap()))
                        .unwrap(),
                )
                .unwrap();
                assert!(report["originals"].as_array().unwrap().contains(original));
                assert_eq!(
                    receipt["process"]["exit_code"].as_i64(),
                    called.then_some(0)
                );
                assert_eq!(
                    receipt["schedule"]["global_selected"],
                    if called {
                        json!(["test:ci"])
                    } else {
                        json!([])
                    }
                );
            }
        }
    }
    fn check_template(case: &str, root: &Path, config: &[u8], command: Command) -> Value {
        let output = all_inputs(root, config, TEMPLATE_PROFILE, command);
        let stderr = String::from_utf8(output.stderr).unwrap();
        let read = |file: &Path| {
            fs::read(file).unwrap_or_else(|e| panic!("{case} {file:?}: {e} {stderr}"))
        };
        let parse = |file: &Path| serde_json::from_slice::<Value>(&read(file)).unwrap();
        let dir = root.join(COLLECTION);
        let evidence = parse(&dir.join("generated-template.json"));
        assert_eq!(evidence["candidate"], CANDIDATE);
        assert_eq!(evidence["repository"], REPOSITORY);
        let (calls, tail, err) = match case {
            "candidate-error" => (0, "", Some("git rev-parse: candidate unavailable")),
            "absent" => (1, "", None),
            "self-template" => (1, "", Some("invalid generating repository ID")),
            "wrong-destination" => (
                1,
                "",
                Some("destination repository differs from branch creation"),
            ),
            "dot-name" => (1, "", Some("invalid generating repository name")),
            "bad-birth" => (2, "", Some("GitHub branch activity identity mismatch")),
            "early-birth" => (2, "", None),
            "changed" => (3, "", Some("target branch update time is ambiguous")),
            "no-runs" => (4, "", Some("missing template workflow runs")),
            "run-id" => (4, "", Some("missing template run identity")),
            "attempt" => (4, "", Some("missing template attempt")),
            "wrong-commit" | "two-runs" => (4, "", None),
            "no-steps" => (5, "", Some("missing source check steps")),
            "duplicate-step" | "wrong-job" | "running-step" => (5, "", None),
            "fetch-error" => (5, "available fetch", Some("git fetch: fetch refused")),
            "identity" => (
                5,
                "available fetch available resolve",
                Some("commit identity mismatch"),
            ),
            "cached" => (5, "available available resolve tree", None),
            "mismatch" => (
                5,
                "available fetch available resolve tree",
                Some("fetched template tree differs from the generated root"),
            ),
            "tree-error" => (
                5,
                "available fetch available resolve tree",
                Some("git rev-parse: source unreadable"),
            ),
            "fetch" | "later-attempt" | "same-second" => {
                (5, "available fetch available resolve tree", None)
            }
            _ => unreachable!(),
        };
        let mut expected = vec!["candidate"];
        expected.extend_from_slice(&["repository", "birth", "history", "run", "jobs"][..calls]);
        expected.extend(tail.split_whitespace());
        let steps = fs::read_to_string(root.join("template-steps")).unwrap();
        assert_eq!(
            steps.lines().collect::<Vec<_>>(),
            expected,
            "{case} {stderr} {evidence}"
        );
        assert_eq!(evidence["commands"].as_array().unwrap().len(), calls);
        let event = dir.join("event.json");
        let validated = root.join("validated-result");
        if let Some(error) = err {
            assert_eq!(output.status.code(), Some(1), "{case} {stderr}");
            assert_eq!(stderr, format!("E_CI: {error}\n"));
            assert!(output.stdout.is_empty() && !validated.exists() && !event.exists());
            assert_eq!(evidence["error"], error);
            assert!(evidence["source"].is_null());
            return evidence;
        }
        assert!(
            output.status.success() && stderr.is_empty(),
            "{case} {stderr}"
        );
        assert!(evidence["error"].is_null());
        let prepared: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(parse(&validated)["result"], prepared);
        let initial = matches!(
            case,
            "absent"
                | "early-birth"
                | "wrong-commit"
                | "two-runs"
                | "duplicate-step"
                | "wrong-job"
                | "running-step"
        );
        assert_eq!(prepared["initial"], initial);
        assert_eq!(prepared["profile"], TEMPLATE_PROFILE);
        let context = parse(&event);
        let report = root.join(prepared["evidence"]["report_path"].as_str().unwrap());
        assert_eq!(
            prepared["evidence"]["report_sha256"],
            digest(&read(&report))
        );
        let saved = parse(&report);
        assert_eq!(
            read(&root.join(saved["context_original"]["path"].as_str().unwrap())),
            read(&event)
        );
        assert_eq!(
            saved["canonical_argv"],
            json!([".chrono-harness/bin/chrono-harness", "check"])
        );
        for doc in [&context, &saved] {
            assert_eq!(doc["initial"], initial);
            assert_eq!(doc["base"], prepared["base"]);
            assert_eq!(doc["candidate"], CANDIDATE);
            if initial {
                assert!(evidence["source"].is_null() && doc.get("generated_template").is_none());
                assert!(doc["base"].is_null());
                assert_eq!(doc["mode"], "initial-inventory");
                assert_eq!(doc["source"], "baseline-creation-initial-inventory");
            } else {
                assert_eq!(doc["base"], BASE);
                assert_eq!(doc["mode"], "delta");
                assert_eq!(doc["source"], "github-generated-template");
                let mut proof = json!({"repository_id":1,"created_at":"2026-12-06T16:59:47Z","source_repository_id":2,
                    "source_repository":"books/template","source_branch":"main","source_commit":BASE,"tree":HEAD,
                    "workflow":WORKFLOW,"run":12,"attempt":1,"job":14,"publication":10,"source_activity":9});
                if case == "later-attempt" {
                    proof["attempt"] = json!(7);
                }
                if case == "same-second" {
                    proof["created_at"] = json!("2026-12-06T16:59:53Z");
                }
                assert_eq!(evidence["source"], proof);
                proof["git_facts"] = json!({"source":"mock-git"});
                assert_eq!(doc["generated_template"], proof);
            }
        }
        evidence
    }

    // Observe the actual production command after the unit left its original context.
    fn production_bindings(root: &Path, command: impl Fn(&str) -> Command) {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let output = root.join("job-output");
        // Reject a dangling argument even when all required options are present.
        // Parsing errors must precede the absent job and any file operation.
        let arguments = [
            "production",
            "--github-output",
            "job-output",
            "--unit",
            "ci",
            "--config",
            PROVIDER,
            "--host-root",
            ".",
        ];
        for (pos, key, error) in [
            (
                9,
                "--extra",
                "production requires host-root, config, unit and github-output",
            ),
            (7, "--unit", "unknown/duplicate production option"),
            (1, "--unknown", "unknown/duplicate production option"),
        ] {
            let mut args = arguments.to_vec();
            if pos == args.len() {
                args.push(key);
            } else {
                args[pos] = key;
            }
            let refused = command("unit_ci")
                .env_remove("GITHUB_JOB")
                .args(args)
                .output()
                .unwrap();
            assert_eq!(refused.status.code(), Some(1));
            assert_eq!(refused.stderr, format!("E_CI: {error}\n").as_bytes());
            assert!(refused.stdout.is_empty() && !output.exists());
        }
        let run = |cmd: &mut Command| {
            cmd.args([
                "production",
                "--host-root",
                ".",
                "--config",
                PROVIDER,
                "--unit",
                "ci",
                "--github-output",
                "job-output",
            ])
            .output()
            .unwrap()
        };
        let reject = |cmd: &mut Command, error: &str| {
            let result = run(cmd);
            assert_eq!(result.status.code(), Some(1), "{error}");
            assert!(result.stdout.is_empty() && !output.exists());
            assert_eq!(
                String::from_utf8_lossy(&result.stderr),
                format!("E_CI: {error}\n")
            );
        };
        reject(
            command("aggregate").env_remove("GITHUB_REPOSITORY"),
            "native unit/aggregate job identity mismatch",
        );
        reject(
            command("unit_ci").env_remove("GITHUB_JOB"),
            "missing native job binding GITHUB_JOB",
        );
        reject(
            command("unit_ci")
                .env_remove("GITHUB_REPOSITORY")
                .env_remove("GITHUB_RUN_ID"),
            "missing native job binding GITHUB_REPOSITORY",
        );
        for key in ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"] {
            let missing = format!("missing native job binding {key}");
            reject(command("unit_ci").env_remove(key), &missing);
            reject(
                command("unit_ci").env(key, OsStr::from_bytes(&[0xff])),
                &missing,
            );
            for bad in ["0", "", "-1", "1 ", "18446744073709551616"] {
                let mut cmd = command("unit_ci");
                if key == "GITHUB_RUN_ID" {
                    cmd.env_remove("GITHUB_RUN_ATTEMPT");
                }
                reject(
                    cmd.env(key, bad),
                    &format!("invalid native job binding {key}"),
                );
            }
        }
        for (key, different) in [
            ("GITHUB_REPOSITORY", "example/fork"),
            ("GITHUB_RUN_ID", "42"),
            ("GITHUB_RUN_ATTEMPT", "2"),
            ("GITHUB_RUN_ID", "18446744073709551615"),
        ] {
            reject(
                command("unit_ci").env(key, different),
                "original production identity differs from executing unit",
            );
        }
        let context = fs::read(root.join(".chrono-harness/state/ci/event.json")).unwrap();
        // Reuse the actual unit job. The detector allows these keys, but only
        // matching descriptors backed by the exact bytes may be excluded.
        let provider = root.join(PROVIDER);
        let original = fs::read(&provider).unwrap();
        let mut cfg: Value = serde_json::from_slice(&original).unwrap();
        cfg["job_gating"]["detector"]["shared_input_unit"] = json!("ci");
        publish(&provider, &serde_json::to_vec(&cfg).unwrap());
        let mut event: Value = serde_json::from_slice(&context).unwrap();
        let directory = ".chrono-harness/state/ci/";
        let event_path = root.join(directory).join("event.json");
        let report_path = root.join(directory).join("check.json");
        let data = [vec![3u8; 65536], vec![4u8; 19]].concat();
        let a = digest(&data);
        let b = digest(b"B");
        let bad = digest(b"Z");
        let absent = digest(b"X");
        let other = digest(b"Q");
        let storage = |key: &str| format!("{directory}blobs/{key}");
        let descriptor = |key: &str, len: usize| {
            json!({"sha256":key, "length":len,
            "schema":"chrono-retained-blob/v1","storage":storage(key)})
        };
        let detection = &mut event["detection"];
        detection["required_units"] = json!(["ci", "second"]);
        detection["base"] = json!(BASE);
        detection["input_original"] = json!({"path":format!("{DETECTOR}native-inputs/manifest.json"),"sha256":digest(b"manifest")});
        detection["shared_blobs"] =
            json!({(a.clone()):data.len(),(b.clone()):1,(bad.clone()):1,(absent.clone()):1});
        let bound = serde_json::to_vec(&event).unwrap();
        publish(&event_path, &bound);
        publish(&root.join(storage(&a)), &data);
        publish(&root.join(storage(&b)), b"B");
        publish(&root.join(storage(&bad)), b"Y");
        let mut rows = json!({
            "1":descriptor(&b,1),"2":descriptor(&a,data.len()),"3":descriptor(&b,1),
            "4":descriptor(&bad,1),"5":descriptor(&absent,1),"6":descriptor(&absent,2),
            "7":descriptor(&absent,1),"8":descriptor(&other,1),"9":{}
        });
        rows["5"]["schema"] = json!("wrong");
        rows["7"]["storage"] = json!("wrong");
        publish(&report_path, b"{}");
        reject(&mut command("unit_ci"), "unit artifacts missing");
        // Wrong original wins over the missing artifact table. Even after
        // one valid row, stop on the first required observation failure.
        event["detection"]["input_original"] = Value::Null;
        publish(&event_path, &serde_json::to_vec(&event).unwrap());
        reject(
            &mut command("unit_ci"),
            "E_NATIVE_INPUTS: missing or invalid detector original binding",
        );
        publish(&event_path, &bound);
        let missing = root.join(storage(&absent));
        fs::create_dir(&missing).unwrap();
        let required = json!({"artifacts":{"1":descriptor(&a,data.len()),
            "2":descriptor(&absent,1),"3":descriptor(&b,1)}});
        publish(&report_path, &serde_json::to_vec(&required).unwrap());
        reject(
            &mut command("unit_ci"),
            &format!("not a regular input file: ./{}", storage(&absent)),
        );
        // The last row alone can veto publication. Keep every field from
        // its own row, even when an earlier row has the same digest.
        let last = json!({"artifacts":{"a":descriptor(&absent,2),"b":descriptor(&absent,1)}});
        publish(&report_path, &serde_json::to_vec(&last).unwrap());
        reject(
            &mut command("unit_ci"),
            &format!("not a regular input file: ./{}", storage(&absent)),
        );
        let report = serde_json::to_vec(&json!({"artifacts":rows})).unwrap();
        publish(&report_path, &report);
        let shared = command("unit_ci").args(arguments).output().unwrap();
        assert_eq!(
            shared.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&shared.stderr)
        );
        assert!(shared.stderr.is_empty());
        let mut keys = [a, b];
        keys.sort();
        let payload = String::from_utf8(shared.stdout).unwrap();
        assert_eq!(
            serde_json::from_str::<Value>(&payload).unwrap(),
            json!({
                "schema":"chrono-ci-production/v1","artifact":"chrono-unit-ci-41-1",
                "native_run":{"repository":REPOSITORY,"run_id":41,"run_attempt":1,"job":"unit_ci"},
                "context_sha256":digest(&bound),"report_sha256":digest(&report),"shared_blobs":keys
            })
        );
        let export = format!(
            "upload_paths<<CHRONO_SHARED_INPUTS\n{directory}\n!{}\n!{}\nCHRONO_SHARED_INPUTS\nproduction={payload}",
            storage(&keys[0]),
            storage(&keys[1])
        );
        assert_eq!(fs::read_to_string(&output).unwrap(), export);
        // Use the actual command receipt to restore the two excluded
        // originals, without linking an unselected local artifact.
        let selected: Value = serde_json::from_str(&payload).unwrap();
        let originals = keys
            .iter()
            .map(|key| (key.clone(), root.join(storage(key))))
            .collect();
        let dest = ".chrono-harness/state/collection/downloads/ci/41/1";
        chrono_ci::native_inputs::restore_shared_files(root, dest, &selected, &originals).unwrap();
        for key in &keys {
            let restored = root.join(dest).join("blobs").join(key);
            assert_eq!(digest(&fs::read(restored).unwrap()), *key);
        }
        assert!(!root.join(dest).join("blobs").join(&bad).exists());
        publish(&provider, &original);
        publish(&event_path, &context);
        fs::rename(&output, root.join("shared-output")).unwrap();
        let bytes = b"unit report";
        publish(&root.join(".chrono-harness/state/ci/check.json"), bytes);
        let result = run(command("unit_ci")
            .env("GITHUB_RUN_ID", "041")
            .env("GITHUB_RUN_ATTEMPT", "+1"));
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(result.stderr.is_empty());
        let produced: Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(
            produced,
            json!({"schema":"chrono-ci-production/v1",
            "artifact":"chrono-unit-ci-41-1",
            "native_run":{"repository":REPOSITORY,"run_id":41,"run_attempt":1,"job":"unit_ci"},
            "context_sha256":digest(&context), "report_sha256":digest(bytes)})
        );
        let line = fs::read_to_string(output).unwrap();
        assert_eq!(
            serde_json::from_str::<Value>(line.trim_end().strip_prefix("production=").unwrap())
                .unwrap(),
            produced
        );
    }

    fn check_native_inputs(scenario: PushCase) -> Result<Value, String> {
        let collect = matches!(
            scenario,
            PushCase::Collect
                | PushCase::Identity("aggregate-job")
                | PushCase::Fixed("lock")
                | PushCase::BadCollectionUpload
                | PushCase::Needs(..)
                | PushCase::Bare
                | PushCase::Storage("verify-original" | "verify-composition")
                | PushCase::Reject(..)
        );
        let fixture = tempfile::tempdir().unwrap();
        let root = fixture.path().canonicalize().unwrap();
        let bin = root.join(".chrono-harness/bin");
        fs::create_dir_all(&bin).unwrap();
        symlink(env::current_exe().unwrap(), bin.join("chrono-harness")).unwrap();
        for tool in ["git", "gh", "chrono-inputs", "chrono-judge-ci"] {
            if tool == "git" && matches!(scenario, PushCase::Template(_)) {
                symlink(env::current_exe().unwrap(), bin.join(tool)).unwrap();
                continue;
            }
            fs::write(bin.join(tool), b"only observed by the mock runner").unwrap();
        }
        let wrong_base = matches!(scenario, PushCase::WrongBase);
        if matches!(scenario, PushCase::RewrittenContext) {
            fs::write(root.join("rewrite-context"), b"").unwrap();
        }
        let case = if collect { "detector" } else { "ordinary" };
        let mut config: Value =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        if let PushCase::Storage(fault) = scenario {
            fs::write(root.join("storage-fault"), fault).unwrap();
            if fault == "validate-preparation-request" {
                symlink(env::current_exe().unwrap(), bin.join("alternate")).unwrap();
                config["collection"]["runner"] = json!(".chrono-harness/bin/alternate");
            }
        }
        config["gather"]["environment"]["MOCK_CASE"] = json!(case);
        if let PushCase::Transfer(case) = scenario {
            if matches!(case, "transport-path" | "transport-missing") {
                config["gather"]["environment"]["PATH"] = json!("preferred");
                if case == "transport-path" {
                    publish(&root.join("preferred/gh"), b"preferred transport");
                }
            }
            if multi_transfer(case) {
                publish(&root.join("multi-units"), b"two selected units");
                let mut second = config["units"]["ci"].clone();
                second["name"] = json!("Second native unit");
                second["context_path"] = json!(".chrono-harness/state/zz/event.json");
                second["artifact_directory"] = json!(".chrono-harness/state/zz/");
                config["units"]["zz"] = second;
                config["job_gating"]["component_actions"]["unit_zz"] =
                    config["job_gating"]["component_actions"]["unit_ci"].clone();
            }
            if retry_case(case) {
                config["gather"]["download_retry"] =
                    json!({"max_attempts":2,"delay_seconds":1,"http_statuses":[503]});
            }
        }
        if let PushCase::Reject(fault, ..) = scenario {
            config["gather"]["environment"]["MOCK_GATHER"] = json!(fault);
            if matches!(
                fault,
                "detector-read-refused" | "detector-carried-read-refused"
            ) {
                publish(
                    &root.join("exact-detector-read"),
                    b"use a non-default limit",
                );
            }
        }
        config["collection"]["include_hidden_files"] = json!(true);
        let profile_bytes = if let PushCase::Scoped {
            program,
            search,
            requirements,
            query,
        } = scenario
        {
            // Only the mock runner can consume these distinct file identities.
            publish(&bin.join("scoped/chrono-judge-ci"), b"scoped judge");
            publish(&bin.join("scoped/only-here"), b"scoped judge");
            publish(&bin.join("requirements"), b"query only");
            fs::write(root.join("expected-schedule"), query).unwrap();
            if let Some(tool) = requirements {
                config["requirements_program"] = json!(tool);
            }
            let mut profile = scoped_check_profile();
            profile["judge"]["output_limit_bytes"] = json!(8_388_608);
            profile["judge"]["program"] = json!(program);
            if let Some(path) = search {
                profile["judge"]["env"] = json!({"PATH":path});
            }
            serde_json::to_vec(&json!({
                "schema":profile["schema"],"judge":profile["judge"],"report_path":profile["report_path"],
                "policy":{"filemap":".chrono-harness/FILEMAP.json","projects":".chrono-harness/projects.json",
                    "registration_config":FACTS,"facts_config":FACTS,"units":profile["units"],
                    "shared_operations":{},"artifacts":[".chrono-harness/state/",".chrono-harness/bin/"],
                    "required_inputs":[PROFILE,PROVIDER],"operation_timeout_seconds":600,
                    "operation_output_limit_bytes":2097152}
            })).unwrap()
        } else {
            config["job_gating"]["detector"]["evidence_directory"] = json!(DETECTOR);
            config["schema"] = json!("chrono-github-units/v2");
            config["requirements_program"] = json!(".chrono-harness/bin/chrono-judge-ci");
            config["full_contexts"] = json!({
                "worktree_origin":{"retained_inputs":PAIR},
                "collection":".chrono-harness/state/collection/full.json",
                "units":{"ci":".chrono-harness/state/ci/full.json"}
            });
            if root.join("multi-units").is_file() {
                config["full_contexts"]["units"]["zz"] =
                    json!(".chrono-harness/state/zz/full.json");
            }
            b"{}".to_vec()
        };
        let promotion = matches!(scenario, PushCase::Promotion(_));
        if let PushCase::Git(mode) = scenario {
            if mode.starts_with("remote-") {
                if matches!(
                    mode,
                    "remote-64"
                        | "remote-default-empty"
                        | "remote-prefix"
                        | "remote-update"
                        | "remote-ref-error"
                ) {
                    config["collection"]["branch_creation_base_ref"] = json!(":default");
                }
                if matches!(mode, "remote-prefix" | "remote-update" | "remote-ref-error") {
                    config["collection"]["push_baselines"] = json!([
                        {"ref_prefix":"refs/heads/other/","base_ref":"refs/heads/unused"},
                        {"ref_prefix":"refs/heads/integration/","base_ref":"refs/heads/stable"}
                    ]);
                }
                config["standalone_profile"] = json!(TEMPLATE_PROFILE);
                publish(&root.join(TEMPLATE_PROFILE), b"{}");
                publish(&root.join("template-case"), b"remote");
            }
        }
        if let PushCase::Template(case) = scenario {
            config["standalone_profile"] = json!(TEMPLATE_PROFILE);
            config["generated_template_baseline"] = json!(true);
            config["gather"]["environment"]["TEMPLATE"] = json!(case);
            publish(&root.join(TEMPLATE_PROFILE), b"{}");
            publish(&root.join("template-case"), case.as_bytes());
        }
        if let PushCase::Promotion(unrelated) = scenario {
            config["standalone_profile"] = json!(".chrono-harness/ci/promotion.json");
            config["full_contexts"]["worktree_origin"]["promotions"] = json!({"dev":"main"});
            config["gather"]["environment"]["PROMOTION_HISTORY"] =
                json!(if unrelated { "unrelated" } else { "accepted" });
        }
        let pull = matches!(scenario, PushCase::PullHistory(_) | PushCase::PullWrite(_));
        if let PushCase::PullHistory(rewritten) | PushCase::PullWrite(rewritten) = scenario {
            config["full_contexts"]["worktree_origin"]["source"] =
                json!("github-branch-publication");
            config["gather"]["environment"]["PULL_HISTORY"] =
                json!(if rewritten { "rewritten" } else { "direct" });
        }
        let config_bytes = serde_json::to_vec(&config).unwrap();
        publish(&root.join(PROVIDER), &config_bytes);
        publish(
            &root.join(".github/workflows/actions.lock"),
            include_bytes!("fixtures/github-actions.lock"),
        );
        for (path, content) in chrono_ci::units::render_from(
            &serde_json::from_value(config).unwrap(),
            PROVIDER,
            |path| fs::read(root.join(path)).map_err(|e| e.to_string()),
        )
        .unwrap()
        {
            if promotion && path == WORKFLOW {
                let (detector_and_unit, aggregate) =
                    content.split_once("\n  aggregate:\n").unwrap();
                let (_, unit) = detector_and_unit.split_once("\n  unit_ci:\n").unwrap();
                assert!(
                    unit.contains("CHRONO_CI_DETECTION: ${{ needs.detect.outputs.detection }}")
                );
                assert!(aggregate.contains(
                    "CHRONO_CI_DETECTION: ${{ needs.detect.outputs.promotion || needs.detect.outputs.detection }}"
                ));
                assert!(aggregate.contains("\n  standalone:\n"));
            }
            publish(&root.join(path), content.as_bytes());
        }
        publish(&root.join(PROFILE), &profile_bytes);
        publish(&root.join(FACTS), b"{}");
        let trace_judges = matches!(scenario, PushCase::Unit | PushCase::Judge(_));
        if let PushCase::Judge(fault) = scenario {
            fs::write(root.join("judge-fault"), fault).unwrap();
        }
        let bindings: Vec<Value> = [
            "registration",
            "filemap",
            "routes",
            "projects",
            "cost",
            "mixed",
            "workflow",
        ]
        .into_iter()
        .map(|id| {
            let executable = if trace_judges {
                let path = format!(".chrono-harness/bin/judge-{id}");
                publish(&root.join(&path), id.as_bytes());
                path
            } else {
                ".chrono-harness/bin/chrono-judge-ci".to_owned()
            };
            json!({"id":id,"after":[],"executable":executable})
        })
        .collect();
        publish(
            &root.join(".chrono-harness/judges.json"),
            json!({"schema_version":2,"judges":bindings})
                .to_string()
                .as_bytes(),
        );
        let payload = if matches!(scenario, PushCase::Template(_)) {
            json!({"repository":{"id":1,"full_name":REPOSITORY,"default_branch":"dev"},
                "ref":"refs/heads/dev","created":true,"deleted":false,"after":CANDIDATE,"before":"0".repeat(40)})
        } else if pull {
            json!({"repository":{"full_name":REPOSITORY},"pull_request":{"number":11,
                "created_at":"2026-12-03T08:24:00Z","head":{"sha":HEAD,"ref":"feat/x","repo":{"full_name":REPOSITORY}},
                "base":{"ref":"dev","repo":{"full_name":REPOSITORY}}}})
        } else {
            json!({"before":BASE,"after":CANDIDATE,"repository":{"full_name":REPOSITORY},
                "ref":"refs/heads/dev","created":false,"deleted":false,"forced":false})
        };
        let payload_path = if pull {
            "pull.json"
        } else if promotion {
            "target.json"
        } else {
            "push.json"
        };
        publish(&root.join(payload_path), payload.to_string().as_bytes());
        let command = |job: &str| {
            let mut command = Command::new(env::var_os("CHRONO_TEST_CI").unwrap());
            command
                .current_dir(&root)
                .env_clear()
                .env("PATH", &bin)
                .env("MOCK_CASE", case)
                .env("CHECK_INPUTS_FIXTURE", "1")
                .env(
                    "GITHUB_EVENT_NAME",
                    if pull { "pull_request" } else { "push" },
                )
                .env("GITHUB_EVENT_PATH", payload_path)
                .env("GITHUB_REPOSITORY", REPOSITORY)
                .env(
                    "CHRONO_WORKFLOW_REVISION",
                    if matches!(
                        scenario,
                        PushCase::Fixed("revision-lock" | "revision-source")
                    ) {
                        BASE
                    } else {
                        CANDIDATE
                    },
                )
                .env("GITHUB_RUN_ID", RUN_ID.to_string())
                .env("GITHUB_RUN_ATTEMPT", "1")
                .env("GITHUB_JOB", job);
            if matches!(scenario, PushCase::Collect) && job == "detect" {
                let parent = r#"{"operation":"outer"}"#;
                command
                    .env(chrono_bulk::ENV, parent)
                    .env("CHRONO_BULK_DATA_SHA256", digest(parent.as_bytes()));
            }
            command
        };
        if let PushCase::Git(mode) = scenario {
            git_probe(mode, &root, &config_bytes, command);
            return Ok(Value::Null);
        }
        if let PushCase::Template(case) = scenario {
            return Ok(check_template(
                case,
                &root,
                &config_bytes,
                command("standalone"),
            ));
        }
        let origin_path = root.join(DETECTOR).join("origin-transport.json");
        if matches!(scenario, PushCase::PullWrite(_)) {
            fs::create_dir_all(root.join(DETECTOR)).unwrap();
            symlink("missing-target", &origin_path).unwrap();
        }
        let drift = b"# chrono-ci: owned github-job-gating/v1\n# edited\n";
        if matches!(scenario, PushCase::DetectorDrift) {
            fs::write(root.join(WORKFLOW), drift).unwrap();
        }
        if let PushCase::DetectorAdmission(case @ ("paths" | "unit")) = scenario {
            publish(&root.join("detector-selection"), case.as_bytes());
        }
        let detector_original = root.join(DETECTOR).join("detection.json");
        if let PushCase::DetectorWrite(mode) = scenario {
            if mode == "retain" {
                fs::create_dir_all(root.join(DETECTOR)).unwrap();
                symlink("absent-original", &detector_original).unwrap();
            } else {
                fs::create_dir(root.join("detector-output")).unwrap();
            }
        }
        if let PushCase::Fixed(
            case @ ("detector" | "revision" | "revision-lock" | "revision-source"),
        ) = scenario
        {
            fs::write(root.join("fixed-case"), case).unwrap();
        }
        if matches!(scenario, PushCase::Collect) {
            let refused = command("detect")
                .args([
                    "detect",
                    "--config",
                    PROVIDER,
                    "--unit",
                    "ci",
                    "--host-root",
                    ".",
                ])
                .output()
                .unwrap();
            assert_eq!(refused.status.code(), Some(1));
            assert_eq!(refused.stderr, b"E_CI: unknown/duplicate detector option\n");
            assert!(refused.stdout.is_empty() && !root.join("detector-output").exists());
        }
        let job = if matches!(scenario, PushCase::DetectorAdmission("identity")) {
            "aggregate"
        } else {
            "detect"
        };
        let detect = command(job)
            .args([
                "detect",
                "--host-root",
                ".",
                "--config",
                PROVIDER,
                "--github-output",
                "detector-output",
            ])
            .output()
            .unwrap();
        if let PushCase::DetectorWrite(mode) = scenario {
            assert_eq!(detect.status.code(), Some(1));
            assert!(detect.stdout.is_empty());
            let stderr = String::from_utf8(detect.stderr).unwrap();
            if mode == "retain" {
                assert!(stderr.contains("symlink path is not allowed"), "{stderr}");
                assert!(detector_original.is_symlink());
                assert!(!root.join("detector-output").exists());
            } else {
                assert!(stderr.contains("Is a directory"), "{stderr}");
                let raw = fs::read(&detector_original).unwrap();
                let saved: Value = serde_json::from_slice(&raw).unwrap();
                assert_eq!(saved["candidate"], CANDIDATE);
                assert_eq!(saved["required_units"], json!(["ci"]));
            }
            return Err(stderr);
        }
        if let PushCase::DetectorAdmission(case) = scenario {
            let message = match case {
                "identity" => "detector job identity mismatch",
                "paths" => "selection owner changed paths disagree with complete Git DELTA",
                "unit" => "detector selection not registered by provider",
                _ => unreachable!(),
            };
            assert_eq!(detect.status.code(), Some(1), "{case}");
            assert_eq!(detect.stderr, format!("E_CI: {message}\n").as_bytes());
            assert!(detect.stdout.is_empty() && !root.join("detector-output").exists());
            assert!(!root.join(DETECTOR).join("detection.json").exists());
            return Err(message.to_owned());
        }
        if let PushCase::Fixed(
            case @ ("detector" | "revision" | "revision-lock" | "revision-source"),
        ) = scenario
        {
            if matches!(case, "revision-lock" | "revision-source") {
                assert_eq!(
                    fs::read_to_string(root.join("fixed-blobs")).unwrap(),
                    format!("{CANDIDATE} {LOCK}\n{BASE} {LOCK}\n")
                );
            }
            let (message, reads) = if case == "detector" {
                (
                    format!("detector input differs from fixed candidate: {PROFILE}"),
                    vec![PROVIDER, PROFILE],
                )
            } else if case == "revision-lock" {
                (
                    format!("detector workflow revision differs from candidate lock: {LOCK}"),
                    vec![],
                )
            } else {
                (
                    "detector executed a different workflow source".to_owned(),
                    vec![PROVIDER, PROFILE, WORKFLOW, WORKFLOW],
                )
            };
            assert_eq!(detect.status.code(), Some(1), "{case}");
            assert_eq!(detect.stderr, format!("E_CI: {message}\n").as_bytes());
            assert!(detect.stdout.is_empty() && !root.join("detector-output").exists());
            assert!(!root.join(DETECTOR).join("detection.json").exists());
            if reads.is_empty() {
                assert!(!root.join("fixed-reads").exists());
                return Err(message);
            }
            assert_eq!(
                fs::read_to_string(root.join("fixed-reads"))
                    .unwrap()
                    .lines()
                    .collect::<Vec<_>>(),
                reads
            );
            return Err(message);
        }
        if matches!(scenario, PushCase::DetectorDrift) {
            assert_eq!(detect.status.code(), Some(1));
            assert_eq!(
                detect.stderr,
                format!("E_CI: generated unit workflow drift: {WORKFLOW}\n").as_bytes()
            );
            assert!(detect.stdout.is_empty());
            assert_eq!(fs::read(root.join(WORKFLOW)).unwrap(), drift);
            assert!(!root.join("detector-output").exists());
            assert!(!root.join(DETECTOR).join("detection.json").exists());
            return Err(String::from_utf8(detect.stderr).unwrap());
        }
        if let PushCase::PullWrite(rewritten) = scenario {
            let expected = format!("symlink path is not allowed: {}", origin_path.display());
            let message = if rewritten {
                format!(
                    "worktree origin is outside the native Git history; origin evidence: {expected}"
                )
            } else {
                expected
            };
            assert_eq!(detect.status.code(), Some(1));
            assert_eq!(
                String::from_utf8_lossy(&detect.stderr),
                format!("E_CI: {message}\n")
            );
            assert!(detect.stdout.is_empty() && !root.join("detector-output").exists());
            assert!(origin_path.is_symlink());
            return Ok(Value::Null);
        }
        if let PushCase::Promotion(unrelated) = scenario {
            let bytes = fs::read(root.join(DETECTOR).join("promotion.json"))
                .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&detect.stderr)));
            let original: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(original["repository"], REPOSITORY);
            assert_eq!(original["base"], BASE);
            assert_eq!(original["candidate"], CANDIDATE);
            assert_eq!(original["target"], "dev");
            assert_eq!(original["development"], "main");
            let queries = original["commands"].as_array().unwrap();
            assert_eq!(queries.len(), if unrelated { 1 } else { 3 });
            assert_eq!(
                queries[0]["argv"][1],
                format!("repos/{REPOSITORY}/compare/{BASE}...{CANDIDATE}?per_page=1")
            );
            if unrelated {
                let error = "worktree origin is outside the native Git history";
                assert_eq!(detect.status.code(), Some(1));
                assert_eq!(
                    String::from_utf8_lossy(&detect.stderr),
                    format!("E_CI: {error}\n")
                );
                assert!(detect.stdout.is_empty() && !root.join("detector-output").exists());
                assert!(!root.join("read-parents").exists());
                assert_eq!(original["error"], error);
                assert!(original["source"].is_null());
            } else {
                assert!(
                    detect.status.success(),
                    "{}",
                    String::from_utf8_lossy(&detect.stderr)
                );
                assert!(detect.stderr.is_empty());
                assert_eq!(
                    fs::read_to_string(root.join("read-parents")).unwrap(),
                    CANDIDATE
                );
                let source = json!({"kind":"fast_forward","development":{"branch":"main","head":CANDIDATE,
                    "run":38,"attempt":2,"workflow":WORKFLOW,"aggregate_job":302}});
                assert!(original["error"].is_null());
                assert_eq!(original["source"], source);
                let receipt: Value = serde_json::from_slice(&detect.stdout).unwrap();
                assert_eq!(receipt["source"], source);
                assert_eq!(receipt["target"], "dev");
                assert_eq!(receipt["development"], "main");
                assert_eq!(receipt["candidate"], CANDIDATE);
                assert_eq!(
                    fs::read_to_string(root.join("detector-output")).unwrap(),
                    format!("promotion={receipt}\n")
                );
            }
            return Ok(original);
        }
        if let PushCase::PullHistory(rewritten) = scenario {
            let bytes = fs::read(root.join(DETECTOR).join("origin-transport.json"))
                .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&detect.stderr)));
            let original: Value = serde_json::from_slice(&bytes).unwrap();
            let queries = original["commands"].as_array().unwrap();
            let endpoints: Vec<_> = queries[4..]
                .iter()
                .map(|r| r["argv"][1].as_str().unwrap())
                .collect();
            let path = |a, b| format!("repos/example/project/compare/{a}...{b}?per_page=1");
            if rewritten {
                let error = "worktree origin is outside the native Git history";
                assert_eq!(detect.status.code(), Some(1));
                assert_eq!(detect.stderr, format!("E_CI: {error}\n").as_bytes());
                assert!(detect.stdout.is_empty() && !root.join("detector-output").exists());
                assert_eq!(original["error"], error);
                assert!(original["observation"].is_null());
                assert_eq!(endpoints, [path(FIRST, HEAD), path(FORK, HEAD)]);
            } else {
                assert!(
                    detect.status.success(),
                    "{}",
                    String::from_utf8_lossy(&detect.stderr)
                );
                assert!(detect.stderr.is_empty());
                let result: Value = serde_json::from_slice(&detect.stdout).unwrap();
                let obs = &result["detection"]["worktree_observation"];
                assert_eq!(original["observation"], *obs);
                assert!(original["error"].is_null());
                assert_eq!(obs["observed_at"], START);
                assert_eq!(obs["origin"]["source_head"], FIRST);
                assert_eq!(obs["origin"]["fork_point"], FORK);
                assert_eq!(
                    endpoints,
                    [path(FIRST, HEAD), path(FORK, FIRST), path(FORK, BASE)]
                );
            }
            return Ok(original);
        }
        assert!(
            detect.status.success(),
            "detect {case}: {}",
            String::from_utf8_lossy(&detect.stderr)
        );
        assert!(detect.stderr.is_empty());
        let detected: Value = serde_json::from_slice(&detect.stdout).unwrap();
        let mut submitted = detected["detection"].clone();
        let detection = &submitted;
        assert_eq!(detection["run_id"], RUN_ID);
        assert_eq!(detection["run_attempt"], 1);
        assert_eq!(detection["repository"], REPOSITORY);
        assert_eq!(detection["base"], BASE);
        assert_eq!(detection["candidate"], CANDIDATE);
        assert_eq!(detection["source"], "push-before-after");
        assert_eq!(detection["changed_paths_count"], 1);
        assert_eq!(
            detection["workflow_sha256"],
            digest(&fs::read(root.join(WORKFLOW)).unwrap())
        );
        assert!(detection.get("worktree_observation").is_none());
        let mut scoped_output = None;
        if matches!(scenario, PushCase::Scoped { .. }) {
            let output = fs::read_to_string(root.join("detector-output")).unwrap();
            let mut lines = output.lines();
            let raw = lines.next().unwrap().strip_prefix("detection=").unwrap();
            assert_eq!(serde_json::from_str::<Value>(raw).unwrap(), *detection);
            assert_eq!(lines.next(), Some("unit_ci=true"));
            scoped_output = Some(raw.to_owned());
        } else if !collect {
            let saved = fs::read(root.join(DETECTOR).join("detection.json")).unwrap();
            assert_eq!(serde_json::from_slice::<Value>(&saved).unwrap(), *detection);
        }
        if wrong_base {
            submitted["base"] = json!(CANDIDATE);
        }
        if let PushCase::Identity(case) = scenario {
            match case {
                "zero" | "zero-only" => submitted["run_attempt"] = json!(0),
                "future" => submitted["run_attempt"] = json!(2),
                "foreign" => submitted["repository"] = json!("example/other"),
                "run" => submitted["run_id"] = json!(42),
                "unknown" => submitted["required_units"] = json!(["absent"]),
                "duplicate" => submitted["required_units"] = json!(["ci", "ci"]),
                "invalid-base" => submitted["base"] = json!("invalid"),
                "schema"
                | "event"
                | "event_sha256"
                | "workflow_source_revision"
                | "candidate"
                | "event_head"
                | "provider_sha256"
                | "workflow_sha256"
                | "check_config_sha256" => submitted[case] = json!("changed"),
                "reuse" | "unit-job" | "aggregate-job" => {}
                _ => unreachable!(),
            }
        }
        let detection = &submitted;
        let directory = if collect {
            ".chrono-harness/state/collection/"
        } else {
            ".chrono-harness/state/ci/"
        };
        let selection = if matches!(scenario, PushCase::Bare) {
            json!({"kind":"all"})
        } else if collect {
            json!({"kind":"collect"})
        } else if matches!(scenario, PushCase::MissingUnit) {
            json!({"kind":"unit","unit":"absent"})
        } else {
            json!({"kind":"unit","unit":"ci"})
        };
        let mut request = json!({"schema":"chrono-check-input-request/v1","source":"ci","host_root":root,
            "host_config":FACTS,"effective_config":FACTS,"host_config_sha256":digest(b"{}"),
            "effective_config_sha256":digest(b"{}"),"profile":PROFILE,"profile_sha256":digest(&profile_bytes),
            "selection":selection,"prepared":null,
            "native_artifacts":{"config_path":PROVIDER,"config_sha256":digest(&config_bytes),"directory":directory}});
        if let PushCase::Fixed(case) = scenario {
            fs::write(root.join("fixed-case"), case).unwrap();
            if matches!(case, "host_config" | "profile") {
                request[case] = json!(".chrono-harness/other.json");
                // An upload error must not hide a request binding failure.
                request["native_artifacts"]["directory"] =
                    json!(".chrono-harness/state/elsewhere/");
            }
        }
        if matches!(scenario, PushCase::BadCollectionUpload) {
            request["native_artifacts"]["directory"] = json!(".chrono-harness/state/ci/");
        }
        if let PushCase::BadUpload(field) = scenario {
            request["native_artifacts"][field] = match field {
                "config_path" => json!(".chrono-harness/ci/other.json"),
                "config_sha256" => json!(digest(b"other")),
                "directory" => json!(".chrono-harness/state/collection/"),
                _ => unreachable!(),
            };
        }
        publish(
            &root.join("expected-request"),
            &serde_json::to_vec(&request).unwrap(),
        );
        let mut stdin = tempfile::tempfile().unwrap();
        stdin.write_all(request.to_string().as_bytes()).unwrap();
        stdin.rewind().unwrap();
        let needs = json!({"detect":{"result":"success","outputs":{"detection":detection.to_string(),
            "unit_ci":"false"}},"unit_ci":{"result":"skipped"}});
        let mut check = command(if collect { "aggregate" } else { "unit_ci" });
        match scenario {
            PushCase::Scoped { .. } => {
                check
                    .env("CHRONO_CHECK_SOURCE", "ci")
                    .env("CHRONO_CI_DETECTION", scoped_output.unwrap());
            }
            PushCase::Needs(raw, _) => {
                if let Some(value) = raw {
                    check.env("CHRONO_CI_NEEDS", value);
                }
                // A later detection decode would mask the prerequisite failure.
                check.env("CHRONO_CI_DETECTION", "{");
            }
            PushCase::UnitWithoutNeeds | PushCase::Bare | PushCase::BadCollectionUpload => {
                check.env("CHRONO_CI_DETECTION", detection.to_string());
            }
            _ => {
                check
                    .env("CHRONO_CI_DETECTION", detection.to_string())
                    .env("CHRONO_CI_NEEDS", needs.to_string());
            }
        }
        if matches!(scenario, PushCase::UnitDrift) {
            // Drift must precede the later failure decoding detection.
            fs::write(root.join(WORKFLOW), drift).unwrap();
            check.env("CHRONO_CI_DETECTION", "{");
        }
        check.env(
            "GITHUB_RUN_ATTEMPT",
            if matches!(scenario, PushCase::Reject("newer-failure", ..)) {
                "2"
            } else if matches!(
                scenario,
                PushCase::Reject("detector-carried-read-refused", ..)
            ) {
                "3"
            } else {
                "1"
            },
        );
        if let PushCase::Identity(case) = scenario {
            match case {
                "zero" => {
                    check.env_remove("GITHUB_RUN_ATTEMPT");
                }
                "foreign" => {
                    check.env_remove("GITHUB_RUN_ID");
                }
                "reuse" => {
                    check.env("GITHUB_RUN_ATTEMPT", "2");
                }
                "unit-job" => {
                    check.env("GITHUB_JOB", "aggregate");
                }
                "aggregate-job" => {
                    check.env("GITHUB_JOB", "unit_ci");
                }
                _ => {}
            }
        }
        let event_key = match scenario {
            PushCase::NativeEnvironment("alias") => {
                check
                    .env("REGISTERED_EVENT", "push")
                    .env("GITHUB_EVENT_NAME", "wrong");
                "REGISTERED_EVENT"
            }
            PushCase::NativeEnvironment("absent") => "UNSET_REGISTERED_EVENT",
            PushCase::NativeEnvironment("invalid") => "INVALID=EVENT",
            _ => "GITHUB_EVENT_NAME",
        };
        if matches!(scenario, PushCase::NativeEnvironment("payload-first")) {
            publish(&root.join("invalid-payload"), b"!");
            check
                .env("GITHUB_EVENT_PATH", "invalid-payload")
                .env_remove("CHRONO_WORKFLOW_REVISION");
        }
        let output = check
            .args([
                "check-inputs",
                "--config",
                PROVIDER,
                "--event-env",
                event_key,
                "--payload-env",
                "GITHUB_EVENT_PATH",
                "--revision-env",
                "CHRONO_WORKFLOW_REVISION",
                "--repository-env",
                "GITHUB_REPOSITORY",
            ])
            .stdin(Stdio::from(stdin))
            .output()
            .unwrap();
        if let PushCase::NativeEnvironment(mode @ ("absent" | "invalid" | "payload-first")) =
            scenario
        {
            let message = match mode {
                "absent" => "missing/non-UTF8 native input UNSET_REGISTERED_EVENT",
                "invalid" => "invalid native input environment binding",
                _ => "expected value at line 1 column 1",
            };
            assert_eq!(output.status.code(), Some(1));
            assert_eq!(output.stderr, format!("E_CI: {message}\n").as_bytes());
            assert!(output.stdout.is_empty() && !root.join(directory).join("event.json").exists());
            assert!(!root.join("validated-result").exists());
            return Err(message.to_owned());
        }
        if let PushCase::Identity(case) = scenario {
            if case != "reuse" {
                let message = match case {
                    "unit-job" | "aggregate-job" => "native unit/aggregate job identity mismatch",
                    "invalid-base" => "invalid detector endpoints",
                    _ => "detector repository/run/attempt/event/source/profile binding mismatch",
                };
                assert_eq!(output.status.code(), Some(1), "{case}");
                assert!(output.stdout.is_empty(), "{case}");
                assert_eq!(
                    String::from_utf8_lossy(&output.stderr),
                    format!("E_CI: {message}\n"),
                    "{case}"
                );
                assert!(!root.join(directory).join("event.json").exists(), "{case}");
                assert!(!root.join("validated-result").exists(), "{case}");
                return Err(message.into());
            }
        }
        if let PushCase::Fixed(case) = scenario {
            let (message, reads) = match case {
                "profile" | "host_config" => (
                    "native short source/profile/facts binding mismatch".to_owned(),
                    vec![],
                ),
                "first" => (
                    format!("unit provider input differs from fixed candidate: {PROVIDER}"),
                    vec![PROVIDER],
                ),
                "workflow" => (
                    format!("unit provider input differs from fixed candidate: {WORKFLOW}"),
                    vec![PROVIDER, PROFILE, WORKFLOW],
                ),
                "lock" => (
                    format!("unit provider input differs from fixed candidate: {LOCK}"),
                    vec![PROVIDER, PROFILE, WORKFLOW, LOCK],
                ),
                "refused" => (
                    "candidate profile refused".to_owned(),
                    vec![PROVIDER, PROFILE],
                ),
                _ => unreachable!(),
            };
            let error = String::from_utf8(output.stderr).unwrap();
            assert_eq!(output.status.code(), Some(1), "{case}: {error}");
            assert_eq!(error, format!("E_CI: {message}\n"), "{case}");
            assert!(output.stdout.is_empty());
            if reads.is_empty() {
                assert!(!root.join("fixed-reads").exists());
            } else {
                assert_eq!(
                    fs::read_to_string(root.join("fixed-reads"))
                        .unwrap()
                        .lines()
                        .collect::<Vec<_>>(),
                    reads
                );
            }
            for path in [
                "judge-calls",
                "validated-result",
                PAIR,
                ".chrono-harness/state/ci/full.json",
                ".chrono-harness/state/ci/event.json",
                ".chrono-harness/state/collection/full.json",
                ".chrono-harness/state/collection/event.json",
                ".chrono-harness/state/collection/gather.json",
            ] {
                assert!(!root.join(path).exists(), "{case}: unexpected {path}");
            }
            return Err(error);
        }
        if matches!(scenario, PushCase::UnitDrift) {
            assert_eq!(output.status.code(), Some(1));
            assert_eq!(
                output.stderr,
                format!("E_CI: generated unit workflow drift: {WORKFLOW}\n").as_bytes()
            );
            assert!(output.stdout.is_empty());
            assert_eq!(fs::read(root.join(WORKFLOW)).unwrap(), drift);
            assert!(!root.join(directory).join("event.json").exists());
            assert!(!root.join("validated-result").exists() && !root.join(PAIR).exists());
            return Err(String::from_utf8(output.stderr).unwrap());
        }
        if matches!(scenario, PushCase::Bare) {
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            let error = String::from_utf8(output.stderr).unwrap();
            assert_eq!(
                error,
                "E_CI: native retained inputs require a unit or collection scope\n"
            );
            let event: Value = serde_json::from_slice(
                &fs::read(root.join(".chrono-harness/state/collection/event.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(event.get("scope"), Some(&Value::Null));
            assert_eq!(
                event["canonical_argv"],
                json!([".chrono-harness/bin/chrono-harness", "check"])
            );
            assert_eq!(event["native_run"]["job"], "aggregate");
            for path in [
                "validated-result",
                PAIR,
                ".chrono-harness/state/collection/gather.json",
            ] {
                assert!(!root.join(path).exists(), "unexpected output {path}");
            }
            return Err(error);
        }
        if matches!(
            scenario,
            PushCase::MissingUnit
                | PushCase::BadUpload(_)
                | PushCase::Needs(..)
                | PushCase::BadCollectionUpload
        ) {
            let expected = match scenario {
                PushCase::MissingUnit => "unregistered workflow unit",
                PushCase::Needs(_, error) => error,
                _ => "unit producer/upload contract mismatch",
            };
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            let error = String::from_utf8(output.stderr).unwrap();
            assert_eq!(error, format!("E_CI: {expected}\n"));
            for path in [
                ".chrono-harness/state/ci/event.json",
                ".chrono-harness/state/collection/event.json",
                ".chrono-harness/state/collection/full.json",
                ".chrono-harness/state/collection/gather.json",
                "validated-result",
                PAIR,
            ] {
                assert!(!root.join(path).exists(), "unexpected output {path}");
            }
            return Err(error);
        }
        let order = [
            "cost",
            "filemap",
            "mixed",
            "projects",
            "registration",
            "routes",
            "workflow",
        ];
        if trace_judges {
            let calls: Vec<Value> = fs::read_to_string(root.join("judge-calls"))
                .unwrap_or_else(|e| {
                    panic!(
                        "judge-calls: {e}; CLI: {}",
                        String::from_utf8_lossy(&output.stderr)
                    )
                })
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            let mut expected = vec![json!({"operation":"validate-schedule","bindings":bindings})];
            let count = match scenario {
                PushCase::Judge("validate") => 0,
                PushCase::Judge("filemap") => 2,
                _ => order.len(),
            };
            for id in &order[..count] {
                expected.push(json!({"operation":"bound-judge-path","binding":{
                    "id":id,"after":[],"executable":format!(".chrono-harness/bin/judge-{id}")
                }}));
            }
            assert_eq!(calls, expected);
            if let PushCase::Judge(fault) = scenario {
                let error = String::from_utf8(output.stderr).unwrap();
                assert_eq!(output.status.code(), Some(1), "{error}");
                assert!(output.stdout.is_empty());
                let diagnostic = if fault == "close" {
                    "judge-evidence-v1 exited exit status: 39".to_owned()
                } else {
                    format!("judge refused {fault}")
                };
                assert!(error.contains(&diagnostic), "{error}");
                return Err(error);
            }
        }
        if let PushCase::Storage(fault) = scenario {
            let calls = fs::read_to_string(root.join("calls")).unwrap();
            let steps: Vec<_> = calls.lines().collect();
            assert_eq!(steps.first(), Some(&"validate-preparation-request"));
            let expected = if fault == "close" {
                assert_eq!(steps.last(), Some(&"validate-preparation-result"));
                "retained-artifacts-v1 exited exit status: 37".to_owned()
            } else {
                assert_eq!(steps.last(), Some(&fault), "{calls}");
                if fault == "verify-composition" {
                    assert!(steps.ends_with(&["verify-original", "verify-composition"]));
                }
                format!("storage refused {fault}")
            };
            let diagnostic = String::from_utf8(output.stderr).unwrap();
            assert_eq!(output.status.code(), Some(1), "{fault}: {diagnostic}");
            assert!(output.stdout.is_empty());
            assert!(diagnostic.contains(&expected), "{fault}: {diagnostic}");
            return Err(diagnostic);
        }
        if let PushCase::Reject(fault, requests, expected) = scenario {
            assert_eq!(
                output.status.code(),
                Some(1),
                "{fault}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(output.stdout.is_empty());
            let report: Value = serde_json::from_slice(
                &fs::read(root.join(".chrono-harness/state/collection/gather.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(report["error"], expected, "{fault}");
            let path = report["retained_report"].as_str().unwrap();
            let original: Value =
                serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap();
            assert_eq!(original["error"], expected);
            assert!(original["result"].is_null());
            let processes = original["processes"].as_array().unwrap();
            assert_eq!(processes.len(), requests, "{fault}");
            if matches!(
                fault,
                "changed-manifest" | "detector-read-refused" | "detector-carried-read-refused"
            ) {
                assert!(processes[..3].iter().all(|p| p["argv"][0] == "api"));
                assert_eq!(processes[3]["argv"][0], "run");
                assert_eq!(processes[3]["exit_code"], 0);
                if fault == "detector-carried-read-refused" {
                    assert_eq!(processes[3]["argv"][6], DETECTOR_ARTIFACT);
                    assert_eq!(
                        processes[3]["argv"][8],
                        json!(root.join(
                            ".chrono-harness/state/collection/downloads/gather-fixture/detect/41/1"
                        ))
                    );
                }
                assert!(!root.join(SOURCES).exists());
                assert!(!root.join(RECEIPT).exists());
            } else {
                assert!(processes.iter().all(|p| p["argv"][0] == "api"), "{fault}");
            }
            if expected == TRANSPORT_ERROR {
                let p = &processes[0];
                assert_eq!(
                    p["argv"],
                    json!(["api", format!("repos/{REPOSITORY}/actions/runs/{RUN_ID}")])
                );
                let bytes: Vec<u8> = serde_json::from_value(p["stdout_bytes"].clone()).unwrap();
                let run: Value = serde_json::from_slice(&bytes).unwrap();
                assert_eq!(run["id"], RUN_ID);
                assert_eq!(run["head_sha"], CANDIDATE);
                assert_eq!(p["stdout_sha256"], digest(&bytes));
                assert_eq!(
                    p["stdout_complete"],
                    !matches!(fault, "short-out" | "read-error")
                );
                assert_eq!(
                    p["stderr_complete"],
                    !matches!(fault, "short-err" | "combined")
                );
                let cause = match fault {
                    "owner-error" => json!("process timed out"),
                    "read-error" => json!("stdout read: interrupted"),
                    "combined" => json!("stderr read: interrupted"),
                    _ => Value::Null,
                };
                assert_eq!(p.get("failure"), Some(&cause));
                let nonzero = matches!(fault, "nonzero" | "combined");
                assert_eq!(p["exit_code"], i32::from(nonzero));
                let stderr: Vec<u8> = serde_json::from_value(p["stderr_bytes"].clone()).unwrap();
                assert_eq!(p["stderr_sha256"], digest(&stderr));
                if nonzero {
                    assert_eq!(
                        stderr,
                        b"gh: Resource not accessible by integration (HTTP 403)\n"
                    );
                } else {
                    assert!(stderr.is_empty());
                }
            }
            let diagnostic = String::from_utf8(output.stderr).unwrap();
            assert!(
                diagnostic.contains(&format!("{expected}; original gather: {path}")),
                "{fault}: {diagnostic}"
            );
            return Err(diagnostic);
        }
        if !output.status.success() {
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            let mut diagnostic = String::from_utf8(output.stderr).unwrap();
            if matches!(scenario, PushCase::RewrittenContext) {
                let calls = fs::read_to_string(root.join("calls")).unwrap();
                assert_eq!(calls.lines().last(), Some("native-context"));
                assert!(!calls.lines().any(|step| step == "full-context"));
                assert!(!root.join("validated-result").exists());
            }
            if let Ok(raw) = fs::read(root.join(".chrono-harness/state/collection/gather.json")) {
                let gathered: Value = serde_json::from_slice(&raw).unwrap();
                if let Some(error) = gathered["error"].as_str() {
                    diagnostic.push_str(error);
                }
            }
            return Err(diagnostic);
        }
        assert!(
            output.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let prepared: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(prepared["schema"], "chrono-check-inputs/v1");
        assert_eq!(prepared["base"], BASE);
        assert_eq!(prepared["candidate"], CANDIDATE);
        assert_eq!(prepared["initial"], false);
        assert_eq!(prepared["scope"]["kind"], selection["kind"]);
        if matches!(scenario, PushCase::Scoped { .. }) {
            assert!(prepared["context"].is_null());
            assert_eq!(prepared["scope"], selection);
            let evidence = &prepared["evidence"];
            let bytes = fs::read(root.join(evidence["report_path"].as_str().unwrap())).unwrap();
            assert_eq!(evidence["report_sha256"], digest(&bytes));
            let report: Value = serde_json::from_slice(&bytes).unwrap();
            let raw = fs::read(root.join(".chrono-harness/state/ci/event.json")).unwrap();
            assert_eq!(report["context_original"]["sha256"], digest(&raw));
            let event: Value = serde_json::from_slice(&raw).unwrap();
            assert_eq!(event["check_config_sha256"], digest(&profile_bytes));
            assert_eq!(event["executables"], report["executables"]);
            assert_eq!(
                event["canonical_argv"],
                json!([
                    ".chrono-harness/bin/chrono-harness",
                    "check",
                    "--unit",
                    "ci"
                ])
            );
            assert_eq!(event["detection"], *detection);
            return Ok(event["executables"]["judge_sha256"].clone());
        }
        verify_preparation(&root, &request, &prepared, collect);
        let context = &prepared["context"];
        let raw: Vec<u8> = serde_json::from_value(context["raw"].clone()).unwrap();
        let round: Value = serde_json::from_slice(&raw).unwrap();
        assert_eq!(
            round,
            json!({"schema_version":2,"run_kind":"push","operation":"validate.delta",
            "base":BASE,"dev_tip":BASE,"candidate":CANDIDATE,"retained_inputs":PAIR})
        );
        assert_eq!(context["sha256"], digest(&raw));
        let saved_context = context["path"].as_str().unwrap();
        assert!(saved_context.starts_with(directory));
        assert_eq!(fs::read(root.join(saved_context)).unwrap(), raw);
        let evidence = &prepared["evidence"];
        let report_raw = fs::read(root.join(evidence["report_path"].as_str().unwrap())).unwrap();
        let report: Value = serde_json::from_slice(&report_raw).unwrap();
        assert_eq!(
            report["native_run"],
            json!({"repository":REPOSITORY,"job":if collect {"aggregate"}else{"unit_ci"},"run_id":RUN_ID,"run_attempt":if matches!(scenario, PushCase::Identity("reuse")){2}else{1}})
        );
        assert_eq!(evidence["report_sha256"], digest(&report_raw));
        assert_eq!(evidence["event"], "push");
        assert_eq!(evidence["source"], "push-before-after");
        let original = &evidence["payload"];
        let bytes = fs::read(root.join(original["path"].as_str().unwrap())).unwrap();
        assert_eq!(original["sha256"], digest(&bytes));
        assert_eq!(serde_json::from_slice::<Value>(&bytes).unwrap(), payload);
        assert_eq!(report["schema"], "chrono-ci-inputs/v1");
        assert_eq!(detection["schema"], "chrono-ci-detection/v2");
        for field in [
            "event",
            "source",
            "initial",
            "base",
            "candidate",
            "event_head",
        ] {
            assert_eq!(report[field], detection[field], "{field}");
        }
        assert_eq!(
            report["full_context"]["path"],
            format!("{directory}full.json")
        );
        assert_eq!(report["full_context"]["sha256"], context["sha256"]);
        assert_eq!(
            report["full_context"]["semantic_digest"],
            context["semantic_digest"]
        );
        assert_eq!(
            fs::read(root.join(report["full_context"]["path"].as_str().unwrap())).unwrap(),
            raw
        );
        assert_eq!(report["detection"], *detection);
        assert_eq!(
            fs::read(root.join(PAIR)).unwrap(),
            if collect {
                b"composed pair".as_slice()
            } else {
                b"unit pair".as_slice()
            }
        );
        if collect {
            let receipt =
                json!({"path":RECEIPT, "sha256":digest(&fs::read(root.join(RECEIPT)).unwrap())});
            assert_eq!(report["input_composition"], receipt);
            assert!(prepared["originals"].as_array().unwrap().contains(&receipt));
            let manifest: Value = serde_json::from_slice(
                &fs::read(root.join(".chrono-harness/state/collection/manifest.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(
                manifest,
                json!({"schema":"chrono-full-collection/v1","reports":[]})
            );
        }
        if let PushCase::Transfer(case) = scenario {
            transfer(&root, &command, request.clone(), case);
        }
        if matches!(scenario, PushCase::Unit) {
            production_bindings(&root, command);
            let pins = order.map(|id| json!({"id":id,"sha256":digest(id.as_bytes())}));
            assert_eq!(report["executables"]["judges"], json!(pins));
            assert_eq!(
                report["executables"]["judge_sha256"],
                digest(&serde_json::to_vec(&pins).unwrap())
            );
            // A matching scope reaches the dispatch check, a wrong scope must fail before it.
            let runner = ".chrono-harness/bin/chrono-harness";
            let mut full = full_config(directory);
            let argv = |value: &Value| {
                chrono_ci::full::argv(&serde_json::from_value(value.clone()).unwrap())
            };
            assert_eq!(argv(&full), [runner, "check"]);
            full["scope"] = json!({"kind":"collect","manifest":".chrono-harness/state/wire.json"});
            assert_eq!(argv(&full), [runner, "check", "--collect"]);
            for (unit, expected) in [
                ("second", "full native profile binding mismatch"),
                ("ci", "full native check requires exact context dispatch"),
            ] {
                full["scope"] = json!({"kind":"unit","unit":unit});
                assert_eq!(argv(&full), [runner, "check", "--unit", unit]);
                let bytes = serde_json::to_vec(&full).unwrap();
                publish(&root.join(PROVIDER), &bytes);
                let mut bound = request.clone();
                bound["native_artifacts"]["config_sha256"] = json!(digest(&bytes));
                let input = serde_json::to_vec(&bound).unwrap();
                publish(&root.join("expected-request"), &input);
                let mut stdin = tempfile::tempfile().unwrap();
                stdin.write_all(&input).unwrap();
                stdin.rewind().unwrap();
                let response = command("unit_ci")
                    .args([
                        "check-inputs",
                        "--config",
                        PROVIDER,
                        "--event-env",
                        "GITHUB_EVENT_NAME",
                        "--payload-env",
                        "GITHUB_EVENT_PATH",
                        "--revision-env",
                        "CHRONO_WORKFLOW_REVISION",
                    ])
                    .stdin(Stdio::from(stdin))
                    .output()
                    .unwrap();
                assert_eq!(response.status.code(), Some(1));
                assert!(response.stdout.is_empty());
                let error = String::from_utf8(response.stderr).unwrap();
                assert!(error.contains(expected), "{error}");
            }
        }
        Ok(round)
    }

    fn mock_event_git() {
        if Path::new("git-replies").is_file() && !Path::new("git-calls").exists() {
            return git_script();
        }
        for line in std::io::stdin().lock().lines() {
            let query: Value = serde_json::from_str(&line.unwrap()).unwrap();
            let value = match query["op"].as_str() {
                None => {
                    assert_eq!(query["mode"], "config");
                    assert!(matches!(query["config"].as_str(), Some(FACTS | PROFILE)));
                    assert_eq!(query["candidate"], CANDIDATE);
                    json!({"bound":true})
                }
                Some("registry-snapshot") => {
                    assert_eq!(query["endpoint"], "base");
                    json!({"effective_path":PROFILE,"values":{(PROFILE):configuration(true)}})
                }
                Some("head") => {
                    let changed = Path::new("preparation-called").is_file()
                        && env::var("MOCK_CASE").as_deref() == Ok("prepare-head-drift");
                    json!(if changed { BASE } else { CANDIDATE })
                }
                Some("check-reference") if Path::new("template-case").is_file() => {
                    assert_eq!(query["reference"], "refs/heads/dev");
                    Value::Null
                }
                Some("parents") if Path::new("template-case").is_file() => {
                    assert_eq!(query["commit"], CANDIDATE);
                    json!([])
                }
                Some("parents") if Path::new("target.json").is_file() => {
                    assert_eq!(query["commit"], CANDIDATE);
                    fs::write("read-parents", CANDIDATE).unwrap();
                    json!([BASE])
                }
                Some("parents") if Path::new("pull.json").is_file() => {
                    assert_eq!(query["commit"], CANDIDATE);
                    json!([BASE, HEAD])
                }
                Some("commit-available")
                    if query["commit"] == BASE && Path::new("template-case").is_file() =>
                {
                    template_step("available");
                    json!(
                        fs::read_to_string("template-case").unwrap() == "cached"
                            || Path::new("template-fetched").is_file()
                    )
                }
                Some("commit-available") => {
                    assert!(matches!(query["commit"].as_str(), Some(BASE | CANDIDATE)));
                    json!(true)
                }
                Some("resolve-commit")
                    if query["commit"] == BASE && Path::new("template-case").is_file() =>
                {
                    template_step("resolve");
                    json!(
                        if fs::read_to_string("template-case").unwrap() == "identity" {
                            FORK
                        } else {
                            BASE
                        }
                    )
                }
                Some("resolve-commit") => {
                    assert!(matches!(query["commit"].as_str(), Some(BASE | CANDIDATE)));
                    query["commit"].clone()
                }
                Some("verify-config") => {
                    assert_eq!(query["candidate"], CANDIDATE);
                    Value::Null
                }
                Some("show-text" | "blob-bytes") => {
                    let path = query["path"].as_str().unwrap();
                    assert!(matches!(
                        path,
                        PROVIDER
                            | PROFILE
                            | PREPARE
                            | WORKFLOW
                            | TEMPLATE_PROFILE
                            | ".github/workflows/actions.lock"
                    ));
                    let mut raw = fs::read(path).unwrap();
                    if path == PREPARE && env::var("MOCK_CASE").as_deref() == Ok("prepare-drift") {
                        raw.push(0);
                    }
                    let case = fs::read_to_string("fixed-case").ok();
                    if matches!(case.as_deref(), Some("revision-lock" | "revision-source"))
                        && query["op"] == "blob-bytes"
                    {
                        assert_eq!(path, LOCK);
                        let commit = query["commit"].as_str().unwrap();
                        assert!(matches!(commit, CANDIDATE | BASE));
                        let mut calls = fs::OpenOptions::new()
                            .create(true)
                            .append(true)
                            .open("fixed-blobs")
                            .unwrap();
                        writeln!(calls, "{commit} {path}").unwrap();
                        if commit == BASE && case.as_deref() == Some("revision-lock") {
                            *raw.last_mut().unwrap() ^= 1;
                        }
                    } else if query["commit"] == BASE && case.as_deref() == Some("revision-source")
                    {
                        assert_eq!(path, WORKFLOW);
                    } else {
                        assert_eq!(query["commit"], CANDIDATE);
                    }
                    if query["op"] == "show-text" {
                        if let Some(case) = case {
                            let mut calls = fs::OpenOptions::new()
                                .create(true)
                                .append(true)
                                .open("fixed-reads")
                                .unwrap();
                            writeln!(calls, "{path}").unwrap();
                            let mismatch = match case.as_str() {
                                "detector" => path == PROFILE,
                                "revision-source" => query["commit"] == BASE,
                                "revision" => {
                                    path == WORKFLOW
                                        && fs::read_to_string("fixed-reads")
                                            .unwrap()
                                            .lines()
                                            .filter(|p| *p == WORKFLOW)
                                            .count()
                                            == 2
                                }
                                "first" => matches!(path, PROVIDER | PROFILE),
                                "lock" => path == LOCK,
                                "workflow" => path == WORKFLOW,
                                "refused" if path == PROFILE => {
                                    println!("{}", json!({"Err":"candidate profile refused"}));
                                    continue;
                                }
                                _ => false,
                            };
                            if mismatch {
                                let mut changed = raw;
                                *changed.last_mut().unwrap() ^= 1;
                                println!("{}", json!({"Ok":String::from_utf8(changed).unwrap()}));
                                continue;
                            }
                        }
                        json!(String::from_utf8(raw).unwrap())
                    } else {
                        json!(raw)
                    }
                }
                Some("changed-paths") => {
                    assert_eq!(query["base"], BASE);
                    assert_eq!(query["candidate"], CANDIDATE);
                    json!(["src/lib.rs"])
                }
                Some("observation") => json!({"source":"mock-git"}),
                other => panic!("unexpected Git facts operation {other:?}: {query}"),
            };
            println!("{}", json!({"Ok":value}));
        }
    }

    fn check_selected_reply() {
        let mut cfg: Value =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        cfg["schema"] = json!("chrono-github-units/v2");
        cfg["collection"]["include_hidden_files"] = json!(true);
        cfg["job_gating"]["detector"]["evidence_directory"] = json!(DETECTOR);
        cfg["full_contexts"] = json!({"worktree_origin":{"retained_inputs":PAIR},
            "collection":".chrono-harness/state/collection/full.json","units":{"ci":".chrono-harness/state/ci/full.json"}});
        let config: chrono_ci::units::Config = serde_json::from_value(cfg).unwrap();
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let runner = root.join(&config.collection.runner);
        fs::create_dir_all(runner.parent().unwrap()).unwrap();
        symlink(env::current_exe().unwrap(), runner).unwrap();
        publish(
            &root.join(".github/workflows/actions.lock"),
            include_bytes!("fixtures/github-actions.lock"),
        );
        for (case, error) in [
            ("exit", "config refused\u{fffd}"),
            ("bad", "expected value at line 1 column 1"),
        ] {
            fs::write(root.join("config-reply"), case).unwrap();
            assert_eq!(
                chrono_ci::units::generate(&root, PROVIDER, &config, false),
                Err(error.to_owned()),
                "{case}"
            );
            assert!(!root.join(WORKFLOW).exists());
        }
        fs::write(root.join("config-reply"), "valid").unwrap();
        assert_eq!(
            chrono_ci::units::generate(&root, PROVIDER, &config, false),
            Ok(true)
        );
        assert!(root.join(WORKFLOW).is_file());
    }

    // A valid payload cannot override a failed process, even when it names the right commit.
    fn scoped_replies() {
        let inconsistent = "scoped execution status differs from its process";
        let different = "scoped process outcome differs from native unit";
        let receipt = "scoped receipt differs from the plan";
        let cardinality = "expected exactly one executed operation";
        let endpoint = "invalid scoped CI endpoint or run";
        let invalid = "invalid scoped unit or evidence directory";
        for (case, error) in [
            ("short-base", endpoint),
            ("short-candidate", endpoint),
            ("wrong-head", endpoint),
            ("wrong-base", endpoint),
            ("base-error", &format!("absent Git commit {BASE}")),
            ("empty-run", endpoint),
            ("bad-unit", invalid),
            ("empty-operation", invalid),
            ("outside", invalid),
            ("selection", "provided string was not `true` or `false`"),
            ("missing", "missing inherited variable OMITTED"),
            ("declared", "duplicated environment variable FIRST"),
            ("repeated", "duplicated environment variable SECOND"),
            ("environment", ""),
            ("head", "absent Git commit HEAD"),
            ("utf8", "invalid utf-8 sequence of 1 bytes from index 0"),
            ("plan", "prepare-scoped-plan-v1 exited exit status: 37"),
            ("malformed", "expected value at line 1 column 1"),
            ("identity", "check-scoped-plan-v1 exited exit status: 37"),
            ("execute", "execute-plan-v1 exited exit status: 37"),
            ("receipts", "check-plan-receipts-v1 exited exit status: 37"),
            ("selected", ""),
            ("skip", ""),
            ("absent", "missing executed rows"),
            ("empty", cardinality),
            ("duplicate", cardinality),
            ("no-exit", "missing process exit"),
            ("diagnostic", inconsistent),
            ("blocked", inconsistent),
            ("operation", inconsistent),
            ("wrong-result", inconsistent),
            ("plan-mismatch", receipt),
            ("receipt-operation", receipt),
            ("skip-selection", "unselected plan is not empty"),
            ("skip-operation", "unselected plan is not empty"),
            ("skip-status", different),
            ("wrong-status", different),
            ("wrong-unit", different),
            ("success", ""),
            ("write", "write check.json: "),
        ] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path().canonicalize().unwrap();
            for name in ["git", "chrono-judge-routes", "chrono-judge-projects"] {
                symlink(env::current_exe().unwrap(), root.join(name)).unwrap();
            }
            fs::write(root.join("contract"), b"operation").unwrap();
            let dir = ".chrono-harness/state/scoped";
            let mut reg = json!({"unit":"ci","operation":"probe","program":"tool","args":["check"],
                "version_args":["version"],"contract":"contract","evidence":dir,
                "timeout_seconds":5,"output_limit_bytes":100,"environment":{},"inherit":[]});
            match case {
                "bad-unit" => reg["unit"] = json!("with space"),
                "empty-operation" => reg["operation"] = json!(""),
                "outside" => reg["evidence"] = json!(".chrono-harness/stateful/scoped"),
                "missing" => {
                    reg["environment"] = json!({"OMITTED":"declared"});
                    reg["inherit"] = json!(["FIRST", "OMITTED", "FIRST"]);
                }
                "declared" => {
                    reg["environment"] = json!({"FIRST":"declared"});
                    reg["inherit"] = json!(["FIRST", "OMITTED"]);
                }
                "repeated" => reg["inherit"] = json!(["FIRST", "SECOND", "SECOND", "OMITTED"]),
                "environment" => {
                    reg["environment"] = json!({"FIXED":"原值"});
                    reg["inherit"] = json!(["SECOND", "FIRST"]);
                }
                _ => {}
            }
            fs::write(root.join("config"), reg.to_string()).unwrap();
            let (selected, status) = match case {
                "selection" | "outside" | "base-error" => ("TRUE", "success"),
                "skip-status" => ("false", "success"),
                _ if case.starts_with("skip") => ("false", "skipped"),
                "success" | "wrong-unit" | "wrong-status" => ("true", "success"),
                _ => ("true", "failure"),
            };
            let out = Command::new(env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(&root)
                .env_clear()
                .env("PATH", &root)
                .env("SCOPED_MOCK", case)
                .env("FIRST", "a=b")
                .env("SECOND", "")
                .args([
                    "compare-scoped-unit",
                    "config",
                    if case == "short-base" { "a" } else { BASE },
                    if case == "short-candidate" {
                        "b"
                    } else {
                        CANDIDATE
                    },
                    if case == "empty-run" { "" } else { "7" },
                    selected,
                    status,
                    if case == "wrong-unit" { "other" } else { "ci" },
                ])
                .output()
                .unwrap();
            if error.is_empty() {
                assert_eq!(
                    out.status.code(),
                    Some(0),
                    "{case}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                assert!(out.stderr.is_empty());
                assert_eq!(out.stdout, b"ci \"bound\"\n");
            } else {
                let expected = if case == "write" {
                    let file = root.join(dir).join("check.json");
                    assert!(file.is_dir());
                    format!("{error}{}", fs::write(file, []).unwrap_err())
                } else {
                    error.to_owned()
                };
                assert_eq!(
                    out.stderr,
                    format!("E_CI: {expected}\n").as_bytes(),
                    "{case}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!(out.status.code(), Some(1));
                assert!(out.stdout.is_empty());
            }
            let (steps, count) = match case {
                "short-base" | "short-candidate" => (0, 0),
                "head" | "utf8" | "wrong-head" => (1, 0),
                "wrong-base" | "base-error" | "empty-run" | "bad-unit" | "empty-operation"
                | "outside" | "selection" => (2, 0),
                "missing" | "declared" | "repeated" => (2, 1),
                "environment" => (6, 5),
                "plan" | "malformed" => (3, 1),
                "identity" => (4, 2),
                _ if case.starts_with("skip") => (4, 3),
                "execute" | "write" => (5, 3),
                "absent" | "empty" | "duplicate" | "no-exit" | "diagnostic" | "blocked"
                | "operation" | "wrong-result" => (5, 4),
                "receipts" => (6, 4),
                "selected" | "plan-mismatch" | "receipt-operation" | "wrong-status"
                | "wrong-unit" | "success" => (6, 5),
                _ => unreachable!(),
            };
            let calls = [
                "HEAD",
                "base",
                "prepare-scoped-plan-v1",
                "check-scoped-plan-v1",
                "execute-plan-v1",
                "check-plan-receipts-v1",
            ];
            if steps == 0 {
                assert!(!root.join("calls").exists());
            } else {
                assert_eq!(
                    fs::read_to_string(root.join("calls")).unwrap(),
                    calls[..steps].join("\n") + "\n",
                    "{case}"
                );
            }
            if count == 0 {
                assert!(!root.join(dir).exists());
            }
            if steps == 2 && count == 1 {
                let binding = json!({"base":BASE,"candidate":CANDIDATE,"unit":"ci","run":"7",
                    "contract_sha256":digest(b"operation")});
                fs::write(root.join("binding"), binding.to_string()).unwrap();
            }
            let files = [
                "binding.json",
                "plan.json",
                "identity.json",
                "check.json",
                "receipt-check.json",
            ];
            for (i, name) in files.iter().enumerate() {
                assert_eq!(
                    root.join(dir).join(name).is_file(),
                    i < count,
                    "{case}: {name}"
                );
                if i < count {
                    let source = ["binding", "plan", "identity", "execute", "receipts"][i];
                    assert_eq!(
                        fs::read(root.join(dir).join(name)).unwrap(),
                        fs::read(root.join(source)).unwrap(),
                        "{case}: retained {name}"
                    );
                }
            }
        }
    }

    fn scoped_mock(args: &[String], case: &str) {
        let mut calls = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open("calls")
            .unwrap();
        let root = env::current_dir().unwrap();
        if args[0] == "-C" {
            assert_eq!(env::args().next().unwrap(), "git");
            assert_eq!(args.len(), 6);
            assert_eq!(
                &args[..5],
                [
                    "-C",
                    root.to_str().unwrap(),
                    "rev-parse",
                    "--verify",
                    "--end-of-options"
                ]
            );
            let head = args[5] == "HEAD^{commit}";
            if !head {
                assert_eq!(args[5], format!("{BASE}^{{commit}}"));
            }
            writeln!(calls, "{}", if head { "HEAD" } else { "base" }).unwrap();
            if case == "utf8" {
                std::io::stdout().write_all(&[255]).unwrap();
            } else {
                let candidate = if head {
                    case != "wrong-head"
                } else {
                    case == "wrong-base"
                };
                println!(" {} ", if candidate { CANDIDATE } else { BASE });
            }
            if case == "head" || (case == "base-error" && !head) {
                std::process::exit(23);
            }
            return;
        }
        assert_eq!(args.len(), 1);
        let judge = if args[0] == "execute-plan-v1" {
            "chrono-judge-projects"
        } else {
            "chrono-judge-routes"
        };
        assert_eq!(
            env::args().next().unwrap(),
            root.join(judge).to_str().unwrap()
        );
        writeln!(calls, "{}", args[0]).unwrap();
        let request: Value = serde_json::from_reader(std::io::stdin()).unwrap();
        let binding = json!({"base":BASE,"candidate":CANDIDATE,"unit":"ci","run":"7","contract_sha256":digest(b"operation")});
        let mut plan = if case.starts_with("skip") {
            json!({"selected":{},"operations":[]})
        } else {
            json!({"selected":{"ci":true},"operations":["probe"]})
        };
        if case == "skip-selection" {
            plan["selected"] = json!({"ci":true});
        }
        if case == "skip-operation" {
            plan["operations"] = json!(["probe"]);
        }
        let success = matches!(case, "success" | "wrong-unit");
        let receipt = json!({"process":{"exit_code":if success { 0 } else { 19 }}});
        let (stage, mut reply) = match args[0].as_str() {
            "prepare-scoped-plan-v1" => {
                let selected = if case.starts_with("skip") {
                    json!([])
                } else {
                    json!(["ci"])
                };
                let environment = if case == "environment" {
                    json!({"FIXED":"原值","FIRST":"a=b","SECOND":""})
                } else {
                    json!({})
                };
                assert_eq!(
                    request,
                    json!({
                        "binding":binding, "report_path":".chrono-harness/state/scoped/check.json",
                        "graph":{
                            "selected":selected, "execute":{"ci":"probe"},
                            "plans":{"ci":{"operations":["probe"],"timeout_seconds":5,"output_limit_bytes":100}},
                            "methods":{"probe":[{"owner":"ci","operation":"probe","tool":"tool","argv":["check"]}]}
                        },
                        "declarations":[{"id":"tool","program":"tool","version_argv":["version"]}],
                        "environment":environment, "reused":{}, "scheduling":null
                    }),
                    "{case}"
                );
                fs::write("binding", binding.to_string()).unwrap();
                ("plan", plan)
            }
            "check-scoped-plan-v1" => {
                assert_eq!(
                    request,
                    json!({"plan":plan,"binding":binding,"report_path":".chrono-harness/state/scoped/check.json"})
                );
                ("identity", json!({"plan":"bound"}))
            }
            "execute-plan-v1" => {
                assert_eq!(request["plan"], plan);
                assert_eq!(
                    request["routes"]["executable"],
                    json!(root.join("chrono-judge-routes"))
                );
                (
                    "execute",
                    json!({"diagnostic_error":null,"results":{"executed":[{"operation":"probe","receipt":receipt}],
                    "blocked":[],"tests":{"ci":"failed"}}}),
                )
            }
            "check-plan-receipts-v1" => {
                assert_eq!(request, json!({"plan":plan,"receipts":{"probe":receipt}}));
                (
                    "receipts",
                    json!({"plan":"bound","operations":{"probe":null}}),
                )
            }
            _ => panic!("unexpected scoped command"),
        };
        if stage == "execute" {
            let rows = &mut reply["results"]["executed"];
            match case {
                "absent" => *rows = Value::Null,
                "empty" => *rows = json!([]),
                "duplicate" => *rows = json!([rows[0], rows[0]]),
                "no-exit" => rows[0]["receipt"]["process"]["exit_code"] = Value::Null,
                "diagnostic" => reply["diagnostic_error"] = json!("error"),
                "blocked" => reply["results"]["blocked"] = json!(["blocked"]),
                "operation" => rows[0]["operation"] = json!("other"),
                "success" | "wrong-unit" | "wrong-result" => {
                    reply["results"]["tests"]["ci"] = json!("passed");
                }
                "write" => {
                    fs::create_dir(".chrono-harness/state/scoped/check.json").unwrap();
                    reply = Value::Null;
                }
                _ => {}
            }
        } else if stage == "receipts" {
            match case {
                "plan-mismatch" => reply["plan"] = json!("other"),
                "receipt-operation" => reply["operations"] = json!({"other":null}),
                _ => {}
            }
        }
        fs::write(stage, reply.to_string()).unwrap();
        if case == "malformed" {
            println!("!");
        } else {
            println!("{reply}");
        }
        if case == stage {
            std::process::exit(37);
        }
    }

    const STANDALONE_PROFILE: &str = ".chrono-harness/ci/standalone.json";

    fn full_profile_precedes_lock_reads_and_output_publication() {
        const FULL_COLLECTION: &str = ".chrono-harness/state/collection/full.json";
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let mut config: Value =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        config["schema"] = json!("chrono-github-units/v2");
        config["standalone_profile"] = json!(STANDALONE_PROFILE);
        config["full_contexts"] = json!({
            "collection":FULL_COLLECTION,
            "units":{"ci":".chrono-harness/state/ci/full.json"}
        });
        let runner = root.join(config["collection"]["runner"].as_str().unwrap());
        fs::create_dir_all(runner.parent().unwrap()).unwrap();
        symlink(env::current_exe().unwrap(), runner).unwrap();
        publish(&root.join(PROVIDER), &serde_json::to_vec(&config).unwrap());
        // No lock exists during the failure cases. Reaching the lock would
        // replace the original rejection with a filesystem error.
        let create = || chrono_ci::generate(&root, PROVIDER, false);
        for (mode, expected, standalone_only) in [
            (
                "full-standalone-refused",
                "standalone profile refused",
                true,
            ),
            (
                "full-standalone-empty",
                "standalone branch inventory requires declared scoped units and an uploaded report",
                true,
            ),
            (
                "full-lexical",
                "invalid relative path: \".chrono-harness/state/ci/../bad\"",
                false,
            ),
            (
                "full-collection",
                "collection report collides with provider outputs",
                false,
            ),
            (
                "full-context",
                "full context overlaps check report publication",
                false,
            ),
        ] {
            publish(&root.join("profile-reply"), mode.as_bytes());
            assert_eq!(create(), Err(expected.into()), "{mode}");
            let reads = fs::read_to_string(root.join("profile-paths")).unwrap();
            let expected_reads = if standalone_only {
                vec![STANDALONE_PROFILE]
            } else {
                vec![STANDALONE_PROFILE, PROFILE]
            };
            assert_eq!(reads.lines().collect::<Vec<_>>(), expected_reads, "{mode}");
            assert!(!root.join(WORKFLOW).exists());
            fs::remove_file(root.join("profile-paths")).unwrap();
        }
        publish(&root.join("profile-reply"), b"full-ready");
        publish(
            &root.join(LOCK),
            include_bytes!("fixtures/github-actions.lock"),
        );
        assert_eq!(create(), Ok(true));
        let generated = fs::read_to_string(root.join(WORKFLOW)).unwrap();
        assert!(generated.contains("actions/checkout@v4.4.0"));
        assert!(generated.contains("actions/upload-artifact@v4.6.2"));
        assert_eq!(chrono_ci::generate(&root, PROVIDER, true), Ok(false));
        assert_eq!(fs::read_to_string(root.join(WORKFLOW)).unwrap(), generated);

        config["full_contexts"]["collection"] =
            json!(".chrono-harness/state/collection/event.json");
        config["gather"]["report_path"] = config["gather"]["manifest_path"].clone();
        publish(&root.join(PROVIDER), &serde_json::to_vec(&config).unwrap());
        fs::remove_file(root.join("profile-paths")).unwrap();
        assert_eq!(
            create(),
            Err("full context must be a separate declared upload input".into())
        );
        assert!(!root.join("profile-paths").exists());
        assert_eq!(fs::read_to_string(root.join(WORKFLOW)).unwrap(), generated);
    }

    fn log_profile_request(path: &str) {
        use std::io::Write;
        let mut log = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open("profile-paths")
            .unwrap();
        writeln!(log, "{path}").unwrap();
    }

    fn registered_profile_precedes_generation() {
        let mut config: chrono_ci::units::Config =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let runner = root.join(&config.collection.runner);
        fs::create_dir_all(runner.parent().unwrap()).unwrap();
        symlink(env::current_exe().unwrap(), runner).unwrap();
        config.standalone_profile = Some(STANDALONE_PROFILE.into());
        publish(&root.join("profile-reply"), b"two-profiles");
        let generate = || chrono_ci::units::generate(&root, PROVIDER, &config, false);
        let reads = || fs::read_to_string(root.join("profile-paths")).unwrap();
        assert_eq!(
            generate().unwrap_err(),
            "workflow units differ from check profile assignments"
        );
        assert_eq!(
            reads().lines().collect::<Vec<_>>(),
            [STANDALONE_PROFILE, PROFILE]
        );
        assert!(!root.join(WORKFLOW).exists());

        publish(&root.join("profile-reply"), b"registered-unit-context");
        fs::remove_file(root.join("profile-paths")).unwrap();
        assert_eq!(
            generate().unwrap_err(),
            "unit report must be uploaded and separate from context"
        );
        assert_eq!(
            reads().lines().collect::<Vec<_>>(),
            [STANDALONE_PROFILE, PROFILE]
        );
        assert!(!root.join(WORKFLOW).exists());

        publish(&root.join("profile-reply"), b"standalone-profile-refused");
        fs::remove_file(root.join("profile-paths")).unwrap();
        assert_eq!(generate().unwrap_err(), "standalone profile refused");
        assert_eq!(reads(), format!("{STANDALONE_PROFILE}\n"));
        assert!(!root.join(WORKFLOW).exists());
    }

    fn check_profile_reply() {
        let config: chrono_ci::units::Config =
            serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let runner = root.join(&config.collection.runner);
        fs::create_dir_all(runner.parent().unwrap()).unwrap();
        symlink(env::current_exe().unwrap(), runner).unwrap();
        publish(
            &root.join(".github/workflows/actions.lock"),
            include_bytes!("fixtures/github-actions.lock"),
        );
        for (case, expected) in [
            ("cut", "E_PROTOCOL: incomplete runner response"),
            ("empty", "E_PROTOCOL: incomplete runner response"),
            ("invalid", "E_PROTOCOL: expected value at line 1 column 1"),
            ("refuse", "profile denied"),
            ("close", "retained-artifacts-v1 exited exit status: 37"),
        ] {
            fs::write(root.join("profile-reply"), case).unwrap();
            let result = chrono_ci::units::generate(&root, PROVIDER, &config, false);
            assert_eq!(result, Err(expected.to_owned()), "{case}");
            assert!(!root.join(WORKFLOW).exists());
        }
        fs::write(root.join("profile-reply"), "accept").unwrap();
        let workflow = root.join(WORKFLOW);
        let generate = |verify| chrono_ci::units::generate(&root, PROVIDER, &config, verify);
        let drift = format!("generated unit workflow drift: {WORKFLOW}");
        assert_eq!(generate(true), Err(drift.clone()));
        assert!(!workflow.exists());
        assert_eq!(
            chrono_ci::units::generate(&root, PROVIDER, &config, false),
            Ok(true)
        );
        assert!(root.join(WORKFLOW).is_file());
        let original = fs::read(&workflow).unwrap();
        assert!(original.starts_with(b"# chrono-ci: owned github-job-gating/v1\n"));
        assert_eq!(generate(false), Ok(false));
        assert_eq!(generate(true), Ok(false));

        // Same bytes must not trigger a write. Force a real staging failure
        // only when an owned edit has actually selected the output.
        let occupied = workflow.with_file_name(format!(".chrono-ci-{}.tmp", std::process::id()));
        fs::write(&occupied, b"busy").unwrap();
        assert_eq!(generate(false), Ok(false));
        let edited = b"# chrono-ci: owned github-job-gating/v1\n# edited\n";
        fs::write(&workflow, edited).unwrap();
        assert_eq!(generate(true), Err(drift));
        let blocked = fs::File::create_new(&occupied).unwrap_err().to_string();
        assert_eq!(generate(false), Err(blocked));
        assert_eq!(fs::read(&occupied).unwrap(), b"busy");
        assert_eq!(fs::read(&workflow).unwrap(), edited);
        fs::remove_file(occupied).unwrap();
        assert_eq!(generate(false), Ok(true));
        assert_eq!(fs::read(&workflow).unwrap(), original);

        for (bytes, message) in [
            (b"\xff".as_slice(), "owned output is not UTF-8".to_owned()),
            (b"manual", format!("unowned workflow collision: {WORKFLOW}")),
        ] {
            fs::write(&workflow, bytes).unwrap();
            for verify in [false, true] {
                assert_eq!(generate(verify), Err(message.clone()));
                assert_eq!(fs::read(&workflow).unwrap(), bytes);
            }
        }

        // A manual file is already present. Size must fail before ownership.
        let mut large = config.clone();
        large.collection.name = "台".repeat(166_667);
        let rendered = chrono_ci::units::render_from(&large, PROVIDER, |_| {
            Ok(include_bytes!("fixtures/github-actions.lock").to_vec())
        })
        .unwrap();
        let size = rendered[WORKFLOW].len();
        assert!(size > 500_000 && rendered[WORKFLOW].chars().count() < 500_000);
        assert_eq!(
            chrono_ci::units::generate(&root, PROVIDER, &large, false),
            Err(format!(
                "GitHub workflow exceeds 500 KB: {WORKFLOW} ({size} bytes); split the registered workflow"
            ))
        );
        assert_eq!(fs::read(&workflow).unwrap(), b"manual");
    }

    fn scoped_check_profile() -> Value {
        json!({
            "schema":"chrono-ci-check/v3",
            "judge":{"program":"judge","timeout_seconds":60,"output_limit_bytes":4096},
            "units":{"ci":{"tests":["ci"],"report_path":".chrono-harness/state/ci/check.json"}},
            "report_path":".chrono-harness/state/collection/check.json","retained_reference":false
        })
    }

    fn profile_reply(args: &[String], case: &str) {
        let runner = env::current_dir()
            .unwrap()
            .join(".chrono-harness/bin/chrono-harness");
        assert_eq!(
            args,
            [
                "exec-with-descriptors-v1",
                runner.to_str().unwrap(),
                "retained-artifacts-v1"
            ]
        );
        let mut input = std::io::stdin().lock();
        let mut request = String::new();
        input.read_line(&mut request).unwrap();
        assert!(request.ends_with('\n'));

        if case.starts_with("full-") {
            assert_eq!(
                serde_json::from_str::<Value>(&request).unwrap(),
                json!({"operation":"scoped-check-profile","path":STANDALONE_PROFILE})
            );
            log_profile_request(STANDALONE_PROFILE);
            let mut profile = scoped_check_profile();
            match case {
                "full-standalone-refused" => {
                    println!("{}", json!({"Err":"standalone profile refused"}));
                }
                "full-standalone-empty" => {
                    profile["units"] = json!({});
                    println!("{}", json!({"Ok":profile}));
                }
                _ => println!("{}", json!({"Ok":profile})),
            }
            assert_eq!(input.read_line(&mut request).unwrap(), 0);
            return;
        }

        if matches!(
            case,
            "two-profiles" | "registered-unit-context" | "standalone-profile-refused"
        ) {
            let request_json: Value = serde_json::from_str(&request).unwrap();
            let path = request_json["path"].as_str().unwrap();
            assert_eq!(
                request_json,
                json!({"operation":"scoped-check-profile","path":path})
            );
            assert!(matches!(path, STANDALONE_PROFILE | PROFILE), "{path}");
            use std::io::Write;
            let mut states = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open("profile-paths")
                .unwrap();
            writeln!(states, "{path}").unwrap();
            if case == "standalone-profile-refused" {
                assert_eq!(path, STANDALONE_PROFILE);
                println!("{}", json!({"Err":"standalone profile refused"}));
            } else {
                let mut profile = scoped_check_profile();
                if path == PROFILE && case == "two-profiles" {
                    let units = profile["units"].as_object_mut().unwrap();
                    let original = units.remove("ci").unwrap();
                    units.insert("other".into(), original);
                }
                if path == PROFILE && case == "registered-unit-context" {
                    profile["units"]["ci"]["report_path"] =
                        json!(".chrono-harness/state/ci/event.json");
                }
                println!("{}", json!({"Ok":profile}));
            }
            assert_eq!(input.read_line(&mut request).unwrap(), 0);
            return;
        }
        assert_eq!(
            serde_json::from_str::<Value>(&request).unwrap(),
            json!({"operation":"scoped-check-profile","path":PROFILE})
        );
        let profile = json!({"Ok":scoped_check_profile()});
        match case {
            "empty" => return,
            "cut" => {
                print!("{profile}");
                std::io::stdout().flush().unwrap();
                return;
            }
            "invalid" => println!("!"),
            "refuse" => println!(r#"{{"Err":"profile denied"}}"#),
            "accept" | "close" => println!("{profile}"),
            _ => panic!("unexpected profile fixture"),
        }
        assert_eq!(input.read_line(&mut request).unwrap(), 0);
        if case != "accept" {
            std::process::exit(37);
        }
    }

    pub fn run() {
        let args: Vec<String> = env::args().skip(1).collect();
        if let Ok(case) = env::var("SCOPED_MOCK") {
            return scoped_mock(&args, &case);
        }
        match args.first().map(String::as_str) {
            Some("rev-parse" | "fetch") if Path::new("template-case").is_file() => {
                template_git(&args)
            }
            Some("exec-with-descriptors-v1") => match args[2].as_str() {
                "git-facts-v1" => mock_event_git(),
                "selected-host-config-v1" => selected_config(),
                "judge-evidence-v1" => {
                    let fault = fs::read_to_string("judge-fault").unwrap_or_default();
                    let mut validated = false;
                    for request in std::io::stdin().lock().lines() {
                        let query: Value = serde_json::from_str(&request.unwrap()).unwrap();
                        let result = match query["operation"].as_str() {
                            Some("full-execution-units") => {
                                query["profile"]["execution_units"].clone()
                            }
                            Some("collection-paths") if Path::new("local-collect").is_file() => {
                                assert_eq!(
                                    query,
                                    json!({"operation":"collection-paths","manifest":LOCAL_MANIFEST,
                                    "report":".chrono-harness/state/collection/check.json","units":[LOCAL_UNIT_REPORT]})
                                );
                                assert!(!Path::new(LOCAL_MANIFEST).exists());
                                publish(Path::new("local-paths-checked"), b"checked");
                                if fs::read_to_string("local-collect").unwrap() == "paths-refused" {
                                    println!(
                                        "{}",
                                        json!({"Err":"local judge refused collection paths"})
                                    );
                                    continue;
                                }
                                Value::Null
                            }
                            Some("validate-schedule") => {
                                assert_eq!(query["bindings"].as_array().unwrap().len(), 7);
                                validated = true;
                                fs::write("judge-calls", format!("{query}\n")).unwrap();
                                if fault == "validate" {
                                    println!("{}", json!({"Err":"judge refused validate"}));
                                    continue;
                                }
                                Value::Null
                            }
                            Some("bound-judge-path") => {
                                assert!(validated);
                                let mut log = fs::OpenOptions::new()
                                    .append(true)
                                    .open("judge-calls")
                                    .unwrap();
                                writeln!(log, "{query}").unwrap();
                                if fault == "filemap" && query["binding"]["id"] == "filemap" {
                                    println!("{}", json!({"Err":"judge refused filemap"}));
                                    continue;
                                }
                                query["binding"]["executable"].clone()
                            }
                            Some("credential-environment") => {
                                let case = env::var("MOCK_CASE").unwrap_or_default();
                                let base = env::current_dir().unwrap().ends_with("checkout");
                                if case.starts_with("keys-") {
                                    assert_eq!(
                                        query,
                                        json!({"operation":"credential-environment","config":configuration(base)})
                                    );
                                    if case == "keys-skip" || (case == "keys-both" && base) {
                                        println!("{}", json!({"Err":"credential query refused"}));
                                        std::io::stdout().flush().unwrap();
                                        std::process::exit(39);
                                    }
                                    if case == "keys-close" {
                                        println!("{}", json!({"Ok":["OTHER_SECRET"]}));
                                        std::io::stdout().flush().unwrap();
                                        std::process::exit(39);
                                    }
                                }
                                if env::current_dir().unwrap().ends_with("checkout") {
                                    json!(["OTHER_SECRET", "BASE_SECRET"])
                                } else {
                                    json!(["OTHER_SECRET"])
                                }
                            }
                            other => panic!("unexpected judge operation {other:?}"),
                        };
                        println!("{}", json!({"Ok":result}));
                    }
                    if validated && !fault.is_empty() {
                        std::process::exit(39);
                    }
                }
                "retained-artifacts-v1" if Path::new("native-report-command").is_file() => {
                    assert!(args[1].ends_with(".chrono-harness/bin/report-runner"));
                    let mut reader = std::io::stdin().lock();
                    let mut line = String::new();
                    reader.read_line(&mut line).unwrap();
                    let request: Value = serde_json::from_str(&line).unwrap();
                    let response = match request["operation"].as_str() {
                        Some("scoped-check-profile") => {
                            assert_eq!(
                                request,
                                json!({"operation":"scoped-check-profile","path":".chrono-harness/config.json"})
                            );
                            json!({"report_path":".chrono-harness/state/check.json","retained_reference":false})
                        }
                        Some("read-bounded-text") => {
                            assert_eq!(
                                request,
                                json!({"operation":"read-bounded-text","path":".chrono-harness/state/check.json","limit":67108864u64})
                            );
                            json!(json!({"schema":"chrono-check-report/v1",
                                "request":{"base":"different-base","candidate":"different-candidate","request_id":"id"},
                                "judge":{"exit_code":0,"failure":null,"owned_work_joined":true},
                                "publication":{"exit_code":0},"response":{"request_id":"id","status":"passed"}}).to_string())
                        }
                        other => panic!("unexpected report request {other:?}"),
                    };
                    println!("{}", json!({"Ok":response}));
                    line.clear();
                    assert_eq!(reader.read_line(&mut line).unwrap(), 0);
                }
                "retained-artifacts-v1" => {
                    if let Ok(case) = fs::read_to_string("profile-reply") {
                        return profile_reply(&args, &case);
                    }
                    let fault = fs::read_to_string("storage-fault").unwrap_or_default();
                    let case = env::var("MOCK_CASE").unwrap_or_default();
                    if fs::read_to_string("transfer-case")
                        .is_ok_and(|transfer| transfer == "managed-gather")
                    {
                        let mut history = fs::OpenOptions::new()
                            .append(true)
                            .create(true)
                            .open("gather-sessions")
                            .unwrap();
                        writeln!(history, "{}", std::process::id()).unwrap();
                    }
                    let mut inventory_log = (case == "inventory")
                        .then(|| fs::File::create("inventory-storage").unwrap());
                    let mut log = case.starts_with("collection").then(|| {
                        fs::OpenOptions::new()
                            .create(true)
                            .append(true)
                            .open("retention.log")
                            .unwrap()
                    });
                    let mut preparing = false;
                    for line in std::io::stdin().lock().lines() {
                        let q: Value = serde_json::from_str(&line.unwrap()).unwrap();
                        let op = q["operation"].as_str().unwrap();
                        if let Ok(transfer) = fs::read_to_string("transfer-case") {
                            if matches!(
                                transfer.as_str(),
                                "adoption-false" | "reference-refused" | "settle-refused"
                            ) {
                                let kind = q["action"]["kind"].as_str().unwrap_or_default();
                                if op == "inventory"
                                    || matches!(kind, "retain-diagnostic" | "reference" | "settle")
                                {
                                    let mut history = fs::OpenOptions::new()
                                        .append(true)
                                        .create(true)
                                        .open("gather-storage")
                                        .unwrap();
                                    writeln!(history, "{q}").unwrap();
                                    if op == "inventory" && transfer == "adoption-false" {
                                        assert_eq!(
                                            q["fact"],
                                            json!({"action":"adoption","producers":["check-original"]})
                                        );
                                        println!("{}", json!({"Ok":false}));
                                        continue;
                                    }
                                    if transfer == format!("{kind}-refused") {
                                        println!(
                                            "{}",
                                            json!({"Err":format!("storage rejected gather {kind}")})
                                        );
                                        continue;
                                    }
                                }
                            }
                        }
                        if op != "scoped-descriptors" {
                            if let Some(log) = &mut inventory_log {
                                let action = if op == "publication" {
                                    q["action"]["kind"].as_str().unwrap()
                                } else {
                                    op
                                };
                                writeln!(log, "{action}").unwrap();
                            }
                        }
                        if op == "validate-preparation-request" {
                            let expected: Value =
                                serde_json::from_slice(&fs::read("expected-request").unwrap())
                                    .unwrap();
                            assert_eq!(q["request"], expected);
                            assert_eq!(
                                expected["host_root"],
                                env::current_dir().unwrap().to_str().unwrap()
                            );
                            if fault == "validate-preparation-request" {
                                assert_eq!(
                                    Path::new(&args[1]),
                                    env::current_dir()
                                        .unwrap()
                                        .join(".chrono-harness/bin/alternate")
                                );
                            }
                            preparing = true;
                        }
                        if preparing {
                            let step = match op {
                                "verify-original" if q["original"]["path"] == RECEIPT => {
                                    "verify-composition"
                                }
                                "retain-original-text" => q["prefix"].as_str().unwrap(),
                                _ => op,
                            };
                            if !fault.is_empty() || Path::new("rewrite-context").exists() {
                                let mut history = fs::OpenOptions::new()
                                    .create(true)
                                    .append(true)
                                    .open("calls")
                                    .unwrap();
                                writeln!(history, "{step}").unwrap();
                            }
                            if op == "validate-preparation-result" {
                                publish(
                                    Path::new("validated-result"),
                                    &serde_json::to_vec(&q).unwrap(),
                                );
                            }
                            if fault == step {
                                println!("{}", json!({"Err":format!("storage refused {step}")}));
                                continue;
                            }
                        }
                        let result = match q["operation"].as_str() {
                            Some("retain-original-text") => {
                                if let Some(log) = &mut log {
                                    writeln!(log, "{op}").unwrap();
                                    assert_eq!(q["directory"], format!("{AGGREGATE_OUT}/"));
                                    assert_eq!(q["prefix"], "native-collection-inputs");
                                    assert_eq!(
                                        q["text"].as_str().unwrap().as_bytes(),
                                        fs::read(PAIR).unwrap()
                                    );
                                    if case == "collection-refuse" {
                                        println!(
                                            "{}",
                                            json!({"Err":"storage rejected collection"})
                                        );
                                        continue;
                                    }
                                }
                                let bytes = q["text"].as_str().unwrap().as_bytes();
                                let sha = digest(bytes);
                                let path = format!(
                                    "{}{}-{sha}.json",
                                    q["directory"].as_str().unwrap(),
                                    q["prefix"].as_str().unwrap()
                                );
                                publish(Path::new(&path), bytes);
                                json!({"path":path,"sha256":sha})
                            }
                            Some("scoped-check-profile")
                                if Path::new("expected-schedule").is_file() =>
                            {
                                assert_eq!(
                                    q,
                                    json!({"operation":"scoped-check-profile","path":PROFILE})
                                );
                                let p: Value =
                                    serde_json::from_slice(&fs::read(PROFILE).unwrap()).unwrap();
                                json!({"schema":p["schema"],"judge":p["judge"],"units":p["policy"]["units"],
                                    "report_path":p["report_path"],"retained_reference":false})
                            }
                            Some("scoped-check-profile")
                                if Path::new("template-case").is_file() =>
                            {
                                assert_eq!(q["path"], TEMPLATE_PROFILE);
                                scoped_check_profile()
                            }
                            Some("scoped-check-profile") if Path::new("target.json").is_file() => {
                                assert_eq!(
                                    q,
                                    json!({"operation":"scoped-check-profile","path":".chrono-harness/ci/promotion.json"})
                                );
                                scoped_check_profile()
                            }
                            Some("scoped-descriptors")
                                if Path::new("transfer-descriptors").is_file() =>
                            {
                                send_descriptor_batch(
                                    q["offset"].as_u64().unwrap().try_into().unwrap(),
                                    &fs::read_to_string("transfer-descriptors").unwrap(),
                                );
                                continue;
                            }
                            Some("scoped-descriptors") => json!(0),
                            Some("accepts") if case == "inventory" => {
                                assert_eq!(
                                    q,
                                    json!({"operation":"accepts","producer":"check-original","path":"reports-"})
                                );
                                json!(matches!(
                                    env::var("INVENTORY_CASE").unwrap().as_str(),
                                    "managed"
                                        | "refused"
                                        | "operation-write-refused"
                                        | "receipt-refused"
                                        | "bad-path"
                                        | "reserved-link"
                                        | "group-omission"
                                        | "report-refused"
                                        | "not-adopted"
                                        | "complete-refused"
                                        | "retain-refused"
                                ))
                            }
                            Some("inventory") => {
                                assert_eq!(q["fact"]["action"], "adoption");
                                Value::Null
                            }
                            Some("validate-preparation-request")
                                if Path::new("local-collect").is_file() =>
                            {
                                assert_eq!(q["request"]["source"], "local");
                                assert_eq!(q["request"]["selection"], json!({"kind":"collect"}));
                                assert_eq!(q["request"]["prepared"]["candidate"], CANDIDATE);
                                json!(format!("{AGGREGATE_OUT}/"))
                            }
                            Some("bounded-file-sha256") if Path::new("local-collect").is_file() => {
                                let expected = json!({"operation":"bounded-file-sha256",
                                    "path":LOCAL_UNIT_REPORT,"limit":LOCAL_REPORT_BYTES});
                                if q != expected {
                                    println!(
                                        "{}",
                                        json!({"Err": format!("local report call differs: expected {expected}; received {q}")})
                                    );
                                    continue;
                                }
                                assert!(!Path::new(LOCAL_MANIFEST).exists());
                                publish(
                                    Path::new("local-report-read"),
                                    LOCAL_UNIT_REPORT.as_bytes(),
                                );
                                if fs::read_to_string("local-collect").unwrap() == "bounded-refused"
                                {
                                    println!("{}", json!({"Err":"local storage refused report"}));
                                    continue;
                                }
                                json!(digest(&fs::read(LOCAL_UNIT_REPORT).unwrap()))
                            }
                            Some("validate-preparation-request") => {
                                assert_eq!(q["request"]["source"], "ci");
                                if Path::new("replacement-config").is_file() {
                                    fs::copy("replacement-config", PROVIDER).unwrap();
                                }
                                json!(format!(
                                    "{}preparation/",
                                    q["request"]["native_artifacts"]["directory"]
                                        .as_str()
                                        .unwrap()
                                ))
                            }
                            Some("validate-preparation-result") => {
                                if matches!(
                                    fs::read_to_string("template-case").as_deref(),
                                    Ok("absent"
                                        | "early-birth"
                                        | "wrong-commit"
                                        | "two-runs"
                                        | "duplicate-step"
                                        | "wrong-job"
                                        | "running-step")
                                ) {
                                    assert!(q["result"]["base"].is_null());
                                } else {
                                    assert_eq!(q["result"]["base"], BASE);
                                }
                                assert_eq!(q["result"]["candidate"], CANDIDATE);
                                Value::Null
                            }
                            Some("identify-original") => {
                                let path = q["path"].as_str().unwrap();
                                json!({"path":path,"sha256":digest(&fs::read(path).unwrap())})
                            }
                            Some("verify-original") => {
                                let o = &q["original"];
                                assert_eq!(
                                    o["sha256"],
                                    digest(&fs::read(o["path"].as_str().unwrap()).unwrap())
                                );
                                Value::Null
                            }
                            Some("read-bounded-text") => {
                                if Path::new("exact-detector-read").is_file() {
                                    let expected = json!({
                                        "operation":"read-bounded-text",
                                        "path":".chrono-harness/state/collection/downloads/gather-fixture/detect/41/1/native-inputs/manifest.json",
                                        "limit":DETECTOR_READ_LIMIT
                                    });
                                    let error = if q == expected {
                                        "storage refused detector manifest"
                                    } else {
                                        "detector path or limit differs"
                                    };
                                    println!("{}", json!({"Err":error}));
                                    continue;
                                }
                                let bytes =
                                    fs::read_to_string(q["path"].as_str().unwrap()).unwrap();
                                assert!(bytes.len() as u64 <= q["limit"].as_u64().unwrap());
                                json!(bytes)
                            }
                            Some("publication") if case == "inventory" => {
                                let a = &q["action"];
                                let dir = "reports-owned";
                                let inventory_case = env::var("INVENTORY_CASE").unwrap();
                                match a["kind"].as_str() {
                                    Some("create") => {
                                        assert_eq!(a["parent"], "");
                                        assert_eq!(a["prefix"], "reports-");
                                        assert_eq!(a["producer"], "check-original");
                                        assert_eq!(
                                            a["outcome"],
                                            json!({"kind":"test-inventory","project":"ci","status":"running"})
                                        );
                                        if inventory_case == "not-adopted" {
                                            println!(
                                                "{}",
                                                json!({"Ok":{"path":dir,"adopted":false}})
                                            );
                                            continue;
                                        }
                                        fs::create_dir_all(dir).unwrap();
                                        json!({"path":dir,"adopted":true})
                                    }
                                    Some("reserve-write") => {
                                        assert_eq!(a["path"], dir);
                                        let name = a["name"].as_str().unwrap();
                                        let mut log = fs::OpenOptions::new()
                                            .create(true)
                                            .append(true)
                                            .open("writes")
                                            .unwrap();
                                        writeln!(log, "{name}").unwrap();
                                        if inventory_case == "reserved-link" && name == "all.stdout"
                                        {
                                            assert_eq!(a["length"], INVENTORY_LISTING.len());
                                            let root = env::current_dir().unwrap();
                                            let reserved = root.join("reserved-link");
                                            symlink(root.join("never-written"), &reserved).unwrap();
                                            println!("{}", json!({"Ok":reserved}));
                                            continue;
                                        }
                                        if env::var("INVENTORY_CASE").unwrap() == "receipt-refused"
                                            && name == "receipts.json"
                                        {
                                            println!("{}", json!({"Err":"receipt refused"}));
                                            continue;
                                        }
                                        if matches!(
                                            env::var("INVENTORY_CASE").unwrap().as_str(),
                                            "group-omission" | "report-refused"
                                        ) && name == "inventory.json"
                                        {
                                            println!(
                                                "{}",
                                                json!({"Err":"inventory report refused"})
                                            );
                                            continue;
                                        }
                                        if matches!(
                                            env::var("INVENTORY_CASE").unwrap().as_str(),
                                            "refused" | "operation-write-refused"
                                        ) && name == "all.stderr"
                                        {
                                            println!("{}", json!({"Err":"write refused"}));
                                            continue;
                                        }
                                        json!(env::current_dir().unwrap().join(dir).join(name))
                                    }
                                    Some("complete") => {
                                        assert_eq!(a["path"], dir);
                                        assert_eq!(a["seal"], true);
                                        assert_eq!(a["outcome"]["kind"], "test-inventory");
                                        assert_eq!(a["outcome"]["project"], "ci");
                                        if inventory_case == "complete-refused" {
                                            assert_eq!(a["outcome"]["status"], "failed");
                                            println!("{}", json!({"Err":"complete refused"}));
                                            continue;
                                        }
                                        fs::write(
                                            "sealed",
                                            a["outcome"]["status"].as_str().unwrap(),
                                        )
                                        .unwrap();
                                        Value::Null
                                    }
                                    Some("retain-diagnostic") => {
                                        assert_eq!(a["path"], dir);
                                        assert!(Path::new("sealed").exists());
                                        if inventory_case == "retain-refused" {
                                            println!("{}", json!({"Err":"retain refused"}));
                                            continue;
                                        }
                                        Value::Null
                                    }
                                    _ => panic!("unexpected inventory publication {a}"),
                                }
                            }
                            Some("publication") => match q["action"]["kind"].as_str() {
                                Some("create") => {
                                    let mut dir = format!(
                                        "{}/gather-fixture",
                                        q["action"]["parent"].as_str().unwrap()
                                    );
                                    if fs::read_to_string("transfer-case")
                                        .is_ok_and(|c| multi_transfer(&c))
                                    {
                                        let artifact =
                                            q["action"]["outcome"]["artifact"].as_str().unwrap();
                                        dir.push_str(match artifact {
                                            UPLOAD => "-ci",
                                            SECOND_UPLOAD => "-zz",
                                            _ => panic!("unexpected artifact {artifact}"),
                                        });
                                    }
                                    fs::create_dir_all(&dir).unwrap();
                                    let adopted = fs::read_to_string("transfer-case")
                                        .is_ok_and(|c| c == "managed-gather");
                                    json!({"path":dir,"adopted":adopted})
                                }
                                Some("create-member" | "complete") => {
                                    assert_eq!(
                                        fs::read_to_string("transfer-case").unwrap(),
                                        "managed-gather"
                                    );
                                    let a = &q["action"];
                                    let mut history = fs::OpenOptions::new()
                                        .append(true)
                                        .create(true)
                                        .open("gather-storage")
                                        .unwrap();
                                    writeln!(history, "{a}").unwrap();
                                    if a["kind"] == "create-member" {
                                        fs::create_dir_all(
                                            Path::new(a["path"].as_str().unwrap())
                                                .join(a["name"].as_str().unwrap()),
                                        )
                                        .unwrap();
                                    }
                                    Value::Null
                                }
                                Some("retain-diagnostic" | "reference" | "settle") => {
                                    if fs::read_to_string("transfer-case")
                                        .is_ok_and(|c| multi_transfer(&c))
                                    {
                                        let mut log = fs::OpenOptions::new()
                                            .append(true)
                                            .create(true)
                                            .open("multi-retention")
                                            .unwrap();
                                        writeln!(log, "{}", q["action"]).unwrap();
                                    }
                                    Value::Null
                                }
                                other => panic!("unexpected publication operation {other:?}"),
                            },
                            other => panic!("unexpected retained artifact operation {other:?}"),
                        };
                        println!("{}", json!({"Ok":result}));
                    }
                    if let Some(log) = &mut log {
                        writeln!(log, "eof").unwrap();
                        if matches!(case.as_str(), "collection-close" | "collection-refuse") {
                            std::process::exit(37);
                        }
                    }
                    if preparing && (fault == "close" || fault == "validate-preparation-result") {
                        std::process::exit(37);
                    }
                }
                "observed-command-v1" => mock_observed(),
                other => panic!("unexpected runner operation {other}"),
            },
            Some("retained-artifacts-v1") if args.len() == 1 => traced_report_runner(),
            Some("case") => run_case(&args[1]),
            None => {
                inventory_listing();
                check_generated_profiles();
                full_initialization_preflights_collection_and_preserves_adopted_config();
                check_short_inputs();
                check_selected_preparation();
                for case in [
                    "missing",
                    "observation",
                    "reprobe-error",
                    "fetch-error",
                    "probe-error",
                    "bad-probe",
                    "resolve-error",
                    "mismatch",
                    "resolved",
                    "integration-create",
                    "integration-update",
                    "integration-pr",
                    "remote-repeat",
                    "remote-valid",
                    "remote-alias",
                    "remote-bad",
                    "remote-extra",
                    "remote-empty",
                    "remote-error",
                    "remote-check",
                    "full-observation",
                    "full-miss",
                    "push-short",
                    "push-undeclared",
                    "push-missing-ref",
                    "push-deleted",
                    "push-invalid-candidate",
                    "push-unbound-config",
                    "remote-default-empty",
                    "remote-64",
                    "remote-prefix",
                    "remote-update",
                    "remote-ref-error",
                    "full-present",
                    "full-order",
                ] {
                    check_native_inputs(PushCase::Git(case)).unwrap();
                }
                check_profile_reply();
                registered_profile_precedes_generation();
                full_profile_precedes_lock_reads_and_output_publication();
                local_collection_handoff();
                scoped_replies();
                check_selected_reply();
                runner_lookup();
                trace_replies();
                registered_workflow();
                for case in [
                    "detector",
                    "revision",
                    "revision-lock",
                    "revision-source",
                    "host_config",
                    "profile",
                    "first",
                    "workflow",
                    "refused",
                    "lock",
                ] {
                    check_native_inputs(PushCase::Fixed(case)).unwrap_err();
                }
                check_native_inputs(PushCase::Identity("reuse")).unwrap();
                for case in [
                    "zero",
                    "zero-only",
                    "future",
                    "foreign",
                    "run",
                    "unknown",
                    "duplicate",
                    "invalid-base",
                    "schema",
                    "event",
                    "event_sha256",
                    "workflow_source_revision",
                    "candidate",
                    "event_head",
                    "provider_sha256",
                    "workflow_sha256",
                    "check_config_sha256",
                    "unit-job",
                    "aggregate-job",
                ] {
                    check_native_inputs(PushCase::Identity(case)).unwrap_err();
                }
                check_native_inputs(PushCase::DetectorDrift).unwrap_err();
                for case in ["identity", "paths", "unit"] {
                    check_native_inputs(PushCase::DetectorAdmission(case)).unwrap_err();
                }
                for mode in ["retain", "append"] {
                    check_native_inputs(PushCase::DetectorWrite(mode)).unwrap_err();
                }
                for mode in ["absent", "invalid", "payload-first"] {
                    check_native_inputs(PushCase::NativeEnvironment(mode)).unwrap_err();
                }
                check_native_inputs(PushCase::NativeEnvironment("alias")).unwrap();
                check_native_inputs(PushCase::UnitDrift).unwrap_err();
                check_native_inputs(PushCase::BadCollectionUpload).unwrap_err();
                for (raw, error) in [
                    (None, "aggregate needs missing"),
                    (Some("!"), "expected value at line 1 column 1"),
                    (
                        Some(r#"{"detect":{"result":"failure"}}"#),
                        "change detection did not succeed",
                    ),
                    (
                        Some(r#"{"detect":{"result":true}}"#),
                        "change detection did not succeed",
                    ),
                ] {
                    check_native_inputs(PushCase::Needs(raw, error)).unwrap_err();
                }
                check_native_inputs(PushCase::Bare).unwrap_err();
                check_native_inputs(PushCase::UnitWithoutNeeds).unwrap();
                check_native_inputs(PushCase::MissingUnit).unwrap_err();
                for field in ["config_path", "config_sha256", "directory"] {
                    check_native_inputs(PushCase::BadUpload(field)).unwrap_err();
                }
                for case in [
                    "carried",
                    "stale",
                    "first",
                    "missing",
                    "future",
                    "context",
                    "report",
                    "retry-success",
                    "retry-denied",
                    "retry-exhausted",
                    "adoption-false",
                    "reference-refused",
                    "settle-refused",
                    "descriptor-complete",
                    "descriptor-short",
                    "descriptor-truncated",
                    "descriptor-overflow",
                    "descriptor-marker",
                    "descriptor-empty-prefix",
                    "descriptor-nonutf-prefix",
                    "managed-gather",
                    "multi-producer",
                    "multi-context",
                    "multi-report",
                    "transport-path",
                    "transport-missing",
                ] {
                    check_native_inputs(PushCase::Transfer(case)).unwrap();
                }
                let unit = check_native_inputs(PushCase::Unit).unwrap();
                for fault in ["validate", "filemap", "close"] {
                    check_native_inputs(PushCase::Judge(fault)).unwrap_err();
                }
                assert_eq!(check_native_inputs(PushCase::Collect).unwrap(), unit);
                for op in [
                    "validate-preparation-request",
                    "native-context",
                    "identify-original",
                    "verify-original",
                    "verify-composition",
                    "validate-preparation-result",
                    "close",
                ] {
                    check_native_inputs(PushCase::Storage(op)).unwrap_err();
                }
                let identity = "artifact missing/ambiguous/expired or run/source binding differs";
                let job = "latest registered job execution did not uniquely succeed";
                let parent = "parent run/repository/event/source/attempt mismatch";
                for (case, requests, expected) in [
                    ("read-error", 1, TRANSPORT_ERROR),
                    ("owner-error", 1, TRANSPORT_ERROR),
                    ("short-out", 1, TRANSPORT_ERROR),
                    ("short-err", 1, TRANSPORT_ERROR),
                    ("nonzero", 1, TRANSPORT_ERROR),
                    ("combined", 1, TRANSPORT_ERROR),
                    ("expired", 3, identity),
                    ("artifact-run", 3, identity),
                    ("artifact-head", 3, identity),
                    ("zero-id", 3, "artifact ID missing"),
                    (
                        "url",
                        3,
                        "artifact archive endpoint differs from selected ID",
                    ),
                    ("parent-attempt", 1, parent),
                    ("parent-repo", 1, parent),
                    ("job-missing", 2, "registered job API execution missing"),
                    ("jobs-shape", 2, "job list missing"),
                    ("job-tie", 2, job),
                    ("job-head", 2, job),
                    ("newer-failure", 2, job),
                    ("duplicate", 3, identity),
                    ("artifact-shape", 3, "artifact metadata list missing"),
                    ("changed-manifest", 4, MANIFEST_CHANGED),
                    (
                        "detector-read-refused",
                        4,
                        "storage refused detector manifest",
                    ),
                    (
                        "detector-carried-read-refused",
                        4,
                        "storage refused detector manifest",
                    ),
                ] {
                    check_native_inputs(PushCase::Reject(case, requests, expected)).unwrap_err();
                }
                let error = check_native_inputs(PushCase::WrongBase).unwrap_err();
                assert!(
                    error.contains("automatic push context disagrees"),
                    "{error}"
                );
                let error = check_native_inputs(PushCase::RewrittenContext).unwrap_err();
                assert!(
                    error.contains("full context differs from prepared"),
                    "{error}"
                );
                protected_registration_qualifies_only_its_declared_default_baseline();
                check_native_inputs(PushCase::PullHistory(false)).unwrap();
                check_native_inputs(PushCase::PullHistory(true)).unwrap();
                for case in [
                    "mismatch",
                    "identity",
                    "candidate-error",
                    "fetch-error",
                    "tree-error",
                    "absent",
                    "changed",
                    "self-template",
                    "wrong-destination",
                    "dot-name",
                    "bad-birth",
                    "early-birth",
                    "same-second",
                    "wrong-commit",
                    "duplicate-step",
                    "running-step",
                    "no-runs",
                    "two-runs",
                    "run-id",
                    "attempt",
                    "wrong-job",
                    "no-steps",
                    "later-attempt",
                    "cached",
                    "fetch",
                ] {
                    check_native_inputs(PushCase::Template(case)).unwrap();
                }
                for fail in [false, true] {
                    check_native_inputs(PushCase::PullWrite(fail)).unwrap();
                    check_native_inputs(PushCase::Promotion(fail)).unwrap();
                }
                check_traced_report_boundary();
                check_configuration_trailing_comma();
                check_report_frame_sources();
                check_report_command_arguments();
                cross_platform_judges();
                let executable = env::current_exe().unwrap();
                for case in [
                    "archive-good",
                    "archive-shared-good",
                    "archive-shared-corrupt",
                    "archive-shared-missing",
                    "archive-shared-manifest",
                    "archive-shared-extra",
                    "archive-shared-prefix",
                    "archive-shared-failed",
                    "archive-shared-attempt",
                    "archive-shared-event",
                    "archive-capture",
                    "archive-shared-run",
                    "archive-attempt",
                    "archive-profile",
                    "archive-platform",
                    "archive-corrupt",
                    "release-data-valid",
                    "release-data-mismatch",
                    "release-direct-both",
                    "release-direct-cargo",
                    "release-direct-mismatch",
                    "native-cargo-unselected",
                    "native-cargo-required",
                    "tool-upgrade",
                    "tool-unchanged",
                    "migration",
                    "keys-both",
                    "keys-close",
                    "keys-skip",
                    "git-table",
                    "git-first",
                    "pair-blocked",
                    "snapshot-blocked",
                    "ordinary",
                    "stale-base",
                    "other-unit",
                    "capture-failure",
                    "capture-overlap",
                    "capture-incomplete",
                    "capture-both-stdout",
                    "capture-both-stderr",
                    "capture-both-json",
                    "checkout-both",
                    "wire-good-unsaved",
                    "wire-tail-unsaved",
                    "snapshot-ok",
                    "snapshot-wrong",
                    "wire-good",
                    "wire-tail",
                    "wire-launcher",
                    "wire-child",
                    "wire-digest",
                    "wire-out-hash",
                    "wire-err-hash",
                    "wire-out-len",
                    "wire-err-len",
                    "wire-both",
                    "wire-exit",
                    "detector",
                    "detector-shared",
                    "detector-endpoint",
                    "detector-conflict",
                    "detector-corrupt",
                    "detector-install-mismatch",
                    "collection",
                    "collection-utf8",
                    "collection-refuse",
                    "collection-close",
                    "compose",
                    "compose-failure",
                    "compose-jobs",
                    "compose-missing-job",
                    "compose-no-collector",
                    "compose-empty-collector",
                    "compose-bad-schema",
                    "compose-bad-base",
                    "compose-bad-candidate",
                    "compose-bad-path",
                    "compose-bad-digest",
                ] {
                    let root = tempfile::tempdir().unwrap();
                    let path = root.path().join(".chrono-harness/bin");
                    fs::create_dir_all(&path).unwrap();
                    symlink(&executable, path.join("chrono-harness")).unwrap();
                    for tool in ["git", "chrono-inputs", "curl"] {
                        fs::write(path.join(tool), b"only observed by the mock runner").unwrap();
                    }
                    let status = Command::new(&executable)
                        .current_dir(&root)
                        .env_clear()
                        .env("PATH", &path)
                        .env(
                            "MOCK_CASE",
                            if matches!(case, "stale-base" | "other-unit") {
                                "ordinary"
                            } else {
                                case
                            },
                        )
                        .env("GH_TOKEN", "do-not-capture")
                        .env("GITHUB_TOKEN", "do-not-capture")
                        .env("OTHER_SECRET", "do-not-capture")
                        .env("BASE_SECRET", "do-not-capture")
                        .env("RUNNER_TEMP", root.path())
                        .args(["case", case])
                        .status()
                        .unwrap();
                    assert!(status.success(), "{case}");
                }
                let bare = "chrono-judge-ci";
                let host = ".chrono-harness/bin/chrono-judge-ci";
                let scoped = ".chrono-harness/bin/scoped/chrono-judge-ci";
                let lookup = ".chrono-harness/bin/requirements";
                let first = Some(".chrono-harness/bin/scoped:.chrono-harness/bin");
                let host_pin = json!(digest(b"only observed by the mock runner"));
                let scoped_pin = json!(digest(b"scoped judge"));
                let actual = [
                    (host, first, None, host),
                    (bare, None, None, host),
                    (
                        bare,
                        Some(".chrono-harness/bin:.chrono-harness/bin/scoped"),
                        None,
                        host,
                    ),
                    (
                        "only-here",
                        first,
                        None,
                        ".chrono-harness/bin/scoped/only-here",
                    ),
                    (bare, first, None, scoped),
                    (bare, first, Some(lookup), lookup),
                    (
                        bare,
                        Some(".chrono-harness/bin/absent"),
                        Some(lookup),
                        lookup,
                    ),
                ]
                .map(|(program, search, requirements, query)| {
                    check_native_inputs(PushCase::Scoped {
                        program,
                        search,
                        requirements,
                        query,
                    })
                });
                assert_eq!(
                    actual,
                    [
                        Ok(host_pin.clone()),
                        Ok(host_pin.clone()),
                        Ok(host_pin),
                        Ok(scoped_pin.clone()),
                        Ok(scoped_pin.clone()),
                        Ok(scoped_pin),
                        Err("E_CI: executable not found: chrono-judge-ci\n".to_owned()),
                    ]
                );
            }
            Some(other) => panic!("unexpected fixture mode {other}"),
        }
    }
}
