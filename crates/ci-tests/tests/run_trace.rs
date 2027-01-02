use super::policy::run_trace::ordered;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg(verus_keep_ghost)]
fn capture_and_exit(p:super::policy::observed::CommandObservation<()>) {
    use super::policy::run_trace::trace_output;
    let diagnostic = |code:i32, bytes:Vec<u8>| -> (s:String)
        requires p.failure is None, p.stdout_complete, p.stderr_complete,
            code == p.exit_code, code != 0, bytes == p.stderr_bytes,
        ensures s@ == "nonzero"@,
        { "nonzero".to_string() };
    let ghost original = p;
    let out = trace_output(Ok(p),diagnostic);
    proof {
        if original.failure is Some {
            assert(out matches Err(e) && e@ == original.failure.unwrap()@);
        } else if !original.stdout_complete || !original.stderr_complete {
            assert(out matches Err(e) && e@ == "incomplete observed command streams"@);
        } else if original.exit_code != 0 {
            assert(out matches Err(e) && e@ == "nonzero"@);
        } else {
            assert(out == Ok::<_,String>(original.stdout_bytes));
        }
    }
}

#[cfg(verus_keep_ghost)]
fn trace_error_stops_projection(error:String) {
    use super::policy::run_trace::{trace_output,process_reply};
    let failed = trace_output::<(),_>(Err(error), |_:i32, _:Vec<u8>| -> String
        requires false, { String::new() });
    let got = process_reply(failed, |_:Vec<u8>| -> Result<Option<(u8,bool)>,String>
        requires false, { Ok(None) });
    assert(got == Err::<u8,String>(error));
}

#[cfg(verus_keep_ghost)]
fn object_only(raw:Vec<u8>, malformed:bool, present:bool, object:bool, id:u64) {
    use super::policy::run_trace::process_reply;
    let decode = |bytes:Vec<u8>| -> (r:Result<Option<(u64,bool)>,String>)
        requires bytes == raw,
        ensures if malformed { r matches Err(e) && e@ == "json"@ }
            else { r == Ok::<_,String>(if present { Some((id,object)) } else { None }) },
        {
            if malformed { Err("json".to_string()) }
            else if present { Ok(Some((id,object))) } else { Ok(None) }
        };
    let result = process_reply(Ok(raw),decode);
    if malformed { assert(result matches Err(e) && e@ == "json"@); }
    else if !present || !object { assert(result matches Err(e) && e@ == "runner rejected process-trace"@); }
    else { assert(result == Ok::<u64,String>(id)); }
}

#[cfg(verus_keep_ghost)]
fn request_bytes<'a>(text:&'a str, failed:bool) {
    use super::policy::run_trace::trace_request;
    use vstd::string::StringSliceAdditionalSpecFns;
    let read = |limit:u64| -> (r:Result<&'a str,String>)
        requires limit == 65537,
        ensures if failed { r matches Err(e) && e@ == "read"@ } else { r == Ok::<_,String>(text) },
        { if failed { Err("read".to_string()) } else { Ok(text) } };
    let query = |input:&'a str| -> (r:Result<String,String>)
        requires !failed, input == text, input.spec_bytes().len() <= 65536,
        ensures r matches Ok(s) && s@ == input@,
        { Ok(input.to_string()) };
    let result = trace_request(read,query);
    if failed { assert(result matches Err(e) && e@ == "read"@); }
    else if text.as_bytes().len() > 65536 {
        assert(result matches Err(e) && e@ == "trace request exceeds 64 KiB"@);
    } else { assert(result matches Ok(s) && s@ == text@); }
}

#[cfg(verus_keep_ghost)]
fn attempts(producer:u64, latest:u64, collection:u64) {
    let ok = ordered(producer, latest, collection);
    if producer == 0 || producer > latest || latest > collection { assert(!ok); }
    else { assert(ok); }
}

#[cfg(verus_keep_ghost)]
fn scope_returns_only_the_bound_evidence<T>(evidence:&T, head:bool, base:bool, scope:bool) {
    use super::policy::run_trace::scoped_binding;
    let schema = "chrono-check-report/v1";
    let protocol = "chrono-ci-judge/v2";
    let result = scoped_binding(schema,protocol,protocol,"a","a",head,base,scope,evidence);
    if !scope || !base || !head {
        assert(result matches Err((k,d)) && k@=="conflict"@ && d@=="scoped report identity"@);
    } else {
        assert(result == Ok::<_,(&str,String)>(evidence));
    }
    let other = scoped_binding(schema,protocol,"wrong","a","a",true,true,true,evidence);
    assert(other matches Err((k,d)) && k@=="conflict"@ && d@=="scoped report identity"@);
    let unsupported = scoped_binding(schema,"wrong","wrong","a","a",true,true,true,evidence);
    assert(unsupported is Err);
    let layout = scoped_binding("other",protocol,protocol,"a","a",true,true,true,evidence);
    assert(layout is Err);
    let empty = scoped_binding(schema,protocol,protocol,"","",true,true,true,evidence);
    assert(empty is Err);
    let wrong = scoped_binding(schema,protocol,protocol,"a","b",true,true,true,evidence);
    assert(wrong is Err);
}

#[cfg(verus_keep_ghost)]
fn original_operation_or_first_error() {
    use super::policy::run_trace::unique_operation;
    let read = |row:&u8| -> (id:Option<&str>)
        ensures if *row == 0 { id is None }
            else if *row == 7 || *row == 9 { id matches Some(s) && s@=="build"@ }
            else { id matches Some(s) && s@=="test"@ },
        { if *row == 0 { None }
          else if *row == 7 || *row == 9 { Some("build") }
          else { Some("test") } };
    let missing = [1u8];
    let rows = [1u8,7,0];
    let repeated = [1u8,7,0,9];
    let absent = unique_operation(missing.as_slice(),"build",Some("other"),read);
    assert(absent matches Err((k,d)) && k@=="missing"@ && d@=="build"@);
    let hit = unique_operation(rows.as_slice(),"build",Some("build"),read);
    assert(hit matches Ok(r) && *r == 7);
    let conflict = unique_operation(rows.as_slice(),"build",None,read);
    assert(conflict matches Err((k,d)) && k@=="conflict"@ && d@=="operation identity"@);
    let duplicate = unique_operation(repeated.as_slice(),"build",Some("build"),read);
    assert(duplicate matches Err((k,d)) && k@=="conflict"@ && d@=="operation identity"@);
}

#[cfg(verus_keep_ghost)]
fn manifest_and_judge_use_their_own_rows() {
    use super::policy::run_trace::{manifest_report,admitted_report};
    let unit = |row:&u8| -> (key:Option<&str>)
        ensures if *row == 0 { key is None }
            else if *row == 1 { key matches Some(s) && s@ == "db"@ }
            else { key matches Some(s) && s@ == "ui"@ },
        { if *row == 0 { None } else if *row == 1 { Some("db") } else { Some("ui") } };
    let fields = |row:&u8| -> (pair:(Option<&str>,Option<&str>))
        ensures pair.0 matches Some(p) && p@ == "state/ui"@,
            pair.1 matches Some(h) && h@ == "original"@,
        { (Some("state/ui"),Some("original")) };
    let manifest = [0u8,1,7];
    let admitted = [1u8,9,0];
    let missing = [0u8,1];
    let repeated = [7u8,1,9];
    let report = manifest_report(manifest.as_slice(),"ui",unit);
    assert(report matches Ok((i,row)) && i == 2 && *row == 7);
    let used = admitted_report(admitted.as_slice(),"ui","state/ui","original",unit,fields);
    assert(used matches Ok(Some((i,row))) && i == 1 && *row == 9);
    let absent = manifest_report(missing.as_slice(),"ui",unit);
    assert(absent matches Err((k,d)) && k@ == "missing"@ && d@ == "ui"@);
    let unused = admitted_report(missing.as_slice(),"ui","state/ui","original",unit,fields);
    assert(unused matches Ok(None));
    let duplicate = manifest_report(repeated.as_slice(),"ui",unit);
    assert(duplicate matches Err((k,d)) && k@ == "conflict"@ && d@ == "duplicate report"@);
    let ambiguous = admitted_report(repeated.as_slice(),"ui","state/ui","original",unit,fields);
    assert(ambiguous matches Err((k,d)) && k@ == "conflict"@ && d@ == "judge report binding"@);
    let wrong_path = admitted_report(admitted.as_slice(),"ui","ui","original",unit,fields);
    assert(wrong_path matches Err((k,d)) && k@ == "conflict"@ && d@ == "judge report binding"@);
    let wrong_hash = admitted_report(admitted.as_slice(),"ui","state/ui","other",unit,fields);
    assert(wrong_hash matches Err((k,d)) && k@ == "conflict"@ && d@ == "judge report binding"@);
}

#[cfg(verus_keep_ghost)]
fn only_the_last_completion_supplies_the_digest() {
    use super::policy::run_trace::{completion_digest,last_completion};
    let judges = [1u8,0,2,0];
    let first = &judges[0];
    let last = &judges[2];
    let read = |r:&u8| -> (v:Option<&u8>)
        ensures if *r == 0 { v is None } else { v == Some(if *r == 2 { last } else { first }) },
        { if *r == 0 { None } else { Some(if *r == 2 { last } else { first }) } };
    let source = |r:&u8| -> (v:Option<Option<&str>>)
        ensures v matches Some(Some(s)) && s@ == (if *r == 2 { "ok"@ } else { "old"@ }),
        { Some(Some(if *r == 2 { "ok" } else { "old" })) };
    let selected = last_completion(judges.as_slice(),"ok",read,source);
    assert(selected matches Ok(Some((i,row))) && i == 2 && *row == 2);
    let bad = last_completion(judges.as_slice(),"old",read,source);
    assert(bad matches Err((kind,detail)) && kind@=="conflict"@ && detail@=="judgment manifest digest"@);
    let absent = [0u8,0];
    let empty = last_completion(absent.as_slice(),"ok",read,source);
    assert(empty matches Ok(None));
    let optional = completion_digest(false,None,"ok");
    let required = completion_digest(true,None,"ok");
    let null = completion_digest(false,Some(None),"ok");
    assert(optional is Ok && required is Err && null is Err);
}

#[cfg(verus_keep_ghost)]
fn judgment_or_operation_then_requested_unit() {
    use super::policy::run_trace::{FailureFields,pending_failure,after_operation,trace_result};
    let findings = [1u8,2];
    let results = [3u8,4];
    let read = |r:&u8| -> (v:FailureFields)
        ensures v.0 matches Some(id) && id@ == (if *r == 4 { "collect"@ } else { "build"@ }),
            v.1 matches Some(code) && code@ == (if *r == 2 { "error"@ } else { "other"@ }),
            v.2 matches Some(s) && s@ == (if *r == 4 { "failed"@ } else { "passed"@ }),
        { (Some(if *r == 4 { "collect" } else { "build" }),
            Some(if *r == 2 { "error" } else { "other" }),
            Some(if *r == 4 { "failed" } else { "passed" })) };
    let full = pending_failure(Some("error"),false,findings.as_slice(),results.as_slice(),read);
    let scoped = pending_failure(Some("collect"),true,findings.as_slice(),results.as_slice(),read);
    let left = pending_failure(Some("build"),true,findings.as_slice(),results.as_slice(),read);
    assert(full is None && scoped is None);
    assert(left matches Some(s) && s@=="build"@);
    let passed = after_operation(left,Some("build"),Some("passed"));
    let miss = after_operation(passed,Some("test"),Some("failed"));
    let hit = after_operation(miss,Some("build"),Some("blocked"));
    let final_key = after_operation(hit,Some("test"),Some("passed"));
    assert(miss matches Some(s) && s@=="build"@);
    assert(final_key is None);
    let units = [7u8];
    let absent:[u8;0] = [];
    let result = trace_result(None,Some(1),units.as_slice(),final_key);
    let failed = trace_result(Some("ui"),None,units.as_slice(),miss);
    let both = trace_result(None,Some(9),absent.as_slice(),miss);
    assert(result is Ok);
    assert(failed matches Err((k,d)) && k@=="missing"@ && d@=="failure_id"@);
    assert(both matches Err((k,d)) && k@=="missing"@ && d@=="requested unit or job"@);
}

#[cfg(verus_keep_ghost)]
fn page_order_and_pagination() {
    use super::policy::run_trace::{api_args,required_pages};
    let list = api_args("org/host","jobs",true);
    assert(list@.len()==4 && list@[1]@=="repos/"@ + "org/host"@ + "/actions/"@ + "jobs"@ &&
        list@[2]@=="--paginate"@ && list@[3]@=="--slurp"@);
    let job = api_args("org/host","jobs/231",false);
    assert(job@.len()==2 && job@[0]@=="api"@ && job@[1]@=="repos/"@ + "org/host"@ + "/actions/"@ + "jobs/231"@);
    let fetch = |i:usize| -> (p:Option<usize>)
        ensures p == if i == 1 || i == 3 { None } else { Some(i) },
        { if i == 1 || i == 3 { None } else { Some(i) } };
    let broken = required_pages(4,fetch);
    proof {
        if broken is Ok {
            assert(fetch.ensures((1usize,),Some(broken.unwrap()@[1])));
        }
        if broken.unwrap_err() > 1 {
            let prefix = choose|rows:Seq<usize>| rows.len()==broken.unwrap_err()
                && #[trigger] super::policy::run_trace::page_prefix(fetch,rows);
            assert(fetch.ensures((1usize,),Some(prefix[1])));
        }
    }
    assert(broken is Err && broken.unwrap_err()==1);
    let pages = required_pages(2,|i:usize| -> (p:Option<usize>)
        ensures p == Some(i), { Some(i) });
    assert(pages is Ok);
    assert(pages.unwrap()@[0]==0 && pages.unwrap()@[1]==1);
}

#[cfg(verus_keep_ghost)]
fn selection_and_archive_identity() {
    use super::policy::{ArtifactMatch,trace_artifact};
    let missing = trace_artifact(ArtifactMatch::Absent,
        |p:usize,r:usize| -> (v:(u8,bool,Option<u64>,bool)) requires false, { (0,false,None,false) });
    assert(missing == Ok::<Option<u8>,&str>(None));
    let dup = trace_artifact(ArtifactMatch::Ambiguous,
        |p:usize,r:usize| -> (v:(u8,bool,Option<u64>,bool)) requires false, { (0,false,None,false) });
    assert(dup is Err && dup.unwrap_err()@=="conflict"@);
    let good = trace_artifact(ArtifactMatch::One{page:5,row:2},
        |p:usize,r:usize| -> (v:(usize,bool,Option<u64>,bool))
            ensures v==(r,p==5,Some(7u64),true), { (r,p==5,Some(7),true) });
    assert(good == Ok::<Option<usize>,&str>(Some(2)));
}

#[cfg(verus_keep_ghost)]
fn read_and_decode() {
    use super::policy::run_trace::{decoded,retained_json};
    let file = retained_json(true,"gather.json",
        || -> (r:Result<u8,String>) ensures r==Ok::<u8,String>(7), { Ok(7) },
        |x:&u8| -> (r:Result<u8,String>) ensures r==Ok::<u8,String>(*x), { Ok(*x) },
        |x:&u8| -> (hash:String) ensures hash@==if *x==7 { "raw"@ } else { "bad"@ },
            { if *x==7 { "raw".to_string() } else { "bad".to_string() } });
    assert(file is Ok && file.unwrap().0==7 && file.unwrap().1@=="raw"@);
    let broken = decoded(Err::<u8,String>("offline".to_string()),
        |x:&u8| -> (r:Result<u8,String>) requires false, { Ok(*x) });
    assert(broken is Err && broken.unwrap_err().0@=="transport"@ && broken.unwrap_err().1@=="offline"@);
    let malformed = decoded(Ok(7u8),|x:&u8| -> (r:Result<u8,String>)
        ensures r is Err && r.unwrap_err()@=="json"@, { Err("json".to_string()) });
    assert(malformed is Err && malformed.unwrap_err().0@=="conflict"@ && malformed.unwrap_err().1@=="json"@);
}

#[cfg(verus_keep_ghost)]
fn invalid_queries_do_not_read() {
    use super::policy::run_trace::{Request,Trace,Located,segment,lookup};
    let valid = |s:&str| -> (yes:bool) ensures yes, { true };
    let dot = segment("..",&valid);
    assert(!dot);
    let req = Request { repository:"o/r".to_string(), run_id:92, attempt:3,
        unit:None, job_id:Some(0), failure_id:None, verify_originals:false };
    let split = |s:&String| -> (p:Option<(&str,&str)>)
        ensures p == Some(("o","r")), { Some(("o","r")) };
    let read = |_:&Request| -> (r:Located<u8>) requires false, { (Trace::new(1),Ok(())) };
    let encode = |_:&'static str,_:String| -> (v:u8) requires false, { 0 };
    let invalid = lookup(&req,split,valid,read,encode);
    assert(invalid matches Err(e) && e@=="invalid run identity"@);
    let req = Request { repository:"o/r".to_string(), run_id:92, attempt:3,
        unit:Some(".".to_owned()), job_id:None, failure_id:None, verify_originals:false };
    let bad_unit = lookup(&req,split,valid,read,encode);
    assert(bad_unit is Err);
    let req = Request { repository:"../r".to_string(), run_id:92, attempt:3,
        unit:None, job_id:None, failure_id:None, verify_originals:false };
    let bad_owner = lookup(&req,|s:&String| -> (p:Option<(&str,&str)>)
        ensures p == Some(("..","r")), { Some(("..","r")) },valid,read,encode);
    assert(bad_owner is Err);
}

#[cfg(verus_keep_ghost)]
fn query_delivers_the_same_evidence_and_final_fault() {
    use super::policy::run_trace::{Gap,Request,Trace,Located,lookup};
    let req = Request { repository:"o/r".to_string(), run_id:92, attempt:3,
        unit:Some("ci".to_owned()), job_id:Some(8), failure_id:Some("x".to_string()), verify_originals:true };
    proof { reveal_strlit("o"); reveal_strlit("r"); reveal_strlit("ci"); reveal_strlit("x"); }
    let split = |s:&String| -> (p:Option<(&str,&str)>)
        requires s@ == "o/r"@, ensures p == Some(("o","r")), { Some(("o","r")) };
    let valid = |s:&str| -> (yes:bool) ensures yes, { true };
    let read = |q:&Request| -> (r:Located<u8>)
        requires *q == req,
        ensures r.0.evidence == 7, r.0.status@ == "conflict"@,
            r.0.diagnostics@ == seq![1u8,2u8,3u8],
            r.1 matches Err((kind,detail)) && kind@ == "missing"@ && detail@ == "failure_id"@,
    {
        let mut t = Trace::new(7u8);
        let none = t.gap(None,|_:&'static str,_:String| -> (v:u8) requires false, { 0 });
        assert(none is None && t.diagnostics@.len() == 0);
        let first = t.gap(Some(Gap::Unavailable(("transport","offline".to_string()))),
            |k:&'static str,d:String| -> (v:u8)
                requires k@ == "transport"@ && d@ == "offline"@, ensures v == 1, { 1 });
        assert(first matches Some(v) && *v == 1);
        let second = t.gap(Some(Gap::Unavailable(("missing","file".to_string()))),
            |k:&'static str,d:String| -> (v:u8)
                requires k@ == "missing"@ && d@ == "file"@, ensures v == 2, { 2 });
        assert(second matches Some(v) && *v == 2);
        assert(t.status@ == "transport"@);
        let last = t.gap(Some(Gap::Mismatch),|k:&'static str,d:String| -> (v:u8)
            requires k@ == "conflict"@ && d@ == "producer check.json digest"@, ensures v == 3, { 3 });
        assert(last matches Some(v) && *v == 3);
        assert(t.diagnostics@ =~= seq![1u8,2u8,3u8]);
        (t,Err(("missing","failure_id".to_string())))
    };
    let encode = |k:&'static str,d:String| -> (v:u8)
        requires k@ == "missing"@ && d@ == "failure_id"@, ensures v == 4, { 4 };
    let reply = lookup(&req,split,valid,read,encode);
    assert(reply is Ok);
    let a = reply.unwrap();
    assert(a.schema@ == "chrono-ci-trace/v1"@ && a.repository@ == "o/r"@);
    assert(a.run_id == 92 && a.attempt == 3);
    assert(a.trace.evidence == 7 && a.trace.status@ == "missing"@);
    assert(a.trace.diagnostics@ =~= seq![1u8,2u8,3u8,4u8]);
    proof { reveal_strlit("error"); }
    let req = Request { repository:"o/r".to_string(), run_id:1, attempt:1,
        unit:None, job_id:None, failure_id:Some("error".to_string()), verify_originals:false };
    let ok = lookup(&req,split,valid,|q:&Request| -> (r:Located<u8>)
        requires *q == req,
        ensures r.0.evidence == 5, r.0.status@ == "transport"@,
            r.0.diagnostics@ == seq![6u8], r.1 is Ok,
        { let mut t = Trace::new(5u8);
          let _ = t.gap(Some(Gap::Unavailable(("transport","offline".to_string()))),
              |_:&'static str,_:String| -> (v:u8) ensures v == 6, { 6 });
          (t,Ok(())) },
        |_:&'static str,_:String| -> (v:u8) requires false, { 0 });
    assert(ok is Ok);
    let kept = ok.unwrap().trace;
    assert(kept.evidence == 5 && kept.status@ == "transport"@ && kept.diagnostics@ == seq![6u8]);
}

#[cfg(verus_keep_ghost)]
fn observed_fields_and_download() {
    use super::policy::run_trace::{from_gather, download_args};
    let a = from_gather("artifact_id");
    let b = from_gather("original_report_sha256");
    let c = from_gather("report_bytes_equal");
    let d = from_gather("original_gap");
    let keep = from_gather("report_sha256");
    assert(!a && !b && !c && !d && keep);
    let args = download_args("org/host","92","chrono-unit-ui-92-1","dir");
    assert(args[0]@ == "run"@ && args[1]@ == "download"@ && args[2]@ == "92"@ &&
        args[3]@ == "--repo"@ && args[4]@ == "org/host"@ && args[5]@ == "--name"@ &&
        args[6]@ == "chrono-unit-ui-92-1"@ && args[7]@ == "--dir"@ && args[8]@ == "dir"@);
}

#[cfg(verus_keep_ghost)]
fn report_file_outcomes() {
    use super::policy::run_trace::report_identity;
    let absent = report_identity(false, || -> (r:Result<(String,u64),String>)
        requires false, { Err("unused".to_string()) });
    assert(absent is Err && (absent->Err_0).0@ == "missing"@);
    let broken = report_identity(true, || -> (r:Result<(String,u64),String>)
        ensures r is Err && (r->Err_0)@ == "disk"@, { Err("disk".to_string()) });
    assert(broken is Err && (broken->Err_0).0@ == "transport"@ && (broken->Err_0).1@ == "disk"@);
    let file = report_identity(true, || -> (r:Result<(String,u64),String>)
        ensures r is Ok && (r->Ok_0).0@ == "sha"@ && (r->Ok_0).1 == 17,
        { Ok(("sha".to_string(),17)) });
    assert(file is Ok && (file->Ok_0).0@ == "sha"@ && (file->Ok_0).1 == 17);
}

#[cfg(verus_keep_ghost)]
fn original_read_outcomes() {
    use super::policy::run_trace::{observe_original, Gap};
    let absent = observe_original(Err::<u64,u8>(3),true,"x",
        || -> (r:Result<String,u8>) requires false, { Err(9) });
    assert(absent.archive is None && absent.comparison is None && absent.gap == Some(Gap::Unavailable(3u8)));
    let off = observe_original(Ok(12u64),false,"x",
        || -> (r:Result<String,u8>) requires false, { Err(9) });
    assert(off.archive == Some(12u64) && off.comparison is None && off.gap is None);
    let failed = observe_original(Ok(12u64),true,"x",
        || -> (r:Result<String,u8>) ensures r == Err::<String,u8>(7), { Err(7) });
    assert(failed.archive == Some(12u64) && failed.comparison is None && failed.gap == Some(Gap::Unavailable(7u8)));
    let same = observe_original(Ok(12u64),true,"abc",
        || -> (r:Result<String,u8>) ensures r is Ok && (r->Ok_0)@ == "abc"@,
        { Ok("abc".to_string()) });
    assert(same.comparison is Some && same.comparison.unwrap().1 && same.gap is None);
    let different = observe_original(Ok(12u64),true,"abc",
        || -> (r:Result<String,u8>) ensures r is Ok && (r->Ok_0)@ == "abd"@,
        { Ok("abd".to_string()) });
    assert(different.comparison is Some && different.comparison.unwrap().0@ == "abd"@ &&
        !different.comparison.unwrap().1 && different.gap == Some(Gap::Mismatch));
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::ordered;
    use chrono_ci::run_trace::query;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{fs, path::Path};

    fn write(root: &Path, path: &str, v: Value) -> String {
        let bytes = serde_json::to_vec(&v).unwrap();
        fs::write(root.join(path), &bytes).unwrap();
        hash(&bytes)
    }

    fn hash(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    fn request() -> Value {
        json!({"repository":"org/host","run_id":92,"attempt":3})
    }
    fn answer(filter: Value, change: &str) -> Value {
        let mut request = request();
        request
            .as_object_mut()
            .unwrap()
            .extend(filter.as_object().unwrap().clone());
        query(&request.to_string(), |args|{
 match args[0].as_str() {
 "api" if args[1].ends_with("/jobs/231")=> Ok(json!({"id":231,"run_id":92,"run_attempt":2,"conclusion":"success"}).to_string().into_bytes()),
 "api" => {
    if change=="transport" {return Err("connection closed".into())}
    Ok(json!([{"artifacts":[{"name":"chrono-collection-92-3","id":11,"expired":false,"workflow_run":{"id":92}},{"name":"chrono-unit-ui-92-1","id":12,"expired":false,"workflow_run":{"id":92}},{"name":"chrono-unit-db-92-3","id":13,"expired":false,"workflow_run":{"id":92}}]}]).to_string().into_bytes())
 },
 "run" => {
    assert_eq!(args[1],"download");
    let root=Path::new(args.last().unwrap());
    if args[6].starts_with("chrono-unit-") {
        if change=="unavailable" && args[6].contains("-ui-") {return Err("offline".into());}
        if change!="absent" {write(root,"check.json",json!({"changed":true}));}
        return Ok(vec![]);
    }
    let head="c".repeat(40);
    let mut reports=Vec::new();
    for unit in ["ui","db"] {
       let path=format!("{unit}.json");
       let mut executed=json!([{"operation":"compile","status":"passed","receipt":{"digest":"d"}}]);
       if change=="failure-search" {
           if unit=="ui" {executed[0]["status"]=json!("failed");}
           else {executed.as_array_mut().unwrap().push(json!({"operation":"late","status":"blocked"}));}
           executed.as_array_mut().unwrap().push(json!({"operation":"test","status":"passed"}));
       }
       let digest=write(root,&path,json!({"candidate":head,"status":"pass","execution_scope":{"kind":"unit","unit":unit},"tests":{"executed":executed}}));
       reports.push(json!({"unit":unit,"path":format!("state/{path}"),"sha256":digest}));
    }
    let digest=write(root,"manifest.json",json!({"reports":reports}));
    write(root,"gather.json",json!({"schema":"chrono-ci-gather/v1","repository":"org/host","result":{"status":"gathered-unjudged","candidate":head,"manifest_path":"state/manifest.json","manifest_sha256":digest,"units":[{"unit":"ui","run":92,"attempt":1,"job_id":231,"conclusion":"success"},{"unit":"db","run":92,"attempt":3,"latest_job_attempt":3,"job_id":232,"conclusion":"success"}]}}));
    if change!="missing" {
      write(root,"check.json",json!({"base":null,"candidate":head,"execution_scope":{"kind":"collect","manifest":"state/manifest.json"},"status":"fail","judges":[{"id":"ci","response":{"status":"fail"}}],"findings":[{"level":"error","code":"E_RECEIPT","message":"wrong receipt"},{"id":"by-id"}]}));
    }
    if change=="conflict" { write(root,"ui.json",json!({})); }
    Ok(vec![])
 },
 _=>panic!("unexpected command")
 }
 }, |_|Ok(json!({"state":"observed"}))).unwrap()
    }

    #[test]
    fn directory_upload_retains_a_judge_failure_without_creating_an_execution() {
        let mut req = request();
        req["failure_id"] = json!("ci.inventory");
        for action in [
            "chrono-check-${{ github.run_id }}-${{ github.run_attempt }}",
            "chrono-check-${{ unknown }}",
        ] {
            let head = "a".repeat(40);
            let answer=query(&req.to_string(), |args|{
                let endpoint=&args[1];
                let reply=if endpoint.contains("/artifacts?") {
                    json!([{"artifacts":[{"name":"chrono-check-92-3","id":1,"expired":false,"created_at":"03","workflow_run":{"id":92,"head_sha":head}}]}])
                }else if endpoint.contains("/contents/"){
                    json!({"jobs":{"check":{"steps":[{"uses":"actions/upload-artifact@abc","name":"Preserve","with":{"name":action,"path":".chrono-harness/state/collection/"}}]}}})
                }else if endpoint.contains("/jobs?"){
                    json!([{"jobs":[{"id":98,"run_id":92,"run_attempt":3,"name":"check","head_sha":head,"completed_at":"04","steps":[{"name":"Preserve","conclusion":"success","started_at":"02"}]}]}])
                }else if endpoint=="download" {
                    assert_eq!(args[6],"chrono-check-92-3");
                    write(Path::new(args.last().unwrap()),"check.json",json!({"schema":"chrono-check-report/v1","judge":{"exit_code":1},"request":{"request_id":"r","candidate":head},"response":{"request_id":"r","status":"failed","results":[{"id":"ci.inventory","status":"failed","exit_code":null,"cause":"removed path"}],"evidence":{"candidate":head,"executed":[]}}}));
                    return Ok(vec![]);
                }else{
                    json!({"id":92,"run_attempt":3,"repository":{"full_name":"org/host"},"head_sha":head,"path":".github/workflows/check.yml"})
                };
                Ok(reply.to_string().into_bytes())
            },|_|panic!("no process should be requested")).unwrap();
            if action.contains("unknown") {
                assert_eq!(answer["status"], "missing");
                continue;
            }
            assert_eq!(answer["status"], "resolved", "{answer}");
            assert_eq!(answer["judgment"]["exit_code"], 1);
            assert_eq!(
                answer["judgment"]["failure"]["result"]["cause"],
                "removed path"
            );
            assert!(answer["judgment"]["failure"]["result"]["exit_code"].is_null());
            assert_eq!(answer["operations"], json!([]));
        }
    }

    #[test]
    fn standalone_requires_the_actual_workflow_and_attempt() {
        for (attempt, tail, expected) in [
            (2, "empty", "missing"),
            (3, "empty", "resolved"),
            (3, "second-result", "resolved"),
            (3, "duplicate", "conflict"),
            (3, "missing", "conflict"),
            (3, "malformed", "conflict"),
        ] {
            let sha = "b".repeat(40);
            let mut downloads = 0;
            let response=query(&request().to_string(),|args|{
            let endpoint=&args[1];
            let v=if endpoint.contains("/artifacts?"){
                assert_eq!(args, ["api","repos/org/host/actions/runs/92/artifacts?per_page=100","--paginate","--slurp"]);
                json!([{"artifacts":[{"name":"report","id":1,"expired":false,"created_at":"04","workflow_run":{"id":92,"head_sha":sha}}]}])
            }else if endpoint.contains("/contents/"){
                assert!(endpoint.contains(&sha));
                json!({"jobs":{"check":{"steps":[{"uses":"actions/upload-artifact@abc","with":{"name":"report","path":".chrono-harness/state/check.json"}}]}}})
            }else if endpoint.contains("/jobs?"){
                assert_eq!(args, ["api","repos/org/host/actions/runs/92/attempts/3/jobs?per_page=100","--paginate","--slurp"]);
                let row = json!({"id":77,"run_id":92,"run_attempt":attempt,"name":"check","head_sha":sha,"completed_at":"05","steps":[{"name":"Run actions/upload-artifact@abc","conclusion":"success","started_at":"02","completed_at":"03"}]});
                let end = match tail {
                    "duplicate" => json!({"jobs":[row]}),
                    "missing" => json!({}),
                    "malformed" => json!({"jobs":{}}),
                    _ => json!({"jobs":[]}),
                };
                json!([{"jobs":[row]}, end])
            }else if endpoint=="download"{
                downloads+=1;
                let results = if tail == "second-result" {
                    json!([{"id":"y","status":"passed","exit_code":0},
                           {"id":"x","status":"failed","exit_code":2,"cause":"compile"}])
                } else {
                    json!([{"id":"x","status":"failed","exit_code":2}])
                };
                write(Path::new(args.last().unwrap()), "check.json", json!({
                    "schema":"chrono-check-report/v1","request":{"request_id":"r","candidate":sha},
                    "response":{"request_id":"r","status":"failed","results":results,
                        "evidence":{"candidate":sha,"executed":[{"operation":"x",
                            "receipt":{"operation":"x","process":{"exit_code":2}}}]}}
                }));
                return Ok(vec![])
            }else{
                assert_eq!(args, ["api","repos/org/host/actions/runs/92/attempts/3"]);
                json!({"id":92,"run_attempt":3,"repository":{"full_name":"org/host"},"head_sha":sha,"path":".github/workflows/check.yml"})
            };
            Ok(v.to_string().into_bytes())
        },|proc|Ok(proc.clone())).unwrap();
            assert_eq!(
                response["status"], expected,
                "{tail} {downloads}: {response}"
            );
            assert_eq!(downloads, usize::from(expected == "resolved"));
            if expected == "resolved" {
                assert_eq!(response["operations"][0]["status"], "failed");
                if tail == "second-result" {
                    assert_eq!(response["operations"][0]["cause"], "compile");
                }
                assert_eq!(response["operations"][0]["exit_code"], 2);
                assert_eq!(
                    response["operations"][0]["process"]["exit_code"], 2,
                    "{response}"
                );
                assert!(response["collection"].is_null());
            } else {
                assert!(response["judgment"].is_null());
                assert_eq!(response["diagnostics"][0]["kind"], expected);
            }
        }
    }

    #[test]
    fn separates_attempts_and_preserves_rejections() {
        assert!(ordered(1, 2, 3));
        assert!(!ordered(2, 1, 3));
        let result = answer(json!({}), "");
        assert_eq!(result["status"], "resolved", "{result}");
        assert_eq!(result["units"].as_array().unwrap().len(), 2);
        assert_eq!(result["judgment"]["status"], "fail");
        let filtered = answer(json!({"job_id":231,"failure_id":"E_RECEIPT"}), "");
        assert_eq!(filtered["units"][0]["attempt"], 1);
        assert_eq!(filtered["units"][0]["latest_job_attempt"], 2);
        assert_eq!(
            filtered["units"][0]["operations"][0]["operation"],
            "compile"
        );
        assert_eq!(filtered["units"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn failures_use_the_requested_rows_and_preserve_the_units() {
        for (filter, detail, count) in [
            (json!({"failure_id":"by-id"}), "", 2),
            (json!({"failure_id":"E_RECEIPT"}), "", 2),
            (json!({"failure_id":"compile"}), "", 2),
            (json!({"failure_id":"late"}), "", 2),
            (json!({"failure_id":"compile","unit":"db"}), "failure_id", 1),
            (json!({"failure_id":"late","job_id":231}), "failure_id", 1),
            (json!({"failure_id":"test"}), "failure_id", 2),
            (
                json!({"failure_id":"absent","job_id":999}),
                "requested unit or job",
                0,
            ),
            (
                json!({"failure_id":"absent","unit":"missing"}),
                "requested unit or job",
                0,
            ),
            (
                json!({"failure_id":"by-id","unit":"db","job_id":231}),
                "requested unit or job",
                0,
            ),
        ] {
            let out = answer(filter.clone(), "failure-search");
            assert_eq!(out["units"].as_array().unwrap().len(), count, "{filter}");
            assert_eq!(out["judgment"]["status"], "fail");
            if detail.is_empty() {
                assert_eq!(out["status"], "resolved", "{filter}");
                assert_eq!(out["diagnostics"], json!([]));
            } else {
                assert_eq!(out["status"], "missing", "{filter}");
                assert_eq!(
                    out["diagnostics"],
                    json!([{"kind":"missing","detail":detail}])
                );
            }
        }
    }

    #[test]
    fn reject_invalid_trace_identity_before_reading() {
        for field in ["unknown", "verify_originals"] {
            let mut req = request();
            req[field] = json!(1);
            let err = query(
                &req.to_string(),
                |_| panic!("malformed request must not read"),
                |_| panic!("no report"),
            )
            .unwrap_err();
            assert!(err.contains(if field == "unknown" {
                "unknown field"
            } else {
                "boolean"
            }));
        }
        for (key, invalid) in [
            ("repository", json!("A!/repo")),
            ("repository", json!("org/re po")),
            ("repository", json!("/repo")),
            ("unit", json!("")),
            ("repository", json!("owner")),
            ("repository", json!("owner/repo/more")),
            ("repository", json!("./repo")),
            ("repository", json!("owner/..")),
            ("repository", json!("owner/")),
            ("run_id", json!(0)),
            ("attempt", json!(0)),
            ("job_id", json!(0)),
            ("unit", json!("..")),
            ("unit", json!("pkg/app")),
            ("failure_id", json!("")),
        ] {
            let mut req = request();
            req[key] = invalid;
            let err = query(
                &req.to_string(),
                |_| panic!("unexpected read for {req}"),
                |_| panic!("no report"),
            )
            .unwrap_err();
            assert_eq!(err, "invalid run identity", "{req}");
        }
    }

    #[test]
    fn transport_keeps_the_request_and_exact_failure() {
        let input = json!({
            "repository":"o-1/R_x.y","run_id":92,"attempt":3,
            "job_id":1,"unit":"...","failure_id":"not/an/id"
        });
        let mut calls = 0;
        let reply = query(
            &input.to_string(),
            |args| {
                calls += 1;
                assert_eq!(
                    args,
                    [
                        "api",
                        "repos/o-1/R_x.y/actions/runs/92/artifacts?per_page=100",
                        "--paginate",
                        "--slurp"
                    ]
                );
                Err(" offline \n".into())
            },
            |_| panic!("no process on transport failure"),
        )
        .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(
            reply,
            json!({
                "schema":"chrono-ci-trace/v1","repository":"o-1/R_x.y","run_id":92,"attempt":3,
                "collection":null,"manifest":null,"units":[],"judgment":null,"status":"transport",
                "diagnostics":[{"kind":"transport","detail":"runs/92/artifacts?per_page=100:  offline \n"}]
            })
        );
    }

    #[test]
    fn trace_preserves_the_first_invalid_page_or_document() {
        let name = "chrono-collection-92-3";
        let item = json!({"name":name,"workflow_run":{"id":92},"expired":false,"id":11});
        let endpoint = "runs/92/artifacts?per_page=100";
        for (case, kind, downloads, detail) in [
            ("transport", "transport", 0, "socket"),
            ("bad-api", "conflict", 0, "line"),
            ("bad-page", "conflict", 0, "artifact list"),
            ("collision", "conflict", 0, name),
            ("expired", "missing", 0, name),
            ("no-id", "conflict", 0, name),
            ("text-id", "conflict", 0, name),
            ("missing", "missing", 1, "gather.json"),
            ("bad-document", "conflict", 1, "gather.json"),
            ("raw", "missing", 1, "manifest"),
        ] {
            let mut count = 0;
            let raw =
                b"{\"schema\":\"chrono-ci-gather/v1\",\"repository\":\"org/host\",\"result\":{}}\n";
            let reply = query(&request().to_string(), |args| {
                if args[0] == "api" {
                    assert_eq!(args, ["api","repos/org/host/actions/runs/92/artifacts?per_page=100","--paginate","--slurp"]);
                    let mut earlier = json!({"name":"unrelated"});
                    let mut last = item.clone();
                    match case {
                        "transport" => return Err("socket".into()),
                        "bad-api" => return Ok(b"{".to_vec()),
                        "bad-page" => return Ok(json!([{"artifacts":[item]},{}]).to_string().into_bytes()),
                        "collision" => { earlier = item.clone(); earlier["expired"] = json!(true); }
                        "expired" => last["expired"] = json!(true),
                        "no-id" => { last.as_object_mut().unwrap().remove("id"); }
                        "text-id" => last["id"] = json!("11"),
                        _ => (),
                    }
                    return Ok(json!([{"artifacts":[earlier]},{"artifacts":[]},{"artifacts":[{},last]}]).to_string().into_bytes());
                }
                assert_eq!(args.len(),9);
                assert_eq!(args[..8], ["run","download","92","--repo","org/host","--name",name,"--dir"]);
                count+=1;
                let path = Path::new(&args[8]).join("gather.json");
                match case {
                    "missing" => (),
                    "bad-document" => fs::write(path, b"{").unwrap(),
                    "raw" => fs::write(path,raw).unwrap(),
                    _ => panic!("unexpected download for {case}"),
                }
                Ok(Vec::new())
            }, |_| panic!("no process")).unwrap();
            assert_eq!(count, downloads, "{case}");
            assert_eq!(reply["status"], kind, "{case}: {reply}");
            let diag = &reply["diagnostics"][0];
            assert_eq!(diag["kind"], kind);
            let message = diag["detail"].as_str().unwrap();
            assert!(message.contains(detail), "{case}: {reply}");
            if matches!(case, "transport" | "bad-api") {
                assert!(message.starts_with(endpoint));
            }
            if case == "raw" {
                assert_eq!(reply["collection"]["gather_sha256"], hash(raw));
                assert_eq!(reply["collection"]["id"], 11);
            }
        }
    }

    #[test]
    fn scoped_trace_uses_the_reported_verdict_and_rejects_conflicts() {
        for (change, status, downloads) in [
            ("", "resolved", 2),
            ("result-hit", "resolved", 2),
            ("result-miss", "missing", 2),
            ("failed", "resolved", 2),
            ("middle", "resolved", 2),
            ("wrong-request", "conflict", 1),
            ("schema", "conflict", 1),
            ("unsupported", "conflict", 1),
            ("wrong-protocol", "conflict", 1),
            ("unit-protocol", "conflict", 1),
            ("empty-id", "conflict", 1),
            ("wrong-candidate", "conflict", 1),
            ("collect-candidate", "conflict", 1),
            ("collect-base", "conflict", 1),
            ("collect-path", "conflict", 1),
            ("gather-digest", "conflict", 1),
            ("scope", "conflict", 1),
            ("base", "conflict", 1),
            ("digest", "conflict", 1),
            ("missing-digest", "conflict", 1),
            ("admission", "conflict", 1),
            ("operation", "conflict", 1),
            ("duplicate", "conflict", 1),
            ("late-duplicate", "conflict", 1),
            ("missing", "missing", 1),
            ("missing-and-wrong", "missing", 1),
            ("malformed-results", "missing", 1),
            ("layout", "conflict", 1),
            ("producer", "conflict", 2),
        ] {
            let mut req = request();
            req["verify_originals"] = json!(true);
            let rejected = matches!(change, "failed" | "middle");
            if rejected {
                req["failure_id"] = json!("build");
            }
            if matches!(change, "result-hit" | "result-miss") {
                req["failure_id"] = json!("collect");
            }
            let verdict = if rejected { "failed" } else { "passed" };
            let exit = if rejected { 7 } else { 0 };
            let protocol = "chrono-ci-judge/v2";
            let envelope = |scope: Value| {
                json!({
                    "schema":"chrono-check-report/v1",
                    "request":{"protocol":protocol,"request_id":"a","base":"b","candidate":"c","scope":scope},
                    "response":{"protocol":protocol,"request_id":"a","status":verdict,
                      "evidence":{"base":"b","candidate":"c","execution_scope":scope}},
                    "judge":{"exit_code":if rejected {1} else {0}}
                })
            };
            let mut unit = envelope(json!({"kind":"unit","unit":"ui"}));
            let mut operation = json!({"id":"build","status":verdict,"exit_code":exit});
            if change == "middle" {
                operation["cause"] = json!("original");
            }
            let other = json!({"id":"test","status":"passed","exit_code":0});
            unit["response"]["results"] = match change {
                "middle" => json!([other, operation, {"id":null}, other]),
                "duplicate" => json!([operation, operation]),
                "late-duplicate" => json!([operation, other, {"id":"build","status":"failed"}]),
                "missing" => json!([]),
                "missing-and-wrong" => json!([other]),
                "malformed-results" => json!({"id":"build"}),
                _ => json!([operation]),
            };
            unit["response"]["evidence"]["executed"] = json!([{
                "operation":"build","receipt":{"operation":"build","process":{"exit_code":exit}}
            }]);
            match change {
                "scope" => unit["request"]["scope"]["unit"] = json!("other"),
                "schema" => unit["schema"] = json!("other"),
                "unsupported" => {
                    unit["request"]["protocol"] = json!("other");
                    unit["response"]["protocol"] = json!("other");
                }
                "unit-protocol" => unit["response"]["protocol"] = json!("other"),
                "wrong-candidate" => unit["request"]["candidate"] = json!("other"),
                "empty-id" => {
                    unit["request"]["request_id"] = json!("");
                    unit["response"]["request_id"] = json!("");
                }
                "operation" | "missing-and-wrong" => {
                    unit["response"]["evidence"]["executed"][0]["receipt"]["operation"] =
                        json!("other")
                }
                _ => {}
            }
            let mut calls = 0;
            let mut projections = 0;
            let answer = query(&req.to_string(), |args| {
                calls += 1;
                if calls == 1 {
                    assert_eq!(args, ["api","repos/org/host/actions/runs/92/artifacts?per_page=100","--paginate","--slurp"]);
                    return Ok(serde_json::to_vec(&json!([{"artifacts":[
                        {"name":"chrono-collection-92-3","id":11,"expired":false,"workflow_run":{"id":92}},
                        {"name":"chrono-unit-ui-92-1","id":12,"expired":false,"workflow_run":{"id":92}}
                    ]}])).unwrap());
                }
                let name = if calls == 2 {"chrono-collection-92-3"} else {"chrono-unit-ui-92-1"};
                assert_eq!(args.len(),9);
                assert_eq!(args[..8], ["run","download","92","--repo","org/host","--name",name,"--dir"]);
                let root = Path::new(&args[8]);
                if calls == 3 {
                    write(root, "check.json", if change=="producer" {json!({})} else {unit.clone()});
                    return Ok(vec![]);
                }
                let hash = write(root,"ui.json",unit.clone());
                let row = json!({"unit":"ui","path":"state/ui.json","sha256":hash});
                let manifest = write(root,"manifest.json",json!({"schema":"chrono-ci-collection/v1","reports":[row]}));
                let gather_digest = if change == "gather-digest" { hash.as_str() } else { manifest.as_str() };
                write(root,"gather.json",json!({"schema":"chrono-ci-gather/v1","repository":"org/host",
                    "result":{"base":"b","candidate":"c","status":"gathered-unjudged","run_attempt":3,
                    "manifest_path":"state/manifest.json","manifest_sha256":gather_digest,
                    "units":[{"unit":"ui","run":92,"attempt":1,"latest_job_attempt":2,"job_id":231,"report_sha256":hash}]}}));
                let mut check = envelope(json!({"kind":"collect","manifest":"state/manifest.json"}));
                match change {
                    "collect-candidate" => {
                        check["request"]["candidate"] = json!("different");
                        check["response"]["evidence"]["candidate"] = json!("different");
                    }
                    "collect-base" => {
                        check["request"]["base"] = json!("different");
                        check["response"]["evidence"]["base"] = json!("different");
                    }
                    "collect-path" => {
                        check["request"]["scope"]["manifest"] = json!("state/other.json");
                        check["response"]["evidence"]["execution_scope"]["manifest"] =
                            json!("state/other.json");
                    }
                    _ => {}
                }
                if matches!(change, "result-hit" | "result-miss") {
                    check["response"]["results"] = json!([{"id":"other","status":"failed"},
                        {"id":"collect","status":if change=="result-hit" {"failed"} else {"passed"}}]);
                }
                let evidence = &mut check["response"]["evidence"];
                evidence["manifest_sha256"] = json!(manifest);
                evidence["reports"] = json!([row]);
                evidence["reports"][0]["status"] = json!("verified");
                match change {
                    "wrong-request" => check["response"]["request_id"] = json!("other"),
                    "wrong-protocol" => check["response"]["protocol"] = json!("other"),
                    "base" => check["request"]["base"] = json!("different"),
                    "digest" => evidence["manifest_sha256"] = json!("wrong"),
                    "missing-digest" => { evidence.as_object_mut().unwrap().remove("manifest_sha256"); },
                    "admission" => evidence["reports"][0]["path"] = json!("state/other.json"),
                    "layout" => check = json!({"candidate":"c","base":"b","execution_scope":{"kind":"collect","manifest":"state/manifest.json"},"status":"passed"}),
                    _ => {}
                }
                write(root,"check.json",check);
                Ok(vec![])
            }, |p| {
                projections += 1;
                Ok(p.clone())
            }).unwrap();
            assert_eq!(answer["status"], status, "{change} {answer}");
            assert_eq!(calls, 1 + downloads, "{change}");
            if change == "result-miss" {
                assert_eq!(answer["units"][0]["unit"], "ui");
                assert_eq!(
                    answer["diagnostics"],
                    json!([{"kind":"missing","detail":"failure_id"}])
                );
            }
            let detail = match change {
                "wrong-request" | "schema" | "unsupported" | "wrong-protocol" | "unit-protocol"
                | "empty-id" | "scope" | "wrong-candidate" | "base" | "layout" => {
                    "scoped report identity"
                }
                "digest" | "missing-digest" => "judgment manifest digest",
                "collect-candidate" | "collect-base" | "collect-path" => "check identity",
                "gather-digest" => "manifest digest",
                "operation" | "duplicate" | "late-duplicate" => "operation identity",
                "missing" | "missing-and-wrong" | "malformed-results" => "build",
                _ => "",
            };
            if !detail.is_empty() {
                assert_eq!(projections, 0, "{change}");
                assert_eq!(answer["units"], json!([]), "{change}");
                assert_eq!(
                    answer["diagnostics"],
                    json!([{"kind":status,"detail":detail}]),
                    "{change}"
                );
            }
            if status == "resolved" {
                assert_eq!(projections, 1);
                assert_eq!(answer["judgment"]["status"], verdict);
                let found = &answer["units"][0];
                assert_eq!(found["attempt"], 1);
                assert_eq!(found["latest_job_attempt"], 2);
                assert_eq!(found["report_bytes_equal"], true);
                assert_eq!(found["admission"]["status"], "verified");
                assert_eq!(
                    found["admission"]["source"],
                    "check.json#/response/evidence/reports/0"
                );
                assert_eq!(found["operations"][0]["status"], verdict);
                if change == "middle" {
                    assert_eq!(found["operations"][0]["cause"], "original");
                } else {
                    assert!(found["operations"][0]["cause"].is_null());
                }
                assert_eq!(found["operations"][0]["exit_code"], exit);
                assert_eq!(
                    found["operations"][0]["source"],
                    "ui.json#/response/evidence/executed/0"
                );
            }
        }
    }

    #[test]
    fn full_collection_keeps_manifest_and_admission_indices_distinct() {
        for (case, status, detail, projections) in [
            ("bad-source", "conflict", "judgment manifest digest", 0),
            ("null-source", "conflict", "judgment manifest digest", 0),
            ("absent-source", "resolved", "", 1),
            ("reordered", "resolved", "", 1),
            ("not-admitted", "resolved", "", 1),
            ("missing", "missing", "ui", 0),
            ("duplicate", "conflict", "duplicate report", 0),
            ("duplicate-before-path", "conflict", "duplicate report", 0),
            ("duplicate-admission", "conflict", "judge report binding", 1),
            ("wrong-path", "conflict", "judge report binding", 1),
            ("wrong-hash", "conflict", "judge report binding", 1),
            ("missing-hash", "conflict", "judge report binding", 1),
        ] {
            let mut req = request();
            req["unit"] = json!("ui");
            req["verify_originals"] = json!(true);
            let doc = json!({"candidate":"c","base":"b","status":"warn",
                "execution_scope":{"kind":"unit","unit":"ui"},
                "tests":{"executed":[{"operation":"compile","status":"passed","receipt":{"process":{"exit_code":0}}}]}});
            let mut calls = 0;
            let mut projected = 0;
            let result = query(&req.to_string(), |args| {
                calls += 1;
                if calls == 1 {
                    assert_eq!(args, ["api","repos/org/host/actions/runs/92/artifacts?per_page=100","--paginate","--slurp"]);
                    return Ok(serde_json::to_vec(&json!([{"artifacts":[
                        {"name":"chrono-collection-92-3","id":11,"expired":false,"workflow_run":{"id":92}},
                        {"name":"chrono-unit-ui-92-1","id":12,"expired":false,"workflow_run":{"id":92}}
                    ]}])).unwrap());
                }
                let name = if calls == 2 {"chrono-collection-92-3"} else {"chrono-unit-ui-92-1"};
                assert_eq!(args.len(),9);
                assert_eq!(args[..8], ["run","download","92","--repo","org/host","--name",name,"--dir"]);
                let root = Path::new(&args[8]);
                if calls == 3 {
                    write(root,"check.json",doc.clone());
                    return Ok(vec![]);
                }
                let hash = write(root,"ui.json",doc.clone());
                let row = json!({"unit":"ui","path":"state/ui.json","sha256":hash});
                let db = json!({"unit":"db","path":"state/db.json","sha256":"other"});
                let mut reports = json!([db,{"unit":"api"},row]);
                let mut used = json!([db,row,{"unit":null}]);
                used[1]["status"] = json!("accepted");
                match case {
                    "missing" => reports[2]["unit"] = json!(null),
                    "duplicate" => reports[0] = row.clone(),
                    "duplicate-before-path" => reports[0] = json!({"unit":"ui","path":"invalid"}),
                    "not-admitted" => used[1] = Value::Null,
                    "duplicate-admission" => used = json!([used[1],db,row]),
                    "wrong-path" => used[1]["path"] = db["path"].clone(),
                    "wrong-hash" => used[1]["sha256"] = db["sha256"].clone(),
                    "missing-hash" => used[1]["sha256"] = Value::Null,
                    _ => {}
                }
                let digest = write(root,"manifest.json",json!({"schema":"chrono-full-collection/v1","reports":reports}));
                write(root,"gather.json",json!({"schema":"chrono-ci-gather/v1","repository":"org/host",
                    "result":{"base":"b","candidate":"c","status":"gathered-unjudged","run_attempt":3,
                    "manifest_path":"state/manifest.json","manifest_sha256":digest,"units":[
                        {"unit":"ui","run":92,"attempt":1,"latest_job_attempt":2,"job_id":231,"report_sha256":hash},
                        {"unit":"api","run":92,"job_id":232},{"unit":"db","run":92,"job_id":233}]}}));
                let mut check = json!({"candidate":"c","base":"b","status":"warn",
                    "execution_scope":{"kind":"collect","manifest":"state/manifest.json"},
                    "judges":[{"id":"routes"},{"id":"projects","response":{"outputs":{"collected_completion":{
                        "status":"passed","source_sha256":digest,"reports":used}}}},{"id":"workflow"}]});
                if matches!(case,"bad-source"|"null-source"|"absent-source") {
                    check["judges"][0]["response"]["outputs"]["collected_completion"]=json!({"status":"superseded","source_sha256":if case=="bad-source" {digest.as_str()} else {"wrong"}});
                    check["judges"][2]["response"]["outputs"]["collected_completion"]=Value::Null;
                }
                let last=&mut check["judges"][1]["response"]["outputs"]["collected_completion"];
                match case {
                    "bad-source" => last["source_sha256"] = json!("wrong"),
                    "null-source" => last["source_sha256"] = Value::Null,
                    "absent-source" => {last.as_object_mut().unwrap().remove("source_sha256");},
                    _ => {}
                }
                write(root,"check.json",check);
                Ok(vec![])
            }, |p| {
                projected += 1;
                Ok(p.clone())
            }).unwrap();
            assert_eq!(result["status"], status, "{case}: {result}");
            assert_eq!(projected, projections, "{case}");
            if detail == "judgment manifest digest" {
                assert_eq!(calls, 2);
                assert_eq!(result["judgment"], Value::Null);
                assert_eq!(
                    result["diagnostics"],
                    json!([{"kind":"conflict","detail":detail}])
                );
                continue;
            }
            assert_eq!(result["judgment"]["completion"], "passed");
            if !detail.is_empty() {
                assert_eq!(calls, 2);
                assert_eq!(result["units"], json!([]));
                assert_eq!(
                    result["diagnostics"],
                    json!([{"kind":status,"detail":detail}])
                );
                continue;
            }
            assert_eq!(calls, 3);
            assert_eq!(result["units"].as_array().unwrap().len(), 1);
            let item = &result["units"][0];
            assert_eq!(item["manifest"], "manifest.json#/reports/2");
            assert_eq!(item["gather"], "gather.json#/result/units/0");
            assert_eq!(item["report"], "ui.json");
            assert_eq!(item["report_bytes_equal"], true);
            if case == "not-admitted" {
                assert_eq!(item.get("admission"), Some(&Value::Null));
            } else {
                assert_eq!(
                    item["admission"],
                    json!({"status":"accepted","source":"check.json#/judges/1/response/outputs/collected_completion/reports/1"})
                );
            }
        }
    }

    #[test]
    fn producer_observations_never_come_from_gather_fields() {
        let name = "chrono-unit-ui-92-1";
        let doc =
            json!({"candidate":"c","status":"pass","execution_scope":{"kind":"unit","unit":"ui"}});
        let bytes = serde_json::to_vec(&doc).unwrap();
        let digest = hash(&bytes);
        let mut newline = bytes.clone();
        newline.push(b'\n');
        let different = hash(&newline);
        for (case, status, downloads, id, actual) in [
            ("off", "resolved", 0, Some(12), None),
            ("same", "resolved", 1, Some(12), Some((&digest, true))),
            (
                "newline",
                "conflict",
                1,
                Some(12),
                Some((&different, false)),
            ),
            ("offline", "transport", 1, Some(12), None),
            ("no-file", "missing", 1, Some(12), None),
            ("expired", "missing", 0, None, None),
            ("missing", "missing", 0, None, None),
            ("duplicate", "conflict", 0, None, None),
            ("wrong-run", "conflict", 0, None, None),
            ("zero", "conflict", 0, None, None),
        ] {
            let mut req = request();
            req["verify_originals"] = json!(case != "off");
            let mut calls = 0;
            let result = query(
                &req.to_string(),
                |args| {
                    if args[0] == "api" {
                        assert_eq!(
                            args,
                            [
                                "api",
                                "repos/org/host/actions/runs/92/artifacts?per_page=100",
                                "--paginate",
                                "--slurp",
                            ]
                        );
                        let mut rows = vec![json!({"name":"chrono-collection-92-3","id":11,
                            "expired":false,"workflow_run":{"id":92}})];
                        let row = json!({"name":name,"id":if case=="zero" {0} else {12},
                            "expired":case=="expired","workflow_run":{"id":if case=="wrong-run" {99} else {92}}});
                        if case != "missing" {
                            rows.push(row.clone());
                        }
                        if case == "duplicate" {
                            rows.push(row);
                        }
                        return Ok(serde_json::to_vec(&json!([{"artifacts":rows}])).unwrap());
                    }
                    let archive = if calls == 0 { "chrono-collection-92-3" } else { name };
                    assert_eq!(args.len(), 9);
                    assert_eq!(
                        args[..8],
                        ["run", "download", "92", "--repo", "org/host", "--name", archive, "--dir"]
                    );
                    let root = Path::new(&args[8]);
                    assert!(root.is_dir());
                    calls += 1;
                    if calls == 1 {
                        let hash = write(root, "ui.json", doc.clone());
                        let manifest = write(root, "manifest.json", json!({"reports":[
                            {"unit":"ui","path":"state/ui.json","sha256":hash}]}));
                        write(root,"gather.json",json!({"schema":"chrono-ci-gather/v1",
                            "repository":"org/host","result":{"candidate":"c","manifest_path":"state/manifest.json",
                            "manifest_sha256":manifest,"units":[{"unit":"ui","run":92,"attempt":1,
                            "latest_job_attempt":2,"job_id":231,"conclusion":"success","artifact_id":999,
                            "workflow_source_revision":"fixed","workflow_sha256":"observed",
                            "report_bytes_equal":true,"original_report_sha256":"unobserved",
                            "original_gap":{"kind":"stale"}}]}}));
                        write(root,"check.json",json!({"candidate":"c","status":"fail",
                            "execution_scope":{"kind":"collect","manifest":"state/manifest.json"}}));
                    } else {
                        match case {
                            "offline" => return Err("connection closed".into()),
                            "no-file" => (),
                            "same" => fs::write(root.join("check.json"), &bytes).unwrap(),
                            "newline" => fs::write(root.join("check.json"), &newline).unwrap(),
                            _ => panic!("unexpected download for {case}"),
                        }
                    }
                    Ok(vec![])
                },
                |_| panic!("no process in the unit report"),
            )
            .unwrap();
            let item = &result["units"][0];
            assert_eq!(calls, downloads + 1, "{case}");
            assert_eq!(result["status"], status, "{case}: {result}");
            assert_eq!(result["judgment"]["status"], "fail");
            assert_eq!(item["report_sha256"], digest);
            assert_eq!(item["workflow_source_revision"], "fixed");
            assert_eq!(item["workflow_sha256"], "observed");
            assert_eq!(item["attempt"], 1);
            assert_eq!(item["latest_job_attempt"], 2);
            assert_eq!(
                item.get("artifact_id").cloned(),
                id.map(Value::from),
                "{case}"
            );
            if let Some((sha, equal)) = actual {
                assert_eq!(item["original_report_sha256"], *sha, "{case}");
                assert_eq!(item["report_bytes_equal"], equal, "{case}");
            } else {
                assert!(item.get("report_bytes_equal").is_none(), "{case}: {item}");
                assert!(item.get("original_report_sha256").is_none(), "{case}");
            }
            if status == "resolved" {
                assert!(item.get("original_gap").is_none());
                assert_eq!(result["diagnostics"], json!([]));
            } else {
                assert_eq!(item["original_gap"]["kind"], status, "{case}");
                assert_eq!(item["original_gap"]["artifact"], name);
                assert_eq!(result["diagnostics"], json!([item["original_gap"]]));
            }
        }
    }

    #[test]
    fn preserves_which_original_failed() {
        for issue in ["missing", "transport", "conflict"] {
            let result = answer(json!({}), issue);
            assert_eq!(result["status"], issue, "{result}");
            assert!(!result["diagnostics"].as_array().unwrap().is_empty());
        }
        assert_eq!(answer(json!({"unit":"absent"}), "")["status"], "missing");
        assert_eq!(
            answer(json!({"failure_id":"absent"}), "")["status"],
            "missing"
        );
        assert!(
            query(
                "{}",
                |_| panic!("invalid requests must not read GitHub"),
                |_| panic!()
            )
            .is_err()
        );
        let mismatch = answer(json!({"verify_originals":true}), "unavailable");
        assert_eq!(mismatch["status"], "conflict");
        assert_eq!(mismatch["diagnostics"].as_array().unwrap().len(), 2);
        assert_eq!(mismatch["units"][0]["original_gap"]["kind"], "transport");
        assert_eq!(mismatch["units"][1]["report_bytes_equal"], false);
        assert_eq!(
            mismatch["diagnostics"][1],
            json!({"kind":"conflict","detail":"producer check.json digest",
                "unit":"db","artifact":"chrono-unit-db-92-3"})
        );
        assert_eq!(mismatch["units"][0]["latest_job_attempt"], 2);
        let miss = answer(
            json!({"verify_originals":true, "failure_id":"absent"}),
            "unavailable",
        );
        assert_eq!(miss["diagnostics"].as_array().unwrap().len(), 3);
        for i in 0..2 {
            assert_eq!(miss["diagnostics"][i], miss["units"][i]["original_gap"]);
        }
        for key in ["collection", "manifest", "judgment", "units"] {
            assert!(!mismatch[key].is_null());
            assert_eq!(miss[key], mismatch[key], "{key}");
        }
        assert_eq!(miss["status"], "missing");
        assert_eq!(miss["judgment"]["status"], "fail");
        assert_eq!(miss["units"][1]["report_bytes_equal"], false);
        assert_eq!(miss["diagnostics"][0]["kind"], "transport");
        assert_eq!(miss["diagnostics"][1]["kind"], "conflict");
        assert_eq!(
            miss["diagnostics"][2],
            json!({"kind":"missing","detail":"failure_id"})
        );
        let missing = answer(json!({"verify_originals":true}), "absent");
        assert_eq!(missing["status"], "missing");
        assert!(missing["units"][0].get("report_bytes_equal").is_none());
    }
}
