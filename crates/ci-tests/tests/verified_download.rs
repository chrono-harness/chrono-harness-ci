//! 下载状态与停止条件的独立预期，同时由 Verus 和普通 Rust 测试执行。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../ci/src/verified_download.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_ci::verified_download as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(verus_keep_ghost)]
mod active_publisher;
#[cfg(verus_keep_ghost)]
#[path = "fixtures/mock_publisher_gh.rs"]
mod mock_publisher_gh;
mod run_trace;

verus! {

#[cfg(verus_keep_ghost)]
fn transport_preserves_setup_errors_before_using_storage() {
    let result = policy::attached_transport("gh", Some("resolved-path"),
        |program:&str,path:&str| -> (r:Result<u8,u8>)
            ensures program@ == "gh"@ && path@ == "resolved-path"@ ==> r == Ok::<u8,u8>(3),
            { Ok(3) },
        |p:u8| -> (r:Result<u8,u8>) ensures p==3 ==> r==Err::<u8,u8>(17), { Err(17) },
        || -> (r:Result<u8,u8>) ensures r==Err::<u8,u8>(29), { Err(29) },
    );
    assert(result == Err::<(u8,u8),u8>(17));
}

#[cfg(verus_keep_ghost)]
fn unit_context_rejection_precedes_every_report_error() {
    let context = || -> (r:Result<(u8,String),String>) ensures r matches Err(e) && e@ == "context denied"@,
        { Err("context denied".to_owned()) };
    let report = || -> (r:Result<(u8,String),String>) ensures r matches Err(e) && e@ == "report denied"@,
        { Err("report denied".to_owned()) };
    let result = policy::downloaded_unit(Some("first"),Some("second"),context,report);
    assert(result matches Err(e) && e@ == "context denied"@);
}

#[cfg(verus_keep_ghost)]
fn adoption_depends_on_presence_only(failed:bool) {
    use policy::retained_diagnostic;
    let absent = retained_diagnostic(failed,
        || -> (r:Result<Option<bool>,u8>) ensures r == Ok::<Option<bool>,u8>(None) { Ok(None) });
    let present = retained_diagnostic(failed,
        || -> (r:Result<Option<bool>,u8>) ensures r == Ok::<Option<bool>,u8>(Some(false)) { Ok(Some(false)) });
    let refused = retained_diagnostic(failed,
        || -> (r:Result<Option<bool>,u8>) ensures r == Err::<Option<bool>,u8>(7) { Err(7) });
    assert(absent == Ok::<bool,u8>(false));
    assert(present == Ok::<bool,u8>(failed));
    if failed { assert(refused == Err::<bool,u8>(7)); }
    else { assert(refused == Ok::<bool,u8>(false)); }
}

#[cfg(verus_keep_ghost)]
fn collection_publication_keeps_the_first_error(
    slot: &str, original: &str, paths: &[String],
) {
    use policy::publish_gather;
    let reference = |s: &str, p: &str, i: &[String]| -> (r: Result<(),u8>)
        ensures s == slot && p == original && i == paths ==> r == Err::<(),u8>(7)
        { Err(7) };
    let rejected = publish_gather(slot,original,paths,reference,
        |_: &str| -> (r: Result<(),u8>) ensures r == Err::<(),u8>(8) { Err(8) },
        |_: &str, _: &str| -> (r: Result<(),u8>) ensures r == Err::<(),u8>(9) { Err(9) },
    );
    assert(rejected == Err::<(),u8>(7));
}

#[cfg(verus_keep_ghost)]
fn bounded_detector_read_preserves_both_arguments(directory: &str, member: &str) {
    let read = |path: String, limit: u64| -> (out: Result<u64,u8>)
        ensures path@ == directory@ + "/"@ + member@ && limit == 12345 ==> out == Err::<u64,u8>(13),
        { Err(13) };
    let read = policy::read_detector_member(directory,member,12345,read);
    assert(read == Err::<u64,u8>(13));
}

#[cfg(verus_keep_ghost)]
fn template_run_errors_precede_unsuccessful_status(head:&str, tree:&str) {
    use policy::{DevelopmentRun,template_run};
    let bad_id = DevelopmentRun { repo:false, head_repo:true, push:true, branch:true, workflow:true,
        complete:true, success:false, head:true, id:Some(0), attempt:None };
    let a = template_run((bad_id,None,None),head,tree);
    assert(a matches Err(e) && e@ == "missing template run identity"@);
    let bad_attempt = DevelopmentRun { repo:false, head_repo:true, push:true, branch:true, workflow:true,
        complete:true, success:false, head:true, id:Some(12), attempt:Some(0) };
    let b = template_run((bad_attempt,None,None),head,tree);
    assert(b matches Err(e) && e@ == "missing template attempt"@);
}

#[cfg(verus_keep_ghost)]
fn same_tree_does_not_replace_the_commit(head:&str, different:&str, tree:&str)
    requires head@ != different@,
{
    use policy::{DevelopmentRun,template_run};
    let run = DevelopmentRun { repo:true, head_repo:true, push:true, branch:true, workflow:true,
        complete:true, success:true, head:true, id:Some(12), attempt:Some(7) };
    let result = template_run((run,Some(different),Some(tree)),head,tree);
    assert(result == Ok::<_,&str>(None));
}

#[cfg(verus_keep_ghost)]
fn template_receipt_keeps_job_and_attempt(head:&str,tree:&str) {
    use policy::{DevelopmentRun,template_receipt};
    let mut rows = Vec::new();
    rows.push(12u64);
    let read = |row:&u64| -> (o:(DevelopmentRun,Option<&str>,Option<&str>))
        ensures o.0.repo && o.0.head_repo && o.0.push && o.0.branch && o.0.workflow &&
            o.0.complete && o.0.success && o.0.head && o.0.id == Some(*row) &&
            o.0.attempt == Some(7) && o.1 == Some(head) && o.2 == Some(tree),
        {
            (DevelopmentRun { repo:true, head_repo:true, push:true, branch:true, workflow:true,
                complete:true, success:true, head:true, id:Some(*row), attempt:Some(7) },Some(head),Some(tree))
        };
    let job = |repo:u64,run:u64,n:u64,commit:&str| -> (o:Result<Option<u64>,String>)
        ensures repo == 2 && run == 12 && n == 7 && commit@ == head@ ==> o == Ok::<_,String>(Some(14)),
        { Ok(Some(14)) };
    let result = template_receipt(Some(&rows),2,head,tree,read,job);
    assert(result == Ok::<_,String>(Some((12,7,14))));
}

#[cfg(verus_keep_ghost)]
fn template_checked_job_failure_is_not_a_missing_step(error:String) {
    use policy::template_job;
    let check = template_job(Err(error),
        |_:&u8| -> (u64,Option<&Vec<u8>>) { (14,None) },
        |_:&u8| -> (&str,&str,&str) { ("","","") });
    assert(check == Ok::<_,String>(None));
}

#[cfg(verus_keep_ghost)]
fn template_steps_require_one_complete_success(duplicate:bool) {
    use policy::{canonical_check,step_observations,named_check,passed_check,one_check,CheckStep};
    let mut steps = Vec::new();
    steps.push(true);
    steps.push(false);
    if duplicate { steps.push(true); }
    let read = |v:&bool| -> (s:(&str,&str,&str))
        ensures s.0@ == (if *v { "Canonical harness check"@ } else { "Post"@ }),
            s.1@ == "completed"@, s.2@ == "success"@,
        { (if *v { "Canonical harness check" } else { "Post" },"completed","success") };
    let result = canonical_check(&steps,read);
    proof {
        reveal_strlit("Post"); reveal_strlit("Canonical harness check");
        assert("Post"@[0] != "Canonical harness check"@[0]);
        assert forall|p:Seq<CheckStep>| #[trigger] step_observations(&steps,read,p)
            implies (p.len() == steps.len() ==> one_check(p) == !duplicate) &&
                (!duplicate ==> forall|i:int| 0 <= i < p.len() && #[trigger] named_check(p[i])
                    ==> i == 0 && passed_check(p[i])) by {
            if p.len() >= 1 {
                assert(read.ensures((&steps[0],),p[0]));
                assert(named_check(p[0]) && passed_check(p[0]));
            }
            if p.len() >= 2 {
                assert(read.ensures((&steps[1],),p[1]));
                assert(!named_check(p[1]));
            }
            if p.len() == 3 {
                assert(read.ensures((&steps[2],),p[2]));
                assert(named_check(p[2]));
                assert(!one_check(p));
            }
        }
    }
    assert(result == !duplicate);
}

#[cfg(verus_keep_ghost)]
proof fn tree_names()
    ensures "head"@ + "^{tree}"@ == "head^{tree}"@,
        "base"@ + "^{tree}"@ == "base^{tree}"@,
        "base^{tree}"@ != "head^{tree}"@,
{
    reveal_strlit("head"); reveal_strlit("base"); reveal_strlit("^{tree}");
    reveal_strlit("head^{tree}"); reveal_strlit("base^{tree}");
    assert("head"@ + "^{tree}"@ =~= "head^{tree}"@);
    assert("base"@ + "^{tree}"@ =~= "base^{tree}"@);
    assert("base^{tree}"@[0] != "head^{tree}"@[0]);
}

#[cfg(verus_keep_ghost)]
fn template_requires_the_original_source_commit(cached:bool, equal:bool) {
    use policy::template_observation;
    proof {
        tree_names();
        reveal_strlit("root"); reveal_strlit("different");
        assert("root"@[0] != "different"@[0]);
        reveal_strlit("https://github.com/"); reveal_strlit("org/template"); reveal_strlit(".git");
        reveal_strlit("https://github.com/org/template.git");
        assert("https://github.com/"@ + "org/template"@ + ".git"@ =~= "https://github.com/org/template.git"@);
    }
    let git = |a:&[&str]| -> (r:Result<String,String>)
        ensures a@.len() == 3 && a@[0]@ == "rev-parse"@ && a@[1]@ == "--verify"@ ==>
            (r matches Ok(t) && t@ == if a@[2]@ == "head^{tree}"@ { "root"@ }
                else if a@[2]@ == "base^{tree}"@ && equal { "root"@ } else { "different"@ }),
    {
        if a.len() == 3 && (a[2] == "head^{tree}" || (equal && a[2] == "base^{tree}")) {
            Ok("root".to_string())
        } else { Ok("different".to_string()) }
    };
    let query = |s:u8,repo:&str,event:&u8,head:&str,tree:&str| -> (r:(u8,Result<Option<u8>,String>))
        ensures s == 0 && repo@ == "owner/repo"@ && *event == 3 && head@ == "head"@ && tree@ == "root"@
            ==> r == (1u8,Ok::<_,String>(Some(7u8))),
        { (1,Ok(Some(7))) };
    let present = |base:&str| -> (r:Result<bool,String>)
        ensures base@ == "base"@ ==> r == Ok::<_,String>(cached), { Ok(cached) };
    let fetch = |a:&[&str]| -> (r:Result<String,String>)
        ensures !cached && a@.len() == 7 && a@[0]@ == "fetch"@ && a@[1]@ == "--no-write-fetch-head"@
            && a@[2]@ == "--no-tags"@ && a@[3]@ == "--no-recurse-submodules"@ && a@[4]@ == "--depth=1"@
            && a@[5]@ == "https://github.com/org/template.git"@ && a@[6]@ == "base"@ ==> r is Ok,
        { Ok(String::new()) };
    let require = |base:&str| -> (r:Result<(),String>)
        ensures base@ == "base"@ ==> r is Ok, { Ok(()) };
    let out = template_observation(0u8,"owner/repo",&3u8,"head",git,query,
        |proof:&u8| -> (f:(Option<&str>,Option<&str>))
            ensures *proof == 7 ==> f == (Some("base"),Some("org/template")),
            { (Some("base"),Some("org/template")) },present,fetch,require);
    assert(out.0 == 1);
    if equal { assert(out.1 == Ok::<_,String>(Some(7u8))); }
    else { assert(out.1 matches Err(e) && e@ == "fetched template tree differs from the generated root"@); }
}

#[cfg(verus_keep_ghost)]
fn template_missing_fields(commit:bool) {
    let out = policy::template_observation((),"repo",&(),"head",
        |_:&[&str]| -> (r:Result<String,String>) ensures r is Ok, { Ok(String::new()) },
        |_:(),_:&str,_:&(),_:&str,_:&str| -> (r:((),Result<Option<()>,String>))
            ensures r.1 == Ok::<_,String>(Some(())), { ((),Ok(Some(()))) },
        |_:&()| -> (f:(Option<&str>,Option<&str>))
            ensures (f.0 is Some) == commit && f.1 is None, { (if commit {Some("base")} else {None},None) },
        |_:&str| -> Result<bool,String> { Ok(false) },
        |_:&[&str]| -> Result<String,String> { Ok(String::new()) },
        |_:&str| -> Result<(),String> { Ok(()) });
    assert(out.1 matches Err(e) && e@ == if commit { "missing template repository"@ } else { "missing template commit"@ });
}

#[cfg(verus_keep_ghost)]
fn template_source_error_or_absence(failed:bool, why:String) {
    let out = policy::template_observation(0u8,"repo",&(),"head",
        |_:&[&str]| -> (r:Result<String,String>) ensures r is Ok, { Ok(String::new()) },
        |_:u8,_:&str,_:&(),_:&str,_:&str| -> (r:(u8,Result<Option<()>,String>))
            ensures r.0 == 1 && r.1 == if failed { Err::<Option<()>,_>(why) } else { Ok::<_,String>(None) },
            { (1,if failed {Err(why)} else {Ok(None)}) },
        |_:&()| -> (Option<&str>,Option<&str>) { (None,None) },
        |_:&str| -> Result<bool,String> { Ok(false) },
        |_:&[&str]| -> Result<String,String> { Ok(String::new()) },
        |_:&str| -> Result<(),String> { Ok(()) });
    assert(out.0 == 1);
    if failed { assert(out.1 == Err::<Option<()>,_>(why)); }
    else { assert(out.1 == Ok::<_,String>(None)); }
}

#[cfg(verus_keep_ghost)]
fn template_first_git_error(stage:u8, why:&str) {
    proof { tree_names(); }
    let out = policy::template_observation(0u8,"repo",&(),"head",
        |a:&[&str]| -> (r:Result<String,String>)
            ensures a@.len() == 3 ==> if stage == 0 || a@[2]@ == "base^{tree}"@ {
                r matches Err(e) && e@ == why@
            } else { r is Ok },
            { if stage == 0 || (a.len() == 3 && a[2] == "base^{tree}") { Err(why.to_string()) }
              else { Ok("root".to_string()) } },
        |_:u8,_:&str,_:&(),_:&str,_:&str| -> (r:(u8,Result<Option<()>,String>))
            ensures r == (1u8,Ok::<_,String>(Some(()))), { (1,Ok(Some(()))) },
        |_:&()| -> (f:(Option<&str>,Option<&str>))
            ensures f == (Some("base"),Some("repo")), { (Some("base"),Some("repo")) },
        |_:&str| -> (r:Result<bool,String>)
            ensures if stage == 1 { r matches Err(e) && e@ == why@ } else { r == Ok::<_,String>(false) },
            { if stage == 1 { Err(why.to_string()) } else { Ok(false) } },
        |_:&[&str]| -> (r:Result<String,String>)
            ensures if stage == 2 { r matches Err(e) && e@ == why@ } else { r is Ok },
            { if stage == 2 { Err(why.to_string()) } else { Ok(String::new()) } },
        |_:&str| -> (r:Result<(),String>)
            ensures if stage == 3 { r matches Err(e) && e@ == why@ } else { r is Ok },
            { if stage == 3 { Err(why.to_string()) } else { Ok(()) } });
    assert(out.0 == if stage == 0 { 0u8 } else { 1u8 });
    assert(out.1 matches Err(e) && e@ == why@);
}

#[cfg(verus_keep_ghost)]
fn promotion_requires_history_then_candidate_parents(repo:&str, base:&str, head:&str, why:String) {
    use policy::promotion_observation;
    let refused = promotion_observation(0u8,"push",&7u8,repo,base,head,
        |_:u8,_:&str,_:&str,_:&str| -> (r:(u8,Result<(),String>))
            ensures r == (1u8,Err::<(),String>(why)), { (1,Err(why)) },
        |_:&str| -> Result<Vec<String>,String> { Ok(Vec::new()) },
        |_:u8,_:&str,_:&u8,_:&str,_:&str,_:&str,_:&Vec<String>| -> (u8,Result<u8,String>) { (2,Ok(3)) });
    assert(refused == (1u8,Err::<u8,String>(why)));

    let check = |s:u8,a:&str,b:&str,c:&str| -> (r:(u8,Result<(),String>))
        ensures s == 0 && a@ == repo@ && b@ == base@ && c@ == head@ ==> r == (1u8,Ok::<(),String>(())),
        { (1,Ok(())) };
    let parents = |c:&str| -> (r:Result<Vec<String>,String>)
        ensures c@ == head@ ==> (r matches Ok(p) && p@.len() == 1 && p@[0]@ == base@),
        { let mut p = Vec::new(); p.push(base.to_string()); Ok(p) };
    let source = |s:u8,event:&str,payload:&u8,a:&str,b:&str,c:&str,p:&Vec<String>| -> (r:(u8,Result<u8,String>))
        ensures s == 1 && event@ == "push"@ && *payload == 7 && a@ == repo@ && b@ == base@ && c@ == head@
            && p@.len() == 1 && p@[0]@ == base@ ==> r == (2u8,Ok::<u8,String>(9u8)),
        { (2,Ok(9)) };
    let accepted = promotion_observation(0u8,"push",&7u8,repo,base,head,check,parents,source);
    assert(accepted == (2u8,Ok::<u8,String>(9u8)));
}

#[cfg(verus_keep_ghost)]
fn original_observation_and_bytes_reach_the_writer(dir:&str) {
    use policy::{Evidence,deliver};
    let observe = |s:u8| -> (r:(u8,Result<u8,String>))
        ensures s == 1 ==> r == (2u8,Ok::<u8,String>(3u8)), { (2,Ok(3)) };
    let encode = |s:&u8,v:Option<&u8>,e:Option<&String>| -> (r:Result<Vec<u8>,String>)
        ensures *s == 2 && v == Some(&3u8) && e is None ==> (r matches Ok(b) && b@ == seq![42u8]),
        { let mut bytes = Vec::new(); bytes.push(42u8); Ok(bytes) };
    let write = |path:String,bytes:Vec<u8>| -> (r:Result<(),String>)
        ensures path@ == dir@ + "promotion.json"@ && bytes@ == seq![42u8] ==> r == Ok::<(),String>(()),
        { Ok(()) };
    let close = |s:u8| -> (r:Result<(),String>) ensures s == 2 ==> r == Ok::<(),String>(()), { Ok(()) };
    let out = deliver(Evidence::Promotion(Some(dir)),1u8,observe,encode,write,close);
    assert(out == Ok::<u8,String>(3u8));
}

#[cfg(verus_keep_ghost)]
fn observation_and_both_retention_failures(why:String, save:String, close:String) {
    use policy::{Evidence,deliver};
    let expected = why.as_str().to_string();
    let observe = |_:()| -> (r:((),Result<(),String>))
        ensures r == ((),Err::<(),String>(why)), { ((),Err(why)) };
    let encode = |_:&(),v:Option<&()>,e:Option<&String>| -> (r:Result<Vec<u8>,String>)
        ensures v is None && e is Some && e.unwrap()@ == expected@ ==> r is Ok, { Ok(Vec::new()) };
    let write = |_:String,_:Vec<u8>| -> (r:Result<(),String>)
        ensures r == Err::<(),String>(save), { Err(save) };
    let end = |_:()| -> (r:Result<(),String>)
        ensures r == Err::<(),String>(close), { Err(close) };
    let out = deliver(Evidence::Origin("logs/"),(),observe,encode,write,end);
    assert(out matches Err(e) && e@ == why@ + "; origin evidence: "@ + save@);
}

#[cfg(verus_keep_ghost)]
fn promotion_parent_failure_is_original(head:&str, why:String) {
    use policy::promotion_observation;
    let checked = |_:(),_:&str,_:&str,_:&str| -> (r:((),Result<(),String>))
        ensures r == ((),Ok::<(),String>(())), { ((),Ok(())) };
    let parents = |tip:&str| -> (r:Result<Vec<String>,String>)
        ensures tip@ == head@ ==> r == Err::<Vec<String>,String>(why), { Err(why) };
    let out = promotion_observation((),"push",&(),"repo","base",head,checked,parents,
        |_:(),_:&str,_:&(),_:&str,_:&str,_:&str,_:&Vec<String>| -> ((),Result<(),String>) { ((),Ok(())) });
    assert(out == ((),Err::<(),String>(why)));
}

#[cfg(verus_keep_ghost)]
fn first_publication_requires_directory_before_encoding(encoding:String) {
    use policy::{Evidence,deliver};
    let absent = deliver(Evidence::First(None),(),
        |_:()| -> ((),Result<(),String>) { ((),Ok(())) },
        |_:&(),_:Option<&()>,_:Option<&String>| -> Result<Vec<u8>,String> { Ok(Vec::new()) },
        |_:String,_:Vec<u8>| -> Result<(),String> { Ok(()) },
        |_:()| -> Result<(),String> { Ok(()) });
    assert(absent matches Err(e) && e@ == "missing detector evidence directory"@);
    let failed = deliver(Evidence::First(Some("logs/")),(),
        |_:()| -> ((),Result<(),String>) { ((),Ok(())) },
        |_:&(),_:Option<&()>,_:Option<&String>| -> (r:Result<Vec<u8>,String>)
            ensures r == Err::<Vec<u8>,String>(encoding), { Err(encoding) },
        |_:String,_:Vec<u8>| -> Result<(),String> { Ok(()) },
        |_:()| -> Result<(),String> { Ok(()) });
    assert(failed == Err::<(),String>(encoding));
}

#[cfg(verus_keep_ghost)]
fn baseline_close_failure_after_save(dir:&str, unit:&str, why:String, close:String) {
    use policy::{Evidence,deliver};
    let observe = |_:()| -> (r:((),Result<(),String>))
        ensures r == ((),Err::<(),String>(why)), { ((),Err(why)) };
    let encode = |_:&(),_:Option<&()>,_:Option<&String>| -> (r:Result<Vec<u8>,String>)
        ensures r is Ok, { Ok(Vec::new()) };
    let write = |path:String,_:Vec<u8>| -> (r:Result<(),String>)
        ensures path@ == dir@ + "baseline-"@ + unit@ + ".json"@ ==> r == Ok::<(),String>(()), { Ok(()) };
    let end = |_:()| -> (r:Result<(),String>) ensures r == Err::<(),String>(close), { Err(close) };
    let out = deliver(Evidence::Baseline(dir,unit),(),observe,encode,write,end);
    assert(out matches Err(e) && e@ == why@ + "; protected baseline evidence: "@ + close@);
}

#[cfg(verus_keep_ghost)]
fn promotion_checks_original_run_and_job(name:&str, head:&str) {
    use policy::{DevelopmentRun,checked_development,checked_page};
    let changed = checked_page(3,Some(4),u64::MAX,1);
    let overflow = checked_page(3,Some(3),u64::MAX,1);
    assert(changed matches Err(e) && e@ == "inconsistent promotion source workflow count"@);
    assert(overflow matches Err(e) && e@ == "promotion source workflow count overflow"@);
    let r = DevelopmentRun { repo:true, head_repo:true, push:true, branch:true, workflow:true,
        complete:true, success:true, head:true, id:Some(38), attempt:Some(2) };
    let job = |id:u64,n:u64,h:&str,start:u64,label:String| -> (o:Result<(u64,u64,String),String>)
        ensures o == Ok::<_,String>((id,n,label)),
        { Ok((id,n,label)) };
    let result = checked_development(Ok(Some(r)),head,name,true,job);
    assert(result matches Ok(Some((38,2,(38,2,s)))) && s@ == name@ + " / push"@);
}

#[cfg(verus_keep_ghost)]
fn promotion_identity_precedes_missing_attempt(head:&str) {
    use policy::{DevelopmentRun,checked_development};
    let run = DevelopmentRun { repo:true, head_repo:false, push:true, branch:true, workflow:true,
        complete:true, success:true, head:true, id:None, attempt:None };
    let result = checked_development(Ok(Some(run)),head,"check",false,
        |_:u64,_:u64,_:&str,_:u64,_:String| -> Result<(),String> { Ok(()) });
    assert(result matches Err(e) && e@ == "accepted promotion source differs from declared development check"@);
}

#[cfg(verus_keep_ghost)]
fn failed_acquisition_keeps_the_original_and_both_errors(
    originals: &mut policy::GatherOriginals, path: String, transfer: String, close: String,
) {
    let create = || -> (r: Result<(String, bool), String>)
        ensures r == Ok::<(String, bool), String>((path, true))
        { Ok((path, true)) };
    let download = |dir: &str, publication: Option<&str>| -> (r: Result<String, String>)
        ensures r == Err::<String, String>(transfer)
        { Err(transfer) };
    let complete = |name: &str, result: &Result<String, String>| -> (r: Result<(), String>)
        ensures r == Err::<(), String>(close)
        { Err(close) };
    let observed = originals.acquire(create, download, complete);
    assert(observed == Err::<String, String>(transfer));
    assert(originals.paths@ == old(originals).paths@.push(path));
    assert(originals.storage_error == Some(close));
}

#[cfg(verus_keep_ghost)]
fn conflicting_trace_evidence() {
    use policy::run_trace::{archive, bound_report, replace_status, requested};
    let duplicate = archive(true,true,Some(1),false);
    let expired = archive(false,true,Some(1),false);
    let different_base = bound_report(true,true,true,true,true,false);
    let wrong_job = requested(true,Some(3),4);
    let conflict = replace_status(false,true);
    assert(duplicate == Err::<(),bool>(true));
    assert(expired == Err::<(),bool>(false));
    assert(!different_base && !wrong_job && conflict);
}

#[cfg(verus_keep_ghost)]
fn aggregate_requires_all_originals_and_same_endpoints() {
    use policy::{composition,check_context,producer_matches,native_parent};
    let missing = composition(2,1,2,false,false,true);
    let failed = composition(2,2,2,true,true,true);
    let empty = composition(0,0,0,false,false,false);
    let cross = composition(1,1,1,false,true,true);
    let same = composition(1,1,1,false,false,true);
    let changed = check_context(false,true,true,true,true);
    let stale = native_parent(true,7,7,true,1,2);
    let future = producer_matches("chrono-ci-production/v1","r","r",7,7,"u","u",1,4,3,"a","a",true,true);
    let absent = producer_matches("chrono-ci-production/v1","r","r",7,7,"u","u",1,3,3,"a","a",true,false);
    assert(missing is Err && failed is Err && empty is Ok && empty.unwrap() is None);
    assert(cross is Ok && cross.unwrap() is Capture && same is Ok && same.unwrap() is Compose);
    assert(changed is Err && !stale && !future && !absent);
}

#[cfg(verus_keep_ghost)]
fn paired_storage_failures() {
    let both = policy::retained_result(Err::<u8,u8>(1),Err(2));
    let store = policy::retained_result(Ok::<u8,u8>(7),Err(2));
    let closed = policy::baseline_result(Err::<(),u8>(1u8),Ok(()),Err(3u8));
    let late = policy::download_accepted(false,false,0);
    assert(both == Err::<u8,u8>(1) && store == Err::<u8,u8>(2));
    assert(closed is Both && closed->Both_0 == 1 && closed->Both_1 == 3 && !late);
}

#[cfg(verus_keep_ghost)]
fn command_admission_edges() {
    use policy::observed::valid_command;
    use vstd::string::StringSliceAdditionalSpecFns;
    proof {
        reveal_strlit("");
        reveal_strlit("x");
        reveal_strlit("g\0h");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("x")
            && vstd::string::is_ascii("g\0h"));
        assert("".spec_bytes().len() == 0);
        assert("x".spec_bytes() =~= seq![120u8]);
        assert("g\0h".spec_bytes() =~= seq![103u8, 0, 104]);
    }
    let first = valid_command("x", true, true, 1, 1);
    let last = valid_command("x", true, true, u64::MAX, 67108864);
    let absent = valid_command("", true, true, 60, 1);
    let nul = valid_command("g\0h", true, true, 60, 1);
    let args = valid_command("x", false, true, 60, 1);
    let env = valid_command("x", true, false, 60, 1);
    let timeout = valid_command("x", true, true, 0, 1);
    let zero = valid_command("x", true, true, 1, 0);
    let large = valid_command("x", true, true, 1, 67108865);
    assert(first is Ok && last is Ok);
    assert(absent is Err && nul is Err && nul->Err_0@ == "invalid command/bounds"@);
    assert(args is Err && env is Err && timeout is Err && zero is Err && large is Err);
}

#[cfg(verus_keep_ghost)]
fn exact_streams_preserve_the_business_exit(
    p:policy::observed::CommandObservation<()>, stdout:Vec<u8>, stderr:Vec<u8>,
) requires
    stdout@.len() == 1 && stderr@.len() == 2,
    p.stdout_size == 1 && p.stderr_size == 2,
    p.stdout_sha256@ == "one"@ && p.stderr_sha256@ == "two"@,
    p.launcher_pid == Some(7u32) && p.child_pid == Some(42u32) && p.sha256@ == "exe"@,
    p.exit_code == 37,
{
    use policy::observed::{admit_streams,finish};
    let hash = |data:&Vec<u8>| -> (s:String)
        ensures s@ == (if data@.len() == 1 { "one"@ } else { "two"@ })
    { if data.len() == 1 { "one".to_string() } else { "two".to_string() } };
    let delivered = admit_streams(p,stdout,stderr,Ok(0),hash);
    let receipt = finish(7,"exe",Ok(true),Ok(|| String::new()),Ok(()),delivered);
    assert(receipt is Ok);
    assert(receipt.unwrap().stdout_bytes == stdout && receipt.unwrap().stderr_bytes == stderr);
    assert(receipt.unwrap().exit_code == 37 && receipt.unwrap().argv == p.argv);
}

#[cfg(verus_keep_ghost)]
fn invalid_terminal_and_child(
    unread:policy::observed::CommandObservation<()>, suffix:policy::observed::CommandObservation<()>,
    invalid:policy::observed::CommandObservation<()>, reason:String,
) requires invalid.child_pid == Some(0u32),
{
    use policy::observed::{admit_streams,finish};
    let read = admit_streams(unread,Vec::new(),Vec::new(),Err(reason),|_:&Vec<u8>| String::new());
    let extra = admit_streams(suffix,Vec::new(),Vec::new(),Ok(1),|_:&Vec<u8>| String::new());
    let child = finish(7,"exe",Ok(true),Ok(|| String::new()),Ok(()),Ok(invalid));
    assert(read is Err && read->Err_0 == reason);
    assert(extra is Err && extra->Err_0@ == "observed command stream identity differs"@);
    assert(child is Err && child->Err_0@ == "observed process identity differs"@);
}

#[cfg(verus_keep_ghost)]
fn original_transport_error<F:FnOnce()->String>(wait:String, reader:String, write:String, receive:String) {
    use policy::observed::finish;
    let diagnostic = || -> (s:String) ensures s@ == "launcher"@ { "launcher".to_string() };
    let first = finish::<(),_>(1,"",Err(wait),Err::<F,String>(reader.clone()),Err(write.clone()),Err(receive.clone()));
    let second = finish::<(),_>(1,"",Ok(false),Err::<F,String>(reader.clone()),Err(write.clone()),Err(receive.clone()));
    let third = finish::<(),_>(1,"",Ok(false),Ok(diagnostic),Err(write.clone()),Err(receive.clone()));
    let fourth = finish::<(),_>(1,"",Ok(true),Ok(diagnostic),Err(write.clone()),Err(receive.clone()));
    let fifth = finish::<(),_>(1,"",Ok(true),Ok(diagnostic),Ok(()),Err(receive.clone()));
    assert(first is Err && first->Err_0 == wait);
    assert(second is Err && second->Err_0 == reader);
    assert(third is Err && third->Err_0@ == "launcher"@);
    assert(fourth is Err && fourth->Err_0 == write);
    assert(fifth is Err && fifth->Err_0 == receive);
}

#[cfg(verus_keep_ghost)]
fn installed_runner_prefers_the_host() {
    use policy::observed::installed_runner;
    let local = |name:&str| -> (id:u8)
        requires name@ == ".chrono-harness/bin/chrono-harness"@,
        ensures id == 7u8,
    { 7u8 };
    let file = |path:&u8| -> (ok:bool)
        requires *path == 7u8,
        ensures ok,
    { true };
    let got = installed_runner(local,file,|_:&str| -> Result<u8,String>
        requires false,
    { Ok(8u8) });
    assert(got == Ok::<u8,String>(7u8));
}

#[cfg(verus_keep_ghost)]
fn installed_runner_preserves_search(answer:Result<u8,String>) {
    use policy::observed::installed_runner;
    let local = |name:&str| -> (id:u8)
        requires name@ == ".chrono-harness/bin/chrono-harness"@,
        ensures id == 7u8,
    { 7u8 };
    let file = |path:&u8| -> (ok:bool)
        requires *path == 7u8,
        ensures !ok,
    { false };
    let search = |name:&str| -> (out:Result<u8,String>)
        requires name@ == "chrono-harness"@,
        ensures out == answer,
    { answer };
    let got = installed_runner(local,file,search);
    assert(got == answer);
}

#[cfg(verus_keep_ghost)]
fn observed_failures() {
    use policy::observed::{frame,process_matches,streams_match,completed,Frame};
    let end = frame(79,2,3,0,5);
    let excess = frame(69,2,0,4,5);
    let overflow = frame(79,1,usize::MAX,0,usize::MAX);
    let huge = frame(84,2097153,0,0,0);
    let foreign = process_matches(7,Some(8),Some(1),"","");
    let absent = process_matches(7,Some(7),None,"","");
    let truncated = streams_match(0,(4,5),(4,4),true,true);
    let suffix = streams_match(1,(4,5),(4,5),true,true);
    let bad_digest = streams_match(0,(4,5),(4,5),true,false);
    let diagnostic = || -> (n:u8) ensures n == 3 { 3u8 };
    let error = completed(false,diagnostic,Err(2u8),Err::<u8,u8>(1u8));
    assert(end == Ok::<Frame,&str>(Frame::Stdout(5)));
    assert(excess is Err && overflow is Err && huge is Err);
    assert(!foreign && !absent && !truncated && !suffix && !bad_digest);
    assert(error == Err::<u8,u8>(3u8));
}


#[cfg(verus_keep_ghost)]
fn command_errors_and_export_keep_the_wire_originals(p:&policy::observed::CommandObservation<()>,
    transfer:Option<u8>)
{
    let diagnostic = |exit:i32,bytes:&[u8]| -> (s:String)
        requires exit == p.exit_code, bytes@ == p.stderr_bytes@,
        ensures s@ == "exit"@,
        { "exit".to_owned() };
    let finish = |x:u8,bytes:&[u8]| -> (r:Result<(),String>)
        requires transfer == Some(x), bytes@ == p.stdout_bytes@,
            p.failure is None, p.stdout_complete && p.stderr_complete, p.exit_code == 0,
        ensures r matches Err(e) && e@ == "exchange"@,
        { Err("exchange".to_owned()) };
    let (r,stdout,stderr) = policy::observed::command_streams(p,transfer,diagnostic,finish);
    assert(stdout@ == p.stdout_bytes@ && stderr@ == p.stderr_bytes@);
    if let Some(first) = &p.failure {
        assert(r matches Err(e) && e@ == first@);
    } else if !p.stdout_complete || !p.stderr_complete {
        assert(r matches Err(e) && e@ == "incomplete observed command streams"@);
    } else if p.exit_code != 0 {
        assert(r matches Err(e) && e@ == "exit"@);
    } else if transfer.is_some() {
        assert(r matches Err(e) && e@ == "exchange"@);
    } else {
        assert(r is Ok);
    }
}

/// Even a permission-looking line cannot authorize classification of a partial response.
#[cfg(verus_keep_ghost)]
fn capture_precedes_transport<'a>(failure: Option<&'a str>, out_done: bool, err_done: bool,
    exit: i32, stdout: &'a [u8], stderr: &'a [u8], line: Option<(&'a str,bool)>)
{
    let error = policy::capture_error(failure, out_done, err_done);
    let reply = policy::query_reply(error, exit, stdout, stderr);
    let (accepted, denied) = policy::transport_observation(&reply, line);
    let message = policy::transport_error(accepted, denied, true);
    if failure.is_some() || !out_done || !err_done {
        assert(reply is Failed && !accepted && !denied);
        assert(message is Some && message.unwrap()@ ==
            "GitHub transport failed; original bounded process evidence retained"@);
    } else if exit == 0 {
        assert(reply == policy::Reply::Output(stdout) && message is None);
    } else {
        assert(reply == policy::Reply::Exited(exit, stderr) && message is Some);
    }
}

#[cfg(verus_keep_ghost)]
fn requirements_only_decode_complete_success<'a>(original: &'a str, exit: i32,
    stdout: &'a [u8], stderr: &'a [u8], out_done: bool, err_done: bool)
{
    use policy::{capture_error, query_reply, Reply};
    let failed = query_reply(capture_error(Some(original), out_done, err_done), exit, stdout, stderr);
    assert(failed == Reply::Failed(original));
    let captured = query_reply(capture_error(None, out_done, err_done), exit, stdout, stderr);
    if !out_done || !err_done {
        assert(captured is Failed && captured->Failed_0@ == "incomplete observed command streams"@);
    } else if exit == 0 {
        assert(captured == Reply::Output(stdout));
    } else {
        assert(captured == Reply::Exited(exit, stderr));
    }
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn original_is_read_once_and_only_the_bound_observation_survives() {
    let mut reads = 0;
    for (expected, bound) in [
        (Some("original"), true),
        (Some("other"), false),
        (None, false),
    ] {
        let before = reads;
        let bytes = b"unit event".to_vec();
        let result = policy::downloaded_original(expected, || {
            reads += 1;
            Ok((bytes, "original".to_owned()))
        })
        .unwrap();
        assert_eq!(reads, before + 1);
        assert_eq!(result.is_some(), bound);
        if let Some((payload, digest)) = result {
            assert_eq!(payload, b"unit event");
            assert_eq!(digest, "original");
        }
    }
    let failure = policy::downloaded_original::<String, _>(Some("original"), || {
        reads += 1;
        Err("report read failed".into())
    });
    assert_eq!(failure.unwrap_err(), "report read failed");
    assert_eq!(reads, 4);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn gathered_unit_keeps_the_producer_and_latest_job_distinct() {
    use serde_json::json;

    let digest = "a".repeat(64);
    for (producer, latest, artifact) in [
        (2, 2, "chrono-unit-build-9-2"),
        (1, 2, "chrono-unit-build-9-1"),
    ] {
        let binding = json!({
            "id": 9, "run_attempt": producer,
            "unit_job_id": 34, "latest_job_attempt": latest, "conclusion": "success",
            "production": {"artifact": artifact, "report_sha256": digest}
        });
        let unit = policy::gathered_unit("build", &binding, "rev", b"workflow", &digest).unwrap();
        assert_eq!(unit["unit"], "build");
        assert_eq!(unit["run"], 9);
        assert_eq!(unit["attempt"], producer);
        assert_eq!(unit["latest_job_attempt"], latest);
        assert_eq!(unit["job_id"], 34);
        assert_eq!(unit["conclusion"], "success");
        assert_eq!(unit["artifact"], artifact);
        assert_eq!(unit["report_sha256"], digest);
        let changed = policy::gathered_unit("build", &binding, "rev", b"workflow", &"b".repeat(64));
        assert_eq!(
            changed.unwrap_err(),
            "unit build manifest digest differs from production"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn github_transport_reports_an_explicit_commit_pull_permission_denial() {
    use policy::{capture_error, query_reply, transport_failure};

    let commit = "a".repeat(40);
    let endpoint = format!("repos/o/r/commits/{commit}/pulls?per_page=100");
    let request = ["api", &endpoint, "--paginate", "--slurp"].map(str::to_owned);
    let denied = b"gh: Resource not accessible by integration (HTTP 403)\n";
    let generic = "GitHub transport failed; original bounded process evidence retained";
    let specific = "GitHub denied GET /commits/{sha}/pulls (HTTP 403). This endpoint requires pull-requests: read. Original bounded process evidence retained.";
    let failed = |stderr| query_reply(None, 1, b"", stderr);
    for complete in [
        denied.as_slice(),
        b"gh: Resource not accessible by integration (HTTP 403)",
        b"gh: Resource not accessible by integration (HTTP 403)\r\n",
    ] {
        assert_eq!(
            transport_failure(&request, failed(complete)),
            Some(specific)
        );
    }
    assert_eq!(
        transport_failure(&request, query_reply(None, 2, b"", denied)),
        Some(generic),
    );
    assert_eq!(
        transport_failure(&request, query_reply(None, 0, b"[]", denied)),
        None,
    );
    for stderr in [
        b"gh: API rate limit exceeded (HTTP 403)\n".as_slice(),
        b"gh: Resource not accessible by personal access token (HTTP 403)\n",
        b"gh: Resource not accessible by integration (HTTP 404)\n",
        b"gh: Resource not accessible by integration (HTTP 403)\nHTTP 502\n",
        b"gh: Resource not accessible by integration (HTTP 403)\n\n",
        b"gh: Resource not accessible by integration (HTTP 403)\r",
        b"gh: Resource not accessible by integration (HTTP 403)\n\xff",
        b"",
    ] {
        assert_eq!(transport_failure(&request, failed(stderr)), Some(generic),);
    }
    assert_eq!(
        transport_failure(
            &request,
            query_reply(capture_error(None, true, false), 1, b"", denied)
        ),
        Some(generic),
    );
    assert_eq!(
        transport_failure(
            &request,
            query_reply(
                capture_error(Some("stderr read: interrupted"), true, false),
                1,
                b"[]",
                denied
            )
        ),
        Some(generic),
    );
    for invalid in [
        "repos/o/r/pulls/1".to_string(),
        "repos/o/r/commits/not-an-oid/pulls".to_string(),
        format!("repos//r/commits/{commit}/pulls"),
        format!("repos/o//commits/{commit}/pulls"),
        format!("repos/o/r/extra/commits/{commit}/pulls"),
        format!("repos/o/r/commits/{commit}/pulls/1"),
        format!("repos/o/r/commits/{}/pulls", "0".repeat(40)),
        format!("other/o/r/commits/{commit}/pulls"),
    ] {
        let request = ["api", &invalid, "--paginate", "--slurp"].map(str::to_owned);
        assert_eq!(transport_failure(&request, failed(denied)), Some(generic),);
    }
    for (index, bad) in [(0, "other"), (2, "--silent"), (3, "--verbose")] {
        let mut changed = request.clone();
        changed[index] = bad.into();
        assert_eq!(transport_failure(&changed, failed(denied)), Some(generic));
    }
    assert_eq!(
        transport_failure(&request[..3], failed(denied)),
        Some(generic)
    );
    let mut extra = request.to_vec();
    extra.push("--verbose".into());
    assert_eq!(transport_failure(&extra, failed(denied)), Some(generic));
    let write_request = ["api", &endpoint, "--method", "POST"].map(str::to_owned);
    assert_eq!(
        transport_failure(&write_request, failed(denied)),
        Some(generic)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_download_preserves_the_first_outage_and_each_attempt_duration() {
    use serde_json::json;
    use std::time::Duration;

    let artifact = "chrono-unit-build-9-1";
    let mut rows = [
        json!({"exit_code":1,"stderr_bytes":b"HTTP 503: unavailable".to_vec()}),
        json!({"exit_code":0,"stderr_bytes":[]}),
    ];
    for (index, row) in rows.iter_mut().enumerate() {
        let attempt = index as u32 + 1;
        let success = row["exit_code"] == 0;
        let stderr: Vec<u8> = serde_json::from_value(row["stderr_bytes"].clone()).unwrap();
        let status = policy::http_status(&stderr);
        let retry = policy::retry(
            success,
            false,
            attempt < 2,
            status == Some(503),
            100,
            100,
            true,
        );
        policy::record_download(
            row,
            artifact,
            &format!("run/attempt-{attempt}"),
            (attempt, 2),
            Duration::from_millis([12, 45][index]),
            status,
            (success, retry),
        );
    }
    assert_eq!(
        rows[0]["stderr_bytes"],
        json!(b"HTTP 503: unavailable".to_vec())
    );
    assert_eq!(
        rows[0]["download"],
        json!({"artifact":artifact,"attempt":1,"max_attempts":2,
        "directory":"run/attempt-1","elapsed_ms":12,"http_status":503,"action":"retry"})
    );
    assert_eq!(
        rows[1]["download"],
        json!({"artifact":artifact,"attempt":2,"max_attempts":2,
        "directory":"run/attempt-2","elapsed_ms":45,"http_status":null,"action":"completed"})
    );
    assert!(policy::original_field(
        rows[1]["download"]["artifact"].as_str(),
        artifact
    ));

    let mut terminal = rows[0].clone();
    policy::record_download(
        &mut terminal,
        artifact,
        "run/attempt-2",
        (2, 2),
        Duration::from_micros(1_003_999),
        Some(503),
        (false, false),
    );
    assert_eq!(
        terminal,
        json!({"exit_code":1,"stderr_bytes":b"HTTP 503: unavailable".to_vec(),"download":{
            "artifact":artifact,"attempt":2,"max_attempts":2,"directory":"run/attempt-2",
            "elapsed_ms":1003,"http_status":503,"action":"failed"
        }})
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn requirements_use_the_original_streams_after_successful_capture() {
    use policy::{Reply, capture_error, query_reply};
    let stdout = br#"{"required_units":[]}"#;
    let stderr = b"original query error\n";
    for complete in [(false, true), (true, false), (false, false)] {
        let error = capture_error(None, complete.0, complete.1);
        assert!(matches!(
            query_reply(error, 0, stdout, stderr),
            Reply::Failed("incomplete observed command streams")
        ));
        let original = capture_error(Some("request timed out"), complete.0, complete.1);
        assert!(matches!(
            query_reply(original, 0, stdout, stderr),
            Reply::Failed("request timed out")
        ));
    }
    let error = capture_error(None, true, true);
    assert!(
        matches!(query_reply(error, 0, stdout, stderr), Reply::Output(bytes) if bytes == stdout)
    );
    assert!(
        matches!(query_reply(error, 2, stdout, stderr), Reply::Exited(2, bytes) if bytes == stderr)
    );
}

// Cargo builds this same release obligation as an executable for the publishing workflow.
mod release_observation {
    #[cfg(not(verus_keep_ghost))]
    use verus_builtin_macros::verus;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    verus! {
    pub fn deployed_workflow() -> &'static str {
        include_str!("../../../.github/workflows/release.yml")
    }

    pub fn diagnostic() -> (value: &'static str)
        ensures value@ == "detect requires fixed host-root, config and github-output"@,
    { "detect requires fixed host-root, config and github-output" }

    pub fn accepts(exit: i32, version_ok: bool, error_matches: bool) -> (accepted: bool)
        ensures accepted == (exit == 1 && version_ok && error_matches),
    {
        exit == 1 && version_ok && error_matches
    }
    }

    #[cfg(not(verus_keep_ghost))]
    fn matching_lines(mode: &str, pattern: &str, path: &str) -> Result<bool, String> {
        use std::io::Write;
        let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
        let mut found = false;
        let mut out = std::io::stdout().lock();
        for line in bytes.split(|b| *b == 10) {
            if if mode == "-Fx" {
                line == pattern.as_bytes()
            } else {
                line.windows(pattern.len())
                    .any(|part| part == pattern.as_bytes())
            } {
                out.write_all(line)
                    .and_then(|_| out.write_all(b"\n"))
                    .map_err(|e| e.to_string())?;
                found = true;
            }
        }
        Ok(found)
    }

    #[cfg(not(verus_keep_ghost))]
    pub(super) fn check_files(
        exit: i32,
        version: &str,
        version_file: &str,
        error_file: &str,
        mut search: impl FnMut(&str, &str, &str) -> Result<bool, String>,
    ) -> Result<bool, String> {
        let version_ok = search("-Fx", &chrono_ci::version_line(version), version_file)?;
        let error_matches = search("-F", diagnostic(), error_file)?;
        Ok(accepts(exit, version_ok, error_matches))
    }

    #[cfg(not(verus_keep_ghost))]
    pub(super) fn evaluate_observations() -> Result<(), String> {
        let arguments: Vec<_> = std::env::args().skip(1).collect();
        if arguments == ["--build"] {
            return release_build::build().map_err(|e| e.to_string());
        }
        observe(&arguments)
    }

    #[cfg(not(verus_keep_ghost))]
    fn observe(arguments: &[String]) -> Result<(), String> {
        let [exit, version_file, error_file] = arguments else {
            return Err("usage: release_observation EXIT VERSION_FILE ERROR_FILE".into());
        };
        let exit = exit.parse::<i32>().map_err(|e| e.to_string())?;
        let admitted = check_files(
            exit,
            chrono_ci::PACKAGE_VERSION,
            version_file,
            error_file,
            matching_lines,
        )?;
        if admitted {
            Ok(())
        } else {
            Err(format!("unexpected release observation for {arguments:?}"))
        }
    }

    #[cfg(not(verus_keep_ghost))]
    mod release_build {
        use std::{
            env, fs,
            io::Write,
            path::{Path, PathBuf},
            process::Command,
        };
        type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
        type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
        fn exercise(binary: &Path, temp: &Path, run: &mut Run<'_>) -> Result<()> {
            let mut cmd = Command::new(binary);
            cmd.arg("--version");
            let (code, stdout, stderr) = run(&mut cmd, b"")?;
            fs::write(temp.join("release-version"), stdout)?;
            std::io::stderr().write_all(&stderr)?;
            if code != 0 {
                return Err(format!("{cmd:?} exited {code}").into());
            }
            let mut cmd = Command::new(binary);
            cmd.arg("detect");
            let (code, stdout, stderr) = run(&mut cmd, b"")?;
            std::io::stdout().write_all(&stdout)?;
            fs::write(temp.join("detect-error"), &stderr)?;

            let path = |file: &str| {
                temp.join(file)
                    .into_os_string()
                    .into_string()
                    .map_err(|_| "release path must be UTF-8")
            };
            super::observe(&[
                code.to_string(),
                path("release-version")?,
                path("detect-error")?,
            ])?;
            Ok(())
        }

        pub(super) fn build() -> Result<()> {
            let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
            let root = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release");
            let binary = root.join("chrono-ci");
            exercise(&binary, &temp, &mut |cmd, _| {
                let out = cmd.output()?;
                Ok((
                    out.status.code().ok_or("child terminated by signal")?,
                    out.stdout,
                    out.stderr,
                ))
            })?;
            let dist = temp.join("dist");
            fs::create_dir(&dist)?;
            let platform = env::var("PLATFORM")?;
            fs::copy(binary, dist.join(format!("chrono-ci-{platform}")))?;

            Ok(())
        }

        #[test]
        fn release_calls_use_the_actual_sample_and_check_outputs() -> Result<()> {
            let owner = tempfile::tempdir()?;
            let temp = owner.path();
            let binary = Path::new("/release/program");
            let mut calls = 0;
            let mut mock = |cmd: &mut Command, input: &[u8]| -> Result<_> {
                calls += 1;
                assert_eq!(cmd.get_program(), binary);
                match calls {
                    1 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                        assert_eq!(input, b"");
                        Ok((
                            0,
                            chrono_ci::version_line(chrono_ci::PACKAGE_VERSION).into_bytes(),
                            b"".to_vec(),
                        ))
                    }
                    2 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["detect"]);
                        assert_eq!(input, b"");
                        Ok((
                            1,
                            b"".to_vec(),
                            b"detect requires fixed host-root, config and github-output\n".to_vec(),
                        ))
                    }
                    _ => panic!("unexpected release process"),
                }
            };
            exercise(binary, temp, &mut mock)?;
            assert_eq!(calls, 2);
            let mut failed = 0;
            let result = exercise(binary, temp, &mut |_, _| {
                failed += 1;
                Ok((7, Vec::new(), Vec::new()))
            });
            assert!(result.is_err());
            assert_eq!(failed, 1);
            Ok(())
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_exercises_the_binary_it_uploads() {
    let workflow: serde_yaml_ng::Value =
        serde_yaml_ng::from_str(release_observation::deployed_workflow()).unwrap();
    let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
    let build = steps.iter().position(|s| s["run"].is_string()).unwrap();
    let observer = &steps[build];
    assert_eq!(observer["shell"], "bash");
    assert_eq!(observer["env"]["PLATFORM"], "${{ matrix.platform }}");
    assert_eq!(
        observer["env"]["CARGO_TARGET_DIR"],
        "${{ runner.temp }}/target"
    );
    assert_eq!(
        observer["run"]
            .as_str()
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        [
            "set -euo pipefail",
            "cargo build --release --locked --manifest-path crates/ci/Cargo.toml",
            "cargo run --quiet --release --locked --manifest-path crates/ci-tests/Cargo.toml --example release_observation -- --build",
        ]
    );
    let upload = &steps[build + 1];
    assert!(
        upload["uses"]
            .as_str()
            .unwrap()
            .starts_with("actions/upload-artifact@")
    );
    assert_eq!(upload["with"]["name"], "${{ matrix.platform }}");
    assert_eq!(upload["with"]["path"], "${{ runner.temp }}/dist/");
    assert_eq!(upload["with"]["if-no-files-found"], "error");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_observes_the_exact_built_package_version() {
    for (version, observed, expected) in [
        ("0.1.25-alpha.1", "chrono-ci 0.1.25-alpha.1", true),
        ("0.1.25", "chrono-ci 0.1.25", true),
        ("0.1.25-alpha.2", "chrono-ci 0.1.25-alpha.1", false),
        ("0.1.25-alpha.1", "chrono-ci 0.1.25", false),
        ("0.1.25", "chrono-ci 0x1x25", false),
        ("0.1.25", "chrono-ci 0.1.25 extra", false),
    ] {
        let admitted = release_observation::check_files(
            1,
            version,
            "version",
            "error",
            |mode, pattern, path| match (mode, path) {
                ("-Fx", "version") => Ok(observed == pattern),
                ("-F", "error") => {
                    Ok("detect requires fixed host-root, config and github-output"
                        .contains(pattern))
                }
                _ => panic!("unexpected grep arguments: {mode} {pattern} {path}"),
            },
        )
        .unwrap();
        assert_eq!(admitted, expected, "{version} / {observed}");
    }
}

#[cfg(all(not(verus_keep_ghost), not(test)))]
fn main() -> Result<(), String> {
    release_observation::evaluate_observations()
}

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn acquisition_charges_both_streams_and_restarts_at_each_artifact() {
    let mut first = policy::AcquisitionBudget::start(Some(45u32), 10).unwrap();
    first.charge(3, 8);
    assert(first.stdout_remaining == 7 && first.stderr_remaining == 2);
    let shorter = policy::transport_limits(60u32, 60, 9,
        Some((20u32, 20, first.stdout_remaining, first.stderr_remaining))).unwrap();
    assert(shorter.0 == 20 && shorter.1 == 2);
    first.charge(9, 1);
    assert(first.stdout_remaining == 0 && first.stderr_remaining == 1);
    let streams = policy::transport_limits(0u32, 0, 9,
        Some((0u32, 0, first.stdout_remaining, first.stderr_remaining))).unwrap_err();
    assert(streams@ == "artifact acquisition cumulative stream limit exhausted"@);
    let mut next = policy::AcquisitionBudget::start(Some(75u32), 6).unwrap();
    assert(next.stdout_remaining == 6 && next.stderr_remaining == 6 && next.deadline == 75);
    next.charge(0, 6);
    let stderr = policy::transport_limits(3u32, 3, 9, Some((9u32, 9, next.stdout_remaining, next.stderr_remaining))).unwrap_err();
    assert(stderr@ == "artifact acquisition cumulative stream limit exhausted"@);
    let elapsed = policy::transport_limits(2u32, 2, 1, Some((0u32, 0, 1, 1))).unwrap_err();
    assert(elapsed@ == "artifact acquisition cumulative deadline exhausted"@);
    let request = policy::transport_limits(2u32, 2, 1, Some((15u32, 15, 4, 6))).unwrap();
    assert(request.0 == 2 && request.1 == 1);
    let unbounded = policy::transport_limits(0u32, 0, 0, None).unwrap();
    assert(unbounded.0 == 0 && unbounded.1 == 0);
    let after = policy::available_time(0u32, 0).unwrap_err();
    assert(after@ == "artifact acquisition cumulative deadline exhausted"@);
    let no_deadline = policy::AcquisitionBudget::<u32>::start(None, 6);
    assert(no_deadline is Err);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(1, true, true);
    assert(accepted);
    let refused_1 = release_observation::accepts(2, true, true);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(1, false, true);
    assert(!refused_2);
    let refused_3 = release_observation::accepts(1, true, false);
    assert(!refused_3);
}


fn expect_true(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn reappearing_on_a_different_page_is_ambiguous<P: policy::ArtifactPage>(
    pages: &[P], name: &str, first: usize, later: usize, first_row: usize, later_row: usize,
)
    requires first < later, later < pages.len(),
        first_row < pages@[first as int].names().len(), later_row < pages@[later as int].names().len(),
        pages@[first as int].names()[first_row as int] == Some(name@),
        pages@[later as int].names()[later_row as int] == Some(name@),
{
    let hit = policy::unique_artifact(pages, name);
    assert(policy::present(pages@,name@,first as int,first_row as int));
    assert(policy::present(pages@,name@,later as int,later_row as int));
    assert(hit is None);
    let result = policy::selected_artifact(pages,name,|_p:usize,_r:usize| -> (out:Result<(),policy::ArtifactError>)
        ensures out is Ok
        { Ok(()) });
    assert(result == Err::<(),policy::ArtifactError>(policy::ArtifactError::Identity));
}

#[cfg(verus_keep_ghost)]
fn unique_row_keeps_the_endpoint_error<P: policy::ArtifactPage>(
    pages: &[P], name: &str, page: usize, row: usize,
)
    requires policy::unique(pages@,name@,page as int,row as int),
{
    let inspect = |p:usize,r:usize| -> (out: Result<(),policy::ArtifactError>)
        ensures out == if p == page && r == row {
            Err::<(),policy::ArtifactError>(policy::ArtifactError::Endpoint)
        } else { Ok(()) }
        { if p == page && r == row { Err(policy::ArtifactError::Endpoint) } else { Ok(()) } };
    let result = policy::selected_artifact(pages,name,inspect);
    assert(result == Err::<(),policy::ArtifactError>(policy::ArtifactError::Endpoint));
}

#[cfg(verus_keep_ghost)]
fn checked_job_selection() {
    let attempts = [Some(1u64),Some(3),Some(2)];
    let valid = policy::successful_job(&attempts,|i:usize| -> (r:(bool,bool))
        ensures r == (i == 1,true)
        { (i == 1,true) });
    let failed = policy::successful_job(&attempts,|i:usize| -> (r:(bool,bool))
        ensures r == (true,i != 1)
        { (true,i != 1) });
    let foreign = policy::successful_job(&attempts,|_i:usize| -> (r:(bool,bool))
        ensures r == (false,true)
        { (false,true) });
    let tied = policy::successful_job(&[Some(2u64),Some(2)],|_i:usize| -> (r:(bool,bool))
        ensures r == (true,true)
        { (true,true) });
    let absent = policy::successful_job(&[None],|_i:usize| -> (r:(bool,bool))
        ensures r == (true,true)
        { (true,true) });
    assert(valid == Ok::<usize,&str>(1));
    assert(failed is Err && foreign is Err && tied is Err);
    assert(absent is Err && absent->Err_0@ == "registered job API execution missing"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn the_observed_run_head_id_and_url_gate_download() {
    use policy::{admit_artifact, ArtifactError};
    proof { reveal_strlit("different"); reveal_strlit("head"); reveal_strlit("url");
        assert("different"@.len() != "head"@.len());
        assert("different"@.len() != "url"@.len()); }
    let admitted = admit_artifact(Some(false),Some(9),9,Some("head"),"head",Some(7),Some("url"),"url");
    let expired = admit_artifact(Some(true),Some(9),9,Some("head"),"head",Some(7),None,"url");
    let run = admit_artifact(Some(false),Some(8),9,Some("head"),"head",None,None,"url");
    let head = admit_artifact(Some(false),Some(9),9,Some("different"),"head",Some(7),None,"url");
    let id = admit_artifact(Some(false),Some(9),9,Some("head"),"head",Some(0),None,"url");
    let url = admit_artifact(Some(false),Some(9),9,Some("head"),"head",Some(7),Some("different"),"url");
    expect_true(admitted.is_ok());
    expect_true(matches!(expired,Err(ArtifactError::Identity)));
    expect_true(matches!(run,Err(ArtifactError::Identity)));
    expect_true(matches!(head,Err(ArtifactError::Identity)));
    expect_true(matches!(id,Err(ArtifactError::MissingId)));
    expect_true(matches!(url,Err(ArtifactError::Endpoint)));
}

proof fn parsed_result_is_unique(bytes: Seq<u8>, left: Option<u16>, right: Option<u16>)
    requires policy::parsed(bytes, left), policy::parsed(bytes, right),
    ensures left == right,
    decreases if left.is_none() { 1nat } else { 0nat },
{
    match (left, right) {
        (Some(a), Some(b)) => {
            let i = choose|i: int| 0 <= i < bytes.len()
                && policy::token_at(bytes, i) && policy::code_at(bytes, i) == a;
            assert(policy::code_at(bytes, i) == b);
        },
        (Some(a), None) => {
            let i = choose|i: int| 0 <= i < bytes.len()
                && policy::token_at(bytes, i) && policy::code_at(bytes, i) == a;
            assert(!policy::prefix(bytes, bytes.len() as int, None));
            let (j, k) = choose|j: int, k: int| policy::token_at(bytes, j)
                && policy::token_at(bytes, k) && policy::code_at(bytes, j) != policy::code_at(bytes, k);
            assert(policy::code_at(bytes, j) == a && policy::code_at(bytes, k) == a);
        },
        (None, Some(b)) => {
            parsed_result_is_unique(bytes, right, left);
        },
        _ => {},
    }
}

fn expect(bytes: &[u8], expected: Option<u16>)
    requires policy::parsed(bytes@, expected),
{
    let actual = policy::http_status(bytes);
    proof { parsed_result_is_unique(bytes@, actual, expected); }
    expect_true(actual == expected);
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[should_panic]
fn runtime_http_expectation_keeps_its_failure_branch() {
    expect(&[], Some(503));
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[should_panic]
fn runtime_retry_expectation_keeps_its_failure_branch() {
    expect_true(false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn job_history_chooses_only_the_unique_latest_attempt() {
    use policy::{LatestAttempt, latest_attempt};

    let attempts: &[Option<u64>] = &[Some(2), None, Some(1), Some(2), Some(3)];
    let latest = latest_attempt(attempts);
    let ambiguous = latest_attempt(&[Some(2), Some(1), Some(2)]);
    let missing = latest_attempt(&[None, None]);
    expect_true(matches!(latest, LatestAttempt::Selected(4)));
    expect_true(matches!(ambiguous, LatestAttempt::Ambiguous));
    expect_true(matches!(missing, LatestAttempt::Missing));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn receipt_attempt_may_be_carried_but_stays_inside_the_selected_history() {
    use policy::{execution_identity, original_attempt, original_field};

    proof {
        reveal_strlit("a");
        reveal_strlit("b");
        reveal_strlit("chrono-unit-harness-9-2");
        reveal_strlit("chrono-unit-harness-9-3");
        assert("a"@ != "b"@) by { assert("a"@[0] != "b"@[0]); }
        assert("chrono-unit-harness-9-2"@ != "chrono-unit-harness-9-3"@) by {
            assert("chrono-unit-harness-9-2"@[22] != "chrono-unit-harness-9-3"@[22]);
        }
    }
    let latest = execution_identity(Some(9), 9, Some("a"), "a", Some(8), Some(3), 1, 3);
    let zero = execution_identity(Some(9), 9, Some("a"), "a", Some(8), Some(0), 1, 3);
    let future = execution_identity(Some(9), 9, Some("a"), "a", Some(8), Some(4), 1, 3);
    let wrong_run = execution_identity(Some(8), 9, Some("a"), "a", Some(8), Some(3), 1, 3);
    let no_job = execution_identity(Some(9), 9, Some("a"), "a", None, Some(3), 1, 3);
    let wrong_head = execution_identity(Some(9), 9, Some("b"), "a", Some(8), Some(3), 1, 3);
    expect_true(latest && !zero && !future && !wrong_run && !no_job && !wrong_head);

    let carried = original_attempt(1, 2, 3);
    let rerun = original_attempt(1, 3, 3);
    let stale = original_attempt(2, 1, 3);
    let later = original_attempt(1, 4, 3);
    expect_true(carried && rerun && !stale && !later);

    let matching = original_field(Some("chrono-unit-harness-9-2"), "chrono-unit-harness-9-2");
    let different = original_field(Some("chrono-unit-harness-9-3"), "chrono-unit-harness-9-2");
    let absent = original_field(None, "chrono-unit-harness-9-2");
    expect_true(matching && !different && !absent);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_complete_ascii_status_tokens_are_accepted() {
    expect(&[], None);
    expect(&[72u8, 84, 84, 80, 32, 53, 48, 51], None);
    let valid: &[u8] = &[72u8, 84, 84, 80, 32, 53, 48, 51, 58];
    proof {
        assert(policy::token_at(valid@, 0));
        assert(policy::code_at(valid@, 0) == 503);
    }
    expect(valid, Some(503));
    expect(&[104u8, 84, 84, 80, 32, 53, 48, 51, 58], None);
    expect(&[72u8, 84, 84, 80, 32, 53, 255, 51, 58], None);
    expect(&[72u8, 84, 84, 80, 32, 53, 48, 51, 59], None);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn repeated_statuses_are_unambiguous_but_conflicting_statuses_are_rejected() {
    let repeated: &[u8] = &[
        72u8, 84, 84, 80, 32, 53, 48, 51, 58,
        72, 84, 84, 80, 32, 53, 48, 51, 58,
    ];
    proof {
        assert(policy::token_at(repeated@, 0) && policy::token_at(repeated@, 9));
        assert(policy::code_at(repeated@, 0) == 503 && policy::code_at(repeated@, 9) == 503);
        assert forall|i: int| policy::token_at(repeated@, i) implies i == 0 || i == 9 by {}
    }
    expect(repeated, Some(503));
    let conflict: &[u8] = &[
        72u8, 84, 84, 80, 32, 53, 48, 51, 58,
        72, 84, 84, 80, 32, 52, 48, 49, 58,
    ];
    proof {
        assert(policy::token_at(conflict@, 0) && policy::token_at(conflict@, 9));
        assert(policy::code_at(conflict@, 0) == 503 && policy::code_at(conflict@, 9) == 401);
    }
    expect(conflict, None);
    let embedded: &[u8] = &[255u8, 72, 84, 84, 80, 32, 48, 48, 48, 58, 0];
    proof {
        assert(policy::token_at(embedded@, 1));
        assert(policy::code_at(embedded@, 1) == 0);
        assert forall|i: int| policy::token_at(embedded@, i) implies i == 1 by {}
    }
    expect(embedded, Some(0));
    let maximum: &[u8] = &[72u8, 84, 84, 80, 32, 57, 57, 57, 58];
    proof {
        assert(policy::token_at(maximum@, 0));
        assert(policy::code_at(maximum@, 0) == 999);
    }
    expect(maximum, Some(999));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn every_missing_retry_obligation_stops_another_download() {
    let allowed = policy::retry(false, false, true, true, 1, 1, true);
    let successful = policy::retry(true, false, true, true, 1, 1, true);
    let failed_process = policy::retry(false, true, true, true, 1, 1, true);
    let exhausted = policy::retry(false, false, false, true, 1, 1, true);
    let unlisted = policy::retry(false, false, true, false, 1, 1, true);
    let no_stdout = policy::retry(false, false, true, true, 0, 1, true);
    let no_stderr = policy::retry(false, false, true, true, 1, 0, true);
    let deadline = policy::retry(false, false, true, true, 1, 1, false);
    expect_true(allowed && !successful && !failed_process && !exhausted && !unlisted
        && !no_stdout && !no_stderr && !deadline);
}

}

#[cfg(all(test, not(verus_keep_ghost)))]
fn archive_digest(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let hex: String = Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    format!("sha256:{hex}")
}

#[cfg(all(test, not(verus_keep_ghost)))]
fn protected_fixture() -> (tempfile::TempDir, serde_json::Value, serde_json::Value) {
    use serde_json::json;
    use std::{fs, os::unix::fs::symlink};
    let tmp = tempfile::tempdir().unwrap();
    let root = &tmp.path().canonicalize().unwrap();
    let data = b"published archive";
    let sha = "a".repeat(40);
    let source =
        json!({"id":7,"repository_id":4,"head_repository_id":4,"head_branch":"dev","head_sha":sha});
    let artifact = json!({"id":12,"name":"results","expired":false,"workflow_run":source,
        "digest":archive_digest(data), "size_in_bytes":data.len()});
    let run = json!({"id":7,"repository":{"id":4},"head_repository":{"id":4},"head_branch":"dev",
        "head_sha":sha,"event":"push","path":".github/workflows/build.yml","status":"completed",
        "conclusion":"success","run_attempt":2});
    let job = json!({"run_id":7,"run_attempt":2,"head_sha":sha,"name":"publish","status":"completed",
        "conclusion":"success","steps":[{"name":"Upload outputs","conclusion":"success"}]});
    // A 65-byte artifact exceeds only the per-archive limit.
    let req = json!({"repository":"example/project","repository_id":4,"artifact":"results",
        "branches":["dev"],"workflow":".github/workflows/build.yml","job":"publish","step":"Upload outputs",
        "timeout_ms":20000,"request_timeout_ms":5000,"metadata_bytes":2048,"archive_bytes":64,
        "total_bytes":128,"max_candidates":2});
    let valid = json!({
        "artifacts": [artifact],
        "branch": {"name":"dev","protected":true,"commit":{"sha":"b".repeat(40)}},
        "run": run,
        "history": {"status":"ahead"},
        "job": job,
    });
    symlink(
        env!("CARGO_BIN_EXE_mock-publisher-gh"),
        root.join("chrono-harness"),
    )
    .unwrap();
    // A fixed regular file suffices for gh identity. Only the runner is executed.
    fs::write(root.join("gh"), b"fixture gh").unwrap();
    fs::write(root.join("archive"), data).unwrap();
    let out = root.join("stage");
    fs::create_dir(&out).unwrap();
    (tmp, valid, req)
}

#[cfg(all(test, not(verus_keep_ghost)))]
fn protected_download(
    root: &std::path::Path,
    rows: &serde_json::Value,
    request: &serde_json::Value,
) -> (serde_json::Value, String, String) {
    use serde_json::json;
    use std::{
        fs,
        process::{Command, Stdio},
    };
    let root = root.canonicalize().unwrap();
    fs::write(
        root.join("list"),
        json!({"artifacts":rows["artifacts"]}).to_string(),
    )
    .unwrap();
    for name in ["branch", "history", "run"] {
        fs::write(root.join(name), rows[name].to_string()).unwrap();
    }
    fs::write(root.join("jobs"), json!({"jobs":[rows["job"]]}).to_string()).unwrap();
    fs::write(root.join("calls"), "").unwrap();
    let mut child = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
        .current_dir(&root)
        .env_clear()
        .env("PATH", &root)
        .arg("protected-artifacts")
        .arg("--stage-parent")
        .arg(root.join("stage"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    serde_json::to_writer(child.stdin.take().unwrap(), request).unwrap();
    let result = child.wait_with_output().unwrap();
    let stderr = String::from_utf8(result.stderr).unwrap();
    assert!(result.status.success(), "{stderr}");
    let receipt = serde_json::from_slice(&result.stdout).unwrap();
    let calls = fs::read_to_string(root.join("calls")).unwrap();
    (receipt, calls, stderr)
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn protected_artifacts_escape_query_and_branch_bytes_without_changing_identity() {
    use serde_json::json;
    use std::fs;
    let (tmp, mut rows, mut request) = protected_fixture();
    let name = "A-._~ +%&=é";
    let branch = "release/v2+中";
    request["artifact"] = json!(name);
    request["branches"] = json!([branch]);
    rows["artifacts"][0]["name"] = json!(name);
    rows["artifacts"][0]["workflow_run"]["head_branch"] = json!(branch);
    rows["branch"]["name"] = json!(branch);
    rows["run"]["head_branch"] = json!(branch);
    fs::write(
        tmp.path().join("quoted-list"),
        json!({"artifacts":rows["artifacts"]}).to_string(),
    )
    .unwrap();
    fs::write(tmp.path().join("quoted-branch"), rows["branch"].to_string()).unwrap();
    let (receipt, calls, stderr) = protected_download(tmp.path(), &rows, &request);
    assert_eq!(stderr, "");
    assert_eq!(
        calls,
        "quoted-list\nquoted-branch\nrun\nhistory\njobs\n12\n"
    );
    assert_eq!(receipt["archives"].as_array().unwrap().len(), 1);
    assert_eq!(receipt["archives"][0]["producer"]["branch"], branch);
    let staged = std::path::Path::new(receipt["path"].as_str().unwrap());
    assert_eq!(
        fs::read(staged.join(receipt["archives"][0]["name"].as_str().unwrap())).unwrap(),
        b"published archive"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn protected_artifacts_bind_the_job_attempt_digest_and_protected_branch() {
    use serde_json::{Value, json};
    use std::fs;
    let (tmp, valid, req) = protected_fixture();
    let data = b"published archive";
    let sha = "a".repeat(40);
    let artifact = &valid["artifacts"][0];
    let check_rows =
        |rows: &Value, request: &Value, single_expectation: Option<(&str, &str, &str)>| {
            let items = rows["artifacts"].as_array().unwrap();
            let (receipt, calls, stderr) = protected_download(tmp.path(), rows, request);
            if let Some((case, expected, diagnostic)) = single_expectation {
                assert_eq!(
                    calls.lines().collect::<Vec<_>>(),
                    expected.split_whitespace().collect::<Vec<_>>(),
                    "{case}: {stderr}"
                );
                assert_eq!(stderr, diagnostic, "{case}");
            } else {
                let unavailable = items.iter().any(|item| item["workflow_run"]["id"] == 8);
                assert!(calls.starts_with("list\nbranch\n"), "{stderr}");
                // Downloads start only after the batch's provenance workers join.
                let mut batch = calls
                    .lines()
                    .skip(2)
                    .take_while(|name| {
                        *name == "run"
                            || *name == "unavailable"
                            || *name == "history"
                            || *name == "jobs"
                    })
                    .collect::<Vec<_>>();
                batch.sort_unstable();
                if unavailable {
                    assert_eq!(batch, ["history", "jobs", "run", "unavailable"], "{stderr}");
                    assert!(calls.ends_with("\n12\nrun\nhistory\njobs\n11\n"), "{calls}");
                    assert_eq!(
                        stderr,
                        "Skipped GitHub artifact 13: GitHub artifact read exited 2\n"
                    );
                } else {
                    assert_eq!(
                        batch,
                        ["history", "history", "jobs", "jobs", "run", "run"],
                        "{stderr}"
                    );
                    assert!(calls.ends_with("\n13\n12\n"), "{calls}");
                    assert_eq!(stderr, "");
                }
                assert_eq!(calls.lines().count(), if unavailable { 11 } else { 10 });
            }
            let staged = std::path::Path::new(receipt["path"].as_str().unwrap());
            let archives = receipt["archives"].as_array().unwrap();
            for entry in archives {
                assert_eq!(
                    entry["producer"],
                    json!({"repository_id":4,"run_id":7,"attempt":2,"sha":sha,"branch":"dev"})
                );
                assert_eq!(
                    fs::read(staged.join(entry["name"].as_str().unwrap())).unwrap(),
                    data
                );
            }
            fs::remove_dir_all(staged).unwrap();
            let ids: Vec<u64> = archives.iter().map(|a| a["id"].as_u64().unwrap()).collect();
            (ids, receipt["transferred"].as_u64().unwrap())
        };
    let check = |rows: &Value, case: &str, calls: &str, diagnostic: &str| {
        check_rows(rows, &req, Some((case, calls, diagnostic)))
    };
    let download = "list branch run history jobs 12";
    assert_eq!(
        check(&valid, "valid", download, ""),
        (vec![12], data.len() as u64)
    );
    // Each change must stop at the indicated metadata request, before any ZIP read.
    let run_lookup = "list branch run";
    let jobs = "list branch run history jobs";
    for (field, value, calls) in [
        ("/artifacts/0/name", json!("other"), "list"),
        ("/artifacts/0/expired", json!(true), "list"),
        ("/artifacts/0/digest", json!(""), "list"),
        (
            "/artifacts/0/digest",
            json!(format!("sha256:{}", "a".repeat(63))),
            "list",
        ),
        (
            "/artifacts/0/digest",
            json!(format!("sha256:{}", "F".repeat(64))),
            "list",
        ),
        (
            "/artifacts/0/workflow_run/head_sha",
            json!("a".repeat(41)),
            "list",
        ),
        (
            "/artifacts/0/workflow_run/head_sha",
            json!("A".repeat(40)),
            "list",
        ),
        // Zeros pass the width check. The run then disagrees with the advertised head.
        (
            "/artifacts/0/workflow_run/head_sha",
            json!("0".repeat(40)),
            run_lookup,
        ),
        ("/artifacts/0/size_in_bytes", json!(65), "list"),
        ("/artifacts/0/workflow_run/repository_id", json!(7), "list"),
        (
            "/artifacts/0/workflow_run/head_repository_id",
            json!(7),
            "list",
        ),
        ("/branch/protected", json!(false), "list branch"),
        ("/run/id", json!(8), run_lookup),
        ("/run/repository/id", json!(7), run_lookup),
        ("/run/head_repository/id", json!(7), run_lookup),
        ("/run/event", json!("pull_request"), run_lookup),
        ("/run/status", json!("in_progress"), run_lookup),
        ("/run/conclusion", json!(true), run_lookup),
        ("/run/conclusion", json!("failure"), run_lookup),
        (
            "/run/path",
            json!(".github/workflows/other.yml"),
            run_lookup,
        ),
        ("/run/head_sha", json!("0".repeat(40)), run_lookup),
        ("/run/head_branch", json!("other"), run_lookup),
        (
            "/history/status",
            json!("diverged"),
            "list branch run history",
        ),
        ("/job/name", json!("other"), jobs),
        ("/job/run_id", json!(3), jobs),
        ("/job/run_attempt", json!(1), jobs),
        ("/job/head_sha", json!("0".repeat(40)), jobs),
        ("/job/status", json!("in_progress"), jobs),
        ("/job/conclusion", json!(null), jobs),
        ("/job/conclusion", json!("skipped"), jobs),
        ("/job/steps", json!([]), jobs),
        ("/job/steps/0/conclusion", json!("failure"), jobs),
    ] {
        let mut changed = valid.clone();
        *changed.pointer_mut(field).unwrap() = value;
        assert_eq!(check(&changed, field, calls, ""), (vec![], 0), "{field}");
    }
    // The run selects the jobs endpoint. Only attempt 2 has a jobs response.
    let mut rerun = valid.clone();
    rerun["run"]["run_attempt"] = json!(3);
    assert_eq!(
        check(
            &rerun,
            "/run/run_attempt",
            "list branch run history missing-jobs",
            "Skipped GitHub artifact 12: GitHub artifact read exited 2\n"
        ),
        (vec![], 0)
    );
    let mut earlier = artifact.clone();
    earlier["id"] = json!(11);
    let mut newest = artifact.clone();
    newest["id"] = json!(13);
    let mut parallel = req.clone();
    parallel["provenance_workers"] = json!(4);
    parallel["max_candidates"] = json!(3);
    let archive_size = data.len() as u64;
    parallel["total_bytes"] = json!(2 * archive_size);
    let mut batch = valid.clone();
    batch["artifacts"] = json!([earlier, artifact, newest]);
    assert_eq!(
        check_rows(&batch, &parallel, None),
        (vec![13, 12], 2 * archive_size)
    );

    // A rejected producer releases the batch reservation for the next archive.
    batch["artifacts"][2]["workflow_run"]["id"] = json!(8);
    assert_eq!(
        check_rows(&batch, &parallel, None),
        (vec![12, 11], 2 * archive_size)
    );
    let mut bad = valid;
    bad["artifacts"][0]["digest"] = json!(format!("sha256:{}", "0".repeat(64)));
    assert_eq!(
        check(
            &bad,
            "digest mismatch",
            download,
            "Skipped GitHub artifact 12: GitHub artifact archive size or digest differs\n"
        ),
        (vec![], data.len() as u64)
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
fn historical_artifacts(
    branch: &str,
    bytes: &[u8; 17],
) -> (tempfile::TempDir, serde_json::Value, serde_json::Value) {
    use serde_json::json;
    use std::fs;
    let (tmp, mut rows, mut request) = protected_fixture();
    let root = tmp.path();
    let sha = "c".repeat(40);
    let mut run = rows["run"].clone();
    run["id"] = json!(9);
    run["head_branch"] = json!(branch);
    run["head_sha"] = json!(sha);
    run["run_attempt"] = json!(3);
    let mut job = rows["job"].clone();
    job["run_id"] = json!(9);
    job["run_attempt"] = json!(3);
    job["head_sha"] = json!(sha);
    fs::write(root.join("run9"), run.to_string()).unwrap();
    fs::write(root.join("jobs9"), json!({"jobs":[job]}).to_string()).unwrap();
    fs::write(root.join("archive14"), bytes).unwrap();
    for name in ["dev-history", "integration-history"] {
        fs::write(root.join(name), rows["history"].to_string()).unwrap();
    }
    let tip = json!({"name":"integration-one","protected":true,"commit":{"sha":"d".repeat(40)}});
    fs::write(root.join("integration"), tip.to_string()).unwrap();
    let mut newer = rows["artifacts"][0].clone();
    newer["id"] = json!(14);
    newer["workflow_run"]["id"] = json!(9);
    newer["workflow_run"]["head_branch"] = json!(branch);
    newer["workflow_run"]["head_sha"] = json!(sha);
    newer["digest"] = json!(archive_digest(bytes));
    rows["artifacts"].as_array_mut().unwrap().push(newer);
    request["total_bytes"] = json!(34);
    request["provenance_workers"] = json!(4);
    (tmp, rows, request)
}

#[cfg(all(test, not(verus_keep_ghost)))]
fn check_history_calls(calls: &str, branch: &str) {
    let (prefix, history) = match branch {
        "dev" => ("list\nbranch\n", "dev-history"),
        "integration-one" => ("list\nintegration\nbranch\n", "integration-history"),
        _ => panic!("unexpected branch {branch}"),
    };
    // Per-run checks may interleave, but both must finish before ZIPs arrive in ID order.
    let checks = calls
        .strip_prefix(prefix)
        .and_then(|s| s.strip_suffix("14\n12\n"))
        .unwrap_or_else(|| panic!("unexpected calls: {calls}"));
    let (newer, older): (Vec<_>, Vec<_>) = checks
        .lines()
        .partition(|&name| name == "run9" || name == history || name == "jobs9");
    assert_eq!(newer, ["run9", history, "jobs9"]);
    assert_eq!(older, ["run", "history", "jobs"]);
}

#[cfg(all(test, not(verus_keep_ghost)))]
fn check_staged_archives(receipt: &serde_json::Value, branch: &str, expected: &[(u64, &[u8])]) {
    use serde_json::json;
    use std::{fs, path::Path};
    let staged = Path::new(receipt["path"].as_str().unwrap());
    let archives = receipt["archives"].as_array().unwrap();
    assert_eq!(archives.len(), expected.len());
    assert_eq!(fs::read_dir(staged).unwrap().count(), expected.len());
    for (entry, &(id, bytes)) in archives.iter().zip(expected) {
        let producer = match id {
            12 => {
                json!({"repository_id":4,"run_id":7,"attempt":2,"sha":"a".repeat(40),"branch":"dev"})
            }
            14 => {
                json!({"repository_id":4,"run_id":9,"attempt":3,"sha":"c".repeat(40),"branch":branch})
            }
            _ => panic!("unexpected artifact {id}"),
        };
        assert_eq!(entry["id"], id);
        assert_eq!(entry["producer"], producer);
        let path = staged.join(entry["name"].as_str().unwrap());
        assert_eq!(fs::read(path).unwrap(), bytes);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn protected_artifacts_keep_independent_runs_from_one_listing() {
    use serde_json::json;
    let dev = b"published archive";
    let integration = b"another publisher";
    for (branch, bytes, allowed, both) in [
        (
            "integration-one",
            integration,
            json!(["dev", "integration-one"]),
            true,
        ),
        ("integration-one", integration, json!(["dev"]), false),
        // Equal payloads from separate dev runs still have distinct provenance.
        ("dev", dev, json!(["dev"]), true),
    ] {
        let (tmp, mut rows, mut request) = historical_artifacts(branch, bytes);
        request["branches"] = allowed;
        let mut unrelated = rows["artifacts"][1].clone();
        unrelated["id"] = json!(15);
        unrelated["workflow_run"]["id"] = json!(10);
        unrelated["workflow_run"]["head_branch"] = json!("integration-other");
        rows["artifacts"].as_array_mut().unwrap().push(unrelated);
        let (receipt, calls, stderr) = protected_download(tmp.path(), &rows, &request);
        assert_eq!(stderr, "");
        if both {
            check_history_calls(&calls, branch);
            assert_eq!(receipt["transferred"], 34);
            check_staged_archives(&receipt, branch, &[(14, bytes), (12, dev)]);
        } else {
            assert_eq!(calls, "list\nbranch\nrun\nhistory\njobs\n12\n");
            assert_eq!(receipt["transferred"], 17);
            check_staged_archives(&receipt, branch, &[(12, dev)]);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn protected_artifacts_charge_failed_transfers_and_keep_the_good_archive_in_either_order() {
    use serde_json::json;
    use std::fs;
    let mismatch = "GitHub artifact archive size or digest differs";
    for (bad, good, bytes) in [
        (14, 12, b"published archive"),
        (12, 14, b"another publisher"),
    ] {
        for (case, reason) in [
            ("short", mismatch),
            ("exit", "GitHub artifact read exited 1"),
            ("digest", mismatch),
        ] {
            let (tmp, mut rows, mut request) = historical_artifacts("dev", b"another publisher");
            let root = tmp.path();
            let item = &mut rows["artifacts"][usize::from(bad == 14)];
            match case {
                "short" => {
                    // The digest matches the short response. Only the length is wrong.
                    let short = b"short";
                    fs::write(
                        root.join(if bad == 14 { "archive14" } else { "archive" }),
                        short,
                    )
                    .unwrap();
                    item["digest"] = json!(archive_digest(short));
                }
                "exit" => fs::write(root.join("failed-zip"), bad.to_string()).unwrap(),
                _ => item["digest"] = json!(format!("sha256:{}", "0".repeat(64))),
            }
            // There is a third candidate, but the two attempted transfers spend the budget.
            request["max_candidates"] = json!(3);
            let mut older = rows["artifacts"][0].clone();
            older["id"] = json!(11);
            rows["artifacts"].as_array_mut().unwrap().push(older);
            let (receipt, calls, stderr) = protected_download(root, &rows, &request);
            assert_eq!(
                stderr,
                format!("Skipped GitHub artifact {bad}: {reason}\n"),
                "{case}"
            );
            check_history_calls(&calls, "dev");
            assert_eq!(receipt["transferred"], 34, "{case} {bad}");
            check_staged_archives(&receipt, "dev", &[(good, bytes)]);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn gather_retains_independent_unit_archives_and_checks_each_limit() {
    let mut originals = policy::GatherOriginals::default();
    let limit = 1_073_741_824_u64;
    for (artifact, bytes) in [
        ("macos", 775_962_232),
        ("linux", 330_905_677),
        ("oversized", limit + 1),
    ] {
        let result = originals.acquire(
            || Ok((artifact.into(), true)),
            |directory, publication| {
                assert_eq!(directory, artifact);
                assert_eq!(publication, Some(artifact));
                Ok(format!("{directory}/contents"))
            },
            |publication, downloaded| {
                assert_eq!(publication, artifact);
                assert_eq!(
                    downloaded.as_ref().unwrap(),
                    &format!("{artifact}/contents")
                );
                if bytes > limit {
                    Err("original over limit".into())
                } else {
                    Ok(())
                }
            },
        );
        assert_eq!(result.is_ok(), bytes <= limit);
    }
    assert_eq!(originals.paths, ["macos", "linux", "oversized"]);
    assert_eq!(
        originals.storage_error.as_deref(),
        Some("original over limit")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn gather_retains_failed_originals_and_separates_download_and_storage_errors() {
    let mut originals = policy::GatherOriginals::default();
    let unmanaged = originals.acquire(
        || Ok(("unmanaged".into(), false)),
        |directory, publication| {
            assert_eq!(publication, None);
            Ok(format!("{directory}/contents"))
        },
        |_, _| panic!("unmanaged output has no publication to complete"),
    );
    assert_eq!(unmanaged.unwrap(), "unmanaged/contents");
    let failed = originals.acquire(
        || Ok(("last-unit".into(), true)),
        |_, _| Err("transport failed".into()),
        |path, outcome| {
            assert_eq!(path, "last-unit");
            assert_eq!(outcome.as_ref().unwrap_err(), "transport failed");
            Err("close failed".into())
        },
    );
    assert_eq!(failed.unwrap_err(), "transport failed");
    assert_eq!(originals.storage_error.as_deref(), Some("close failed"));
    let create_failure = originals.acquire(
        || Err("cannot create".into()),
        |_, _| panic!("no acquisition exists"),
        |_, _| panic!("no publication exists"),
    );
    assert_eq!(create_failure.unwrap_err(), "cannot create");
    assert_eq!(originals.paths, ["unmanaged", "last-unit"]);
    assert_eq!(originals.storage_error.as_deref(), Some("close failed"));

    let mut completed = false;
    let download_failure = originals.acquire(
        || Ok(("detector".into(), true)),
        |directory, publication| {
            assert_eq!((directory, publication), ("detector", Some("detector")));
            Err("missing data".into())
        },
        |name, result| {
            assert_eq!(name, "detector");
            assert_eq!(result.as_ref().unwrap_err(), "missing data");
            completed = true;
            Ok(())
        },
    );
    assert!(completed);
    assert_eq!(download_failure.unwrap_err(), "missing data");
    assert_eq!(originals.paths, ["unmanaged", "last-unit", "detector"]);
    assert_eq!(originals.storage_error.as_deref(), Some("close failed"));
}
