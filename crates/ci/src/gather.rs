//! GitHub transports fixed unit artifacts. The scoped judge decides their acceptance.
use super::requirements::Reply;
#[cfg(verus_keep_ghost)]
use super::{http_status, parsed, retry};
#[cfg(not(verus_keep_ghost))]
use crate::verified_download::{http_status, retry};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum Publication { Correction, Registration, First }
pub fn publication(root_base:bool, first_base:bool, first_head:bool) -> (path:Publication)
    ensures (path is Correction) == (!root_base && !first_base),
        (path is First) == (root_base && first_head),
        (path is Registration) == ((root_base || first_base) && !(root_base && first_head)),
{
    if !root_base && !first_base { Publication::Correction }
    else if !root_base || !first_head { Publication::Registration }
    else { Publication::First }
}

pub fn receipt_range(range:bool, actor:bool, template:bool, owner:bool, repo:bool,
    creation:Option<u64>, first:Option<u64>) -> (ok:bool)
    ensures ok == (range && actor && template && owner && repo &&
        creation.is_some() && first.is_some() && 0 < creation.unwrap() < first.unwrap()),
{
    range && actor && template && owner && repo && match (creation,first) {
        (Some(a),Some(b)) => a > 0 && a < b, _ => false
    }
}

pub fn push_identity(repo:bool, head_repo:bool, push:bool, branch:bool, workflow:bool,
                     complete:bool, succeeded:bool, head:bool) -> (ok:bool)
    ensures ok == (repo && head_repo && push && branch && workflow && complete && succeeded && head),
{
    repo && head_repo && push && branch && workflow && complete && succeeded && head
}

pub fn checked_page(total:u64, observed:Option<u64>, seen:u64, count:u64)
    -> (out:Result<u64,&'static str>)
    ensures out.is_ok() == (observed == Some(total) && seen as int + count <= u64::MAX),
        out.is_ok() ==> out.unwrap() == seen as int + count,
        out is Err ==> out->Err_0@ == if observed != Some(total) { "inconsistent promotion source workflow count"@ } else { "promotion source workflow count overflow"@ },
{
    if observed != Some(total) { return Err("inconsistent promotion source workflow count"); }
    match seen.checked_add(count) { Some(n) => Ok(n), None => Err("promotion source workflow count overflow") }
}

// Preserve the provider order. Even after finding a successful run, every
// remaining page must still supply the same total and its array of runs.
pub(crate) struct DevelopmentRun {
    pub repo:bool, pub head_repo:bool, pub push:bool, pub branch:bool,
    pub workflow:bool, pub complete:bool, pub success:bool, pub head:bool,
    pub id:Option<u64>, pub attempt:Option<u64>,
}

#[verifier::prophetic]
spec fn skipped<'a,T,R:Fn(&'a T)->DevelopmentRun>(row:&'a T, read:R) -> bool {
    exists|r:DevelopmentRun| #[trigger] read.ensures((row,),r) && !(r.complete && r.success)
}

#[verifier::prophetic]
spec fn first_success<'a,T,R:Fn(&'a T)->DevelopmentRun>(rows:&'a Vec<T>, read:R, choice:Option<DevelopmentRun>) -> bool {
    match choice {
        None => forall|i:int| 0 <= i < rows.len() ==> #[trigger] skipped(&rows[i],read),
        Some(r) => r.complete && r.success &&
            exists|j:int| 0 <= j < rows.len() && #[trigger] read.ensures((&rows[j],),r) &&
                forall|i:int| 0 <= i < j ==> #[trigger] skipped(&rows[i],read),
    }
}

fn successful_run<'a,T,R:Fn(&'a T)->DevelopmentRun>(rows:&'a Vec<T>, read:&R)
    -> (choice:Option<DevelopmentRun>)
    requires forall|r:&'a T| (*read).requires((r,)),
    ensures first_success(rows,*read,choice),
{
    let mut j = 0;
    while j < rows.len()
        invariant j <= rows.len(), forall|i:int| 0 <= i < j ==> #[trigger] skipped(&rows[i],*read),
            forall|r:&'a T| (*read).requires((r,)),
        decreases rows.len()-j,
    {
        let r = read(&rows[j]);
        assert((*read).ensures((&rows[j as int],),r));
        if r.complete && r.success {
            assert(first_success(rows,*read,Some(r)));
            return Some(r);
        }
        assert(skipped(&rows[j as int],*read));
        j += 1;
    }
    None
}

type Counted = (u64,Option<DevelopmentRun>);

#[verifier::prophetic]
spec fn page_counted<'a,T,R:Fn(&'a T)->DevelopmentRun>(
    total:u64, observed:Option<u64>, list:Option<&'a Vec<T>>, read:R, before:Counted,
    out:Result<Counted,&str>,
) -> bool {
    if list is None { out matches Err(e) && e@ == "promotion source workflow runs missing"@ }
    else if observed != Some(total) { out matches Err(e) && e@ == "inconsistent promotion source workflow count"@ }
    else if before.0 as int + list.unwrap().len() > u64::MAX {
        out matches Err(e) && e@ == "promotion source workflow count overflow"@
    } else {
        out matches Ok((count,choice)) && count == before.0 as int + list.unwrap().len()
            && if before.1 is Some { choice == before.1 } else { first_success(list.unwrap(),read,choice) }
    }
}

fn count_runs<'a,T,R:Fn(&'a T)->DevelopmentRun>(
    total:u64, observed:Option<u64>, list:Option<&'a Vec<T>>, read:&R, before:Counted,
) -> (out:Result<Counted,&'static str>)
    requires forall|r:&'a T| (*read).requires((r,)),
    ensures page_counted(total,observed,list,*read,before,out),
{
    let Some(rows) = list else { return Err("promotion source workflow runs missing"); };
    let count = checked_page(total,observed,before.0,rows.len() as u64)?;
    let choice = match before.1 {
        Some(r) => Some(r),
        None => successful_run(rows,read),
    };
    Ok((count,choice))
}

#[verifier::prophetic]
spec fn run_step<'a,T,P:Fn(&'a T)->(Option<u64>,Option<&'a Vec<T>>),R:Fn(&'a T)->DevelopmentRun>(
    page:&'a T, project:P, read:R, total:u64, before:Counted, out:Result<Counted,&str>,
) -> bool {
    exists|fields:(Option<u64>,Option<&Vec<T>>)| #[trigger] project.ensures((page,),fields)
        && page_counted(total,fields.0,fields.1,read,before,out)
}

#[verifier::prophetic]
spec fn counted_pages<'a,T,P:Fn(&'a T)->(Option<u64>,Option<&'a Vec<T>>),R:Fn(&'a T)->DevelopmentRun>(
    pages:&'a Vec<T>, project:P, read:R, total:u64, path:Seq<Counted>,
) -> bool {
    &&& 1 <= path.len() <= pages.len()+1 && path[0] == (0u64,None)
    &&& forall|i:int| 0 <= i < path.len()-1 ==>
        #[trigger] run_step(&pages[i],project,read,total,path[i],Ok(path[i+1]))
}

#[verifier::prophetic]
spec fn all_runs<'a,T,P:Fn(&'a T)->(Option<u64>,Option<&'a Vec<T>>),R:Fn(&'a T)->DevelopmentRun>(
    ps:&'a Vec<T>, project:P, read:R, total:u64, out:Result<Option<DevelopmentRun>,&str>,
) -> bool {
    exists|path:Seq<Counted>| #[trigger] counted_pages(ps,project,read,total,path)
        && if path.len() <= ps.len() {
            out matches Err(e) && run_step(&ps[path.len()-1],project,read,total,path.last(),Err(e))
        } else if path.last().0 != total {
            out matches Err(e) && e@ == "incomplete promotion source workflow runs"@
        } else { out == Ok::<_,&str>(path.last().1) }
}

#[verifier::prophetic]
spec fn run_selection<'a,T,P:Fn(&'a T)->(Option<u64>,Option<&'a Vec<T>>),R:Fn(&'a T)->DevelopmentRun>(
    pages:Option<&'a Vec<T>>, project:P, read:R, out:Result<Option<DevelopmentRun>,&str>,
) -> bool {
    if pages is None || pages.unwrap().len() == 0 {
        out matches Err(e) && e@ == "promotion source workflow pages missing"@
    } else {
        let ps = pages.unwrap();
        exists|first:(Option<u64>,Option<&Vec<T>>)| #[trigger] project.ensures((&ps[0],),first)
        && match first.0 {
            None => out matches Err(e) && e@ == "promotion source workflow count missing"@,
            Some(total) => all_runs(ps,project,read,total,out),
        }
    }
}

fn select_development<'a,T,P:Fn(&'a T)->(Option<u64>,Option<&'a Vec<T>>),R:Fn(&'a T)->DevelopmentRun>(
    pages:Option<&'a Vec<T>>, project:P, read:R,
) -> (out:Result<Option<DevelopmentRun>,&'static str>)
    requires forall|p:&'a T| project.requires((p,)), forall|r:&'a T| read.requires((r,)),
    ensures run_selection(pages,project,read,out),
{
    let ps = match pages {
        Some(ps) if ps.len() > 0 => ps,
        _ => return Err("promotion source workflow pages missing"),
    };
    let first = project(&ps[0]);
    assert(project.ensures((&ps[0],),first));
    let Some(total) = first.0 else { return Err("promotion source workflow count missing"); };
    let mut state:Counted = (0,None);
    let ghost mut path = seq![state];
    let mut i = 0;
    while i < ps.len()
        invariant i <= ps.len(), path.len() == i+1, state == path.last(),
            counted_pages(ps,project,read,total,path),
            project.ensures((&ps[0],),first), first.0 == Some(total), pages == Some(ps), ps.len() > 0,
            forall|p:&'a T| project.requires((p,)), forall|r:&'a T| read.requires((r,)),
        decreases ps.len()-i,
    {
        let fields = if i == 0 { first } else { project(&ps[i]) };
        assert(project.ensures((&ps[i as int],),fields));
        let step = count_runs(total,fields.0,fields.1,&read,state);
        assert(run_step(&ps[i as int],project,read,total,state,step));
        let next = match step {
            Ok(n) => n,
            Err(e) => {
                assert(counted_pages(ps,project,read,total,path));
                assert(all_runs(ps,project,read,total,Err(e)));
                return Err(e);
            },
        };
        proof {
            let t = path.push(next);
            assert forall|j:int| 0 <= j < t.len()-1 implies
                #[trigger] run_step(&ps[j],project,read,total,t[j],Ok(t[j+1])) by {
                if j < i { assert(run_step(&ps[j],project,read,total,path[j],Ok(path[j+1]))); }
            }
            assert(t[0] == path[0]);
            path = t;
        }
        state = next;
        i += 1;
    }
    assert(counted_pages(ps,project,read,total,path));
    if state.0 != total { return Err("incomplete promotion source workflow runs"); }
    Ok(state.1)
}

pub(crate) open spec fn push_name(name:&str, by_event:bool, label:String) -> bool {
    label@ == if by_event { name@ + " / push"@ } else { name@ }
}

pub(crate) open spec fn run_matches(r:DevelopmentRun) -> bool {
    r.repo && r.head_repo && r.push && r.branch && r.workflow && r.complete && r.success && r.head
}

#[verifier::prophetic]
pub(crate) open spec fn development_result<J,F:FnOnce(u64,u64,&str,u64,String)->Result<J,String>>(
    choice:Result<Option<DevelopmentRun>,&str>, head:&str, name:&str, by_event:bool, job:F,
    out:Result<Option<(u64,u64,J)>,String>,
) -> bool {
    match choice {
        Err(msg) => out matches Err(e) && e@ == msg@,
        Ok(None) => out == Ok::<_,String>(None),
        Ok(Some(r)) => if !run_matches(r) {
            out matches Err(e) && e@ == "accepted promotion source differs from declared development check"@
        } else if r.id is None || r.id.unwrap() == 0 {
            out matches Err(e) && e@ == "development run ID missing"@
        } else if r.attempt is None || r.attempt.unwrap() == 0 {
            out matches Err(e) && e@ == "development attempt missing"@
        } else {
            let id = r.id.unwrap();
            let n = r.attempt.unwrap();
            exists|label:String| #[trigger] push_name(name,by_event,label) && match out {
                Err(e) => job.ensures((id,n,head,1u64,label),Err(e)),
                Ok(Some((run,attempt,j))) => run == id && attempt == n && job.ensures((id,n,head,1u64,label),Ok(j)),
                _ => false,
            }
        },
    }
}

pub(crate) fn checked_development<J,F:FnOnce(u64,u64,&str,u64,String)->Result<J,String>>(
    choice:Result<Option<DevelopmentRun>,&'static str>, head:&str, name:&str, by_event:bool, job:F,
) -> (out:Result<Option<(u64,u64,J)>,String>)
    requires forall|id:u64,a:u64,n:String| 0 < id && 0 < a && push_name(name,by_event,n) ==>
            #[trigger] job.requires((id,a,head,1u64,n)),
    ensures development_result(choice,head,name,by_event,job,out),
{
    let r = match choice {
        Err(msg) => return Err(msg.to_string()),
        Ok(None) => return Ok(None),
        Ok(Some(r)) => r,
    };
    if !push_identity(r.repo,r.head_repo,r.push,r.branch,r.workflow,r.complete,r.success,r.head) {
        return Err("accepted promotion source differs from declared development check".to_string());
    }
    let id = match r.id { Some(id) if id > 0 => id, _ => return Err("development run ID missing".to_string()) };
    let attempt = match r.attempt { Some(a) if a > 0 => a, _ => return Err("development attempt missing".to_string()) };
    let mut label = name.to_string();
    if by_event { label.push_str(" / push"); }
    assert(push_name(name,by_event,label));
    let aggregate = job(id,attempt,head,1,label);
    assert(job.ensures((id,attempt,head,1u64,label),aggregate));
    Ok(Some((id,attempt,aggregate?)))
}

fn development_receipt<'a,T,J,P:Fn(&'a T)->(Option<u64>,Option<&'a Vec<T>>),R:Fn(&'a T)->DevelopmentRun,
    F:FnOnce(u64,u64,&str,u64,String)->Result<J,String>>(
    pages:Option<&'a Vec<T>>, project:P, read:R, head:&str, name:&str, by_event:bool, job:F,
) -> (out:Result<Option<(u64,u64,J)>,String>)
    requires forall|p:&'a T| project.requires((p,)), forall|r:&'a T| read.requires((r,)),
        forall|id:u64,a:u64,n:String| 0 < id && 0 < a && push_name(name,by_event,n) ==>
            #[trigger] job.requires((id,a,head,1u64,n)),
    ensures exists|choice:Result<Option<DevelopmentRun>,&str>| #[trigger] run_selection(pages,project,read,choice)
        && development_result(choice,head,name,by_event,job,out),
{
    let choice = select_development(pages,project,read);
    checked_development(choice,head,name,by_event,job)
}

pub fn retained_result<T,E>(download:Result<T,E>,storage:Result<(),E>) -> (result:Result<T,E>)
    ensures result == match download {
        Err(error) => Err(error),
        Ok(value) => match storage { Err(error) => Err(error),Ok(()) => Ok(value) },
    },
{
    match download {
        Err(error) => Err(error),
        Ok(value) => match storage { Ok(()) => Ok(value),Err(error) => Err(error) },
    }
}

pub fn download_label(success:bool,retry:bool) -> (label:&'static str)
    ensures label@ == if success { "completed"@ } else if retry { "retry"@ } else { "failed"@ },
{
    if success { "completed" } else if retry { "retry" } else { "failed" }
}

pub fn download_accepted(time:bool,error:bool,exit:i32) -> (ok:bool)
    ensures ok == (time && !error && exit == 0),
{
    time && !error && exit == 0
}

/// The native adapter decodes stderr and supplies the first line and any trailing line.
pub fn transport_observation(reply: &Reply, lines: Option<(&str, bool)>) -> (observed: (bool, bool))
    ensures observed.0 == (*reply is Output),
        observed.1 == (*reply is Exited && reply->Exited_0 == 1 && lines is Some &&
            lines.unwrap().0@ == "gh: Resource not accessible by integration (HTTP 403)"@ &&
            !lines.unwrap().1),
{
    let denied = match (reply, lines) {
        (Reply::Exited(1, _), Some((first, more))) =>
            !more && first == "gh: Resource not accessible by integration (HTTP 403)",
        _ => false,
    };
    (matches!(reply, Reply::Output(_)), denied)
}

/// Only the registered paginated read can use the commit-specific diagnostic.
pub fn requested_pulls(denied: bool, args: &[String]) -> (endpoint: Option<&str>)
    ensures (endpoint is Some) == (denied && args.len() == 4 && args[0]@ == "api"@ &&
            args[2]@ == "--paginate"@ && args[3]@ == "--slurp"@),
        endpoint is Some ==> endpoint.unwrap()@ == args[1]@,
{
    if denied && args.len() == 4 && args[0].as_str() == "api" &&
        args[2].as_str() == "--paginate" && args[3].as_str() == "--slurp" {
        Some(args[1].as_str())
    } else {
        None
    }
}

pub fn transport_error(output:bool,denied:bool,commit_pulls:bool) -> (message:Option<&'static str>)
    ensures (message is None) == output,
        message is Some ==> message.unwrap()@ == if denied && commit_pulls {
            "GitHub denied GET /commits/{sha}/pulls (HTTP 403). This endpoint requires pull-requests: read. Original bounded process evidence retained."@
        } else { "GitHub transport failed; original bounded process evidence retained"@ },
{
    if output { return None; }
    if denied && commit_pulls {
        Some("GitHub denied GET /commits/{sha}/pulls (HTTP 403). This endpoint requires pull-requests: read. Original bounded process evidence retained.")
    } else { Some("GitHub transport failed; original bounded process evidence retained") }
}

pub fn pulls_route(parts: Option<(&str, &str, bool, bool)>) -> (ok:bool)
    ensures ok == (parts is Some && parts.unwrap().0@ != ""@ && parts.unwrap().1@ != ""@ &&
        parts.unwrap().2 && !parts.unwrap().3),
{
    match parts {
        Some((owner, repo, commit, extra)) => owner != "" && repo != "" && commit && !extra,
        None => false,
    }
}

pub enum BaselineResult<T,E> { Accept(T), Reject(E), Both(E,E) }
pub fn baseline_result<T,E>(result:Result<T,E>,save:Result<(),E>,closed:Result<(),E>) -> (out:BaselineResult<T,E>)
    ensures out == match (result,save,closed) {
        (Err(a),Err(b),_) | (Err(a),Ok(()),Err(b)) => BaselineResult::Both(a,b),
        (Err(e),Ok(()),Ok(())) | (Ok(_),Err(e),_) | (Ok(_),Ok(()),Err(e)) => BaselineResult::Reject(e),
        (Ok(value),Ok(()),Ok(())) => BaselineResult::Accept(value),
    },
{
    let retained = match save { Err(e) => Err(e),Ok(()) => closed };
    match (result,retained) {
        (Err(a),Err(b)) => BaselineResult::Both(a,b),
        (Err(e),Ok(())) | (Ok(_),Err(e)) => BaselineResult::Reject(e),
        (Ok(value),Ok(())) => BaselineResult::Accept(value),
    }
}

// Baseline and pull validate the directory before opening the transport.
// First publication and promotion check it only after recording the observation.
pub(crate) enum Evidence<'a> {
    Baseline(&'a str, &'a str),
    Origin(&'a str),
    First(Option<&'a str>),
    Template(&'a str),
    Promotion(Option<&'a str>),
}

pub(crate) open spec fn destination(kind:Evidence, route:Result<(String,&str),String>) -> bool {
    match route {
        Err(e) => match kind {
            Evidence::First(None) => e@ == "missing detector evidence directory"@,
            Evidence::Promotion(None) => e@ == "promotion detector evidence directory missing"@,
            _ => false,
        },
        Ok((path,label)) => match kind {
            Evidence::Baseline(dir,unit) => path@ == dir@ + "baseline-"@ + unit@ + ".json"@
                && label@ == "; protected baseline evidence: "@,
            Evidence::Origin(dir) => path@ == dir@ + "origin-transport.json"@ && label@ == "; origin evidence: "@,
            Evidence::First(Some(dir)) => path@ == dir@ + "first-publication.json"@ && label@ == "; first publication evidence: "@,
            Evidence::Template(dir) => path@ == dir@ + "generated-template.json"@ && label@ == "; template evidence: "@,
            Evidence::Promotion(Some(dir)) => path@ == dir@ + "promotion.json"@ && label@ == "; promotion evidence: "@,
            _ => false,
        },
    }
}

fn evidence_path(kind:Evidence) -> (route:Result<(String,&'static str),String>)
    ensures destination(kind,route),
{
    let (dir,file,label) = match kind {
        Evidence::Baseline(dir,unit) => {
            let mut path = dir.to_string();
            path.push_str("baseline-");
            path.push_str(unit);
            path.push_str(".json");
            return Ok((path,"; protected baseline evidence: "));
        },
        Evidence::Origin(d) => (d,"origin-transport.json","; origin evidence: "),
        Evidence::First(Some(d)) => (d,"first-publication.json","; first publication evidence: "),
        Evidence::Template(d) => (d,"generated-template.json","; template evidence: "),
        Evidence::Promotion(Some(d)) => (d,"promotion.json","; promotion evidence: "),
        Evidence::First(None) => return Err("missing detector evidence directory".to_string()),
        Evidence::Promotion(None) => return Err("promotion detector evidence directory missing".to_string()),
    };
    let mut path = dir.to_string();
    path.push_str(file);
    Ok((path,label))
}

pub(crate) open spec fn delivered<T>(result:Result<T,String>, save:Result<(),String>,
    closed:Result<(),String>, label:&str, out:Result<T,String>) -> bool {
    match (result,save,closed) {
        (Err(a),Err(b),_) | (Err(a),Ok(()),Err(b)) => out matches Err(e) && e@ == a@ + label@ + b@,
        (Err(e),Ok(()),Ok(())) | (Ok(_),Err(e),_) | (Ok(_),Ok(()),Err(e)) => out == Err::<T,String>(e),
        (Ok(value),Ok(()),Ok(())) => out == Ok::<T,String>(value),
    }
}

pub(crate) open spec fn report_fields<'a,T,S>(state:&'a S, result:&'a Result<T,String>) -> (&'a S,Option<&'a T>,Option<&'a String>) {
    match result { Ok(v) => (state,Some(v),None), Err(e) => (state,None,Some(e)) }
}

// Serialization failures return before writing or explicitly closing. Once
// serialized, close is attempted even when the write failed.
pub(crate) fn deliver<T,S,
    O:FnOnce(S)->(S,Result<T,String>),
    E:FnOnce(&S,Option<&T>,Option<&String>)->Result<Vec<u8>,String>,
    W:FnOnce(String,Vec<u8>)->Result<(),String>,
    C:FnOnce(S)->Result<(),String>,
>(kind:Evidence, initial:S, observe:O, encode:E, write:W, close:C) -> (out:Result<T,String>)
    requires
        observe.requires((initial,)),
        forall|s:S,r:Result<T,String>| #[trigger] observe.ensures((initial,),(s,r)) ==>
            encode.requires(report_fields(&s,&r)) && close.requires((s,)),
        forall|path:String,label:&str,b:Vec<u8>| #[trigger] destination(kind,Ok((path,label))) ==>
            #[trigger] write.requires((path,b)),
    ensures
        exists|s:S,r:Result<T,String>,route:Result<(String,&str),String>|
            #[trigger] observe.ensures((initial,),(s,r)) && #[trigger] destination(kind,route) &&
            match route {
                Err(e) => out == Err::<T,String>(e),
                Ok((path,label)) => exists|encoded:Result<Vec<u8>,String>|
                    #[trigger] encode.ensures(report_fields(&s,&r),encoded) &&
                    match encoded {
                        Err(e) => out == Err::<T,String>(e),
                        Ok(bytes) => exists|saved:Result<(),String>,closed:Result<(),String>|
                            #[trigger] write.ensures((path,bytes),saved) && #[trigger] close.ensures((s,),closed)
                            && delivered(r,saved,closed,label,out),
                    },
            },
{
    let (state,result) = observe(initial);
    assert(observe.ensures((initial,),(state,result)));
    let route = evidence_path(kind);
    assert(destination(kind,route));
    let (path,label) = route?;
    let (value,error) = match &result { Ok(v) => (Some(v),None), Err(e) => (None,Some(e)) };
    let encoded = encode(&state,value,error);
    assert(encode.ensures(report_fields(&state,&result),encoded));
    let bytes = encoded?;
    let saved = write(path,bytes);
    assert(write.ensures((path,bytes),saved));
    let closed = close(state);
    assert(close.ensures((state,),closed));
    match baseline_result(result,saved,closed) {
        BaselineResult::Both(mut error,retention) => {
            error.push_str(label);
            error.push_str(&retention);
            Err(error)
        },
        BaselineResult::Reject(error) => Err(error),
        BaselineResult::Accept(value) => Ok(value),
    }
}

// A template run is usable only for the exact source commit and tree.
// A missing run ID or attempt is a protocol error even on an unsuccessful row.
pub(crate) type TemplateRun<'a> = (DevelopmentRun, Option<&'a str>, Option<&'a str>);

pub(crate) open spec fn template_run_result(row:TemplateRun, head:&str, tree:&str,
    out:Result<Option<(u64,u64)>,&str>) -> bool {
    let r = row.0;
    if r.id is None || r.id.unwrap() == 0 {
        out matches Err(e) && e@ == "missing template run identity"@
    } else if r.attempt is None || r.attempt.unwrap() == 0 {
        out matches Err(e) && e@ == "missing template attempt"@
    } else if run_matches(r) && row.1 is Some && row.1.unwrap()@ == head@
        && row.2 is Some && row.2.unwrap()@ == tree@ {
        out == Ok::<_,&str>(Some((r.id.unwrap(),r.attempt.unwrap())))
    } else { out == Ok::<_,&str>(None) }
}

pub(crate) fn template_run(row:TemplateRun, head:&str, tree:&str)
    -> (out:Result<Option<(u64,u64)>,&'static str>)
    ensures template_run_result(row,head,tree,out),
{
    let (r,commit,root) = row;
    let id = match r.id { Some(id) if id > 0 => id, _ => return Err("missing template run identity") };
    let attempt = match r.attempt { Some(n) if n > 0 => n, _ => return Err("missing template attempt") };
    if !push_identity(r.repo,r.head_repo,r.push,r.branch,r.workflow,r.complete,r.success,r.head) {
        return Ok(None);
    }
    let (Some(c),Some(t)) = (commit,root) else { return Ok(None); };
    if !str::eq(c,head) || !str::eq(t,tree) { return Ok(None); }
    Ok(Some((id,attempt)))
}

#[verifier::prophetic]
pub(crate) open spec fn template_selection<'a,T,R:FnOnce(&'a T)->TemplateRun<'a>>(
    rows:Option<&'a Vec<T>>, read:R, head:&str, tree:&str,
    out:Result<Option<(u64,u64)>,&str>) -> bool {
    match rows {
        None => out matches Err(e) && e@ == "missing template workflow runs"@,
        Some(rs) => if rs.len() != 1 { out == Ok::<_,&str>(None) } else {
            exists|row:TemplateRun| #[trigger] read.ensures((&rs[0],),row)
                && template_run_result(row,head,tree,out)
        }
    }
}

fn select_template<'a,T,R:FnOnce(&'a T)->TemplateRun<'a>>(
    rows:Option<&'a Vec<T>>, read:R, head:&str, tree:&str)
    -> (out:Result<Option<(u64,u64)>,&'static str>)
    requires rows is Some && rows.unwrap().len() == 1 ==> read.requires((&rows.unwrap()[0],)),
    ensures template_selection(rows,read,head,tree,out),
{
    let Some(rs) = rows else { return Err("missing template workflow runs"); };
    if rs.len() != 1 { return Ok(None); }
    let row = read(&rs[0]);
    assert(read.ensures((&rs[0],),row));
    template_run(row,head,tree)
}

#[verifier::prophetic]
pub(crate) open spec fn template_delivery<J,F:FnOnce(u64,u64,u64,&str)->Result<Option<J>,String>>(
    source:u64, head:&str, selected:Result<Option<(u64,u64)>,&str>, job:F,
    out:Result<Option<(u64,u64,J)>,String>) -> bool {
    match selected {
        Err(msg) => out matches Err(e) && e@ == msg@,
        Ok(None) => out == Ok::<_,String>(None),
        Ok(Some((id,n))) => match out {
            Ok(Some((r,a,j))) => r == id && a == n && job.ensures((source,id,n,head),Ok(Some(j))),
            Ok(None) => job.ensures((source,id,n,head),Ok(None)),
            Err(e) => job.ensures((source,id,n,head),Err(e)),
        },
    }
}

pub(crate) fn template_receipt<'a,T,J,R:FnOnce(&'a T)->TemplateRun<'a>,
    F:FnOnce(u64,u64,u64,&str)->Result<Option<J>,String>>(
    rows:Option<&'a Vec<T>>, source:u64, head:&str, tree:&str, read:R, job:F)
    -> (out:Result<Option<(u64,u64,J)>,String>)
    requires rows is Some && rows.unwrap().len() == 1 ==> read.requires((&rows.unwrap()[0],)),
        forall|id:u64,n:u64| id > 0 && n > 0 ==> #[trigger] job.requires((source,id,n,head)),
    ensures exists|sel:Result<Option<(u64,u64)>,&str>|
        #[trigger] template_selection(rows,read,head,tree,sel) &&
        template_delivery(source,head,sel,job,out),
{
    let sel = select_template(rows,read,head,tree);
    assert(template_selection(rows,read,head,tree,sel));
    let (id,n) = match sel {
        Err(e) => return Err(e.to_string()),
        Ok(None) => return Ok(None),
        Ok(Some(pair)) => pair,
    };
    let result = job(source,id,n,head);
    assert(job.ensures((source,id,n,head),result));
    match result {
        Err(e) => Err(e),
        Ok(None) => Ok(None),
        Ok(Some(j)) => Ok(Some((id,n,j))),
    }
}

// Only matching names count. A failed match or a second match rules out
// this source immediately, regardless of any later steps.
pub(crate) type CheckStep<'a> = (&'a str,&'a str,&'a str);

pub(crate) open spec fn named_check(s:CheckStep) -> bool {
    s.0@ == "Canonical harness check"@
}

pub(crate) open spec fn passed_check(s:CheckStep) -> bool {
    s.1@ == "completed"@ && s.2@ == "success"@
}

pub(crate) open spec fn one_check(seen:Seq<CheckStep>) -> bool {
    exists|i:int| 0 <= i < seen.len() && #[trigger] named_check(seen[i]) && passed_check(seen[i]) &&
        forall|k:int| 0 <= k < seen.len() && k != i ==> !#[trigger] named_check(seen[k])
}

#[verifier::prophetic]
pub(crate) open spec fn step_observations<'a,T,R:Fn(&'a T)->CheckStep<'a>>(
    rows:&'a Vec<T>,read:R,seen:Seq<CheckStep>) -> bool {
    seen.len() <= rows.len() && forall|i:int| 0 <= i < seen.len() ==>
        #[trigger] read.ensures((&rows[i],),seen[i])
}

#[verifier::prophetic]
pub(crate) open spec fn steps_result<'a,T,R:Fn(&'a T)->CheckStep<'a>>(
    rows:&'a Vec<T>,read:R,ok:bool) -> bool {
    exists|seen:Seq<CheckStep>| #[trigger] step_observations(rows,read,seen) &&
        if ok { seen.len() == rows.len() && one_check(seen) }
        else {
            (seen.len() == rows.len() && !one_check(seen)) ||
            (exists|i:int| 0 <= i < seen.len() && #[trigger] named_check(seen[i]) &&
                (!passed_check(seen[i]) ||
                exists|j:int| 0 <= j < i && #[trigger] named_check(seen[j])))
        }
}

pub(crate) fn canonical_check<'a,T,R:Fn(&'a T)->CheckStep<'a>>(rows:&'a Vec<T>, read:R) -> (ok:bool)
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],)),
    ensures steps_result(rows,read,ok),
{
    let ghost mut seen:Seq<CheckStep> = Seq::empty();
    let mut found:Option<usize> = None;
    let mut i = 0;
    while i < rows.len()
        invariant i == seen.len(), step_observations(rows,read,seen),
            found is Some ==> found.unwrap() < i && passed_check(seen[found.unwrap() as int]),
            forall|k:int| 0 <= k < i ==> #[trigger] named_check(seen[k])
                == (found is Some && found.unwrap() == k),
            forall|k:int| 0 <= k < rows.len() ==> #[trigger] read.requires((&rows[k],)),
        decreases rows.len()-i,
    {
        let s = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),s));
        let ghost next = seen.push(s);
        assert(next[i as int] == s);
        assert(step_observations(rows,read,next));
        if str::eq(s.0,"Canonical harness check") {
            if found.is_some() || !str::eq(s.1,"completed") || !str::eq(s.2,"success") {
                if let Some(j) = found {
                    assert(named_check(next[j as int]));
                }
                assert(named_check(next[i as int]));
                assert(steps_result(rows,read,false));
                return false;
            }
            found = Some(i);
        }
        proof {
            assert forall|k:int| 0 <= k <= i implies #[trigger] named_check(next[k])
                == (found is Some && found.unwrap() == k) by {
                if k < i { assert(next[k] == seen[k]); }
            }
            seen = next;
        }
        i += 1;
    }
    if let Some(j) = found {
        assert(named_check(seen[j as int]));
        assert(one_check(seen));
    }
    found.is_some()
}

#[verifier::prophetic]
pub(crate) open spec fn template_job_result<'a,T,J,P:FnOnce(&'a T)->(J,Option<&'a Vec<T>>),
    R:Fn(&'a T)->CheckStep<'a>>(job:Result<&'a T,String>, project:P, read:R,
    out:Result<Option<J>,String>) -> bool {
    match job {
        Err(_) => out == Ok::<_,String>(None),
        Ok(j) => exists|p:(J,Option<&Vec<T>>)| #[trigger] project.ensures((j,),p) &&
            match p.1 {
                None => out matches Err(e) && e@ == "missing source check steps"@,
                Some(rows) => exists|ok:bool| #[trigger] steps_result(rows,read,ok) &&
                    out == Ok::<_,String>(if ok { Some(p.0) } else { None }),
            },
    }
}

pub(crate) fn template_job<'a,T,J,P:FnOnce(&'a T)->(J,Option<&'a Vec<T>>),
    R:Fn(&'a T)->CheckStep<'a>>(job:Result<&'a T,String>, project:P, read:R)
    -> (out:Result<Option<J>,String>)
    requires job is Ok ==> project.requires((job.unwrap(),)),
        forall|s:&'a T| read.requires((s,)),
    ensures template_job_result(job,project,read,out),
{
    let Ok(j) = job else { return Ok(None); };
    let p = project(j);
    assert(project.ensures((j,),p));
    let Some(steps) = p.1 else { return Err("missing source check steps".to_string()); };
    let ok = canonical_check(steps,read);
    assert(steps_result(steps,read,ok));
    Ok(if ok { Some(p.0) } else { None })
}

pub(crate) open spec fn tree_args(args:Seq<&str>, commit:&str) -> bool {
    args.len() == 3 && args[0]@ == "rev-parse"@ && args[1]@ == "--verify"@
        && args[2]@ == commit@ + "^{tree}"@
}

pub(crate) open spec fn fetch_args(args:Seq<&str>, source:&str, commit:&str) -> bool {
    args.len() == 7 && args[0]@ == "fetch"@ && args[1]@ == "--no-write-fetch-head"@
        && args[2]@ == "--no-tags"@ && args[3]@ == "--no-recurse-submodules"@
        && args[4]@ == "--depth=1"@ && args[5]@ == "https://github.com/"@ + source@ + ".git"@
        && args[6]@ == commit@
}

// The native reader projects Git's UTF-8 stdout to its trimmed tree ID.
#[verifier::prophetic]
pub(crate) open spec fn tree_reply<G:Fn(&[&str])->Result<String,String>>(
    git:&G, commit:&str, out:Result<String,String>) -> bool {
    exists|args:&[&str]| tree_args(args@,commit) && #[trigger] (*git).ensures((args,),out)
}

fn read_tree<G:Fn(&[&str])->Result<String,String>>(git:&G, commit:&str) -> (out:Result<String,String>)
    requires forall|a:&[&str]| tree_args(a@,commit) ==> #[trigger] (*git).requires((a,)),
    ensures tree_reply(git,commit,out),
{
    let mut revision = commit.to_string();
    revision.push_str("^{tree}");
    let args = ["rev-parse","--verify",revision.as_str()];
    let query = args.as_slice();
    assert(tree_args(query@,commit));
    let out = git(query);
    assert((*git).ensures((query,),out));
    out
}

#[verifier::prophetic]
pub(crate) open spec fn source_available<A:FnOnce(&str)->Result<bool,String>,
    F:FnOnce(&[&str])->Result<String,String>>(base:&str, source:&str, available:A, fetch:F,
    out:Result<(),String>) -> bool {
    exists|seen:Result<bool,String>| #[trigger] available.ensures((base,),seen) && match seen {
        Err(e) => out == Err::<(),String>(e),
        Ok(true) => out == Ok::<(),String>(()),
        Ok(false) => exists|a:&[&str],r:Result<String,String>| fetch_args(a@,source,base)
            && #[trigger] fetch.ensures((a,),r) && match r {
                Err(e) => out == Err::<(),String>(e), Ok(_) => out == Ok::<(),String>(()),
            },
    }
}

fn fetch_template<A:FnOnce(&str)->Result<bool,String>,F:FnOnce(&[&str])->Result<String,String>>(
    base:&str, source:&str, available:A, fetch:F) -> (out:Result<(),String>)
    requires available.requires((base,)),
        forall|a:&[&str]| fetch_args(a@,source,base) ==> #[trigger] fetch.requires((a,)),
    ensures source_available(base,source,available,fetch,out),
{
    let seen = available(base);
    assert(available.ensures((base,),seen));
    if !seen? {
        let mut url = "https://github.com/".to_string();
        url.push_str(source);
        url.push_str(".git");
        let args = ["fetch","--no-write-fetch-head","--no-tags","--no-recurse-submodules",
            "--depth=1",url.as_str(),base];
        let query = args.as_slice();
        assert(fetch_args(query@,source,base));
        let r = fetch(query);
        assert(fetch.ensures((query,),r));
        r?;
    }
    Ok(())
}

#[verifier::prophetic]
pub(crate) open spec fn template_checked<G:Fn(&[&str])->Result<String,String>,
    A:FnOnce(&str)->Result<bool,String>,F:FnOnce(&[&str])->Result<String,String>,
    R:FnOnce(&str)->Result<(),String>>(tree:&str, fields:(Option<&str>,Option<&str>),
    git:&G, available:A, fetch:F, require:R, out:Result<(),String>) -> bool {
    match fields {
        (None,_) => out matches Err(e) && e@ == "missing template commit"@,
        (_,None) => out matches Err(e) && e@ == "missing template repository"@,
        (Some(base),Some(source)) =>
            exists|r:Result<(),String>| #[trigger] source_available(base,source,available,fetch,r)
                && match r {
                    Err(e) => out == Err::<(),String>(e),
                    Ok(()) => exists|check:Result<(),String>| #[trigger] require.ensures((base,),check) && match check {
                        Err(e) => out == Err::<(),String>(e),
                        Ok(()) => exists|reply:Result<String,String>| #[trigger] tree_reply(git,base,reply) && match reply {
                            Err(e) => out == Err::<(),String>(e),
                            Ok(id) => if id@ == tree@ { out == Ok::<(),String>(()) }
                                else { out matches Err(e) && e@ == "fetched template tree differs from the generated root"@ },
                        },
                    },
                },
    }
}

fn check_template<G:Fn(&[&str])->Result<String,String>,
    A:FnOnce(&str)->Result<bool,String>,F:FnOnce(&[&str])->Result<String,String>,
    R:FnOnce(&str)->Result<(),String>>(tree:&str, fields:(Option<&str>,Option<&str>),
    git:&G, available:A, fetch:F, require:R) -> (out:Result<(),String>)
    requires forall|a:&[&str],b:&str| #[trigger] tree_args(a@,b) ==> (*git).requires((a,)),
        forall|a:&[&str],s:&str,b:&str| #[trigger] fetch_args(a@,s,b) ==> fetch.requires((a,)),
        forall|b:&str| available.requires((b,)), forall|b:&str| require.requires((b,)),
    ensures template_checked(tree,fields,git,available,fetch,require,out),
{
    let Some(base) = fields.0 else { return Err("missing template commit".to_string()); };
    let Some(source) = fields.1 else { return Err("missing template repository".to_string()); };
    let r = fetch_template(base,source,available,fetch);
    assert(source_available(base,source,available,fetch,r));
    r?;
    let check = require(base);
    assert(require.ensures((base,),check));
    check?;
    let reply = read_tree(git,base);
    assert(tree_reply(git,base,reply));
    let id = reply?;
    if id.as_str() != tree {
        return Err("fetched template tree differs from the generated root".to_string());
    }
    Ok(())
}

// Keep the transport from the source query, including its failed observations.
// Only the original proof whose commit resolved to the candidate tree can pass.
pub(crate) fn template_observation<S,V,G:Fn(&[&str])->Result<String,String>,
    Q:FnOnce(S,&str,&V,&str,&str)->(S,Result<Option<V>,String>),
    P:FnOnce(&V)->(Option<&str>,Option<&str>), A:FnOnce(&str)->Result<bool,String>,
    F:FnOnce(&[&str])->Result<String,String>,R:FnOnce(&str)->Result<(),String>>(
    initial:S, repo:&str, event:&V, candidate:&str, git:G, source:Q, project:P,
    available:A, fetch:F, require:R) -> (out:(S,Result<Option<V>,String>))
    requires forall|a:&[&str],b:&str| #[trigger] tree_args(a@,b) ==> git.requires((a,)),
        forall|a:&[&str],s:&str,b:&str| #[trigger] fetch_args(a@,s,b) ==> fetch.requires((a,)),
        forall|tree:&str| source.requires((initial,repo,event,candidate,tree)),
        forall|proof:&V| project.requires((proof,)),
        forall|b:&str| available.requires((b,)), forall|b:&str| require.requires((b,)),
    ensures exists|first:Result<String,String>| #[trigger] tree_reply(&git,candidate,first)
        && match first {
            Err(e) => out == (initial,Err::<Option<V>,String>(e)),
            Ok(tree) => exists|t:&str,s:S,r:Result<Option<V>,String>|
                t@ == tree@ && #[trigger] source.ensures((initial,repo,event,candidate,t),(s,r)) &&
                match r {
                    Ok(Some(proof)) => exists|fields:(Option<&str>,Option<&str>),check:Result<(),String>|
                        #[trigger] project.ensures((&proof,),fields) &&
                        #[trigger] template_checked(t,fields,&git,available,fetch,require,check) &&
                        match check {
                            Err(e) => out == (s,Err::<Option<V>,String>(e)),
                            Ok(()) => out == (s,r),
                        },
                    _ => out == (s,r),
                },
        },
{
    let first = read_tree(&git,candidate);
    assert(tree_reply(&git,candidate,first));
    let tree = match first { Ok(t) => t, Err(e) => return (initial,Err(e)) };
    let t = tree.as_str();
    let (state,r) = source(initial,repo,event,candidate,t);
    assert(source.ensures((initial,repo,event,candidate,t),(state,r)));
    if let Ok(Some(proof)) = &r {
        let fields = project(proof);
        assert(project.ensures((proof,),fields));
        let check = check_template(t,fields,&git,available,fetch,require);
        assert(template_checked(t,fields,&git,available,fetch,require,check));
        if let Err(e) = check { return (state,Err(e)); }
    }
    (state,r)
}

// The same transport accumulates the history and source requests. Even on
// failure the caller needs that state to publish the original observations.
pub(crate) fn promotion_observation<S,V,T,
    H:FnOnce(S,&str,&str,&str)->(S,Result<(),String>),
    P:FnOnce(&str)->Result<Vec<String>,String>,
    F:FnOnce(S,&str,&V,&str,&str,&str,&Vec<String>)->(S,Result<T,String>),
>(initial:S, event:&str, payload:&V, repo:&str, before:&str, after:&str,
    history:H, parents:P, source:F) -> (out:(S,Result<T,String>))
    requires
        history.requires((initial,repo,before,after)),
        forall|s:S,r:Result<(),String>| #[trigger] history.ensures((initial,repo,before,after),(s,r)) && r is Ok ==>
            parents.requires((after,)) && forall|p:Vec<String>| #[trigger] parents.ensures((after,),Ok(p))
                ==> source.requires((s,event,payload,repo,before,after,&p)),
    ensures
        exists|s:S,r:Result<(),String>| #[trigger] history.ensures((initial,repo,before,after),(s,r))
            && match r {
                Err(e) => out == (s,Err::<T,String>(e)),
                Ok(()) => exists|p:Result<Vec<String>,String>| #[trigger] parents.ensures((after,),p)
                    && match p {
                        Err(e) => out == (s,Err::<T,String>(e)),
                        Ok(list) => source.ensures((s,event,payload,repo,before,after,&list),out),
                    },
            },
{
    let (state,check) = history(initial,repo,before,after);
    assert(history.ensures((initial,repo,before,after),(state,check)));
    if let Err(error) = check { return (state,Err(error)); }
    let p = parents(after);
    assert(parents.ensures((after,),p));
    match p {
        Err(error) => (state,Err(error)),
        Ok(list) => {
            assert(parents.ensures((after,),Ok(list)));
            source(state,event,payload,repo,before,after,&list)
        },
    }
}

pub fn producer_matches(schema:&str,repo:&str,expected_repo:&str,run:u64,expected_run:u64,
    job:&str,expected_job:&str,detector:u64,producer:u64,execution:u64,
    artifact:&str,expected_artifact:&str,context_digest:bool,report_digest:bool) -> (ok:bool)
    ensures ok == (schema@ == "chrono-ci-production/v1"@ && repo@ == expected_repo@ &&
        run == expected_run && job@ == expected_job@ && detector <= producer <= execution &&
        artifact@ == expected_artifact@ && context_digest && report_digest),
{
    schema == "chrono-ci-production/v1" && repo == expected_repo && run == expected_run &&
        job == expected_job && original_attempt(detector,producer,execution) &&
        original_field(Some(artifact),expected_artifact) && context_digest && report_digest
}

pub fn parent_matches(id:Option<u64>,attempt:Option<u64>,run:u64,expected_attempt:u64,
    head:bool,event:bool,workflow:bool,repository:bool) -> (ok:bool)
    ensures ok == (id == Some(run) && attempt == Some(expected_attempt) && head && event && workflow && repository),
{
    run_attempt_matches(id,attempt,run,expected_attempt) && head && event && workflow && repository
}

pub fn native_parent(same:bool,id:u64,run:u64,repository:bool,attempt:u64,detector:u64) -> (ok:bool)
    ensures ok == (same && id == run && repository && detector <= attempt),
{
    same && id == run && repository && attempt >= detector
}

pub fn obligations<E,F,G>(units:bool,digest:F,count:G,expected:usize) -> (out:Result<bool,E>)
    where F:FnOnce()->Result<bool,E>,G:FnOnce()->Result<usize,E>,
    requires units ==> digest.requires(()), units && digest.ensures((),Ok(true)) ==> count.requires(()),
    ensures
        !units ==> out == Ok::<bool,E>(false),
        units && out == Ok::<bool,E>(true) ==> digest.ensures((),Ok(true)) && count.ensures((),Ok(expected)),
        units && out == Ok::<bool,E>(false) ==> digest.ensures((),Ok(false)) ||
            (digest.ensures((),Ok(true)) && exists|n:usize| n != expected && #[trigger] count.ensures((),Ok(n))),
        out is Err ==> digest.ensures((),Err(out->Err_0)) ||
            (digest.ensures((),Ok(true)) && count.ensures((),Err(out->Err_0))),
{
    if !units { return Ok(false); }
    let matches = digest();
    assert(digest.ensures((),matches));
    match matches { Err(e) => return Err(e), Ok(false) => return Ok(false), _ => {} }
    let paths = count();
    assert(count.ensures((),paths));
    match paths {
        Err(e) => Err(e),
        Ok(n) => {
            if n != expected { assert(count.ensures((),Ok(n))); }
            Ok(n == expected)
        },
    }
}

pub fn cached<T,E,F:FnOnce()->Result<T,E>>(previous:Option<T>,request:F) -> (out:Result<T,E>)
    requires previous is None ==> request.requires(()),
    ensures match previous { Some(value) => out == Ok::<T,E>(value), None => request.ensures((),out) },
{
    match previous { Some(value) => Ok(value), None => request() }
}

/// Resolve the transport and bind its identity before opening retained storage.
pub(crate) fn attached_transport<P,H,S,E,R,I,O>(
    program:&str, search:Option<&str>, resolve:R, identify:I, open:O,
) -> (out:Result<(H,S),E>)
    where R:FnOnce(&str,&str)->Result<P,E>, I:FnOnce(P)->Result<H,E>, O:FnOnce()->Result<S,E>,
    requires resolve.requires((program,match search { Some(path) => path, None => "" })),
        forall|p:P| identify.requires((p,)), open.requires(()),
    ensures exists|path:&str, resolved:Result<P,E>| path == (match search { Some(path) => path, None => "" })
        && #[trigger] resolve.ensures((program,path),resolved) && match resolved {
            Err(e) => out == Err::<_,E>(e),
            Ok(p) => exists|identity:Result<H,E>| #[trigger] identify.ensures((p,),identity)
                && match identity {
                    Err(e) => out == Err::<_,E>(e),
                    Ok(h) => exists|storage:Result<S,E>| #[trigger] open.ensures((),storage)
                        && out == match storage { Err(e) => Err(e), Ok(s) => Ok((h,s)) },
                },
        },
{
    let path = match search { Some(path) => path, None => "" };
    let resolved = resolve(program,path);
    assert(resolve.ensures((program,path),resolved));
    let executable = resolved?;
    let identity = identify(executable);
    assert(identify.ensures((executable,),identity));
    let identity = identity?;
    let storage = open();
    assert(open.ensures((),storage));
    Ok((identity,storage?))
}

pub fn automatic(event:&str) -> (ok:bool)
    ensures ok == (event@ == "push"@ || event@ == "pull_request"@),
{
    event == "push" || event == "pull_request"
}

pub fn compare_pair(judge:bool,same:bool) -> (required:bool)
    ensures required == (judge && !same),
{
    judge && !same
}

pub fn require_receipt(unit:bool,digest:bool) -> (ok:bool)
    ensures ok == (unit && digest),
{
    unit && digest
}

pub fn retained_diagnostic<T,E,F:FnOnce()->Result<Option<T>,E>>(failed:bool,adopted:F) -> (keep:Result<bool,E>)
    requires failed ==> adopted.requires(()),
    ensures if failed {
        exists|reply:Result<Option<T>,E>| #[trigger] adopted.ensures((),reply)
            && keep == match reply { Ok(value) => Ok(value is Some), Err(error) => Err(error) }
    } else { keep == Ok::<bool,E>(false) },
{
    if !failed { return Ok(false); }
    let reply = adopted();
    assert(adopted.ensures((),reply));
    Ok(reply?.is_some())
}

/// Publish the same original through reference, local write, and settle.
pub(crate) fn publish_gather<'a, E, R, W, S>(
    slot: &'a str, original: &'a str, paths: &'a [String], reference: R, write: W, settle: S,
) -> (out: Result<(),E>)
    where R: FnOnce(&'a str,&'a str,&'a [String])->Result<(),E>,
        W: FnOnce(&'a str)->Result<(),E>, S: FnOnce(&'a str,&'a str)->Result<(),E>,
    requires reference.requires((slot,original,paths)), write.requires((slot,)),
        settle.requires((slot,original)),
    ensures exists|r:Result<(),E>| #[trigger] reference.ensures((slot,original,paths),r)
        && if r is Err { out == r } else {
            exists|w:Result<(),E>| #[trigger] write.ensures((slot,),w)
                && if w is Err { out == w } else { settle.ensures((slot,original),out) }
        },
{
    let referenced = reference(slot,original,paths);
    assert(reference.ensures((slot,original,paths),referenced));
    referenced?;
    let written = write(slot);
    assert(write.ensures((slot,),written));
    written?;
    settle(slot,original)
}

/// The retained directory and detector member determine the bounded read together.
pub(crate) fn read_detector_member<T, E, R>(
    directory: &str, member: &str, limit: u64, read: R,
) -> (out: Result<T,E>)
    where R: FnOnce(String,u64)->Result<T,E>,
    requires forall|path:String| path@ == directory@ + "/"@ + member@ ==> read.requires((path,limit)),
    ensures exists|path:String| path@ == directory@ + "/"@ + member@
        && #[trigger] read.ensures((path,limit),out),
{
    let mut path = directory.to_string();
    path.push_str("/");
    path.push_str(member);
    read(path,limit)
}

pub enum Composition { Capture, Compose, None }

pub fn composition(required:usize,reports:usize,identities:usize,failed:bool,cross:bool,retained:bool)
    -> (action:Result<Composition,&'static str>)
    ensures (action is Ok) == (required == reports && required == identities && !failed),
        action is Ok ==> action.unwrap() == if cross { Composition::Capture }
            else if retained { Composition::Compose } else { Composition::None },
        action is Err ==> action->Err_0@ == if failed {
            "native unit workflow failed"@
        } else { "required original count mismatch"@ },
{
    if failed { return Err("native unit workflow failed"); }
    if required != reports || required != identities { return Err("required original count mismatch"); }
    if cross { Ok(Composition::Capture) } else if retained { Ok(Composition::Compose) } else { Ok(Composition::None) }
}

pub fn check_context(common:bool,scope:bool,argv:bool,detector:bool,source:bool)
    -> (result:Result<(),&'static str>)
    ensures (result is Ok) == (common && scope && argv && detector && source),
        result is Err ==> result->Err_0@ == if !common || !scope || !argv {
            "context disagrees with fixed collection inputs"@
        } else { "parent run/attempt/source detection mismatch"@ },
{
    if !common || !scope || !argv { return Err("context disagrees with fixed collection inputs"); }
    if !detector || !source { return Err("parent run/attempt/source detection mismatch"); }
    Ok(())
}

pub fn job_matches(repo:bool,id:u64,expected:u64,attempt:u64,actual:u64,job:bool) -> (ok:bool)
    ensures ok == (repo && id == expected && attempt == actual && job),
{
    repo && id == expected && attempt == actual && job
}

#[derive(Debug, PartialEq, Eq)]
pub enum LatestAttempt {
    Missing,
    Ambiguous,
    Selected(usize),
}

pub open spec fn tied_latest(attempts: Seq<Option<u64>>) -> bool {
    exists|i:int,j:int| 0 <= i < attempts.len() && 0 <= j < attempts.len()
        && i != j && attempts[i] is Some && attempts[j] == attempts[i]
        && forall|k:int| 0 <= k < attempts.len() && attempts[k] is Some
            ==> attempts[k].unwrap() <= attempts[i].unwrap()
}

pub open spec fn newest(attempts: Seq<Option<u64>>, i: usize) -> bool {
    i < attempts.len() && attempts[i as int] is Some
        && forall|j: int| 0 <= j < attempts.len() && j != i && attempts[j] is Some
            ==> attempts[j].unwrap() < attempts[i as int].unwrap()
}

/// GitHub job pages may contain earlier executions and carry successful jobs forward.
pub fn latest_attempt(attempts: &[Option<u64>]) -> (result: LatestAttempt)
    ensures
        match result {
            LatestAttempt::Missing =>
                forall|i: int| 0 <= i < attempts.len() ==> attempts@[i] is None,
            LatestAttempt::Ambiguous => tied_latest(attempts@),
            LatestAttempt::Selected(i) => newest(attempts@, i),
        },
{
    let mut latest: Option<(usize, u64)> = None;
    let mut tied = false;
    let mut i = 0;
    while i < attempts.len()
        invariant
            i <= attempts.len(),
            match latest {
                None => forall|j: int| 0 <= j < i ==> attempts@[j] is None,
                Some((index, value)) =>
                    index < i && attempts@[index as int] == Some(value)
                    && (forall|j: int| 0 <= j < i && attempts@[j] is Some
                        ==> attempts@[j].unwrap() <= value)
                    && (tied <==> exists|j: int| 0 <= j < i && j != index
                        && attempts@[j] == Some(value)),
            },
        decreases attempts.len() - i,
    {
        if let Some(attempt) = attempts[i] {
            match latest {
                Some((_, value)) if attempt <= value => {
                    tied = tied || attempt == value;
                }
                _ => {
                    latest = Some((i, attempt));
                    tied = false;
                }
            }
        }
        i += 1;
    }
    match latest {
        None => LatestAttempt::Missing,
        Some((index, value)) => {
            if tied {
                assert(exists|j: int| 0 <= j < attempts.len() && j != index
                    && attempts@[j] == Some(value));
                LatestAttempt::Ambiguous
            } else {
                LatestAttempt::Selected(index)
            }
        }
    }
}

/// A tie rejects the job before any one of its rows can supply a verdict.
pub(crate) fn successful_job<F: FnOnce(usize) -> (bool,bool)>(
    attempts: &[Option<u64>], observe: F,
) -> (out: Result<usize, &'static str>)
    requires forall|i:usize| i < attempts.len() ==> #[trigger] observe.requires((i,)),
    ensures match out {
        Ok(i) => newest(attempts@,i) && observe.ensures((i,),(true,true)),
        Err(e) => if (forall|i:int| 0 <= i < attempts.len() ==> attempts@[i] is None) {
            e@ == "registered job API execution missing"@
        } else {
            e@ == "latest registered job execution did not uniquely succeed"@ && (
                tied_latest(attempts@)
                || (exists|i:usize,a:bool,b:bool| newest(attempts@,i)
                    && #[trigger] observe.ensures((i,),(a,b)) && !(a && b)))
        },
    },
{
    match latest_attempt(attempts) {
        LatestAttempt::Missing => return Err("registered job API execution missing"),
        LatestAttempt::Ambiguous => {
            assert(exists|j:int| 0 <= j < attempts.len() && attempts@[j] is Some);
        },
        LatestAttempt::Selected(i) => {
            let facts = observe(i);
            assert(observe.ensures((i,),facts));
            if facts.0 && facts.1 { return Ok(i); }
            assert(attempts@[i as int] is Some);
            assert(observe.ensures((i,),(facts.0,facts.1)));
            assert(exists|j:usize,a:bool,b:bool| newest(attempts@,j)
                && #[trigger] observe.ensures((j,),(a,b)) && !(a && b));
        },
    }
    Err("latest registered job execution did not uniquely succeed")
}

pub fn execution_identity(
    observed_run: Option<u64>, run: u64, observed_head: Option<&str>, head: &str,
    id: Option<u64>, attempt: Option<u64>, earliest: u64, parent: u64,
) -> (valid: bool)
    ensures valid == (observed_run == Some(run) && observed_head is Some
        && observed_head.unwrap()@ == head@ && id is Some && id.unwrap() > 0
        && attempt is Some && earliest <= attempt.unwrap() <= parent),
{
    if let (Some(r), Some(h), Some(id), Some(attempt)) = (observed_run, observed_head, id, attempt) {
        r == run && str::eq(h, head) && id > 0 && earliest <= attempt && attempt <= parent
    } else {
        false
    }
}

/// The producer may be older than the listed job, within the selected detector's history.
pub fn original_attempt(detector: u64, producer: u64, execution: u64) -> (valid: bool)
    ensures valid == (detector <= producer <= execution),
{
    detector <= producer && producer <= execution
}

pub fn run_attempt_matches(observed_run: Option<u64>, observed_attempt: Option<u64>,
    run: u64, attempt: u64) -> (matches: bool)
    ensures matches == (observed_run == Some(run) && observed_attempt == Some(attempt)),
{
    observed_run == Some(run) && observed_attempt == Some(attempt)
}

pub fn original_field(observed: Option<&str>, expected: &str) -> (matches: bool)
    ensures matches == (observed is Some && observed.unwrap()@ == expected@),
{
    match observed {
        Some(value) => str::eq(value, expected),
        None => false,
    }
}

/// The caller gets the exact payload and digest from one observation, or
/// the original read failure. A missing or conflicting receipt binds nothing.
#[verifier::prophetic]
pub open spec fn download_binding<T,F:FnOnce()->Result<(T,String),String>>(
    expected:Option<&str>, read:F, out:Result<Option<(T,String)>,String>,
) -> bool {
    match out {
        Err(e) => read.ensures((),Err(e)),
        Ok(Some((value,digest))) => read.ensures((),Ok((value,digest))) &&
            expected is Some && expected.unwrap()@ == digest@,
        Ok(None) => exists|value:T,digest:String| #[trigger] read.ensures((),Ok((value,digest))) &&
            (expected is None || expected.unwrap()@ != digest@),
    }
}

pub fn downloaded_original<T,F:FnOnce()->Result<(T,String),String>>(expected:Option<&str>, read:F)
    -> (out:Result<Option<(T,String)>,String>)
    requires read.requires(()),
    ensures download_binding(expected,read,out),
{
    let observed = read();
    assert(read.ensures((),observed));
    let (value,digest) = observed?;
    if !original_field(expected,digest.as_str()) {
        assert(read.ensures((),Ok((value,digest))));
        return Ok(None);
    }
    Ok(Some((value,digest)))
}

/// A unit supplies its bound context before any read of its report.
pub(crate) fn downloaded_unit<C,R,X,Y>(
    context:Option<&str>, report:Option<&str>, read_context:X, read_report:Y,
) -> (out:Result<Option<(C,R,String)>,String>)
    where X:FnOnce()->Result<(C,String),String>, Y:FnOnce()->Result<(R,String),String>,
    requires read_context.requires(()),
        forall|data:C,digest:String| #[trigger] download_binding(
            context,read_context,Ok(Some((data,digest)))) ==> read_report.requires(()),
    ensures exists|first:Result<Option<(C,String)>,String>|
        #[trigger] download_binding(context,read_context,first) && match first {
            Err(e) => out == Err::<_,String>(e),
            Ok(None) => out == Ok::<_,String>(None),
            Ok(Some((data,_))) => exists|second:Result<Option<(R,String)>,String>|
                #[trigger] download_binding(report,read_report,second) && out == match second {
                    Err(e) => Err(e),
                    Ok(None) => Ok(None),
                    Ok(Some((value,digest))) => Ok(Some((data,value,digest))),
                },
        },
{
    let first = downloaded_original(context,read_context);
    let Some((data,_)) = first? else { return Ok(None); };
    let second = downloaded_original(report,read_report);
    let Some((value,digest)) = second? else { return Ok(None); };
    Ok(Some((data,value,digest)))
}

pub struct AcquisitionBudget<D> {
    pub deadline: D,
    pub stdout_remaining: usize,
    pub stderr_remaining: usize,
}

impl<D> AcquisitionBudget<D> {
    pub fn start(deadline: Option<D>, limit: usize) -> (result: Result<Self, &'static str>)
        ensures match deadline {
            Some(value) => result is Ok && result.unwrap().deadline == value
                && result.unwrap().stdout_remaining == limit && result.unwrap().stderr_remaining == limit,
            None => result is Err && result->Err_0@ == "artifact acquisition deadline overflow"@,
        },
    {
        match deadline {
            Some(deadline) => Ok(Self { deadline, stdout_remaining: limit, stderr_remaining: limit }),
            None => Err("artifact acquisition deadline overflow"),
        }
    }

    pub fn charge(&mut self, stdout: usize, stderr: usize)
        ensures final(self).deadline == old(self).deadline,
            final(self).stdout_remaining as int == if stdout <= old(self).stdout_remaining {
                old(self).stdout_remaining - stdout } else { 0 },
            final(self).stderr_remaining as int == if stderr <= old(self).stderr_remaining {
                old(self).stderr_remaining - stderr } else { 0 },
    {
        self.stdout_remaining = self.stdout_remaining.saturating_sub(stdout);
        self.stderr_remaining = self.stderr_remaining.saturating_sub(stderr);
    }

    pub(crate) fn charge_capture<P>(&mut self, capture: &super::observed::CommandObservation<P>)
        ensures
            final(self).deadline == old(self).deadline,
            final(self).stdout_remaining as int == if capture.stdout_bytes@.len() <= old(self).stdout_remaining {
                old(self).stdout_remaining - capture.stdout_bytes@.len() } else { 0 },
            final(self).stderr_remaining as int == if capture.stderr_bytes@.len() <= old(self).stderr_remaining {
                old(self).stderr_remaining - capture.stderr_bytes@.len() } else { 0 },
    {
        self.charge(capture.stdout_bytes.len(),capture.stderr_bytes.len());
    }
}

/// Durations come from the monotonic clock. A zero observation includes a past deadline.
pub fn available_time<T>(value: T, nanos: u128) -> (result: Result<T, &'static str>)
    ensures if nanos == 0 {
        result is Err && result->Err_0@ == "artifact acquisition cumulative deadline exhausted"@
    } else { result == Ok::<T, &'static str>(value) },
{
    if nanos == 0 { Err("artifact acquisition cumulative deadline exhausted") } else { Ok(value) }
}

/// Continue from the same capture whose streams were charged to this download.
pub(crate) fn download_attempt<P,D,F:FnOnce()->bool>(
    budget: &mut AcquisitionBudget<D>,
    process: &super::observed::CommandObservation<P>,
    time_left: bool,
    more_attempts: bool,
    allowed_statuses: &[u16],
    delay_fits: F,
) -> (out: (Option<u16>, bool, bool))
    requires delay_fits.requires(()),
    ensures
        final(budget).deadline == old(budget).deadline,
        final(budget).stdout_remaining as int == if process.stdout_bytes@.len() <= old(budget).stdout_remaining {
            old(budget).stdout_remaining - process.stdout_bytes@.len() } else { 0 },
        final(budget).stderr_remaining as int == if process.stderr_bytes@.len() <= old(budget).stderr_remaining {
            old(budget).stderr_remaining - process.stderr_bytes@.len() } else { 0 },
        parsed(process.stderr_bytes@, out.0),
        out.1 == (time_left && process.failure is None && process.stdout_complete
            && process.stderr_complete && process.exit_code == 0),
        exists|fits:bool| #[trigger] delay_fits.ensures((),fits) &&
        out.2 == (process.exit_code != 0 && process.failure is None && process.stdout_complete
            && process.stderr_complete && more_attempts
            && (out.0 is Some && allowed_statuses@.contains(out.0.unwrap()))
            && final(budget).stdout_remaining > 0 && final(budget).stderr_remaining > 0 && fits),
{
    budget.charge_capture(process);
    let capture_failed = process.failure.is_some() || !process.stdout_complete || !process.stderr_complete;
    let status = http_status(process.stderr_bytes.as_slice());
    let allowed = match status {
        Some(code) => allowed_statuses.contains(&code),
        None => false,
    };
    let success = download_accepted(time_left, capture_failed, process.exit_code);
    let fits = delay_fits();
    assert(delay_fits.ensures((),fits));
    let retry = retry(
        process.exit_code == 0, capture_failed, more_attempts, allowed,
        budget.stdout_remaining, budget.stderr_remaining, fits,
    );
    (status, success, retry)
}

pub fn transport_limits<T>(requested: T, requested_nanos: u128, output_limit: usize,
    budget: Option<(T, u128, usize, usize)>) -> (result: Result<(T, usize), &'static str>)
    ensures match budget {
        None => result == Ok::<(T, usize), &'static str>((requested, output_limit)),
        Some((time, nanos, stdout, stderr)) =>
            if output_limit == 0 || stdout == 0 || stderr == 0 {
                result is Err && result->Err_0@ == "artifact acquisition cumulative stream limit exhausted"@
            } else if nanos == 0 {
                result is Err && result->Err_0@ == "artifact acquisition cumulative deadline exhausted"@
            } else {
                result is Ok && result.unwrap().0 == if requested_nanos <= nanos { requested } else { time }
                    && result.unwrap().1 as int == vstd::math::min(output_limit as int, vstd::math::min(stdout as int, stderr as int))
            },
    },
{
    let Some((time, nanos, stdout, stderr)) = budget else { return Ok((requested, output_limit)); };
    let limit = output_limit.min(stdout).min(stderr);
    if limit == 0 { return Err("artifact acquisition cumulative stream limit exhausted"); }
    let available = available_time(time, nanos)?;
    let chosen = if requested_nanos <= nanos { requested } else { available };
    Ok((chosen, limit))
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::observed::Observation;
#[cfg(not(verus_keep_ghost))]
use crate::{
    files::{file_identity, sha256},
    observed::CommandSpec,
};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) struct ArtifactPage<'a>(pub(crate) &'a [Value]);

#[cfg(not(verus_keep_ghost))]
impl crate::verified_download::ArtifactPage for ArtifactPage<'_> {
    // verus-boundary 88025b3ff8352f2dd17e9fdd83d25dd2e27240a3533e98e72fb882771e6654c6 Exposes API page length to the verified artifact reader.
    fn len(&self) -> usize {
        self.0.len()
    }

    // verus-boundary f67823eda64ebe50da70ffb12ac723b7916806f1e0a64a33df96a9459e28b1ec Borrows one artifact name from the API page's JSON.
    fn name(&self, i: usize) -> Option<&str> {
        self.0[i]["name"].as_str()
    }
}

#[cfg(not(verus_keep_ghost))]
impl AcquisitionBudget<Instant> {
    // verus-boundary af59a0fd7d6642a8eeb2e6ad0dc0689022efbfc63ea8978ee2605d5a01856f06 Samples the monotonic clock for available_time.
    fn remaining(&self) -> Result<Duration, String> {
        let value = self.deadline.saturating_duration_since(Instant::now());
        Ok(available_time(value, value.as_nanos())?)
    }
}

verus! {
/// The gather report retains each opened artifact, including failed acquisitions.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct GatherOriginals {
    pub paths: Vec<String>,
    pub storage_error: Option<String>,
}

impl GatherOriginals {
    pub fn acquire<C, D, F>(&mut self, create: C, download: D, complete: F)
        -> (out: Result<String, String>)
        where C: FnOnce() -> Result<(String, bool), String>,
            D: FnOnce(&str, Option<&str>) -> Result<String, String>,
            F: FnOnce(&str, &Result<String, String>) -> Result<(), String>,
        requires create.requires(()),
            forall|name: &str, publication: Option<&str>| download.requires((name, publication)),
            forall|name: &str, result: &Result<String, String>| complete.requires((name, result)),
        ensures
            (out is Err && create.ensures((), Err(out->Err_0)) && *final(self) == *old(self)) ||
            exists|path: String, adopted: bool, name: &str, result: Result<String, String>,
                publication: Option<&str>|
                #[trigger] create.ensures((), Ok((path, adopted))) && name@ == path@ &&
                final(self).paths@ == old(self).paths@.push(path) &&
                publication == (if adopted { Some(name) } else { None }) &&
                #[trigger] download.ensures((name, publication), result) &&
                if adopted {
                    exists|storage: Result<(), String>|
                        #[trigger] complete.ensures((name, &result), storage) &&
                        final(self).storage_error == (match storage {
                            Err(error) => Some(error), Ok(()) => old(self).storage_error,
                        }) &&
                        out == match (result, storage) {
                            (Err(e), _) | (Ok(_), Err(e)) => Err(e),
                            (Ok(value), Ok(())) => Ok(value),
                        }
                } else { out == result && final(self).storage_error == old(self).storage_error },
    {
        let created = create();
        assert(create.ensures((), created));
        let (path, adopted) = match created {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        assert(create.ensures((), Ok((path, adopted))));
        self.paths.push(path.clone());
        let name = path.as_str();
        let publication = if adopted { Some(name) } else { None };
        let result = download(name, publication);
        assert(download.ensures((name, publication), result));
        let storage = if adopted { complete(name, &result) } else { Ok(()) };
        assert(adopted ==> complete.ensures((name, &result), storage));
        if let Err(error) = &storage {
            self.storage_error = Some(error.clone());
        }
        retained_result(result, storage)
    }
}
}

/// Keep each process and its matching download decision together, including failed reads.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 34668616b80181afb5d3b156e92534b838f169b524b9b19d7c2b2649c936c035 Serializes elapsed time, retry status and the verified download_label alongside the process.
pub fn record_download(
    observation: &mut Value,
    artifact: &str,
    directory: &str,
    (attempt, max_attempts): (u32, u32),
    elapsed: Duration,
    status: Option<u16>,
    (success, retry): (bool, bool),
) {
    observation["download"] = json!({"artifact":artifact,"attempt":attempt,"max_attempts":max_attempts,
        "directory":directory,"http_status":status,"elapsed_ms":elapsed.as_millis(),
        "action":download_label(success,retry)});
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f64659463bc0245c60e8c79f7b015b67611b025bd52cb6bd6c6edbc36439323 Decode stderr lines for transport_observation and check the endpoint supplied by requested_pulls before reporting transport_error.
pub fn transport_failure(
    args: &[String],
    reply: crate::requirements::Reply<'_>,
) -> Option<&'static str> {
    let lines = match reply {
        Reply::Exited(_, stderr) => std::str::from_utf8(stderr).ok().and_then(|text| {
            let mut lines = text.lines();
            Some((lines.next()?, lines.next().is_some()))
        }),
        _ => None,
    };
    let (output, denied) = transport_observation(&reply, lines);
    let pulls = requested_pulls(denied, args).is_some_and(commit_pulls_endpoint);
    transport_error(output, denied, pulls)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3aff34486bdd9c65374420ae29376f0e65ea16bdf483b17e69489c4e4f4dd6de Split the GitHub path, pass the owner, name, full_oid result and extra separators to pulls_route.
fn commit_pulls_endpoint(endpoint: &str) -> bool {
    let path = endpoint.split_once('?').map_or(endpoint, |(path, _)| path);
    let parts = path
        .strip_prefix("repos/")
        .and_then(|path| path.strip_suffix("/pulls"))
        .and_then(|path| path.rsplit_once("/commits/"))
        .and_then(|(repository, commit)| {
            let (owner, name) = repository.split_once('/')?;
            Some((owner, name, full_oid(commit), name.contains('/')))
        });
    pulls_route(parts)
}

#[cfg(not(verus_keep_ghost))]
struct Transport<'a> {
    root: &'a Path,
    config: &'a units::Gather,
    environment: BTreeMap<String, String>,
    executable: String,
    digest: String,
    observations: Vec<Value>,
    runner: std::path::PathBuf,
    storage: crate::storage::Storage,
    acquisition: Option<AcquisitionBudget<Instant>>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Transport<'a> {
    // verus-boundary 1f9db39b424a3e16e3aed7105aa5f09ec972087b1e887df01b4b6331af938e5f Builds the registered process environment and opens the retained storage channel.
    fn new(root: &'a Path, runner: &str, c: &'a units::Gather) -> Result<Self, String> {
        let mut environment = BTreeMap::new();
        for key in &c.inherit_environment {
            if let Ok(value) = std::env::var(key) {
                environment.insert(key.clone(), value);
            }
        }
        environment.extend(c.environment.clone());
        let ((executable, digest), storage) = attached_transport(
            &c.program,
            environment.get("PATH").map(String::as_str),
            |program, search| crate::files::resolve_program(root, program, Some(search)),
            |exe| {
                let name = exe.to_str().ok_or("non UTF-8 transport")?.to_owned();
                Ok::<_, String>((name, file_identity(&exe)?.0))
            },
            || crate::storage::Storage::open(root, &units::installed_runner_path(root, runner)?),
        )?;
        Ok(Self {
            root,
            config: c,
            environment,
            executable,
            digest,
            observations: vec![],
            runner: root.join(runner),
            storage,
            acquisition: None,
        })
    }

    // verus-boundary 2793973e511bf1807096f49dd81305196f49341cc8468f68a5d02a6e912045a8 Passes the command output through query_reply and transport_failure after sampling the acquisition clock.
    fn run(&mut self, args: &[String]) -> Result<Vec<u8>, String> {
        let p = self.process(
            args,
            Duration::from_secs(self.config.timeout_seconds),
            self.config.output_limit_bytes,
        )?;
        if let Some(budget) = &self.acquisition {
            budget.remaining()?;
        }
        let reply = crate::requirements::query_reply(
            p.capture_error(),
            p.exit_code,
            &p.stdout_bytes,
            &p.stderr_bytes,
        );
        if let Some(error) = transport_failure(args, reply) {
            return Err(error.into());
        }
        Ok(p.stdout_bytes)
    }

    // verus-boundary 5bf87b23c245a04a38242b1607cbb02f3972565c7c2146a687ffe3ff15233204 Binds observed command IO and environment to transport_limits and cumulative charge.
    fn process(
        &mut self,
        args: &[String],
        remaining: Duration,
        output_limit: usize,
    ) -> Result<Observation, String> {
        let budget = self.acquisition.as_ref().map(|budget| {
            let time = budget.deadline.saturating_duration_since(Instant::now());
            (
                time,
                time.as_nanos(),
                budget.stdout_remaining,
                budget.stderr_remaining,
            )
        });
        let (remaining, output_limit) =
            transport_limits(remaining, remaining.as_nanos(), output_limit, budget)?;
        let spec = CommandSpec {
            program: self.executable.clone(),
            args: args.to_vec(),
            env: self.environment.clone(),
            timeout_seconds: self.config.timeout_seconds,
            output_limit_bytes: output_limit,
        };
        let p = crate::observed::run(self.root, &self.runner, &spec, &[], &self.digest, remaining)?;
        let mut observed_environment = spec.env;
        observed_environment.remove("CHRONO_PROCESS_FDS");
        if crate::codec::digest(&observed_environment)? != p.environment_digest {
            return Err("transport environment differs from the observed command".into());
        }
        observed_environment.retain(|key, _| !self.config.credential_environment.contains(key));
        self.observations.push(json!({"argv":p.argv,"cwd":p.cwd,"executable":p.executable,"sha256":p.sha256,
            "environment":observed_environment,"omitted_credentials":self.config.credential_environment,"original_environment_digest":p.environment_digest,
            "stdin_sha256":sha256(&[]),"stdout_complete":p.stdout_complete,"stderr_complete":p.stderr_complete,
            "stdout_bytes":p.stdout_bytes,"stderr_bytes":p.stderr_bytes,
            "stdout_sha256":p.stdout_sha256,"stderr_sha256":p.stderr_sha256,"exit_code":p.exit_code,"failure":p.failure}));
        if let Some(budget) = &mut self.acquisition {
            budget.charge_capture(&p);
        }
        Ok(p)
    }

    // verus-boundary 2871d5df218d805204548dc3d20315aa3b380929d4e1a19733014c3e48d1af7d Computes the OS-clock deadline for AcquisitionBudget::start.
    fn begin_artifact(&mut self) -> Result<(), String> {
        let deadline = Instant::now().checked_add(Duration::from_secs(self.config.timeout_seconds));
        self.acquisition = Some(AcquisitionBudget::start(
            deadline,
            self.config.output_limit_bytes,
        )?);
        Ok(())
    }

    // verus-boundary 5b45050103eb6c20a8d2b2e701b7edcea2fe95c3e4daddb99f7f5e4824b32556 Decode pages with visit and supply the selected_artifact row and canonical URL to admit_artifact.
    fn artifact_metadata(
        pages: &Value,
        run: u64,
        repository: &str,
        name: &str,
        candidate: &str,
    ) -> Result<(), String> {
        use crate::verified_download::{ArtifactError, admit_artifact, selected_artifact};

        let pages = pages.as_array().ok_or("artifact metadata pages missing")?;
        let pages = crate::verified_literals::visit(
            Vec::with_capacity(pages.len()),
            pages.len(),
            |mut rows, i| {
                rows.push(ArtifactPage(
                    pages[i]["artifacts"]
                        .as_array()
                        .ok_or("artifact metadata list missing")?,
                ));
                Ok::<_, &str>(rows)
            },
        )?;
        selected_artifact(&pages, name, |page, row| {
            let artifact = &pages[page].0[row];
            let id = artifact["id"].as_u64();
            let url = id.map(|id| {
                format!("https://api.github.com/repos/{repository}/actions/artifacts/{id}/zip")
            });
            admit_artifact(
                artifact["expired"].as_bool(),
                artifact["workflow_run"]["id"].as_u64(),
                run,
                artifact["workflow_run"]["head_sha"].as_str(),
                candidate,
                id,
                artifact["archive_download_url"].as_str(),
                url.as_deref().unwrap_or(""),
            )
        })
        .map_err(|cause| {
            match cause {
                ArtifactError::Identity => {
                    "artifact missing/ambiguous/expired or run/source binding differs"
                }
                ArtifactError::MissingId => "artifact ID missing",
                ArtifactError::Endpoint => "artifact archive endpoint differs from selected ID",
            }
            .into()
        })
    }

    // verus-boundary dc50e6fb87221209de8c8f89b5d0e6ae7fa25772eb2c04fc11a51a22018cc737 Reserves the download directory and invokes storage callbacks through GatherOriginals::acquire.
    fn gather_artifact(
        &mut self,
        originals: &mut GatherOriginals,
        repository: &str,
        run: u64,
        artifact: &str,
        member: &str,
        restore: impl FnOnce(&Path, &str) -> Result<(), String>,
    ) -> Result<String, String> {
        let parent = no_symlink_parents(self.root, &self.config.download_directory)?;
        fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
        let parent = parent
            .strip_prefix(self.root)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("download parent UTF-8")?;
        let storage = self.storage.clone();
        originals.acquire(
            || storage.start(parent, "gather-", Some("publication-recheck"),
                json!({"kind":"native-acquisition","artifact":artifact,"outcome":"not-established"})),
            |path, publication| {
                let destination = self.download(run, repository, artifact, &format!("{path}/{member}"), publication)?;
                restore(self.root, &destination)?;
                Ok(destination)
            },
            |path, result| storage.publication(json!({
                "kind":"complete","path":path,"outcome":{"kind":"native-acquisition",
                "artifact":artifact,"result":result.as_ref().ok(),"error":result.as_ref().err(),"completion":"not-established"}
            })),
        )
    }

    // verus-boundary 98d67e540886da7e54b01809a01fed649388d0296949939cc6eea6c7f99b0869 Observes timed download processes using download_accepted, http_status and retry for the bounded policy.
    fn download(
        &mut self,
        run: u64,
        repository: &str,
        artifact: &str,
        directory: &str,
        publication: Option<&str>,
    ) -> Result<String, String> {
        let deadline = if let Some(budget) = &self.acquisition {
            budget.deadline
        } else {
            Instant::now()
                .checked_add(Duration::from_secs(self.config.timeout_seconds))
                .ok_or("artifact download deadline overflow")?
        };
        let absolute = no_symlink_parents(self.root, directory)?;
        if absolute.exists() {
            return Err("artifact download destination exists; retain original acquisition".into());
        }
        self.storage.directory(self.root, publication, directory)?;
        let policy = self.config.download_retry.clone();
        let attempts = policy.as_ref().map_or(1, |p| p.max_attempts);
        let mut download_budget =
            AcquisitionBudget::start(Some(deadline), self.config.output_limit_bytes)?;
        for attempt in 1..=attempts {
            let destination = if policy.is_some() {
                let path = format!("{directory}/attempt-{attempt}");
                self.storage.directory(self.root, publication, &path)?;
                path
            } else {
                directory.into()
            };
            let output_limit = download_budget
                .stdout_remaining
                .min(download_budget.stderr_remaining);
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() || output_limit == 0 {
                return Err(
                    "artifact download budget exhausted; original attempts retained".into(),
                );
            }
            let args = vec![
                "run".into(),
                "download".into(),
                run.to_string(),
                "--repo".into(),
                repository.into(),
                "--name".into(),
                artifact.into(),
                "--dir".into(),
                no_symlink_parents(self.root, &destination)?
                    .to_str()
                    .ok_or("download path UTF-8")?
                    .into(),
            ];
            let started = Instant::now();
            let p = self.process(&args, remaining, output_limit)?;
            let elapsed = started.elapsed();
            let budget = self.acquisition.as_ref().map(|b| b.remaining()).transpose();
            let delay = policy
                .as_ref()
                .map(|p| Duration::from_secs(p.delay_seconds));
            let (status, success, retry) = download_attempt(
                &mut download_budget,
                &p,
                budget.is_ok(),
                attempt < attempts,
                policy.as_ref().map_or(&[], |p| p.http_statuses.as_slice()),
                || delay.is_some_and(|d| d < deadline.saturating_duration_since(Instant::now())),
            );
            if policy.is_some() {
                record_download(
                    self.observations
                        .last_mut()
                        .ok_or("download observation missing")?,
                    artifact,
                    &destination,
                    (attempt, attempts),
                    elapsed,
                    status,
                    (success, retry),
                );
            }
            budget?;
            if success {
                return Ok(destination);
            }
            if !retry {
                return Err(
                    "GitHub transport failed; original bounded process evidence retained".into(),
                );
            }
            std::thread::sleep(delay.ok_or("retry delay missing")?);
        }
        Err("artifact download attempts exhausted; original attempts retained".into())
    }

    // verus-boundary 3a110aaa5affa176b6eb0bbb5128cb847c305e9a86c02d07e31c31969dfb8805 Requests JSON pages via the configured native transport.
    fn api(&mut self, endpoint: &str, paginate: bool) -> Result<Value, String> {
        let mut args = vec!["api".into(), endpoint.into()];
        if paginate {
            args.extend(["--paginate".into(), "--slurp".into()]);
        }
        crate::codec::json(&self.run(&args)?)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 04d8fd32a47aa5a228a2ce41b503ba037393505c157c17565378541e8584c369 Supplies the transport, JSON decoder and borrowed comparison fields to compare_history.
fn github_ancestor(
    run: &mut impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    repo: &str,
    ancestor: &str,
    head: &str,
) -> Result<bool, String> {
    crate::full::compare_history(repo, ancestor, head, run, crate::codec::json, |row| {
        (
            row["base"].as_str(),
            row["merge_base"].as_str(),
            row["status"].as_str(),
        )
    })
}

#[cfg(not(verus_keep_ghost))]
impl Transport<'_> {
    // verus-boundary 83c6a4fb0f57bf9ec90edc8526ee0726eaa4762d558219fa4865263a5f8114e0 Binds GitHub ancestry requests to the native transport.
    fn ancestry(&mut self, repo: &str, ancestor: &str, head: &str) -> Result<bool, String> {
        github_ancestor(&mut |args| self.run(args), repo, ancestor, head)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a4b1211ec779f460457b60b8ce0cf1cfe0cf88135b9b4bc44332d48715bb5d0b Opens baseline storage and supplies qualification, JSON and file I/O to deliver.
pub(crate) fn qualify_baseline_unit(
    root: &Path,
    config: &units::Config,
    repository: &str,
    unit: &str,
    source: &units::BaselineUnitOriginal,
) -> Result<(), String> {
    let directory = config
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("protected baseline detector evidence directory missing")?;
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let access = Transport::new(&root, &config.collection.runner, &config.gather)?;
    deliver(
        Evidence::Baseline(directory, unit),
        access,
        |mut access| {
            let result = qualify_baseline_source(&mut access, config, repository, unit, source);
            (access, result)
        },
        |access, _, error| {
            let report = json!({"schema":"chrono-ci-baseline-acquisition/v1","unit":unit,"source":source,
        "processes":access.observations,"error":error});
            serde_json::to_vec(&report).map_err(|e| e.to_string())
        },
        |path, bytes| write_file(&root, &path, &bytes),
        |access| access.storage.close(),
    )
}

#[cfg(not(verus_keep_ghost))]
impl units::ProtectedBaselineRegistration {
    // verus-boundary 2af765f81dfdf772072438ea2f1367118014435fea42cdb9d8f1116507a9661e Reads the default branch, protected registration history and immutable declaration via GitHub.
    pub fn qualify(
        &self,
        mut run: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
        repository: &str,
        repository_id: u64,
        workflow: &str,
        unit: &str,
        source: &units::BaselineUnitOriginal,
    ) -> Result<(), String> {
        let owner: Value =
            crate::codec::json(&run(&["api".into(), format!("repos/{repository}")])?)?;
        if owner["id"].as_u64() != Some(repository_id) || owner["default_branch"] != source.branch {
            return Err("registered baseline push is outside the repository default branch".into());
        }
        let anchor: Value = crate::codec::json(&run(&[
            "api".into(),
            format!(
                "repos/{repository}/branches/{}",
                crate::artifact_source::github_path_segment(&self.branch)
            ),
        ])?)?;
        let tip = anchor["commit"]["sha"]
            .as_str()
            .filter(|oid| crate::full_oid(oid))
            .ok_or("protected registration branch tip missing")?;
        if anchor["name"] != self.branch
            || anchor["protected"] != true
            || !github_ancestor(&mut run, repository, &self.commit, tip)?
        {
            return Err("baseline registration is outside authorized protected history".into());
        }
        let path = self
            .path
            .split('/')
            .map(crate::artifact_source::github_path_segment)
            .collect::<Vec<_>>()
            .join("/");
        let bytes = run(&[
            "api".into(),
            "-H".into(),
            "Accept: application/vnd.github.raw+json".into(),
            format!("repos/{repository}/contents/{path}?ref={}", self.commit),
        ])?;
        let declaration: Value = crate::codec::json(&bytes)?;
        let mut expected = json!({
            "schema": "chrono-ci-default-branch-baseline/v1",
            "repository": repository, "workflow": workflow, "unit": unit,
            "branch": source.branch, "commit": source.commit, "run": source.run,
            "attempt": source.attempt, "artifact_id": source.artifact_id,
            "archive_sha256": source.archive_sha256
        });
        if let Some(detector) = &source.detector_artifact {
            expected["detector_artifact"] = json!(detector);
        }
        if declaration != expected {
            return Err("protected registration differs from the requested baseline source".into());
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 27eb8dd68ba1b79cd881ea2f5a0c180cda47ba61be9f49221ac66ccd90bb5ac3 Observes branch protection, push_identity fields, ancestry and registered archive digests before acquiring a baseline.
fn qualify_baseline_source(
    transport: &mut Transport<'_>,
    config: &units::Config,
    repository: &str,
    unit: &str,
    source: &units::BaselineUnitOriginal,
) -> Result<(), String> {
    transport.begin_artifact()?;
    let branch = transport.api(
        &format!(
            "repos/{repository}/branches/{}",
            crate::artifact_source::github_path_segment(&source.branch)
        ),
        false,
    )?;
    let run = transport.api(
        &format!(
            "repos/{repository}/actions/runs/{}/attempts/{}",
            source.run, source.attempt
        ),
        false,
    )?;
    let repository_id = run["repository"]["id"]
        .as_u64()
        .filter(|id| *id != 0)
        .ok_or("protected baseline repository ID missing")?;
    if branch["name"] != source.branch
        || run["head_repository"]["id"].as_u64() != Some(repository_id)
        || run["id"] != source.run
        || run["run_attempt"] != source.attempt
        || !push_identity(
            run["repository"]["full_name"] == repository,
            run["head_repository"]["full_name"] == repository,
            run["event"] == "push",
            run["head_branch"] == source.branch,
            run["path"] == config.run_workflow(),
            run["status"] == "completed",
            run["conclusion"] == "success",
            run["head_sha"] == source.commit,
        )
    {
        return Err("protected baseline push identity or conclusion differs".into());
    }
    match &source.protected_registration {
        Some(registration) => registration.qualify(
            |args| transport.run(args),
            repository,
            repository_id,
            config.run_workflow(),
            unit,
            source,
        )?,
        None if branch["protected"] != true => {
            return Err(
                "baseline push requires a protected branch or its protected registration".into(),
            );
        }
        None => {}
    }
    let tip = branch["commit"]["sha"]
        .as_str()
        .filter(|sha| crate::full_oid(sha))
        .ok_or("protected baseline branch tip missing")?;
    if !transport.ancestry(repository, &source.commit, tip)? {
        return Err("baseline commit is outside current protected history".into());
    }
    let mut qualify = |id: u64, digest: &str, name: &str| {
        let artifact = transport.api(
            &format!("repos/{repository}/actions/artifacts/{}", id),
            false,
        )?;
        let expected = format!("sha256:{digest}");
        if artifact["id"] != id
            || artifact["digest"] != expected
            || artifact["workflow_run"]["repository_id"] != run["repository"]["id"]
            || artifact["workflow_run"]["head_repository_id"] != run["repository"]["id"]
        {
            return Err("protected baseline artifact digest or repository differs".into());
        }
        Transport::artifact_metadata(
            &json!([{"artifacts":[artifact]}]),
            source.run,
            repository,
            name,
            &source.commit,
        )
    };
    qualify(
        source.artifact_id,
        &source.archive_sha256,
        &format!("chrono-unit-{unit}-{}-{}", source.run, source.attempt),
    )?;
    if let Some(detector) = &source.detector_artifact {
        qualify(
            detector.artifact_id,
            &detector.archive_sha256,
            &format!("chrono-detector-evidence-{}-{}", source.run, source.attempt),
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary da3d238e93e4404110f8b19fed54d99360c77ce123e76f217aa586a7419cb05c Supplies Git/API origin observation and transport JSON I/O to deliver.
pub(crate) fn pull_observation(
    root: &Path,
    c: &units::Config,
    detection: &crate::gating::Detection,
    payload: &Value,
) -> Result<crate::full::OriginObservation, String> {
    let dir = c
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("worktree origin detector directory missing")?;
    let root = fs::canonicalize(root).map_err(|error| error.to_string())?;
    let access = Transport::new(&root, &c.collection.runner, &c.gather)?;
    deliver(
        Evidence::Origin(dir),
        access,
        |mut access| {
            let result = observe_pull(&mut access, c, detection, payload);
            (access, result)
        },
        |access, value, error| {
            let report = json!({"repository":detection.repository,"run":detection.run_id,"attempt":detection.run_attempt,
        "commands":access.observations,"observation":value,"error":error});
            serde_json::to_vec(&report).map_err(|e| e.to_string())
        },
        |path, bytes| write_file(&root, &path, &bytes),
        |access| access.storage.close(),
    )
}

/// A repository can acquire its first publication before pull requests open. Bind
/// this single range to the original GitHub repository and its oldest ref activity.
#[cfg(not(verus_keep_ghost))]
impl units::InitialPublication {
    // verus-boundary b29fa0daef28aef050b28cb291a1f774c9c00624bc62dcb482ca81060d51ba36 Decodes optional registration and correction fields for receipt_range with native activity IDs.
    pub fn matches_receipt(&self, proof: &Value, payload: &Value) -> bool {
        let range = match (
            proof.get("registration_path"),
            proof.get("registration_activity"),
            proof.get("correction"),
        ) {
            (None, None, None) => true,
            (Some(path), Some(id), None) => {
                self.registration_path
                    .as_deref()
                    .is_some_and(|expected| path == expected)
                    && proof["publication_activity"]
                        .as_u64()
                        .zip(id.as_u64())
                        .is_some_and(|(first, second)| first < second)
            }
            (None, None, Some(correction)) => {
                self.correction_path
                    .as_deref()
                    .is_some_and(|expected| correction["path"] == expected)
                    && correction["signed_commit"] == payload["after"]
                    && correction["parent"] == payload["before"]
            }
            _ => false,
        };
        receipt_range(
            range,
            proof["actor_id"] == self.actor_id,
            proof["template_id"] == self.template_id,
            proof["owner_id"] == self.owner_id,
            proof["repository_id"] == payload["repository"]["id"],
            proof["creation_activity"].as_u64(),
            proof["publication_activity"].as_u64(),
        )
    }

    // verus-boundary f4f1ac67d8d9e7d531c4639f3d81b9113e648025e779cd6f7434a0326ce5edd6 Uses publication to choose original, registration or correction observations from GitHub events and Git patches.
    pub fn resolve(
        &self,
        repository: &str,
        payload: &Value,
        before: &str,
        after: &str,
        changed_paths: impl FnOnce() -> Result<Vec<String>, String>,
        git: impl FnOnce(&[&str]) -> Result<String, String>,
        mut read: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Option<Value>, String> {
        let mut request = |args: &[String]| crate::codec::json(&read(args)?);
        let metadata = request(&["api".into(), format!("repos/{repository}")])?;
        if metadata["id"] != payload["repository"]["id"]
            || metadata["full_name"] != repository
            || metadata["owner"]["id"] != self.owner_id
            || metadata["template_repository"]["id"] != self.template_id
        {
            return Ok(None);
        }
        let reference = payload["ref"]
            .as_str()
            .ok_or("missing initial publication ref")?;
        let rows = request(&[
            "api".into(),
            "--method".into(),
            "GET".into(),
            format!("repos/{repository}/activity"),
            "-f".into(),
            format!("ref={reference}"),
            "-f".into(),
            "direction=asc".into(),
            "-f".into(),
            if self.registration_path.is_some() {
                "per_page=3"
            } else {
                "per_page=2"
            }
            .into(),
        ])?;
        let rows = rows.as_array().ok_or("invalid initial branch activities")?;
        let [birth, first, tail @ ..] = rows.as_slice() else {
            return Ok(None);
        };
        let root_oid = birth["after"]
            .as_str()
            .filter(|oid| full_oid(oid))
            .ok_or("invalid initial branch commit")?;
        let id = |row: &Value| {
            row["id"]
                .as_u64()
                .filter(|id| *id > 0)
                .ok_or("missing initial branch activity ID")
        };
        let push_from = |row: &Value, start: &str| {
            row["activity_type"] == "push"
                && row["actor"]["id"] == self.actor_id
                && row["ref"] == reference
                && row["before"] == start
        };
        if birth["activity_type"] != "branch_creation"
            || birth["actor"]["id"] != self.actor_id
            || birth["ref"] != reference
            || birth["before"] != "0".repeat(root_oid.len())
            || !push_from(first, root_oid)
        {
            return Ok(None);
        }
        let creation = id(birth)?;
        let publication = id(first)?;
        if creation >= publication {
            return Err("unordered initial branch activity".into());
        }
        let mut source = json!({"creation_activity":creation,"publication_activity":publication,
            "repository_id":metadata["id"],"template_id":self.template_id,"actor_id":self.actor_id,"owner_id":self.owner_id});
        let path = crate::gather::publication(
            root_oid == before,
            first["after"] == before,
            first["after"] == after,
        );
        if matches!(path, Publication::Correction) {
            let Some(path) = self.correction_path.as_deref() else {
                return Ok(None);
            };
            if payload["after"] != after || payload["before"] != before {
                return Ok(None);
            }
            // Compare both fixed trees, including file modes and any unregistered siblings.
            let delta = git(&[
                "diff-tree",
                "--raw",
                "--no-abbrev",
                "--no-renames",
                "-r",
                "-z",
                before,
                after,
                "--",
            ])?;
            let Some((header, paths)) = delta.split_once('\0') else {
                return Ok(None);
            };
            let fields: Vec<_> = header.split(' ').collect();
            if paths.strip_suffix('\0') != Some(path)
                || !matches!(fields.as_slice(), [":100644", "100644", old, new, "M"]
                    if old != new && full_oid(old) && full_oid(new))
            {
                return Ok(None);
            }
            let commit = request(&["api".into(), format!("repos/{repository}/commits/{after}")])?;
            if commit["sha"] != after
                || commit["author"]["id"] != self.actor_id
                || commit["author"]["type"] != "Bot"
                || commit["commit"]["verification"]["verified"] != true
                || commit["commit"]["verification"]["reason"] != "valid"
                || !commit["parents"].as_array().is_some_and(
                    |parents| matches!(parents.as_slice(), [parent] if parent["sha"] == before),
                )
            {
                return Ok(None);
            }
            source["correction"] = json!({"path":path,"signed_commit":after,"parent":before});
        } else if matches!(path, Publication::Registration) {
            let (Some(path), Some(registration)) =
                (self.registration_path.as_deref(), tail.first())
            else {
                return Ok(None);
            };
            if first["after"] != before
                || !push_from(registration, before)
                || registration["after"] != after
                || changed_paths()? != [path]
            {
                return Ok(None);
            }
            let registered = id(registration)?;
            if registered <= publication {
                return Err("unordered initial registration activity".into());
            }
            let first_commit = request(&[
                "api".into(),
                format!("repos/{repository}/git/commits/{before}"),
            ])?;
            if first_commit["sha"] != before
                || !first_commit["parents"].as_array().is_some_and(
                    |parents| matches!(parents.as_slice(), [parent] if parent["sha"] == root_oid),
                )
            {
                return Err(
                    "publication commit is not the direct child of the original root".into(),
                );
            }
            source["registration_activity"] = json!(registered);
            source["registration_path"] = json!(path);
        }
        // A depth-two detector checkout may have the true root at or beyond its shallow boundary.
        let root = request(&[
            "api".into(),
            format!("repos/{repository}/git/commits/{root_oid}"),
        ])?;
        if root["sha"] != root_oid || !root["parents"].as_array().is_some_and(Vec::is_empty) {
            return Err("first publication base is not the original root".into());
        }
        Ok(Some(source))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a0d971fb88b4fd8938bef2d94b5b1c8955067293a7f224d842de7dff3c554223 Reads the initial policy and supplies its resolver and JSON I/O to deliver.
pub(crate) fn first_publication(
    root: &Path,
    config: &units::Config,
    facts: &crate::event_git::EventGit,
    repository: &str,
    payload: &Value,
    before: &str,
    after: &str,
) -> Result<Option<Value>, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let access = Transport::new(&root, &config.collection.runner, &config.gather)?;
    let policy = config
        .initial_publication()
        .ok_or("missing initial publication selection")?;
    deliver(
        Evidence::First(config.job_gating.detector.evidence_directory.as_deref()),
        access,
        |mut access| {
            let result = policy.resolve(
                repository,
                payload,
                before,
                after,
                || facts.changed_paths(Some(before), after),
                |args| crate::event_git::git_text(&root, args),
                |args| access.run(args),
            );
            (access, result)
        },
        |access, value, error| {
            let report = json!({"repository":repository,"base":before,"candidate":after,"commands":access.observations,
        "source":value,"error":error});
            serde_json::to_vec(&report).map_err(|e| e.to_string())
        },
        |path, bytes| write_file(&root, &path, &bytes),
        |access| access.storage.close(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f090a253bd0a13072d52bafa762cb4403d4ea4582f5fbd8b722000c21e077e3 Supplies trimmed Git output, source metadata, JSON fields and Git facts to template_observation, and transport and report I/O to deliver.
pub(crate) fn generated_template(
    root: &Path,
    config: &units::Config,
    repo: &str,
    event: &Value,
    candidate: &str,
    facts: &crate::event_git::EventGit,
) -> Result<Option<Value>, String> {
    let access = Transport::new(root, &config.collection.runner, &config.gather)?;
    deliver(
        Evidence::Template(&config.collection.artifact_directory),
        access,
        |access| {
            template_observation(
                access,
                repo,
                event,
                candidate,
                |args| crate::event_git::git_text(root, args).map(|s| s.trim().to_owned()),
                |mut access, repo, event, candidate, tree| {
                    let result =
                        config.generated_template_source(repo, event, candidate, tree, |args| {
                            access.run(args)
                        });
                    (access, result)
                },
                |proof| {
                    (
                        proof["source_commit"].as_str(),
                        proof["source_repository"].as_str(),
                    )
                },
                |base| facts.available(base),
                |args| crate::event_git::git_text(root, args),
                |base| facts.require_commit(base),
            )
        },
        |access, value, error| {
            let report = json!({"repository":repo, "candidate":candidate, "source":value,
        "error":error, "commands":access.observations});
            serde_json::to_vec(&report).map_err(|e| e.to_string())
        },
        |path, bytes| write_file(root, &path, &bytes),
        |access| access.storage.close(),
    )
}

#[cfg(not(verus_keep_ghost))]
impl units::Config {
    /// Resolve only a checked source tree from the generating repository recorded by GitHub.
    // verus-boundary af3d5026c19b792bdc4ef59d30bcfd96293e7fae0c7e23d84d64213ab0e784a1 Projects GitHub metadata, activity and checked_job into the template selectors, formats requests and serializes the selected receipt.
    pub fn generated_template_source(
        &self,
        repository: &str,
        event: &Value,
        candidate: &str,
        tree: &str,
        mut request: impl FnMut(&[String]) -> Result<Vec<u8>, String>,
    ) -> Result<Option<Value>, String> {
        use crate::full::{
            TemplateBirth, template_birth, template_event, template_repository, template_tip,
        };

        let before = event["before"].as_str().unwrap_or_default();
        let Some((id, branch)) = template_event(
            self.generated_template_baseline,
            event["repository"]["id"].as_u64(),
            event["repository"]["default_branch"].as_str(),
            event["ref"].as_str(),
            repository,
            event["repository"]["full_name"].as_str(),
            event["created"].as_bool(),
            event["deleted"].as_bool(),
            before,
            event["after"].as_str(),
            candidate,
        )?
        else {
            return Ok(None);
        };
        let destination =
            crate::codec::json(&request(&["api".into(), format!("repositories/{id}")])?)?;
        let template = &destination["template_repository"];
        let Some((source_id, source, source_branch, created)) = template_repository(
            id,
            repository,
            branch,
            destination["id"].as_u64(),
            destination["full_name"].as_str(),
            destination["default_branch"].as_str(),
            template.is_null(),
            template["id"].as_u64(),
            template["full_name"].as_str(),
            template["default_branch"].as_str(),
            destination["created_at"].as_str(),
        )?
        else {
            return Ok(None);
        };
        let workflow = self.run_workflow();
        let workflow_file = workflow.rsplit('/').next().ok_or("missing workflow file")?;
        let mut birth_request = crate::full::activity(repository, branch, None);
        birth_request.extend([
            "-f".into(),
            "activity_type=branch_creation".into(),
            "-f".into(),
            "per_page=2".into(),
        ]);
        let births = crate::codec::json(&request(&birth_request)?)?;
        let Some((publication, published)) = template_birth(
            births.as_array(),
            branch,
            before,
            candidate,
            created,
            |birth| TemplateBirth {
                branch: birth["ref"].as_str(),
                id: birth["id"].as_u64(),
                time: birth["timestamp"].as_str(),
                kind: birth["activity_type"].as_str(),
                before: birth["before"].as_str(),
                after: birth["after"].as_str(),
            },
        )?
        else {
            return Ok(None);
        };
        let Some(tip) = crate::full::branch_tip_before(
            source,
            source_branch,
            created,
            published,
            &mut request,
        )?
        else {
            return Ok(None);
        };
        let Some(sha) = template_tip(tip["after"].as_str()) else {
            return Ok(None);
        };
        let runs = crate::codec::json(&request(&[
            "api".into(),
            "--method".into(),
            "GET".into(),
            format!("repositories/{source_id}/actions/workflows/{workflow_file}/runs"),
            "-f".into(),
            "event=push".into(),
            "-f".into(),
            format!("branch={source_branch}"),
            "-f".into(),
            format!("head_sha={sha}"),
            "-f".into(),
            "per_page=1".into(),
        ])?)?;
        let receipt = template_receipt(
            runs["workflow_runs"].as_array(),
            source_id,
            sha,
            tree,
            |run| {
                (
                    DevelopmentRun {
                        repo: run["repository"]["id"] == source_id,
                        head_repo: run["head_repository"]["id"] == source_id,
                        push: run["event"] == "push",
                        branch: run["head_branch"] == source_branch,
                        workflow: run["path"] == workflow,
                        complete: run["status"] == "completed",
                        success: run["conclusion"] == "success",
                        head: run["head_sha"] == sha,
                        id: run["id"].as_u64(),
                        attempt: run["run_attempt"].as_u64(),
                    },
                    run["head_commit"]["id"].as_str(),
                    run["head_commit"]["tree_id"].as_str(),
                )
            },
            |repo, run, attempt, head| {
                let pages = crate::codec::json(&request(&[
                    "api".into(),
                    format!(
                        "repositories/{repo}/actions/runs/{run}/attempts/{attempt}/jobs?per_page=100"
                    ),
                    "--paginate".into(),
                    "--slurp".into(),
                ])?)?;
                let jobs = job_rows(&pages)?;
                let job = checked_job(
                    &jobs,
                    &self.run_job_name(&self.collection.name),
                    run,
                    head,
                    attempt,
                    attempt,
                );
                template_job(
                    job,
                    |row| (row["id"].clone(), row["steps"].as_array()),
                    |step| {
                        (
                            step["name"].as_str().unwrap_or_default(),
                            step["status"].as_str().unwrap_or_default(),
                            step["conclusion"].as_str().unwrap_or_default(),
                        )
                    },
                )
            },
        )?;
        Ok(receipt.map(|(run, attempt, job)| {
            json!({"repository_id":id, "created_at":created, "source_repository_id":source_id,
                "source_repository":source, "source_branch":source_branch,"source_commit":sha,"tree":tree,
                "workflow":workflow,"run":run,"attempt":attempt,"job":job,
                "publication":publication,"source_activity":tip["id"]})
        }))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d290ee87ae39aabc8a48bf217106d3e607e4fd3ae6c6b1290dfc72eacd2b1c74 Supplies transport, shared history, Git parents and source queries to promotion_observation and JSON I/O to deliver.
pub(crate) fn promotion(
    root: &Path,
    config: &units::Config,
    facts: &crate::event_git::EventGit,
    repo: &str,
    event: &str,
    payload: &Value,
    target: &str,
    development: &str,
    before: &str,
    after: &str,
) -> Result<Option<Value>, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let access = Transport::new(&root, &config.collection.runner, &config.gather)?;
    deliver(
        Evidence::Promotion(config.job_gating.detector.evidence_directory.as_deref()),
        access,
        |access| {
            promotion_observation(
                access,
                event,
                payload,
                repo,
                before,
                after,
                |mut access, repo, base, head| {
                    let result = crate::full::shared_history(access.ancestry(repo, base, head));
                    (access, result)
                },
                |head| facts.parents(head),
                |mut access, event, payload, repo, base, head, parents| {
                    let result = config.promotion_source(
                        event,
                        payload,
                        repo,
                        base,
                        head,
                        parents,
                        |endpoint, paginate| access.api(endpoint, paginate),
                    );
                    (access, result)
                },
            )
        },
        |access, value, error| {
            let report = json!({"repository":repo,"base":before,"candidate":after,"development":development,"target":target,
        "commands":access.observations,"source":value,"error":error});
            serde_json::to_vec(&report).map_err(|e| e.to_string())
        },
        |path, bytes| write_file(&root, &path, &bytes),
        |access| access.storage.close(),
    )
}

#[cfg(not(verus_keep_ghost))]
impl units::Config {
    /// Resolve the immutable event using registered branch names and the read-only GitHub API.
    // verus-boundary 9b2c0eb73d8e2710c37e28f5ea312369d24761fc9f3375ad76e9ca3771cbf6a8 Supplies registered branches, PR fields and API lookups to promotion_route and encodes its receipt.
    pub fn promotion_source(
        &self,
        event: &str,
        payload: &Value,
        repo: &str,
        before: &str,
        after: &str,
        parents: &[String],
        mut api: impl FnMut(&str, bool) -> Result<Value, String>,
    ) -> Result<Option<Value>, String> {
        let (target, development) = self
            .promotion_branches(event, payload, repo)
            .ok_or("unregistered promotion event")?;
        let pr = &payload["pull_request"];
        let source = crate::full::promotion_route(
            &mut api,
            event,
            before,
            after,
            parents,
            pr["head"]["sha"].as_str(),
            pr["number"].as_u64(),
            |api, head| {
                let run = development_check(self, repo, development, head, api)?;
                Ok((api, run))
            },
            |api, commit, head| {
                let pages = api(
                    &format!("repos/{repo}/commits/{commit}/pulls?per_page=100"),
                    true,
                )?;
                let pr = crate::full::landed_pull(&pages, repo, target, commit, Some(head))?;
                Ok((
                    api,
                    crate::full::Delivery {
                        same_repo: pr["head"]["repo"]["full_name"] == repo,
                        development: pr["head"]["ref"] == development,
                        number: pr["number"].as_u64(),
                    },
                ))
            },
        )?;
        Ok(source.map(|receipt| {
            let mut value = json!({"kind":receipt.kind,"development":receipt.run});
            if let Some(number) = receipt.pull {
                value["pull"] = json!(number);
            }
            value
        }))
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary edbb9d873c711577352d5c8a7470ba27c21f86cb51b42f574171d473d6b756a3 Supplies workflow JSON and checked_job to development_receipt and projects its result.
fn development_check(
    config: &units::Config,
    repo: &str,
    development: &str,
    head: &str,
    api: &mut impl FnMut(&str, bool) -> Result<Value, String>,
) -> Result<Option<Value>, String> {
    let workflow = config.run_workflow();
    let name = workflow
        .rsplit('/')
        .next()
        .ok_or("promotion workflow name missing")?;
    let endpoint = format!(
        "repos/{repo}/actions/workflows/{name}/runs?branch={development}&event=push&head_sha={head}&per_page=100"
    );
    let pages = api(&endpoint, true)?;
    let receipt = development_receipt(
        pages.as_array(),
        |page| {
            (
                page["total_count"].as_u64(),
                page["workflow_runs"].as_array(),
            )
        },
        |run| DevelopmentRun {
            repo: run["repository"]["full_name"] == repo,
            head_repo: run["head_repository"]["full_name"] == repo,
            push: run["event"] == "push",
            branch: run["head_branch"] == development,
            workflow: run["path"] == workflow,
            complete: run["status"] == "completed",
            success: run["conclusion"] == "success",
            head: run["head_sha"] == head,
            id: run["id"].as_u64(),
            attempt: run["run_attempt"].as_u64(),
        },
        head,
        &config.collection.name,
        config.job_gating.aggregate_name_by_event,
        |id, attempt, head, earliest, name| {
            let pages = api(
                &format!("repos/{repo}/actions/runs/{id}/jobs?filter=all&per_page=100"),
                true,
            )?;
            let jobs = job_rows(&pages)?;
            let aggregate = checked_job(
                &jobs,
                &config.run_job_name(&name),
                id,
                head,
                earliest,
                attempt,
            )?;
            Ok(aggregate["id"].clone())
        },
    )?;
    Ok(receipt.map(|(id, attempt, aggregate)| {
        json!({"branch":development,"head":head,"run":id,"attempt":attempt,"workflow":workflow,"aggregate_job":aggregate})
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c2d837dd3c9b96ecb2822fcf79a6dabeb441460769aad97e8a97a9d9021fdd4 Supplies the parent, publication, ancestry and source binding callbacks to full::observe_pull.
fn observe_pull(
    access: &mut Transport<'_>,
    c: &units::Config,
    detection: &crate::gating::Detection,
    payload: &Value,
) -> Result<crate::full::OriginObservation, String> {
    let pr = &payload["pull_request"];
    crate::full::observe_pull(
        access,
        &detection.repository,
        detection.run_id,
        detection.run_attempt,
        detection.base.as_deref(),
        &detection.event_head,
        pr["head"]["sha"].as_str(),
        pr["number"].as_u64(),
        |access, repo, run, attempt| {
            let metadata = access.api(
                &format!("repos/{repo}/actions/runs/{run}/attempts/{attempt}"),
                false,
            )?;
            parent_run(&metadata, repo, detection, c, attempt)?;
            Ok((access, metadata))
        },
        |metadata| metadata["run_started_at"].as_str(),
        |access, repo, metadata| {
            let origin =
                crate::full::github_pull_publication(repo, pr, metadata, |args| access.run(args))?;
            Ok((access, origin))
        },
        |access, repo, ancestor, head| {
            let result = access.ancestry(repo, ancestor, head);
            (access, result)
        },
        |access, mut observation, base, head, descendant| {
            let selected = c
                .full_contexts
                .as_ref()
                .and_then(|ctx| ctx.worktree_origin.as_ref())
                .and_then(|input| input.source);
            observation
                .bind_source_history(selected, base, head, descendant, |args| access.run(args))?;
            Ok(observation)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1f3883efcf8fa1c952fa7feb662772ebb8d289d00bdd98c8a274fe2c72c60eb3 Projects the live GitHub parent run response into parent_matches.
fn parent_run(
    run: &Value,
    repository: &str,
    d: &super::gating::Detection,
    c: &units::Config,
    attempt: u64,
) -> Result<(), String> {
    if !parent_matches(
        run["id"].as_u64(),
        run["run_attempt"].as_u64(),
        d.run_id,
        attempt,
        run["head_sha"] == d.event_head,
        run["event"] == d.event,
        run["path"] == c.run_workflow(),
        run["repository"]["full_name"] == repository,
    ) {
        return Err("parent run/repository/event/source/attempt mismatch".into());
    }
    // The aggregate is currently running. Waiting for parent completion would wait on itself.
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9efe3cca7ee2ece7a8412a6cbc1ffa90d00f0ef9977e181a1d94f9388b2b3b82 Flattens paged jobs in API order using visit and rejects malformed pages.
fn job_rows(pages: &Value) -> Result<Vec<&Value>, String> {
    let pages = pages.as_array().ok_or("job pages missing")?;
    crate::verified_literals::visit(Vec::new(), pages.len(), |mut rows, i| {
        rows.extend(pages[i]["jobs"].as_array().ok_or("job list missing")?);
        Ok(rows)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 61467639e9acc8246a91faf96295da22ae95a8be4eed5aa670f9648df275f12d Supply matching job attempts and the selected row's execution_identity and native_job_state to successful_job.
fn checked_job<'a>(
    jobs: &[&'a Value],
    name: &str,
    run: u64,
    head: &str,
    earliest: u64,
    parent_attempt: u64,
) -> Result<&'a Value, String> {
    let detector: Vec<_> = jobs.iter().filter(|j| j["name"] == name).collect();
    let attempts: Vec<_> = detector.iter().map(|j| j["run_attempt"].as_u64()).collect();
    let selected = successful_job(&attempts, |index| {
        let latest = detector[index];
        let identity = execution_identity(
            latest["run_id"].as_u64(),
            run,
            latest["head_sha"].as_str(),
            head,
            latest["id"].as_u64(),
            attempts[index],
            earliest,
            parent_attempt,
        );
        let success = matches!(
            crate::verified_literals::native_job_state(
                latest["status"].as_str(),
                latest["conclusion"].as_str(),
                None,
                None,
            ),
            crate::verified_literals::NativeJobState::Succeeded
        );
        (identity, success)
    })?;
    Ok(detector[selected])
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary dbdce045d3f3fa77b629f499727cb09e20a5c6518c772d40724c0f97d143bab4 Feeds native run and requirement responses to obligations and native_parent, visiting each selected unit for producer_matches.
fn parent_units(
    root: &Path,
    c: &units::Config,
    repository: &str,
    context: &Value,
    d: &super::gating::Detection,
    transport: &mut Transport<'_>,
) -> Result<BTreeMap<String, Value>, String> {
    let needs: Value = decode(
        std::env::var(super::gating::NEEDS_ENV)
            .map_err(|_| "aggregate needs missing")?
            .as_bytes(),
    )?;
    super::gating::validate_statuses(c, d, &needs)?;
    if d.repository != repository {
        return Err("detection repository mismatch".into());
    }
    let requirements =
        super::gating::requirements(root, c, d.base.clone(), d.candidate.clone(), d.initial)?;
    if !obligations(
        requirements["required_units"] == json!(d.required_units),
        || {
            Ok::<_, String>(
                crate::value_digest(&requirements["global_selected"])? == d.selection_sha256,
            )
        },
        || {
            Ok(requirements["changed_paths"]
                .as_array()
                .ok_or("complete delta missing")?
                .len())
        },
        d.changed_paths_count,
    )? {
        return Err("aggregate obligations disagree with fixed detection".into());
    }
    let native: super::gating::NativeRun = serde_json::from_value(context["native_run"].clone())
        .map_err(|e| format!("native parent binding missing: {e}"))?;
    if !native_parent(
        native == super::gating::native_run(None)?,
        native.run_id,
        d.run_id,
        native.repository == d.repository,
        native.run_attempt,
        d.run_attempt,
    ) {
        return Err("aggregate parent run/attempt binding mismatch".into());
    }
    let run = transport.api(
        &format!("repos/{repository}/actions/runs/{}", d.run_id),
        false,
    )?;
    parent_run(&run, repository, d, c, native.run_attempt)?;
    let pages = transport.api(
        &format!(
            "repos/{repository}/actions/runs/{}/jobs?filter=all&per_page=50",
            d.run_id
        ),
        true,
    )?;
    let jobs = job_rows(&pages)?;
    checked_job(
        &jobs,
        &c.run_job_name("Detect registered DELTA"),
        d.run_id,
        &d.event_head,
        d.run_attempt,
        native.run_attempt,
    )?;
    // Only selected jobs require API metadata and uploads. validate_statuses checked all skips.
    let selected = c
        .units
        .iter()
        .filter(|(unit, _)| d.required_units.contains(unit));
    let (completed, _, _) = crate::verified_literals::visit(
        (BTreeMap::new(), selected, transport),
        d.required_units.len(),
        |(mut completed, mut selected, transport), _| {
            let (unit, workflow) = selected
                .next()
                .ok_or("required unit missing in provider registration")?;
            // Independent job retries keep successful prerequisites' original attempts.
            // Choose the last actual execution inside this exact parent run, never another run.
            let job_name = c.run_job_name(&workflow.name);
            let relevant: Vec<_> = jobs.iter().filter(|job| job["name"] == job_name).collect();
            let attempts = crate::verified_literals::visit(
                Vec::with_capacity(relevant.len()),
                relevant.len(),
                |mut attempts, i| {
                    let job = relevant[i];
                    let attempt = job["run_attempt"].as_u64();
                    if !execution_identity(
                        job["run_id"].as_u64(),
                        d.run_id,
                        job["head_sha"].as_str(),
                        &d.event_head,
                        job["id"].as_u64(),
                        attempt,
                        1,
                        native.run_attempt,
                    ) {
                        return Err(format!("unit {unit} job run/attempt identity malformed"));
                    }
                    attempts.push(attempt);
                    Ok(attempts)
                },
            )?;
            let index = match latest_attempt(&attempts) {
                LatestAttempt::Missing => {
                    return Err(format!("unit {unit} job missing in parent history"));
                }
                LatestAttempt::Ambiguous => {
                    return Err(format!(
                        "unit {unit} latest native execution did not uniquely succeed"
                    ));
                }
                LatestAttempt::Selected(index) => index,
            };
            let latest_attempt = attempts[index].ok_or("selected native job attempt missing")?;
            let latest = super::gating::completed_native_job(relevant[index], |id| {
                transport.api(&format!("repos/{repository}/actions/jobs/{id}"), false)
            })
            .map_err(|error| format!("unit {unit} {error}"))?;
            // API attempts can describe carried jobs. needs outputs bind the actual
            // producer; API latest status remains a separate necessary predicate.
            let production: super::gating::Production = decode(
                needs[super::gating::job_id(unit)]["outputs"]["production"]
                    .as_str()
                    .ok_or("original unit production output missing")?
                    .as_bytes(),
            )?;
            let p = &production.native_run;
            if !producer_matches(
                &production.schema,
                &p.repository,
                repository,
                p.run_id,
                d.run_id,
                &p.job,
                &super::gating::job_id(unit),
                d.run_attempt,
                p.run_attempt,
                latest_attempt,
                &production.artifact,
                &format!("chrono-unit-{unit}-{}-{}", p.run_id, p.run_attempt),
                crate::codec::is_digest(&production.context_sha256),
                crate::codec::is_digest(&production.report_sha256),
            ) {
                return Err(format!("unit {unit} original producer binding invalid"));
            }
            let mut binding = run.clone();
            binding["conclusion"] = latest["conclusion"].clone();
            binding["unit_job_id"] = latest["id"].clone();
            binding["run_attempt"] = json!(p.run_attempt);
            binding["latest_job_attempt"] = json!(latest_attempt);
            binding["production"] = json!(production);
            completed.insert(unit.clone(), binding);
            Ok((completed, selected, transport))
        },
    )?;
    Ok(completed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 806ffe22c69886d8e231c20a4fa87f55ee5402e7462e01df0747fdc15fa22331 Reads and retains the detector upload using checked artifact metadata and the bounded manifest reader.
fn detector_inputs(
    c: &units::Config,
    d: &super::gating::Detection,
    original: &crate::preparation::Original,
    originals: &mut GatherOriginals,
    limit: u64,
    transport: &mut Transport<'_>,
) -> Result<(Value, BTreeMap<String, std::path::PathBuf>), String> {
    let directory = c
        .job_gating
        .detector
        .evidence_directory
        .as_deref()
        .ok_or("detector evidence directory missing")?;
    let member = original
        .path
        .strip_prefix(directory)
        .ok_or("detector original outside upload directory")?;
    let (id, attempt, repository) = (d.run_id, d.run_attempt, &d.repository);
    // A carried detector can appear in a later jobs listing. Its output identifies the upload.
    let artifact = format!("chrono-detector-evidence-{id}-{attempt}");
    transport.begin_artifact()?;
    let pages = transport.api(
        &format!("repos/{repository}/actions/runs/{id}/artifacts?per_page=100"),
        true,
    )?;
    Transport::artifact_metadata(&pages, id, repository, &artifact, &d.event_head)?;
    let destination = transport.gather_artifact(
        originals,
        repository,
        id,
        &artifact,
        &format!("detect/{id}/{attempt}"),
        |_, _| Ok(()),
    )?;
    let manifest: String = read_detector_member(&destination, member, limit, |path, limit| {
        transport
            .storage
            .call(json!({"operation":"read-bounded-text","path":path,"limit":limit}))
    })?;
    let source = super::native_inputs::detector_composition_source(
        original,
        &manifest,
        &json!({
            "source_directory":directory,"directory":format!("{destination}/")
        }),
    )?;
    let files =
        super::native_inputs::shared_detector_files(transport.root, &d.shared_blobs, &source)?;
    transport
        .acquisition
        .as_ref()
        .ok_or("artifact budget missing")?
        .remaining()?;
    transport.acquisition = None;
    Ok((source, files))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1912e99fae64b20060fe6d91f448de49f765b23c249ff21ce3b355780363bd77 Builds the original workflow JSON record only after original_field confirms its report digest.
pub fn gathered_unit(
    unit: &str,
    run: &Value,
    revision: &str,
    source: &[u8],
    report_sha256: &str,
) -> Result<Value, String> {
    let production = &run["production"];
    if !original_field(production["report_sha256"].as_str(), report_sha256) {
        return Err(format!(
            "unit {unit} manifest digest differs from production"
        ));
    }
    // A carried job has a new GitHub identity but still consumes the original upload.
    Ok(json!({
        "unit": unit,
        "run": run["id"],
        "attempt": run["run_attempt"],
        "artifact": production["artifact"],
        "report_sha256": report_sha256,
        "latest_job_attempt": run["latest_job_attempt"],
        "job_id": run["unit_job_id"],
        "conclusion": run["conclusion"],
        "workflow_source_revision": revision,
        "workflow_sha256": sha256(source)
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3b5bf5cbda9affb4d1cb1132fa793c020824cf4e5f505410dfd0e67272c94dc3 Supply the context bytes and report path with their streamed digests to downloaded_original. Forward only bound observations through check_context, job_matches and composition.
fn inner(
    root: &Path,
    path: &str,
    c: &units::Config,
    repository: &str,
    transport: &mut Transport<'_>,
    originals: &mut GatherOriginals,
) -> Result<Value, String> {
    units::generate(root, path, c, true)?;
    let context: Value = decode(
        &fs::read(no_symlink_parents(root, &c.collection.context_path)?)
            .map_err(|e| e.to_string())?,
    )?;
    let candidate = context["candidate"]
        .as_str()
        .filter(|v| full_oid(v))
        .ok_or("fixed collection candidate missing")?;
    let event_head = context["event_head"]
        .as_str()
        .filter(|v| full_oid(v))
        .ok_or("fixed event head missing")?;
    let event = context["event"]
        .as_str()
        .ok_or("collection event missing")?;
    if !automatic(event) {
        return Err("automatic gathering requires push/pull_request; manual unit checks use explicit collection manifests".into());
    }
    if context["scope"] != json!(c.scope(None))
        || context["provider_sha256"] != file_identity(&root.join(path))?.0
    {
        return Err(
            "collection context does not bind current provider and collection scope".into(),
        );
    }
    let registered = units::profile(root, c)?.units;
    if context["check_config_sha256"] != file_identity(&root.join(&c.collection.check_config))?.0 {
        return Err("collection check profile changed".into());
    }
    let canonical = vec![
        c.collection.runner.clone(),
        "check".into(),
        "--collect".into(),
    ];
    if context["canonical_argv"] != json!(canonical) {
        return Err("collection command context mismatch".into());
    }
    let retained_streams = if c.schema == units::SCHEMA {
        units::scoped_profile(root, c)?.retained_reference
    } else {
        false
    };
    let d: super::gating::Detection = serde_json::from_value(context["detection"].clone())
        .map_err(|e| format!("fixed detection missing: {e}"))?;
    let completed = parent_units(root, c, repository, &context, &d, transport)?;
    let detector_original = super::gating::detector_input_original(c, &d)?;
    let retained_inputs = super::native_inputs::registered_output(c);
    let report_limit = if retained_inputs.is_some() {
        crate::runtime_session::Session::selected_config(
            root,
            &c.collection.runner,
            &c.collection.check_config,
        )?["execution_units"]["collection_limits"]["report_bytes"]
            .as_u64()
            .ok_or("full report bound missing")?
    } else {
        0
    };
    let mut sources = Vec::new();
    let mut shared_files = BTreeMap::new();
    if let Some(original) = detector_original {
        let (detector_source, files) =
            detector_inputs(c, &d, original, originals, report_limit, transport)?;
        if d.required_units.is_empty() {
            sources.push(detector_source);
        } else {
            shared_files = files;
        }
    }
    // Parent jobs share a completed artifact inventory and immutable workflow
    // revision. Reuse those observations only within this one acquisition.
    #[derive(Default)]
    struct Downloads {
        artifacts: Option<Value>,
        workflow: Option<Vec<u8>>,
        native_pairs: Vec<Value>,
        cross_platform: bool,
        reports: Vec<Value>,
        identities: Vec<Value>,
        sources: Vec<Value>,
    }
    let downloads = Downloads {
        sources,
        ..Downloads::default()
    };
    let (downloads, _, _, transport) = crate::verified_literals::visit(
        (downloads, completed.into_iter(), originals, transport),
        d.required_units.len(),
        |(mut downloads, mut remaining, originals, transport), _| {
            let (unit, run) = remaining
                .next()
                .ok_or("selected original producer missing")?;
            let id = run["id"].as_u64().ok_or("unit run ID missing")?;
            let attempt = run["run_attempt"]
                .as_u64()
                .filter(|n| *n > 0)
                .ok_or("unit run attempt missing")?;
            let w = &c.units[&unit];
            let artifact = run["production"]["artifact"]
                .as_str()
                .ok_or("original artifact name missing")?
                .to_owned();
            transport.begin_artifact()?;
            let artifacts = cached(downloads.artifacts.take(), || {
                transport.api(
                    &format!("repos/{repository}/actions/runs/{id}/artifacts?per_page=100"),
                    true,
                )
            })?;
            Transport::artifact_metadata(&artifacts, id, repository, &artifact, event_head)?;
            downloads.artifacts = Some(artifacts);
            let destination = transport.gather_artifact(
                originals,
                repository,
                id,
                &artifact,
                &format!("{unit}/{id}/{attempt}"),
                |root, destination| {
                    super::native_inputs::restore_shared_files(
                        root,
                        destination,
                        &run["production"],
                        &shared_files,
                    )
                },
            )?;
            let downloaded = |input: &str| -> Result<String, String> {
                let relative = input
                    .strip_prefix(&w.artifact_directory)
                    .ok_or("report/context outside uploaded unit artifacts")?;
                relative_path(relative)?;
                Ok(format!("{destination}/{relative}"))
            };
            let mismatch =
                || format!("unit {unit} artifact differs from original production output");
            let (context_bytes, report_path, report_sha256) = downloaded_unit(
                run["production"]["context_sha256"].as_str(),
                run["production"]["report_sha256"].as_str(),
                || {
                    let path = no_symlink_parents(root, &downloaded(&w.context_path)?)?;
                    let mut bytes = Vec::new();
                    let (digest, _) = crate::files::read_hashed_file(&path, &mut bytes)?;
                    Ok((bytes, digest))
                },
                || {
                    let path = downloaded(&registered[&unit].report_path)?;
                    let (digest, _) = file_identity(&no_symlink_parents(root, &path)?)?;
                    Ok((path, digest))
                },
            )?
            .ok_or_else(mismatch)?;
            if retained_streams {
                let budget = transport
                    .acquisition
                    .as_ref()
                    .ok_or("artifact budget missing")?;
                let digest = &run["production"]["report_sha256"];
                let query = json!({"operation":"unit-originals","profile_sha256":context["check_config_sha256"],
                "unit":unit,"report":{"path":registered[&unit].report_path,"sha256":digest},
                "transport":{"source_directory":w.artifact_directory,"directory":format!("{destination}/")}});
                let receipt =
                    super::requirements::request(root, c, query, Some(budget.remaining()?))?;
                if !require_receipt(receipt["unit"] == unit, receipt["report_sha256"] == *digest) {
                    return Err(format!("unit {unit} original report receipt mismatch"));
                }
                budget.remaining()?;
            }
            let unit_context: Value = decode(&context_bytes)?;
            drop(context_bytes);
            let scope = c.scope(Some(&unit));
            let expected = vec![
                c.collection.runner.clone(),
                "check".into(),
                "--unit".into(),
                unit.clone(),
            ];
            check_context(
                [
                    "event",
                    "base",
                    "candidate",
                    "event_head",
                    "initial",
                    "provider_sha256",
                    "check_config_sha256",
                ]
                .iter()
                .all(|k| unit_context[*k] == context[*k]),
                unit_context["scope"] == json!(scope),
                unit_context["canonical_argv"] == json!(expected),
                unit_context["detection"] == context["detection"],
                unit_context["workflow_source_revision"] == context["workflow_source_revision"],
            )
            .map_err(|reason| format!("unit {unit} {reason}"))?;
            let native: super::gating::NativeRun =
                serde_json::from_value(unit_context["native_run"].clone())
                    .map_err(|e| format!("unit native run missing: {e}"))?;
            if !job_matches(
                native.repository == repository,
                native.run_id,
                id,
                native.run_attempt,
                attempt,
                native.job == super::gating::job_id(&unit),
            ) {
                return Err(format!("unit {unit} artifact run/attempt/job mismatch"));
            }
            let workflow_path = &c.collection.workflow_path;
            let revision = unit_context["workflow_source_revision"]
                .as_str()
                .filter(|v| full_oid(v))
                .ok_or("workflow source revision missing")?;
            let source_args = [
                "api".into(),
                format!(
                    "repos/{repository}/contents/{}?ref={revision}",
                    workflow_path
                ),
                "--header".into(),
                "Accept: application/vnd.github.raw".into(),
            ];
            let source = cached(downloads.workflow.take(), || {
                let source = transport.run(&source_args)?;
                crate::incremental_receipts::equal_bytes(
                    &source,
                    &fs::read(root.join(workflow_path)).map_err(|e| e.to_string())?,
                )
                .then_some(source)
                .ok_or_else(|| format!("unit {unit} executed a different workflow source"))
            })?;
            let identity = gathered_unit(&unit, &run, revision, &source, &report_sha256)?;
            downloads.workflow = Some(source);
            let mut input = json!({"unit":unit,"path":report_path,"sha256":report_sha256,
            "runner_sha256":unit_context["executables"]["runner_sha256"],"judge_sha256":unit_context["executables"]["judge_sha256"],
            "artifacts":{"source_directory":w.artifact_directory,"directory":format!("{destination}/")}});
            if c.schema == units::FULL_SCHEMA {
                let collection_pins = &context["executables"]["judges"];
                let unit_pins = &unit_context["executables"]["judges"];
                if unit_context["full_context"]["semantic_digest"]
                    != context["full_context"]["semantic_digest"]
                {
                    return Err("full unit context differs from collection".into());
                }
                if let Some(config_path) = &w.judge_config {
                    let facts = super::event_git::EventGit::new(root, &c.collection, candidate)?;
                    crate::full::verify_unit_judges(
                        config_path,
                        &c.collection.check_config,
                        &unit_context,
                        collection_pins,
                        |path| facts.blob(candidate, path),
                    )?;
                    facts.close()?;
                } else if unit_pins != collection_pins {
                    return Err(
                        "full unit context/seven-judge binding differs from collection".into(),
                    );
                }
                if let Some(pair_path) = retained_inputs {
                    let raw: String = transport.storage.call(json!({
                        "operation":"read-bounded-text", "path":report_path, "limit":report_limit
                    }))?;
                    if !original_field(
                        run["production"]["report_sha256"].as_str(),
                        &sha256(raw.as_bytes()),
                    ) {
                        return Err(format!(
                            "unit {unit} report changed during input acquisition"
                        ));
                    }
                    let report: Value = decode(raw.as_bytes())?;
                    let mut source = super::native_inputs::composition_source(
                        pair_path,
                        &report,
                        &input["artifacts"],
                    )
                    .map_err(|error| format!("unit {unit}: {error}"))?;
                    source["unit_job"] = json!({"unit": unit, "job": native.job});
                    if compare_pair(
                        w.judge_config.is_some(),
                        unit_context["git_facts"]["selection"]["platform"]
                            == context["git_facts"]["selection"]["platform"],
                    ) {
                        downloads.cross_platform = true;
                        let original: String = transport.storage.call(json!({
                            "operation":"read-original", "original":source["pair"],
                            "transport":source["transport"],"artifacts":source["artifacts"]
                        }))?;
                        if source["pair"]["sha256"] != sha256(original.as_bytes()) {
                            return Err(format!("unit {unit} native input pair changed"));
                        }
                        let facts =
                            super::event_git::EventGit::new(root, &c.collection, candidate)?;
                        crate::full::verify_native_pair(
                            &decode(original.as_bytes())?,
                            &c.collection.check_config,
                            &unit_context["git_facts"],
                            d.base.as_deref().ok_or("native pair has no base")?,
                            candidate,
                            |endpoint, path| facts.blob(endpoint, path),
                        )?;
                        facts.close()?;
                    }
                    downloads
                        .native_pairs
                        .push(json!({"unit":unit, "job":native.job,
                    "report":{"path":report_path,"sha256":input["sha256"]},
                    "pair":source["pair"], "transport":source["transport"],
                    "selection":unit_context["git_facts"]["selection"]}));
                    downloads.sources.push(source);
                }
            }
            if input["artifacts"].is_null() {
                input.as_object_mut().unwrap().remove("artifacts");
            }
            downloads.reports.push(input);
            transport
                .acquisition
                .as_ref()
                .ok_or("artifact budget missing")?
                .remaining()?;
            downloads.identities.push(identity);
            Ok((downloads, remaining, originals, transport))
        },
    )?;
    let Downloads {
        sources,
        native_pairs,
        cross_platform,
        reports,
        identities,
        ..
    } = downloads;
    crate::verified_literals::optional(identities.first(), |_| {
        let fresh = transport.api(
            &format!("repos/{repository}/actions/runs/{}", d.run_id),
            false,
        )?;
        parent_run(
            &fresh,
            repository,
            &d,
            c,
            context["native_run"]["run_attempt"]
                .as_u64()
                .ok_or("parent attempt missing")?,
        )?;
        transport
            .acquisition
            .as_ref()
            .ok_or("artifact budget missing")?
            .remaining()?;
        transport.acquisition = None;
        Ok::<_, String>(())
    })?;
    let action = composition(
        d.required_units.len(),
        reports.len(),
        identities.len(),
        identities.iter().any(|i| i["conclusion"] != "success"),
        cross_platform,
        retained_inputs.is_some(),
    )
    .map_err(|reason| {
        format!(
            "{reason}; original downloaded reports retained: {}",
            json!(identities)
        )
    })?;
    let input_composition = match action {
        Composition::Capture => Some(super::native_inputs::capture_collection(root, c, &context)?),
        Composition::Compose => Some(super::native_inputs::compose_collection(
            root, c, &context, sources,
        )?),
        Composition::None => None,
    };
    let manifest = json!({"schema":if c.schema==units::FULL_SCHEMA {"chrono-full-collection/v1"}else{"chrono-ci-collection/v1"},"reports":reports});
    let manifest_path = no_symlink_parents(root, &c.gather.manifest_path)?;
    write_file(
        root,
        &c.gather.manifest_path,
        &serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?,
    )?;
    let mut retained = crate::preparation::Originals::open(root, &c.collection.runner)?;
    let manifest_original = json!(retained.retain(
        &format!("{}preparation/", c.collection.artifact_directory),
        "manifest",
        &fs::read(&manifest_path).map_err(|e| e.to_string())?
    )?);
    retained.close()?;
    let mut result = json!({
        "status": "gathered-unjudged", "base": context["base"], "candidate": candidate,
        "run_attempt": context["native_run"]["run_attempt"], "units": identities,
        "manifest_path": c.gather.manifest_path,
        "manifest_sha256": file_identity(&manifest_path)?.0, "manifest_original": manifest_original
    });
    if cross_platform {
        result["native_input_sources"] = json!(native_pairs);
    }
    if let Some(composition) = input_composition {
        result["input_composition"] = json!(composition);
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 26f44137f0ae103c339c057f7aedfca4e155a08ef3b81941a5d8a483780801ef Publishes the retained gather report and propagates acquisition failures after retained_diagnostic.
pub(super) fn gather(
    root: &Path,
    path: &str,
    c: &units::Config,
    repository: &str,
) -> Result<String, String> {
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let root = root.as_path();
    units::validate(c)?;
    let parts: Vec<_> = repository.split('/').collect();
    if parts.len() != 2 || parts.iter().any(|p| !crate::units::valid_id(p)) {
        return Err("repository must be explicit owner/name".into());
    }
    let mut transport = Transport::new(root, &c.collection.runner, &c.gather)?;
    let mut originals = GatherOriginals::default();
    let result = inner(root, path, c, repository, &mut transport, &mut originals);
    let mut report = json!({"schema":"chrono-ci-gather/v1","repository":repository,"result":result.as_ref().ok(),"error":result.as_ref().err(),"storage_error":originals.storage_error,"processes":transport.observations});
    let mut retained = crate::preparation::Originals::open(root, &c.collection.runner)?;
    let gather_original = retained
        .retain(
            &format!("{}preparation/", c.collection.artifact_directory),
            "native-gather",
            &serde_json::to_vec(&report).map_err(|e| e.to_string())?,
        )?
        .path;
    retained.close()?;
    report["retained_report"] = json!(gather_original);
    if retained_diagnostic(result.is_err(), || transport.storage.adoption())? {
        transport
            .storage
            .publication::<()>(json!({"kind":"retain-diagnostic","path":gather_original}))?;
    }
    publish_gather(
        &c.gather.report_path,
        &gather_original,
        &originals.paths,
        |slot, path, inputs| {
            transport.storage.publication::<()>(
                json!({"kind":"reference","slot":slot,"path":path,"inputs":inputs}),
            )
        },
        |slot| {
            write_file(
                root,
                slot,
                &serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
            )
        },
        |slot, path| {
            transport
                .storage
                .publication::<()>(json!({"kind":"settle","slot":slot,"path":path}))
        },
    )?;
    if let Err(error) = result {
        return Err(format!("{error}; original gather: {gather_original}"));
    }
    Ok(serde_json::to_string(&report).map_err(|e| e.to_string())? + "\n")
}
