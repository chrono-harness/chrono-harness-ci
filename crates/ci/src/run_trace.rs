//! Resolve retained collection evidence without dispatching or replaying work.
#[cfg(verus_keep_ghost)]
use super::gather::original_field;
use super::observed::{CommandObservation, capture_error};
use super::requirements::{Reply, query_reply};
#[cfg(not(verus_keep_ghost))]
use crate::gather::original_field;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// Only an intact capture and a zero business exit authorize using stdout.
pub(crate) fn trace_output<P,F:FnOnce(i32,Vec<u8>)->String>(
    observed:Result<CommandObservation<P>,String>, diagnostic:F,
) -> (out:Result<Vec<u8>,String>)
    requires forall|p:CommandObservation<P>| observed == Ok::<_,String>(p) &&
        p.failure is None && p.stdout_complete && p.stderr_complete && p.exit_code != 0
        ==> #[trigger] diagnostic.requires((p.exit_code,p.stderr_bytes)),
    ensures match observed {
        Err(e) => out == Err::<Vec<u8>,String>(e),
        Ok(p) => match p.failure {
            Some(e) => out matches Err(s) && s@ == e@,
            None => if !p.stdout_complete || !p.stderr_complete {
                out matches Err(s) && s@ == "incomplete observed command streams"@
            } else if p.exit_code != 0 {
                out is Err && diagnostic.ensures((p.exit_code,p.stderr_bytes),out->Err_0)
            } else { out == Ok::<_,String>(p.stdout_bytes) },
        },
    },
{
    let p = observed?;
    let reason = match &p.failure { Some(e) => Some(e.as_str()), None => None };
    let error = capture_error(reason,p.stdout_complete,p.stderr_complete);
    match query_reply(error,p.exit_code,p.stdout_bytes.as_slice(),p.stderr_bytes.as_slice()) {
        Reply::Failed(reason) => Err(reason.to_string()),
        Reply::Exited(code,_) => Err(diagnostic(code,p.stderr_bytes)),
        Reply::Output(_) => Ok(p.stdout_bytes),
    }
}

/// A successful command still needs an object in the runner's Ok field.
pub(crate) fn process_reply<V,F:FnOnce(Vec<u8>)->Result<Option<(V,bool)>,String>>(
    output:Result<Vec<u8>,String>, decode:F,
) -> (out:Result<V,String>)
    requires output is Ok ==> decode.requires((output->Ok_0,)),
    ensures match output {
        Err(e) => out == Err::<V,String>(e),
        Ok(bytes) => exists|parsed:Result<Option<(V,bool)>,String>|
            #[trigger] decode.ensures((bytes,),parsed) && match parsed {
                Err(e) => out == Err::<V,String>(e),
                Ok(Some((value,true))) => out == Ok::<V,String>(value),
                _ => out matches Err(e) && e@ == "runner rejected process-trace"@,
            },
    },
{
    let bytes = output?;
    let parsed = decode(bytes);
    assert(decode.ensures((bytes,),parsed));
    match parsed? {
        Some((value,true)) => Ok(value),
        _ => Err("runner rejected process-trace".to_string()),
    }
}

/// Read one byte beyond the limit so an oversized request cannot become a valid prefix.
pub(crate) fn trace_request<'a,R:FnOnce(u64)->Result<&'a str,String>,Q:FnOnce(&'a str)->Result<String,String>>(
    read:R, query:Q,
) -> (out:Result<String,String>)
    requires read.requires((65537u64,)),
        forall|text:&'a str| #[trigger] read.ensures((65537u64,),Ok::<_,String>(text))
            && text.spec_bytes().len() <= 65536 ==> query.requires((text,)),
    ensures exists|input:Result<&'a str,String>| #[trigger] read.ensures((65537u64,),input)
        && match input {
            Err(e) => out == Err::<String,String>(e),
            Ok(text) => if text.spec_bytes().len() > 65536 {
                out matches Err(e) && e@ == "trace request exceeds 64 KiB"@
            } else { query.ensures((text,),out) },
        },
{
    let input = read(65537);
    assert(read.ensures((65537u64,),input));
    let text = input?;
    if text.as_bytes().len() > 65536 {
        return Err("trace request exceeds 64 KiB".to_string());
    }
    let value = query(text);
    assert(query.ensures((text,),value));
    value
}

pub fn archive(duplicate:bool, run:bool, id:Option<u64>, current:bool)
        -> (result:Result<(),bool>)
    ensures result.is_ok() == (!duplicate && run && id.is_some() && id.unwrap() > 0 && current),
        (result == Err::<(),bool>(true)) == (duplicate || !run || id.is_none() || id == Some(0)),
        (result == Err::<(),bool>(false)) == (!duplicate && run && id.is_some() && id.unwrap() > 0 && !current),
{
    if duplicate || !run || id.is_none() || id == Some(0) { Err(true) }
    else if !current { Err(false) } else { Ok(()) }
}

pub fn bound_report(format_or_digest:bool, request_or_digest:bool, identity:bool, subject:bool, head:bool, base:bool)
    -> (ok:bool)
    ensures ok == (format_or_digest && request_or_digest && identity && subject && head && base),
{
    format_or_digest && request_or_digest && identity && subject && head && base
}

/// A collection report belongs to the downloaded manifest and gather subject.
pub(crate) fn collected_check(
    kind: Option<&str>, manifest: Option<&str>, expected_manifest: &str,
    candidate: Option<&str>, same_candidate: bool, same_base: bool,
) -> (out: Result<(), (&'static str, String)>)
    ensures out.is_ok() == (
        kind is Some && kind.unwrap()@ == "collect"@ &&
        manifest is Some && manifest.unwrap()@ == expected_manifest@ &&
        candidate is Some && candidate.unwrap()@ != ""@ && same_candidate && same_base
    ),
    out is Err ==> out->Err_0.0@ == "conflict"@ && out->Err_0.1@ == "check identity"@,
{
    let named = match candidate { Some(s) => !str::eq(s, ""), None => false };
    if original_field(kind, "collect") && original_field(manifest, expected_manifest)
        && named
        && same_candidate && same_base
    {
        Ok(())
    } else {
        Err(("conflict", "check identity".to_string()))
    }
}

/// A scoped response can supply execution evidence only for its own request.
pub(crate) fn scoped_binding<V>(
    schema:&str, request:&str, response:&str, id:&str, echoed:&str,
    head:bool, base:bool, scope:bool, evidence:V,
) -> (out:Result<V,(&'static str,String)>)
    ensures if schema@ == "chrono-check-report/v1"@ &&
        request@ == "chrono-ci-judge/v2"@ && response@ == request@ &&
        id@ != ""@ && id@ == echoed@ && head && base && scope {
        out == Ok::<_,(&str,String)>(evidence)
    } else {
        out matches Err((kind,detail)) && kind@ == "conflict"@ && detail@ == "scoped report identity"@
    },
{
    if str::eq(schema,"chrono-check-report/v1") &&
        str::eq(request,"chrono-ci-judge/v2") && str::eq(response,request) &&
        !str::eq(id,"") && str::eq(id,echoed) && head && base && scope {
        Ok(evidence)
    } else {
        Err(("conflict","scoped report identity".to_string()))
    }
}

#[verifier::prophetic]
pub(crate) open spec fn row_key<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    row:&'a T, read:F, key:&str, hit:bool,
) -> bool {
    exists|id:Option<&str>| #[trigger] read.ensures((row,),id)
        && hit == (id matches Some(s) && s@ == key@)
}

/// Each inspected row agrees with its projected key. Only the saved row may match.
#[verifier::prophetic]
pub(crate) open spec fn key_prefix<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    rows:&'a [T], read:F, key:&str, end:int, found:Option<usize>,
) -> bool {
    &&& 0 <= end <= rows.len()
    &&& found is Some ==> found.unwrap() < end
    &&& forall|j:int| 0 <= j < end ==>
        row_key(&(#[trigger] rows[j]),read,key,found == Some(j as usize))
}

#[verifier::prophetic]
pub(crate) open spec fn duplicate_key<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    rows:&'a [T], read:F, key:&str,
) -> bool {
    exists|first:usize,end:int| #[trigger] key_prefix(rows,read,key,end,Some(first))
        && end < rows.len() && row_key(&rows[end],read,key,true)
}

/// Keep the original index. A second hit ends the scan before any row is used.
pub(crate) fn unique_index<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    rows:&'a [T], key:&str, read:F,
) -> (out:Result<Option<usize>,()>)
    requires forall|r:&'a T| read.requires((r,)),
    ensures match out {
        Ok(found) => key_prefix(rows,read,key,rows.len() as int,found),
        Err(()) => duplicate_key(rows,read,key),
    },
{
    let mut found:Option<usize> = None;
    let mut i = 0;
    while i < rows.len()
        invariant key_prefix(rows,read,key,i as int,found),
            forall|r:&'a T| read.requires((r,)),
        decreases rows.len()-i,
    {
        let id = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),id));
        if original_field(id,key) {
            assert(row_key(&rows[i as int],read,key,true));
            if found.is_some() {
                assert(key_prefix(rows,read,key,i as int,Some(found.unwrap())));
                return Err(());
            }
            found = Some(i);
        } else {
            assert(row_key(&rows[i as int],read,key,false));
        }
        i += 1;
    }
    Ok(found)
}

/// A bad receipt cannot hide a missing operation.
pub(crate) fn unique_operation<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    rows:&'a [T], op:&str, receipt:Option<&str>, read:F,
) -> (out:Result<&'a T,(&'static str,String)>)
    requires forall|r:&'a T| read.requires((r,)),
    ensures match out {
        Ok(row) => (receipt matches Some(s) && s@ == op@) && exists|k:usize|
            #[trigger] key_prefix(rows,read,op,rows.len() as int,Some(k)) && row == &rows[k as int],
        Err((kind,detail)) =>
            (kind@ == "missing"@ && detail@ == op@ && key_prefix(rows,read,op,rows.len() as int,None))
            || (kind@ == "conflict"@ && detail@ == "operation identity"@ &&
                (duplicate_key(rows,read,op) || (!(receipt matches Some(s) && s@ == op@) &&
                    exists|k:usize| #[trigger] key_prefix(rows,read,op,rows.len() as int,Some(k))))),
    },
{
    match unique_index(rows,op,read) {
        Ok(None) => Err(("missing",op.to_string())),
        Ok(Some(k)) if original_field(receipt,op) => Ok(&rows[k]),
        _ => Err(("conflict","operation identity".to_string())),
    }
}

/// The manifest must contain exactly one report for the selected unit.
pub(crate) fn manifest_report<'a,T,F:Fn(&'a T)->Option<&'a str>>(
    rows:&'a [T], unit:&str, read:F,
) -> (out:Result<(usize,&'a T),(&'static str,String)>)
    requires forall|r:&'a T| read.requires((r,)),
    ensures match out {
        Ok((i,row)) => key_prefix(rows,read,unit,rows.len() as int,Some(i)) && row == &rows[i as int],
        Err((kind,detail)) =>
            (kind@ == "missing"@ && detail@ == unit@ && key_prefix(rows,read,unit,rows.len() as int,None))
            || (kind@ == "conflict"@ && detail@ == "duplicate report"@ && duplicate_key(rows,read,unit)),
    },
{
    match unique_index(rows,unit,read) {
        Ok(Some(i)) => Ok((i,&rows[i])),
        Ok(None) => Err(("missing",unit.to_string())),
        Err(()) => Err(("conflict","duplicate report".to_string())),
    }
}

/// A judge may omit a unit. Its admission must refer to the exact report we read.
pub(crate) fn admitted_report<'a,T,F,G>(
    rows:&'a [T], unit:&str, path:&str, hash:&str, read:F, fields:G,
) -> (out:Result<Option<(usize,&'a T)>,(&'static str,String)>)
    where F:Fn(&'a T)->Option<&'a str>, G:FnOnce(&'a T)->(Option<&'a str>,Option<&'a str>),
    requires forall|r:&'a T| read.requires((r,)) && fields.requires((r,)),
    ensures match out {
        Ok(None) => key_prefix(rows,read,unit,rows.len() as int,None),
        Ok(Some((i,row))) => key_prefix(rows,read,unit,rows.len() as int,Some(i)) &&
            row == &rows[i as int] && exists|p:&str,h:&str|
                #[trigger] fields.ensures((row,),(Some(p),Some(h))) && p@ == path@ && h@ == hash@,
        Err((kind,detail)) => kind@ == "conflict"@ && detail@ == "judge report binding"@ &&
            (duplicate_key(rows,read,unit) || exists|i:usize,p:Option<&str>,h:Option<&str>|
                key_prefix(rows,read,unit,rows.len() as int,Some(i)) &&
                #[trigger] fields.ensures((&rows[i as int],),(p,h)) &&
                (!(p matches Some(s) && s@ == path@) || !(h matches Some(s) && s@ == hash@))),
    },
{
    match unique_index(rows,unit,read) {
        Ok(None) => return Ok(None),
        Ok(Some(i)) => {
            let row = &rows[i];
            let (p,h) = fields(row);
            assert(fields.ensures((row,),(p,h)));
            if original_field(p,path) && original_field(h,hash) {
                return Ok(Some((i,row)));
            }
        }
        Err(()) => {}
    }
    Err(("conflict","judge report binding".to_string()))
}

/// Scoped evidence requires a digest. Full completions may omit the field, but
/// a present null or non-string is never a match.
pub(crate) fn completion_digest(required:bool, source:Option<Option<&str>>, digest:&str)
    -> (out:Result<(),(&'static str,String)>)
    ensures match out {
        Ok(()) => (!required && source is None) ||
            (source matches Some(Some(s)) && s@ == digest@),
        Err((kind,detail)) => kind@ == "conflict"@ && detail@ == "judgment manifest digest"@ &&
            (required || source is Some) && !(source matches Some(Some(s)) && s@ == digest@),
    },
{
    match source {
        None if !required => Ok(()),
        Some(value) if original_field(value,digest) => Ok(()),
        _ => Err(("conflict","judgment manifest digest".to_string())),
    }
}

#[verifier::prophetic]
pub(crate) open spec fn no_completion<'a,T,F:Fn(&'a T)->Option<&'a T>>(
    judges:&'a [T], read:F, start:int,
) -> bool {
    forall|j:int| start <= j < judges.len() ==>
        read.ensures((&(#[trigger] judges[j]),),None)
}

/// Later judges supersede earlier ones. Check only the selected source.
pub(crate) fn last_completion<'a,T,F,G>(
    judges:&'a [T], digest:&str, read:F, source:G,
) -> (out:Result<Option<(usize,&'a T)>,(&'static str,String)>)
    where F:Fn(&'a T)->Option<&'a T>, G:FnOnce(&'a T)->Option<Option<&'a str>>,
    requires forall|r:&'a T| read.requires((r,)) && source.requires((r,)),
    ensures match out {
        Ok(None) => no_completion(judges,read,0),
        Ok(Some((i,row))) => i < judges.len() && no_completion(judges,read,i+1) &&
            read.ensures((&judges[i as int],),Some(row)) &&
            (source.ensures((row,),None) || exists|s:&str|
                #[trigger] source.ensures((row,),Some(Some(s))) && s@ == digest@),
        Err((kind,detail)) => kind@ == "conflict"@ && detail@ == "judgment manifest digest"@ &&
            exists|i:int,row:&T,value:Option<&str>| 0 <= i < judges.len() &&
                no_completion(judges,read,i+1) && #[trigger] read.ensures((&judges[i],),Some(row)) &&
                #[trigger] source.ensures((row,),Some(value)) &&
                !(value matches Some(s) && s@ == digest@),
    },
{
    let mut end = judges.len();
    while end > 0
        invariant end <= judges.len(), no_completion(judges,read,end as int),
            forall|r:&'a T| read.requires((r,)) && source.requires((r,)),
        decreases end,
    {
        end -= 1;
        let next = read(&judges[end]);
        assert(read.ensures((&judges[end as int],),next));
        if let Some(row) = next {
            let field = source(row);
            assert(source.ensures((row,),field));
            completion_digest(false,field,digest)?;
            return Ok(Some((end,row)));
        }
    }
    Ok(None)
}

pub(crate) type FailureFields<'a> = (Option<&'a str>,Option<&'a str>,Option<&'a str>);

pub(crate) open spec fn failure_hit(scoped:bool, key:&str, fields:FailureFields) -> bool {
    let id = fields.0 matches Some(s) && s@ == key@;
    if scoped { id && (fields.2 matches Some(s) && s@ == "failed"@) }
    else { id || (fields.1 matches Some(s) && s@ == key@) }
}

#[verifier::prophetic]
pub(crate) open spec fn failure_row<'a,T,F:Fn(&'a T)->FailureFields<'a>>(
    row:&'a T, read:F, scoped:bool, key:&str, hit:bool,
) -> bool {
    exists|fields:FailureFields| #[trigger] read.ensures((row,),fields) &&
        hit == failure_hit(scoped,key,fields)
}

#[verifier::prophetic]
pub(crate) open spec fn failure_prefix<'a,T,F:Fn(&'a T)->FailureFields<'a>>(
    rows:&'a [T], read:F, scoped:bool, key:&str, end:int,
) -> bool {
    forall|j:int| 0 <= j < end ==> failure_row(&(#[trigger] rows[j]),read,scoped,key,false)
}

#[verifier::prophetic]
pub(crate) open spec fn failure_search<'a,T,F:Fn(&'a T)->FailureFields<'a>>(
    rows:&'a [T], read:F, scoped:bool, key:&str, out:Option<&str>,
) -> bool {
    match out {
        Some(left) => left == key && failure_prefix(rows,read,scoped,key,rows.len() as int),
        None => exists|i:int| 0 <= i < rows.len() &&
            #[trigger] failure_prefix(rows,read,scoped,key,i) &&
            failure_row(&rows[i],read,scoped,key,true),
    }
}

/// Carry only a still-unmatched filter into the selected units.
pub(crate) fn pending_failure<'a,'k,T,F:Fn(&'a T)->FailureFields<'a>>(
    filter:Option<&'k str>, scoped:bool, findings:&'a [T], results:&'a [T], read:F,
) -> (out:Option<&'k str>)
    requires forall|r:&'a T| read.requires((r,)),
    ensures match filter {
        None => out is None,
        Some(key) => failure_search(if scoped { results } else { findings },read,scoped,key,out),
    },
{
    let key = match filter { Some(key) => key, None => return None };
    let rows = if scoped { results } else { findings };
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), failure_prefix(rows,read,scoped,key,i as int),
            filter == Some(key), rows == (if scoped { results } else { findings }),
            forall|r:&'a T| read.requires((r,)),
        decreases rows.len()-i,
    {
        let fields = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),fields));
        let id = original_field(fields.0,key);
        let hit = if scoped { id && original_field(fields.2,"failed") }
            else { id || original_field(fields.1,key) };
        if hit {
            assert(failure_row(&rows[i as int],read,scoped,key,true));
            assert(failure_search(rows,read,scoped,key,None));
            return None;
        }
        assert(failure_row(&rows[i as int],read,scoped,key,false));
        i += 1;
    }
    Some(key)
}

pub(crate) fn after_operation<'a>(pending:Option<&'a str>, op:Option<&str>, status:Option<&str>)
    -> (left:Option<&'a str>)
    ensures left == if (pending matches Some(key) && op matches Some(name) && name@ == key@)
        && !(status matches Some(s) && s@ == "passed"@) { None } else { pending },
{
    match pending {
        Some(key) if original_field(op,key) && !original_field(status,"passed") => None,
        _ => pending,
    }
}

pub(crate) fn trace_result<T>(unit:Option<&str>, job:Option<u64>, units:&[T], pending:Option<&str>)
    -> (out:Result<(),(&'static str,String)>)
    ensures ({
        let missing = (unit is Some || job is Some) && units.len() == 0;
        match out {
            Ok(()) => !missing && pending is None,
            Err((kind,detail)) => kind@ == "missing"@ && if missing {
                detail@ == "requested unit or job"@
            } else { pending is Some && detail@ == "failure_id"@ },
        }
    }),
{
    if (unit.is_some() || job.is_some()) && units.is_empty() {
        Err(("missing","requested unit or job".to_string()))
    } else if pending.is_some() {
        Err(("missing","failure_id".to_string()))
    } else {
        Ok(())
    }
}

pub fn replace_status(resolved:bool, conflict:bool) -> (replace:bool)
    ensures replace == (resolved || conflict),
{ resolved || conflict }

#[verifier::prophetic]
pub(crate) open spec fn page_prefix<P,F:Fn(usize)->Option<P>>(get:F,rows:Seq<P>) -> bool {
    forall|j:int| 0 <= j < rows.len() ==> get.ensures((j as usize,),Some(#[trigger] rows[j]))
}

/// A missing list on any page invalidates the search, even after an earlier hit.
pub(crate) fn required_pages<P,F:Fn(usize)->Option<P>>(count:usize, get:F)
    -> (out:Result<Vec<P>,usize>)
    requires forall|i:usize| i < count ==> #[trigger] get.requires((i,)),
    ensures match out {
        Ok(rows) => rows@.len() == count && page_prefix(get,rows@),
        Err(i) => i < count && get.ensures((i,),None) &&
            exists|rows:Seq<P>| rows.len()==i && #[trigger] page_prefix(get,rows),
    },
{
    let mut rows = Vec::with_capacity(count);
    let mut i = 0;
    while i < count
        invariant i <= count, rows@.len() == i,
            forall|j:usize| j < count ==> #[trigger] get.requires((j,)),
            page_prefix(get,rows@),
        decreases count-i,
    {
        let next = get(i);
        assert(get.ensures((i,),next));
        let page = match next {
            Some(p) => p,
            None => {
                assert(page_prefix(get,rows@));
                return Err(i);
            },
        };
        rows.push(page);
        i += 1;
    }
    Ok(rows)
}

pub(crate) fn api_args(repo:&str,path:&str,paginate:bool) -> (args:Vec<String>)
    ensures args@.len() == if paginate { 4int } else { 2int },
        args@[0]@ == "api"@,
        args@[1]@ == "repos/"@ + repo@ + "/actions/"@ + path@,
        paginate ==> args@[2]@ == "--paginate"@ && args@[3]@ == "--slurp"@,
{
    let mut url = "repos/".to_string();
    url.push_str(repo);
    url.push_str("/actions/");
    url.push_str(path);
    let mut args = Vec::new();
    args.push("api".to_string());
    args.push(url);
    if paginate {
        args.push("--paginate".to_string());
        args.push("--slurp".to_string());
    }
    args
}

/// Parse only the bytes actually returned. Preserve their identity for file digests.
pub(crate) fn decoded<B,V,F:FnOnce(&B)->Result<V,String>>(
    bytes:Result<B,String>, parse:F,
) -> (out:Result<(V,B),(&'static str,String)>)
    requires bytes is Ok ==> parse.requires((&(bytes->Ok_0),)),
    ensures match bytes {
        Err(e) => out is Err && (out->Err_0).0@ == "transport"@ && (out->Err_0).1 == e,
        Ok(raw) => match out {
            Err((kind,e)) => kind@ == "conflict"@ && parse.ensures((&raw,),Err(e)),
            Ok((value,original)) => original == raw && parse.ensures((&raw,),Ok(value)),
        }
    },
{
    let raw = match bytes { Err(e) => return Err(("transport",e)), Ok(v) => v };
    let reply = parse(&raw);
    assert(parse.ensures((&raw,),reply));
    match reply {
        Err(e) => Err(("conflict",e)),
        Ok(v) => Ok((v,raw)),
    }
}

/// Read once. Only a valid document gets a digest, computed over the exact parser input.
pub(crate) fn retained_json<B,V,R,P,H>(file:bool, name:&str, read:R, parse:P, digest:H)
    -> (out:Result<(V,String),(&'static str,String)>)
    where R:FnOnce()->Result<B,String>, P:FnOnce(&B)->Result<V,String>, H:FnOnce(&B)->String,
    requires file ==> read.requires(()),
        forall|raw:B| parse.requires((&raw,)) && digest.requires((&raw,)),
    ensures if !file {
        out is Err && (out->Err_0).0@ == "missing"@ && (out->Err_0).1@ == name@
    } else {
        match out {
            Ok((value,sha)) => exists|raw:B| #[trigger] read.ensures((),Ok(raw)) &&
                parse.ensures((&raw,),Ok(value)) && digest.ensures((&raw,),sha),
            Err((kind,e)) => (kind@ == "transport"@ && read.ensures((),Err(e))) ||
                (kind@ == "conflict"@ && exists|raw:B| #[trigger] read.ensures((),Ok(raw)) &&
                    parse.ensures((&raw,),Err(e))),
        }
    },
{
    if !file { return Err(("missing",name.to_string())); }
    let bytes = read();
    assert(read.ensures((),bytes));
    match decoded(bytes,parse) {
        Err(reason) => Err(reason),
        Ok((value,raw)) => {
            let sha = digest(&raw);
            assert(digest.ensures((&raw,),sha));
            Ok((value,sha))
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Request {
    pub repository: String,
    pub run_id: u64,
    pub attempt: u64,
    pub unit: Option<String>,
    pub job_id: Option<u64>,
    pub failure_id: Option<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub verify_originals: bool,
}

#[verifier::prophetic]
pub(crate) open spec fn checked_segment<'a,V:Fn(&'a str)->bool>(text:&'a str, valid:V, ok:bool) -> bool {
    exists|id:bool| #[trigger] valid.ensures((text,),id) &&
        ok == (id && text@ != "."@ && text@ != ".."@)
}

/// The identifier policy is shared with units::valid_id in the literals root.
pub(crate) fn segment<'a,V:Fn(&'a str)->bool>(text:&'a str, valid:&V) -> (ok:bool)
    requires valid.requires((text,)),
    ensures checked_segment(text,*valid,ok),
{
    let id = valid(text);
    assert(valid.ensures((text,),id));
    id && text != "." && text != ".."
}

pub(crate) open spec fn permitted(req:&Request, repo:bool, unit:bool) -> bool {
    repo && unit && req.run_id > 0 && req.attempt > 0 && req.job_id != Some(0u64)
        && (req.failure_id is None || req.failure_id.unwrap()@.len() > 0)
}

/// The splitter supplies the first slash. The identifier policy also excludes any further slash.
#[verifier::prophetic]
pub(crate) open spec fn admitted<'a,S,V>(req:&'a Request, split:S, valid:V, ok:bool) -> bool
    where S:FnOnce(&'a String)->Option<(&'a str,&'a str)>, V:Fn(&'a str)->bool,
{
    exists|parts:Option<(&'a str,&'a str)>, repo:bool, unit:bool|
        #[trigger] split.ensures((&req.repository,),parts) &&
        (match parts {
            None => !repo,
            Some((owner,name)) =>
                (checked_segment(owner,valid,false) && !repo) ||
                (checked_segment(owner,valid,true) && checked_segment(name,valid,repo)),
        }) &&
        (match req.unit {
            None => unit,
            Some(u) => exists|s:&str| s@ == u@ && #[trigger] checked_segment(s,valid,unit),
        }) &&
        ok == #[trigger] permitted(req,repo,unit)
}

pub(crate) struct Answer<'a,T> {
    pub schema: &'static str,
    pub repository: &'a str,
    pub run_id: u64,
    pub attempt: u64,
    pub trace: Trace<T>,
}

pub(crate) type Located<T> = (Trace<T>,Result<(),Fault>);

/// The response keeps the request identity and the evidence returned even on a terminal fault.
#[verifier::prophetic]
pub(crate) open spec fn delivered<T,E:FnOnce(&'static str,String)->T>(
    req:&Request, located:Located<T>, encode:E, answer:Answer<T>,
) -> bool {
    let (prior,result) = located;
    &&& answer.schema@ == "chrono-ci-trace/v1"@
    &&& answer.repository@ == req.repository@
    &&& answer.run_id == req.run_id && answer.attempt == req.attempt
    &&& answer.trace.evidence == prior.evidence
    &&& match result {
        Ok(()) => answer.trace == prior,
        Err((kind,detail)) => answer.trace.status == kind && exists|row:T|
            #[trigger] encode.ensures((kind,detail),row) &&
            answer.trace.diagnostics@ == prior.diagnostics@.push(row),
    }
}

/// Only the checked request can reach the reader, including its filters and verification mode.
pub(crate) fn lookup<'a,T,S,V,F,E>(req:&'a Request, split:S, valid:V, read:F, encode:E)
    -> (out:Result<Answer<'a,T>,&'static str>)
    where S:FnOnce(&'a String)->Option<(&'a str,&'a str)>, V:Fn(&'a str)->bool,
        F:FnOnce(&'a Request)->Located<T>, E:FnOnce(&'static str,String)->T,
    requires split.requires((&req.repository,)),
        forall|s:&'a str| valid.requires((s,)),
        admitted(req,split,valid,true) ==> read.requires((req,)),
        forall|prior:Trace<T>,fault:Fault| admitted(req,split,valid,true) &&
            #[trigger] read.ensures((req,),(prior,Err(fault))) ==> encode.requires(fault),
    ensures admitted(req,split,valid,out.is_ok()),
        out is Ok ==> exists|located:Located<T>| #[trigger] read.ensures((req,),located) &&
            delivered(req,located,encode,out->Ok_0),
        out is Err ==> (out->Err_0)@ == "invalid run identity"@,
{
    let parts = split(&req.repository);
    assert(split.ensures((&req.repository,),parts));
    let repo = match parts {
        None => false,
        Some((owner,name)) => segment(owner,&valid) && segment(name,&valid),
    };
    let unit = match &req.unit {
        None => true,
        Some(u) => {
            let s = u.as_str();
            let ok = segment(s,&valid);
            assert(exists|t:&str| t@ == u@ && #[trigger] checked_segment(t,valid,ok));
            ok
        },
    };
    assert(admitted(req,split,valid,permitted(req,repo,unit)));
    if !repo || !unit || req.run_id == 0 || req.attempt == 0 || req.job_id == Some(0) ||
        matches!(&req.failure_id,Some(id) if id.is_empty()) {
        return Err("invalid run identity");
    }
    let located = read(req);
    assert(read.ensures((req,),located));
    let (mut trace,result) = located;
    // A terminal fault always wins, even after a producer conflict.
    if let Err((kind,detail)) = result {
        trace.status = kind;
        let row = encode(kind,detail);
        assert(encode.ensures((kind,detail),row));
        trace.diagnostics.push(row);
    }
    let answer = Answer { schema:"chrono-ci-trace/v1", repository:req.repository.as_str(),
        run_id:req.run_id, attempt:req.attempt, trace };
    assert(delivered(req,located,encode,answer));
    Ok(answer)
}

pub(crate) type Fault = (&'static str,String);

/// Evidence and earlier diagnostics survive an unsuccessful lookup.
pub(crate) struct Trace<V> {
    pub evidence: V,
    pub status: &'static str,
    pub diagnostics: Vec<V>,
}

impl<V> Trace<V> {
    pub(crate) fn new(evidence:V) -> (out:Self)
        ensures out.evidence == evidence, out.status@ == "resolved"@, out.diagnostics@ == Seq::<V>::empty(),
    {
        Trace { evidence, status:"resolved", diagnostics:Vec::new() }
    }

    /// The same row describes the unit gap and the next diagnostic in the trace.
    pub(crate) fn gap<F:FnOnce(&'static str,String)->V>(
        &mut self, gap:Option<Gap<Fault>>, encode:F,
    ) -> (row:Option<&V>)
        requires forall|reason:Fault| #[trigger] producer_fault(gap,reason) ==> encode.requires(reason),
        ensures match gap {
            None => row is None && *final(self) == *old(self),
            Some(_) => row is Some && final(self).evidence == old(self).evidence &&
                final(self).diagnostics@ == old(self).diagnostics@.push(*row.unwrap()) &&
                exists|reason:Fault| #[trigger] producer_fault(gap,reason) &&
                    encode.ensures(reason,*row.unwrap()) &&
                    final(self).status == if old(self).status@ == "resolved"@ || reason.0@ == "conflict"@ {
                        reason.0
                    } else { old(self).status },
        },
    {
        let (kind,detail) = match gap {
            None => return None,
            Some(Gap::Unavailable(reason)) => reason,
            Some(Gap::Mismatch) => ("conflict","producer check.json digest".to_string()),
        };
        assert(producer_fault(gap,(kind,detail)));
        let diagnostic = encode(kind,detail);
        assert(encode.ensures((kind,detail),diagnostic));
        self.diagnostics.push(diagnostic);
        if replace_status(self.status == "resolved",kind == "conflict") {
            self.status = kind;
        }
        self.diagnostics.last()
    }
}

pub(crate) open spec fn producer_fault(gap:Option<Gap<Fault>>, reason:Fault) -> bool {
    match gap {
        None => false,
        Some(Gap::Unavailable(e)) => reason == e,
        Some(Gap::Mismatch) => reason.0@ == "conflict"@ && reason.1@ == "producer check.json digest"@,
    }
}

/// Only the current artifact listing and independent read can supply these fields.
pub(crate) fn from_gather(key:&str) -> (keep:bool)
    ensures keep == (key@ != "artifact_id"@ && key@ != "original_report_sha256"@ &&
        key@ != "report_bytes_equal"@ && key@ != "original_gap"@),
{
    key != "artifact_id" && key != "original_report_sha256" &&
        key != "report_bytes_equal" && key != "original_gap"
}

/// All downloads, including the original producer's, are bound to this exact request.
pub(crate) fn download_args(repo:&str, run:&str, name:&str, directory:&str) -> (args:[String;9])
    ensures args[0]@ == "run"@ && args[1]@ == "download"@ && args[2]@ == run@ &&
        args[3]@ == "--repo"@ && args[4]@ == repo@ && args[5]@ == "--name"@ &&
        args[6]@ == name@ && args[7]@ == "--dir"@ && args[8]@ == directory@,
{
    ["run".to_string(), "download".to_string(), run.to_string(), "--repo".to_string(),
        repo.to_string(), "--name".to_string(), name.to_string(), "--dir".to_string(), directory.to_string()]
}

/// An absent report has no digest. A failed read preserves the transport diagnostic.
pub(crate) fn report_identity<F:FnOnce()->Result<(String,u64),String>>(file:bool, read:F)
    -> (out:Result<(String,u64),(&'static str,String)>)
    requires file ==> read.requires(()),
    ensures
        !file ==> out is Err && (out->Err_0).0@ == "missing"@ && (out->Err_0).1@ == "producer check.json"@,
        file && out is Err ==> (out->Err_0).0@ == "transport"@ && read.ensures((),Err((out->Err_0).1)),
        out is Ok ==> file && read.ensures((),Ok(out->Ok_0)),
{
    if !file { return Err(("missing","producer check.json".to_string())); }
    let identity = read();
    assert(read.ensures((),identity));
    match identity {
        Ok(pair) => Ok(pair),
        Err(e) => Err(("transport",e)),
    }
}

pub(crate) enum Gap<E> { Unavailable(E), Mismatch }

pub(crate) struct Original<A,E> {
    pub archive: Option<A>,
    pub comparison: Option<(String,bool)>,
    pub gap: Option<Gap<E>>,
}

/// Locate the archive even for a metadata-only request. Compare only a fresh digest.
pub(crate) fn observe_original<A,E,F:FnOnce()->Result<String,E>>(
    archive:Result<A,E>, verify:bool, collected:&str, read:F,
) -> (out:Original<A,E>)
    requires archive is Ok && verify ==> read.requires(()),
    ensures match archive {
        Err(e) => out.archive is None && out.comparison is None && out.gap == Some(Gap::Unavailable(e)),
        Ok(row) => out.archive == Some(row) && if !verify {
            out.comparison is None && out.gap is None
        } else {
            match out.comparison {
                None => exists|e:E| #[trigger] read.ensures((),Err(e)) && out.gap == Some(Gap::Unavailable(e)),
                Some((digest,same)) => read.ensures((),Ok(digest)) && same == (digest@ == collected@) &&
                    out.gap == if same { None } else { Some(Gap::Mismatch) },
            }
        },
    },
{
    let row = match archive {
        Err(e) => return Original { archive:None, comparison:None, gap:Some(Gap::Unavailable(e)) },
        Ok(row) => row,
    };
    if !verify { return Original { archive:Some(row), comparison:None, gap:None }; }
    let result = read();
    assert(read.ensures((),result));
    match result {
        Err(e) => {
            assert(read.ensures((),Err(e)));
            Original { archive:Some(row), comparison:None, gap:Some(Gap::Unavailable(e)) }
        },
        Ok(digest) => {
            let same = original_field(Some(digest.as_str()),collected);
            Original { archive:Some(row), comparison:Some((digest,same)),
                gap:if same { None } else { Some(Gap::Mismatch) } }
        },
    }
}

pub fn requested(unit_matches:bool, expected:Option<u64>, job:u64) -> (take:bool)
    ensures take == (unit_matches && (expected.is_none() || expected == Some(job))),
{ unit_matches && (expected.is_none() || expected == Some(job)) }

pub fn ordered(producer:u64, latest:u64, collection:u64) -> (ok:bool)
    ensures ok == (0 < producer <= latest <= collection),
{
    producer > 0 && producer <= latest && latest <= collection
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::dispatch;
#[cfg(not(verus_keep_ghost))]
pub use native::query;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Fault, Request, Trace, ordered};
    use crate::gather::ArtifactPage;
    use crate::verified_download::{artifact_match, trace_artifact};
    use crate::{files, observed, units};
    use serde_json::{Value, json};
    use std::{collections::BTreeSet, fs, io::Read, path::Path, time::Duration};

    type Result<T> = std::result::Result<T, Fault>;
    type ReadGh<'a> = dyn FnMut(&[String]) -> std::result::Result<Vec<u8>, String> + 'a;
    // verus-boundary a25dc6d5c549673bd7c5c0817ce484fb8fc723b53d698e09a3c35bb3c36d7eb9 Encodes the missing evidence diagnostic.
    fn missing(what: &str) -> Fault {
        ("missing", what.into())
    }
    // verus-boundary c94fd126d9d604f3eee578dd4a1f129aacb8b8041782b6b601f420665ce15711 Encodes the conflicting evidence diagnostic.
    fn conflict(what: &str) -> Fault {
        ("conflict", what.into())
    }

    // verus-boundary 3f70947b1e469450e34de12d15f94e3062af7a8869561dfa84eb6a2b1027ed53 Projects safe file type, read, JSON parsing and raw digest operations into retained_json.
    fn document(root: &Path, name: &str) -> Result<(Value, String)> {
        let path = files::no_symlink_parents(root, name).map_err(|e| conflict(&e))?;
        super::retained_json(
            path.is_file(),
            name,
            || fs::read(path).map_err(|e| format!("{name}: {e}")),
            |raw| crate::codec::json(raw).map_err(|e| format!("{name}: {e}")),
            |raw| files::sha256(raw),
        )
    }

    // verus-boundary 8dcc48a0a4702f662f6597ba668fbf7687d36fc42988b74bd6bab933a74adc53 Supplies JSON identity fields at the coordinates chosen by artifact_match to trace_artifact.
    fn artifact<'a>(pages: &[ArtifactPage<'a>], name: &str, run: u64) -> Result<Option<&'a Value>> {
        trace_artifact(artifact_match(pages, name), |page, row| {
            let entry = &pages[page].0[row];
            (
                entry,
                entry["workflow_run"]["id"] == run,
                entry["id"].as_u64(),
                entry["expired"] == false,
            )
        })
        .map_err(|kind| (kind, name.to_owned()))
    }

    // verus-boundary 75c9195852b098dbb43ce2bbf5d7223fdf7cd78353e158979572cd8a8d8c3631 Invokes the injected reader with api_args and maps decoded errors to endpoint diagnostics.
    fn api(read: &mut ReadGh<'_>, repo: &str, path: &str, paginate: bool) -> Result<Value> {
        let args = super::api_args(repo, path, paginate);
        super::decoded(read(&args), |raw| crate::codec::json(raw))
            .map(|(value, _)| value)
            .map_err(|(kind, e)| (kind, format!("{path}: {e}")))
    }

    type Process<'a> = dyn FnMut(&Value) -> std::result::Result<Value, String> + 'a;

    // verus-boundary f2d304c17d39ed5b62f150caf8007b33203a589fa4a30e487c7f8ef355b20cea Projects the file type and file_identity into report_identity and returns its digest.
    fn producer_digest(read: &mut ReadGh<'_>, repo: &str, run: u64, name: &str) -> Result<String> {
        let dir = download(read, repo, run, name)?;
        let path = files::no_symlink_parents(dir.path(), "check.json").map_err(|e| conflict(&e))?;
        super::report_identity(path.is_file(), || files::file_identity(&path)).map(|(sha, _)| sha)
    }

    // verus-boundary c191bbae3bcc7652d7d24126802ca12e15c91e35d113a9d48fd3bd6de9653b86 Provides a fresh native directory and decimal run number to download_args and invokes the injected gh reader.
    fn download(
        read: &mut ReadGh<'_>,
        repo: &str,
        run: u64,
        name: &str,
    ) -> Result<tempfile::TempDir> {
        let temp = tempfile::tempdir().map_err(|e| ("transport", e.to_string()))?;
        let dir = temp
            .path()
            .to_str()
            .ok_or_else(|| conflict("non-UTF8 temporary directory"))?;
        let args = super::download_args(repo, &run.to_string(), name, dir);
        read(&args).map_err(|e| ("transport", e))?;
        Ok(temp)
    }

    // verus-boundary 03f907a1c840bf3245f8fefa9b9a3693162c9e627c9d1fbaf28bb8872b0ffcb1 Projects workflow YAML and job times after required_pages validates every job list.
    fn single(
        request: &Request,
        read: &mut ReadGh<'_>,
        project: &mut Process<'_>,
        artifacts: &[ArtifactPage<'_>],
        out: &mut Value,
    ) -> Result<()> {
        let (repo, run, attempt) = (&request.repository, request.run_id, request.attempt);
        let endpoint = format!("runs/{run}/attempts/{attempt}");
        let meta = api(read, repo, &endpoint, false)?;
        if meta["id"] != run
            || meta["run_attempt"] != attempt
            || meta["repository"]["full_name"] != *repo
        {
            return Err(conflict("workflow identity"));
        }
        let head = meta["head_sha"]
            .as_str()
            .filter(|s| s.len() == 40 && s.bytes().all(|v| v.is_ascii_hexdigit()))
            .ok_or_else(|| missing("workflow revision"))?;
        let path = meta["path"]
            .as_str()
            .filter(|s| {
                s.starts_with(".github/workflows/")
                    && s.split('/').count() == 3
                    && units::valid_id(s.split('/').next_back().unwrap_or(""))
            })
            .ok_or_else(|| conflict("workflow path"))?;
        let workflow = read(&[
            "api".into(),
            format!("repos/{repo}/contents/{path}?ref={head}"),
            "-H".into(),
            "Accept: application/vnd.github.raw+json".into(),
        ])
        .map_err(|e| ("transport", e))?;
        let spec: Value =
            serde_yaml_ng::from_slice(&workflow).map_err(|e| conflict(&e.to_string()))?;
        let mut declared = None;
        for (id, job) in spec["jobs"]
            .as_object()
            .ok_or_else(|| missing("workflow jobs"))?
        {
            for step in job["steps"].as_array().into_iter().flatten() {
                let Some(action) = step["uses"]
                    .as_str()
                    .filter(|s| s.starts_with("actions/upload-artifact@"))
                else {
                    continue;
                };
                let Some(name) = step["with"]["name"].as_str() else {
                    continue;
                };
                let name = name
                    .replace("${{ github.run_id }}", &run.to_string())
                    .replace("${{ github.run_attempt }}", &attempt.to_string());
                if !units::valid_id(&name) {
                    continue;
                }
                let paths = step["with"]["path"].as_str().unwrap_or("");
                if !paths.lines().any(|line| {
                    matches!(
                        line.trim(),
                        ".chrono-harness/state/check.json" | ".chrono-harness/state/collection/"
                    )
                }) {
                    continue;
                }
                let job_name = job["name"].as_str().unwrap_or(id);
                let step_name = step["name"]
                    .as_str()
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("Run {action}"));
                if declared.replace((name, job_name, step_name)).is_some() {
                    return Err(conflict("multiple standalone uploads"));
                }
            }
        }
        let (name, job_name, step) =
            declared.ok_or_else(|| missing("registered standalone report"))?;
        let source = artifact(artifacts, &name, run)?.ok_or_else(|| missing(&name))?;
        let created = source["created_at"]
            .as_str()
            .ok_or_else(|| missing("archive creation time"))?;
        if source["workflow_run"]["head_sha"] != head {
            return Err(conflict("archive revision"));
        }
        let jobs = api(read, repo, &format!("{endpoint}/jobs?per_page=100"), true)?;
        let pages = jobs.as_array().ok_or_else(|| conflict("job pages"))?;
        let rows = super::required_pages(pages.len(), |i| pages[i]["jobs"].as_array())
            .map_err(|_| conflict("job list"))?;
        let mut found = rows.into_iter().flatten().filter(|j| {
            j["name"] == job_name
                && j["run_id"] == run
                && j["run_attempt"] == attempt
                && j["head_sha"] == head
                && j["steps"].as_array().into_iter().flatten().any(|s| {
                    s["name"] == step
                        && s["conclusion"] == "success"
                        && s["started_at"].as_str().is_some_and(|t| t <= created)
                        && j["completed_at"].as_str().is_some_and(|t| created <= t)
                })
        });
        let job = found
            .next()
            .ok_or_else(|| missing("matching upload job for this attempt"))?;
        if found.next().is_some() {
            return Err(conflict("ambiguous standalone upload job"));
        }
        if request.job_id.is_some_and(|j| job["id"] != j) || request.unit.is_some() {
            return Err(missing("requested unit or job"));
        }
        let dir = download(read, repo, run, &name)?;
        let (doc, digest) = document(dir.path(), "check.json")?;
        let req = &doc["request"];
        let response = &doc["response"];
        let evidence = &response["evidence"];
        if !super::bound_report(
            doc["schema"] == "chrono-check-report/v1",
            req["request_id"].is_string(),
            req["request_id"] == response["request_id"],
            req["candidate"].is_string(),
            req["candidate"] == evidence["candidate"],
            req["base"] == evidence["base"],
        ) {
            return Err(conflict("standalone check identity"));
        }
        out["standalone"] = json!({"artifact":name,"artifact_id":source["id"],"workflow":path,"head_sha":head,"job_id":job["id"],"attempt":attempt,"report":"check.json","report_sha256":digest,"request_id":req["request_id"]});
        out["judgment"] = json!({"candidate":req["candidate"],"base":req["base"],"status":response["status"],"exit_code":doc["judge"]["exit_code"],"results":response["results"]});
        let mut ops = vec![];
        for (index, execution) in evidence["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .enumerate()
        {
            let op = execution["operation"]
                .as_str()
                .ok_or_else(|| missing("operation"))?;
            let receipt = &execution["receipt"];
            let row = operation_result(response, op, receipt)?;
            if request
                .failure_id
                .as_ref()
                .is_some_and(|id| id != op || row["status"] == "passed")
            {
                continue;
            }
            let process = project(&receipt["process"])
                .unwrap_or_else(|gap| json!({"state":"unknown","gap":gap}));
            ops.push(json!({"operation":op,"status":row["status"],"cause":row["cause"],"exit_code":row["exit_code"],"process":process,"receipt":receipt["digest"],"plan":receipt["plan"],"source":format!("check.json#/response/evidence/executed/{index}")}));
        }
        if let Some(id) = &request.failure_id {
            let mut rows = response["results"]
                .as_array()
                .into_iter()
                .flatten()
                .enumerate()
                .filter(|(_, row)| row["id"] == id.as_str() && row["status"] == "failed");
            let (i, row) = rows.next().ok_or_else(|| missing("failure_id"))?;
            if rows.next().is_some() {
                return Err(conflict("ambiguous failure_id"));
            }
            out["judgment"]["failure"] =
                json!({"source":format!("check.json#/response/results/{i}"),"result":row});
        }
        out["operations"] = json!(ops);
        Ok(())
    }

    // verus-boundary ecd2d0f3045ee7541f701d0622e2a0442d41bbe05672881a98018eedc266b0ee Borrow the unfiltered JSON results, each optional ID and the receipt operation for unique_operation.
    fn operation_result<'a>(
        response: &'a Value,
        operation: &str,
        receipt: &Value,
    ) -> Result<&'a Value> {
        super::unique_operation(
            response["results"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            operation,
            receipt["operation"].as_str(),
            |row| row["id"].as_str(),
        )
    }

    // verus-boundary c09f75a7b37a4162c98dbe58917b75d936b81102968bba90821527c71c88bf6b Borrow the JSON protocol and identity fields for scoped_binding before exposing response evidence.
    fn scoped_evidence(doc: &Value) -> Result<&Value> {
        let req = &doc["request"];
        let resp = &doc["response"];
        let evidence = &resp["evidence"];
        super::scoped_binding(
            doc["schema"].as_str().unwrap_or_default(),
            req["protocol"].as_str().unwrap_or_default(),
            resp["protocol"].as_str().unwrap_or_default(),
            req["request_id"].as_str().unwrap_or_default(),
            resp["request_id"].as_str().unwrap_or_default(),
            req["candidate"] == evidence["candidate"],
            req["base"] == evidence["base"],
            req["scope"] == evidence["execution_scope"],
            evidence,
        )
    }

    // verus-boundary d323456ea138b4c96418ca26b06094584782142c46c758280206babe4ff3ae51 Projects ordered JSON rows, completion and failure fields, operation results and producer gaps for trace selection.
    fn locate(
        request: &Request,
        read: &mut ReadGh<'_>,
        project: &mut Process<'_>,
        trace: &mut Trace<Value>,
    ) -> Result<()> {
        let (repo, run, attempt) = (&request.repository, request.run_id, request.attempt);
        let name = format!("chrono-collection-{run}-{attempt}");
        let listing = api(
            read,
            repo,
            &format!("runs/{run}/artifacts?per_page=100"),
            true,
        )?;
        let pages = listing
            .as_array()
            .ok_or_else(|| conflict("artifact pages"))?;
        let artifacts = super::required_pages(pages.len(), |i| {
            pages[i]["artifacts"].as_array().map(|a| ArtifactPage(a))
        })
        .map_err(|_| conflict("artifact list"))?;
        let Some(source) = artifact(&artifacts, &name, run)? else {
            return single(request, read, project, &artifacts, &mut trace.evidence);
        };
        trace.evidence["collection"] = json!({"artifact":name,"id":source["id"],"digest":source["digest"],"gather":"gather.json","check":"check.json"});
        let temp = download(read, repo, run, &name)?;
        let root = temp.path();

        let (gather, gather_sha) = document(root, "gather.json")?;
        let result = &gather["result"];
        if gather["schema"] != "chrono-ci-gather/v1"
            || gather["repository"] != *repo
            || result.get("run_attempt").is_some_and(|v| v != attempt)
        {
            return Err(conflict("gather identity"));
        }
        trace.evidence["collection"]["gather_sha256"] = json!(gather_sha);
        trace.evidence["collection"]["status"] = result["status"].clone();
        if !gather["error"].is_null() {
            trace.evidence["collection"]["error"] = gather["error"].clone();
            if let Some(unit) = gather["error"]
                .as_str()
                .and_then(|s| s.strip_prefix("unit "))
                .and_then(|s| s.split_once(':'))
                .map(|(unit, _)| unit)
                .filter(|u| units::valid_id(u) && request.unit.as_ref().is_none_or(|v| v == u))
            {
                let name = format!("chrono-unit-{unit}-{run}-{attempt}");
                let original = artifact(&artifacts, &name, run)?.ok_or_else(|| missing(&name))?;
                let dir = download(read, repo, run, &name)?;
                let mut ops = vec![];
                let prep = files::no_symlink_parents(dir.path(), "preparation")
                    .map_err(|e| conflict(&e))?;
                for entry in fs::read_dir(prep).map_err(|_| missing("unit preparation"))? {
                    let entry = entry.map_err(|e| ("transport", e.to_string()))?;
                    let file = entry.file_name().to_string_lossy().into_owned();
                    if !file.starts_with("acquisition-") || !file.ends_with(".json") {
                        continue;
                    }
                    let path = format!("preparation/{file}");
                    let (obs, sha) = document(dir.path(), &path)?;
                    if file != format!("acquisition-{sha}.json") {
                        return Err(conflict("acquisition digest"));
                    }
                    let op = &obs["action"]["operation"];
                    if obs["process"]["exit_code"] == 0
                        || request
                            .failure_id
                            .as_ref()
                            .is_some_and(|id| op != id.as_str())
                    {
                        continue;
                    }
                    let process = project(&obs["process"])
                        .unwrap_or_else(|gap| json!({"state":"unknown","gap":gap}));
                    ops.push(json!({"operation":op,"status":"failed","exit_code":obs["process"]["exit_code"],"process":process,"source":path}));
                }
                trace.evidence["units"] = json!([{"unit":unit,"artifact":name,"artifact_id":original["id"],"attempt":attempt,"operations":ops}]);
            }
            return Err(missing("gather.json#/result"));
        }
        let manifest_path = result["manifest_path"]
            .as_str()
            .ok_or_else(|| missing("manifest_path"))?;
        let (prefix, leaf) = manifest_path
            .rsplit_once('/')
            .ok_or_else(|| conflict("manifest_path"))?;
        let (manifest, digest) = document(root, leaf)?;
        if result["manifest_sha256"] != digest {
            return Err(conflict("manifest digest"));
        }
        trace.evidence["manifest"] = json!({"path":manifest_path,"sha256":digest});
        let (check_doc, sha) = document(root, "check.json")?;
        let scoped = manifest["schema"] == "chrono-ci-collection/v1";
        let check = if scoped {
            scoped_evidence(&check_doc)?
        } else {
            &check_doc
        };
        super::collected_check(
            check["execution_scope"]["kind"].as_str(),
            check["execution_scope"]["manifest"].as_str(),
            manifest_path,
            check["candidate"].as_str(),
            check["candidate"] == result["candidate"],
            check["base"] == result["base"],
        )?;
        let verdict = if scoped {
            &check_doc["response"]
        } else {
            check
        };
        let status = verdict["status"]
            .as_str()
            .ok_or_else(|| missing("check.json#/status"))?;
        let (completion_index, completion) = if scoped {
            super::completion_digest(
                true,
                check.get("manifest_sha256").map(Value::as_str),
                &digest,
            )?;
            (0, &Value::Null)
        } else {
            super::last_completion(
                check["judges"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default(),
                &digest,
                |judge| {
                    let row = &judge["response"]["outputs"]["collected_completion"];
                    (!row.is_null()).then_some(row)
                },
                |row| row.get("source_sha256").map(Value::as_str),
            )?
            .unwrap_or((0, &Value::Null))
        };
        trace.evidence["judgment"] = if scoped {
            json!({"status":status,"sha256":sha,"candidate":check["candidate"],"base":check["base"],"exit_code":check_doc["judge"]["exit_code"],"results":verdict["results"],"source":"check.json#/response"})
        } else {
            let mut judgments = vec![];
            for (index, judge) in check["judges"].as_array().into_iter().flatten().enumerate() {
                let response = &judge["response"];
                judgments.push(json!({"judge":judge["id"],"status":response["status"],"source":format!("check.json#/judges/{index}/response"),"error":judge["error"]}));
            }
            json!({"status":status,"sha256":sha,"candidate":check["candidate"],"base":check["base"],"judges":judgments,"completion":completion["status"],"findings":check["findings"],"unresolved":check["unresolved"],"unit_evidence":check["unit_evidence"]})
        };
        let mut pending = super::pending_failure(
            request.failure_id.as_deref(),
            scoped,
            check["findings"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            verdict["results"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            |row| {
                (
                    row["id"].as_str(),
                    row["code"].as_str(),
                    row["status"].as_str(),
                )
            },
        );
        let reports = manifest["reports"]
            .as_array()
            .ok_or_else(|| missing("manifest reports"))?;
        let identities = result["units"]
            .as_array()
            .ok_or_else(|| missing("gather units"))?;
        if identities.len() != reports.len() {
            return Err(conflict("manifest unit count"));
        }
        let mut seen = BTreeSet::new();
        for (index, identity) in identities.iter().enumerate() {
            let unit = identity["unit"]
                .as_str()
                .filter(|s| units::valid_id(s))
                .ok_or_else(|| conflict("unit identity"))?;
            if !seen.insert(unit) || identity["run"] != run {
                return Err(conflict("duplicate unit or run mismatch"));
            }
            let job = identity["job_id"]
                .as_u64()
                .filter(|&id| id > 0)
                .ok_or_else(|| missing("job_id"))?;
            if !super::requested(
                request.unit.as_ref().is_none_or(|s| s == unit),
                request.job_id,
                job,
            ) {
                continue;
            }
            let producer = identity["attempt"]
                .as_u64()
                .ok_or_else(|| missing("producer attempt"))?;
            let latest = if let Some(value) = identity.get("latest_job_attempt") {
                value
                    .as_u64()
                    .ok_or_else(|| conflict("latest_job_attempt"))?
            } else {
                let observed = api(read, repo, &format!("jobs/{job}"), false)?;
                if observed["id"] != job
                    || observed["run_id"] != run
                    || observed["conclusion"] != identity["conclusion"]
                {
                    return Err(conflict("latest job identity"));
                }
                observed["run_attempt"]
                    .as_u64()
                    .ok_or_else(|| missing("latest job attempt"))?
            };
            if !ordered(producer, latest, attempt) {
                return Err(conflict("attempt order"));
            }
            let original = format!("chrono-unit-{unit}-{run}-{producer}");
            if identity.get("artifact").is_some_and(|s| *s != original) {
                return Err(conflict("unit artifact"));
            }
            let artifact = artifact(&artifacts, &original, run)
                .and_then(|row| row.ok_or_else(|| missing(&original)));
            let (report_index, row) =
                super::manifest_report(reports, unit, |r| r["unit"].as_str())?;
            let report_path = row["path"]
                .as_str()
                .ok_or_else(|| conflict("report path"))?;
            let path = report_path
                .strip_prefix(&format!("{prefix}/"))
                .ok_or_else(|| conflict("report path"))?;
            let (unit_doc, hash) = document(root, path)?;
            let report = if scoped {
                scoped_evidence(&unit_doc)?
            } else {
                &unit_doc
            };
            if !super::bound_report(
                row["sha256"] == hash,
                identity.get("report_sha256").is_none_or(|v| *v == hash),
                report["execution_scope"]["kind"] == "unit",
                report["execution_scope"]["unit"] == unit,
                report["candidate"] == check["candidate"],
                report["base"] == check["base"],
            ) {
                return Err(conflict(&format!("{unit} report identity or digest")));
            }
            let mut operations = vec![];
            let (executions, source) = if scoped {
                (&report["executed"], "response/evidence/executed")
            } else {
                (&report["tests"]["executed"], "tests/executed")
            };
            for (i, op) in executions.as_array().into_iter().flatten().enumerate() {
                let result = if scoped {
                    let name = op["operation"]
                        .as_str()
                        .ok_or_else(|| missing("operation"))?;
                    operation_result(&unit_doc["response"], name, &op["receipt"])?
                } else {
                    op
                };
                pending = super::after_operation(
                    pending,
                    op["operation"].as_str(),
                    result["status"].as_str(),
                );
                let process = if op["receipt"]["process"].is_null() {
                    json!({"state":"unknown","gap":"missing"})
                } else {
                    project(&op["receipt"]["process"])
                        .unwrap_or_else(|e| json!({"state":"unknown","gap":e}))
                };
                let mut projected = json!({"operation":op["operation"],"status":result["status"],"error":op["error"],"receipt":op["receipt"]["digest"],"plan":op["receipt"]["plan"],"process":process,"source":format!("{path}#/{source}/{i}")});
                if scoped {
                    projected["cause"] = result["cause"].clone();
                    projected["exit_code"] = result["exit_code"].clone();
                }
                operations.push(projected);
            }
            let mut admission = Value::Null;
            let accepted_reports = if scoped { check } else { completion };
            if let Some((i, admitted)) = super::admitted_report(
                accepted_reports["reports"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default(),
                unit,
                report_path,
                &hash,
                |r| r["unit"].as_str(),
                |r| (r["path"].as_str(), r["sha256"].as_str()),
            )? {
                let source = if scoped {
                    format!("check.json#/response/evidence/reports/{i}")
                } else {
                    format!(
                        "check.json#/judges/{completion_index}/response/outputs/collected_completion/reports/{i}"
                    )
                };
                admission = json!({"status":admitted["status"],"source":source});
            }
            let observed =
                super::observe_original(artifact, request.verify_originals, &hash, || {
                    producer_digest(read, repo, run, &original)
                });
            let mut item = identity.clone();
            item.as_object_mut()
                .ok_or_else(|| conflict("unit identity"))?
                .retain(|key, _| super::from_gather(key));
            item["attempt"] = json!(producer);
            item["latest_job_attempt"] = json!(latest);
            item["artifact"] = json!(original);
            if let Some(artifact) = observed.archive {
                item["artifact_id"] = artifact["id"].clone();
            }
            if let Some((actual, same)) = observed.comparison {
                item["original_report_sha256"] = Value::String(actual);
                item["report_bytes_equal"] = Value::Bool(same);
            }
            if let Some(row) = trace.gap(
                observed.gap,
                |kind, detail| json!({"kind":kind,"detail":detail,"unit":unit,"artifact":original}),
            ) {
                item["original_gap"] = row.clone();
            }
            item["report_sha256"] = json!(hash);
            item["report"] = json!(path);
            item["gather"] = json!(format!("gather.json#/result/units/{index}"));
            item["manifest"] = json!(format!("{leaf}#/reports/{report_index}"));
            if scoped {
                item["status"] = unit_doc["response"]["status"].clone();
                item["inputs"] = json!({"request_id":unit_doc["request"]["request_id"],"source":format!("{path}#/request")});
            } else {
                item["status"] = report["status"].clone();
                item["inputs"] = json!({"identity":report["effective_inputs"]["identity"],"request_digest":report["request_digest"],"source":format!("{path}#/effective_inputs")});
            }
            item["operations"] = json!(operations);
            item["admission"] = admission;
            trace.evidence["units"].as_array_mut().unwrap().push(item);
        }
        super::trace_result(
            request.unit.as_deref(),
            request.job_id,
            trace.evidence["units"].as_array().unwrap(),
            pending,
        )
    }

    // verus-boundary b84832c94fe13c4a78061ca0a08dfbf3fac1cf3c922bf06d94e8662c11737b70 Supplies serde, slash splitting and valid_id to lookup and encodes the trace and ordered diagnostics.
    pub fn query(
        input: &str,
        mut read: impl FnMut(&[String]) -> std::result::Result<Vec<u8>, String>,
        mut project: impl FnMut(&Value) -> std::result::Result<Value, String>,
    ) -> std::result::Result<Value, String> {
        let req: Request = serde_json::from_str(input).map_err(|e| e.to_string())?;
        let answer = super::lookup(
            &req,
            |s| s.split_once('/'),
            units::valid_id,
            |request| {
                let mut trace = Trace::new(json!({
                    "collection":null,"manifest":null,"units":[],"judgment":null
                }));
                let result = locate(request, &mut read, &mut project, &mut trace);
                (trace, result)
            },
            |kind, detail| json!({"kind":kind,"detail":detail}),
        )
        .map_err(str::to_owned)?;
        let mut out = answer.trace.evidence;
        out["schema"] = json!(answer.schema);
        out["repository"] = json!(answer.repository);
        out["run_id"] = json!(answer.run_id);
        out["attempt"] = json!(answer.attempt);
        out["status"] = json!(answer.trace.status);
        out["diagnostics"] = Value::Array(answer.trace.diagnostics);
        Ok(out)
    }

    // verus-boundary 9e40f6feeb03607dbfc1d3fc5b6089c4efaaf372cad1affe05f0b0f64fc9a2e3 Supplies the observed runner result, exit formatter and JSON field projection to trace_output and process_reply.
    fn process_trace(process: &Value) -> std::result::Result<Value, String> {
        let root = Path::new(".");
        let runner = observed::installed(root)?;
        let executable = files::resolve_program(root, "chrono-harness", None)?;
        let (digest, _) = files::file_identity(&executable)?;
        let mut input = serde_json::to_vec(&json!({"operation":"process-trace","process":process}))
            .map_err(|e| e.to_string())?;
        input.push(b'\n');
        let exchange = chrono_bulk::Exchange::new(
            "judge-evidence-v1",
            &input,
            67_108_864,
            65536,
            128 * 1024 * 1024,
            chrono_bulk::MAX_BYTES,
        )?;
        let mut spec = observed::CommandSpec {
            program: executable
                .to_str()
                .ok_or("non-UTF8 runner path")?
                .to_owned(),
            args: vec!["judge-evidence-v1".into()],
            env: std::env::vars().collect(),
            timeout_seconds: 60,
            output_limit_bytes: 65536,
        };
        exchange.configure(&mut spec.env);
        let output = super::trace_output(
            observed::run(
                root,
                &runner,
                &spec,
                exchange.input(&input),
                &digest,
                Duration::from_secs(60),
            ),
            |code, _| format!("judge-evidence-v1 exited {code}"),
        );
        super::process_reply(output.and_then(|wire| exchange.finish(wire)), |bytes| {
            let mut value: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            Ok(value.get_mut("Ok").map(|v| {
                let object = v.is_object();
                (v.take(), object)
            }))
        })
    }

    // verus-boundary aa905e85efc777681c7804afb5f6481be64afff41fa37a97f1d59a1e64e6d361 Supplies the bounded stdin reader, query, observed gh command and exit formatter to trace_request and trace_output.
    pub(crate) fn dispatch() -> std::result::Result<String, String> {
        let peer = chrono_bulk::Receiver::from_env("trace-run-v1", 65536, chrono_bulk::MAX_BYTES)?;
        let mut buffer = String::new();
        let response = super::trace_request(
            |limit| {
                if let Some(peer) = &peer {
                    buffer = String::from_utf8(peer.read(std::io::stdin().lock())?)
                        .map_err(|e| e.to_string())?;
                } else {
                    std::io::stdin()
                        .take(limit)
                        .read_to_string(&mut buffer)
                        .map_err(|e| e.to_string())?;
                }
                Ok(buffer.as_str())
            },
            |input| {
                let root = Path::new(".");
                let mut program = None;
                query(
                    input,
                    |args| {
                        if program.is_none() {
                            let executable = files::resolve_program(root, "gh", None)?;
                            let (digest, _) = files::file_identity(&executable)?;
                            program = Some((executable, digest, observed::installed(root)?));
                        }
                        let (exe, digest, runner) = program.as_ref().unwrap();
                        let spec = observed::CommandSpec {
                            program: exe.to_str().ok_or("non-UTF8 gh path")?.to_string(),
                            args: args.to_vec(),
                            env: std::env::vars()
                                .filter(|(name, _)| name != chrono_bulk::ENV)
                                .collect(),
                            timeout_seconds: 300,
                            output_limit_bytes: 16 * 1024 * 1024,
                        };
                        super::trace_output(
                            observed::run(
                                root,
                                runner,
                                &spec,
                                &[],
                                digest,
                                Duration::from_secs(300),
                            ),
                            |code, stderr| {
                                format!("gh exited {code}: {}", String::from_utf8_lossy(&stderr))
                            },
                        )
                    },
                    process_trace,
                )
                .map(|v| v.to_string())
            },
        )?;
        let Some(peer) = peer else {
            return Ok(response);
        };
        let mut wire = Vec::new();
        peer.write(&mut wire, response.as_bytes())?;
        String::from_utf8(wire).map_err(|e| e.to_string())
    }
}
