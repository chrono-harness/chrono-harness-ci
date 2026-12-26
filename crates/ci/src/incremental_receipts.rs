//! Verify both provenance and successful completion of every scheduled CI unit.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    codec, full_oid, gating::digest_text, identifier_byte, object_id, optional_text_is,
    selected_jobs::declared_entries, text_is, units,
};
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec, units,
    verified_literals::{full_oid, text_is},
};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// Missing or empty receipts are left for the exact set comparison. A failed job
/// cannot contribute a nonempty receipt, even if its recorded exit code is zero.
pub fn supplied_receipt<'a>(raw:&'a str,success:bool) -> (selected:Result<Option<&'a str>,()>)
    ensures selected == if raw@ == ""@ { Ok(None) } else if success { Ok(Some(raw)) } else { Err(()) },
{
    if raw == "" { Ok(None) } else if success { Ok(Some(raw)) } else { Err(()) }
}

pub fn binding(base:bool, candidate:bool, digest:bool, run:Option<u64>, attempt:Option<u64>) -> (ok:bool)
    ensures ok == (base && candidate && digest && run is Some && run.unwrap() > 0 &&
        attempt is Some && attempt.unwrap() > 0),
{
    match (run,attempt) { (Some(r),Some(a)) => base && candidate && digest && r > 0 && a > 0, _ => false }
}

pub(crate) fn equal_bytes(expected: &[u8], observed: &[u8]) -> (equal: bool)
    ensures equal == (expected@ == observed@),
{
    if expected.len() != observed.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len(), expected.len() == observed.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j]) == observed@[j],
        decreases expected.len() - i,
    {
        if expected[i] != observed[i] { return false; }
        i += 1;
    }
    assert(expected@ =~= observed@);
    true
}

/// The adapter encodes (base, head, plan digest, run/attempt, unit) for each row.
/// The expected rows are distinct in unit order. Each observation carries its exit code.
pub fn required_passes(expected: &[Vec<u8>], observed: &[(Vec<u8>, i32)]) -> (accepted: bool)
    ensures accepted == (expected.len() == observed.len() &&
        forall|i: int| 0 <= i < expected.len() ==> (#[trigger] expected@[i])@ == observed@[i].0@
            && observed@[i].1 == 0),
{
    if expected.len() != observed.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len(), expected.len() == observed.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j])@ == observed@[j].0@
                && observed@[j].1 == 0,
        decreases expected.len() - i,
    {
        if !equal_bytes(&expected[i], &observed[i].0) || observed[i].1 != 0 {
            return false;
        }
        assert forall|j: int| 0 <= j < i + 1 implies
            (#[trigger] expected@[j])@ == observed@[j].0@ && observed@[j].1 == 0 by {
            if j != i { assert(0 <= j < i); }
        }
        i += 1;
    }
    true
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize, serde::Serialize), serde(deny_unknown_fields))]
pub(crate) struct Binding {
    pub(crate) base: String,
    pub(crate) candidate: String,
    pub(crate) plan: String,
    pub(crate) run: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize, serde::Serialize), serde(deny_unknown_fields))]
pub(crate) struct Receipt {
    pub(crate) binding: Binding,
    pub(crate) unit: String,
    pub(crate) exit_code: i32,
}

/// Parse only canonical positive run IDs and attempts.
pub(crate) open spec fn decimal(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { 10 * decimal(s.drop_last()) + s.last() - 48 }
}

pub(crate) open spec fn positive(s: Seq<u8>) -> bool {
    &&& s.len() > 0
    &&& s[0] != 48
    &&& forall|i:int| 0 <= i < s.len() ==> 48 <= #[trigger] s[i] <= 57
    &&& 0 < decimal(s) <= u64::MAX
}

fn number(s: &[u8]) -> (parsed: Option<u64>)
    ensures parsed is Some <==> positive(s@),
        parsed is Some ==> parsed.unwrap() as int == decimal(s@),
{
    if s.is_empty() || s[0] == b'0' { return None; }
    let mut i = 0;
    let mut value = 0u128;
    while i < s.len()
        invariant i <= s.len(), s[0] != 48, s.len() > 0,
            value <= u64::MAX as u128 ==> value as int == decimal(s@.take(i as int)),
            value > u64::MAX as u128 ==> decimal(s@.take(i as int)) > u64::MAX,
            forall|j:int| 0 <= j < i ==> 48 <= #[trigger] s@[j] <= 57,
        decreases s.len() - i,
    {
        let b = s[i];
        if b < b'0' || b > b'9' { assert(!positive(s@)); return None; }
        let ghost next = s@.take(i+1);
        assert(next.drop_last() =~= s@.take(i as int));
        assert(next.last() == b);
        if value <= u64::MAX as u128 { value = 10 * value + (b - b'0') as u128; }
        assert(decimal(next) == decimal(s@.take(i as int)) * 10 + b - 48);
        i += 1;
    }
    assert(s@.take(i as int) =~= s@);
    if value == 0 || value > u64::MAX as u128 { None } else { Some(value as u64) }
}

pub(crate) open spec fn first_dash(s: Seq<u8>, i:int) -> bool {
    0 <= i <= s.len() && (i == s.len() || s[i] == 45)
        && forall|j:int| 0 <= j < i ==> #[trigger] s[j] != 45
}

pub(crate) open spec fn binding_error(b:&Binding) -> Option<&'static str> {
    let s = vstd::utf8::encode_utf8(b.run@);
    let i = choose|i:int| first_dash(s,i);
    if i == s.len() { Some("expected a run ID and attempt") }
    else if object_id(vstd::utf8::encode_utf8(b.base@)) && object_id(vstd::utf8::encode_utf8(b.candidate@))
        && digest_text(b.plan@) && positive(s.take(i)) && positive(s.skip(i+1)) { None }
    else { Some("invalid CI receipt binding") }
}

impl Binding {
    pub(crate) fn validate(&self) -> (out: Result<(),&'static str>)
        ensures out == match binding_error(self) { Some(e) => Err(e), None => Ok(()) },
    {
        let s = self.run.as_str().as_bytes();
        let mut i = 0;
        while i < s.len() && s[i] != b'-'
            invariant i <= s.len(), forall|j:int| 0 <= j < i ==> #[trigger] s@[j] != 45,
            decreases s.len() - i,
        { i += 1; }
        proof {
            assert(first_dash(s@,i as int));
            let k = choose|k:int| first_dash(s@,k);
            assert(k == i);
        }
        if i == s.len() { return Err("expected a run ID and attempt"); }
        let run = number(s.split_at(i).0);
        let attempt = number(s.split_at(i+1).1);
        if binding(full_oid(self.base.as_str()), full_oid(self.candidate.as_str()),
            codec::is_digest(self.plan.as_str()), run, attempt) {
            Ok(())
        } else { Err("invalid CI receipt binding") }
    }
}

pub(crate) fn bind(base:&str, candidate:&str, run:&str, plan:String) -> (out:Result<Binding,&'static str>)
    ensures match out {
        Ok(b) => b.base@ == base@ && b.candidate@ == candidate@ && b.run@ == run@
            && b.plan == plan && binding_error(&b) is None,
        Err(e) => exists|b:Binding| b.base@ == base@ && b.candidate@ == candidate@ && b.run@ == run@
            && b.plan == plan && #[trigger] binding_error(&b) == Some(e),
    },
{
    let b = Binding { base:base.to_string(), candidate:candidate.to_string(), run:run.to_string(), plan };
    b.validate()?;
    Ok(b)
}

pub(crate) open spec fn unit_name(u:Seq<char>) -> bool {
    let bytes = vstd::utf8::encode_utf8(u);
    bytes.len() > 0 && forall|i:int| 0 <= i < bytes.len()
        ==> identifier_byte(#[trigger] bytes[i],false)
}

pub(crate) fn record<'a,Parse:FnOnce(&'a str)->Option<i32>>(
    b:Binding, unit:&str, code:&'a str, parse:Parse,
) -> (out:Result<Receipt,&'static str>)
    requires binding_error(&b) is None && unit_name(unit@) ==> parse.requires((code,)),
    ensures match binding_error(&b) {
        Some(e) => out == Err::<Receipt,&str>(e),
        None => if !unit_name(unit@) { out matches Err(e) && e@ == "invalid receipt unit"@ }
            else { match out {
                Err(e) => parse.ensures((code,),None) && e@ == "invalid unit exit"@,
                Ok(row) => parse.ensures((code,),Some(row.exit_code))
                    && row.binding == b && row.unit@ == unit@,
            } },
    },
{
    b.validate()?;
    if !units::valid_id(unit) { return Err("invalid receipt unit"); }
    let parsed = parse(code);
    assert(parse.ensures((code,),parsed));
    let Some(exit_code) = parsed else { return Err("invalid unit exit"); };
    Ok(Receipt { binding:b, unit:unit.to_string(), exit_code })
}

/// Selection and validation use the same ordered registry, including unselected keys.
pub(crate) open spec fn hits<'a>(rows:Seq<(&'a String,&bool)>) -> Seq<&'a String>
    decreases rows.len(),
{
    if rows.len() == 0 { seq![] } else {
        let earlier = hits(rows.drop_last());
        if *rows.last().1 { earlier.push(rows.last().0) } else { earlier }
    }
}

pub(crate) open spec fn registry_ok(map:Map<String,bool>) -> bool {
    map.dom().len() > 0 && forall|k:String| #[trigger] map.contains_key(k) ==> unit_name(k@)
}

pub(crate) fn selection<'a>(map:&'a BTreeMap<String,bool>, collect:bool) -> (out: Option<Vec<&'a String>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(map),
    ensures out is Some <==> registry_ok(map@),
        out is Some ==> (forall|i:int| 0 <= i < out.unwrap().len() ==> map@.contains_key(*#[trigger] out.unwrap()@[i]) && map@[*out.unwrap()@[i]]),
        out is Some && collect ==> exists|rows:Seq<(&'a String,&'a bool)>|
            #[trigger] declared_entries(map@,rows) && hits(rows) == out.unwrap()@,
{
    if map.is_empty() { return None; }
    let mut entries = map.iter();
    let mut picked = Vec::new();
    let ghost rows = entries.remaining();
    let ghost mut end: int = 0;
    loop
        invariant
            map@.dom().len() > 0, declared_entries(map@,rows),
            0 <= end <= rows.len(), entries.remaining() == rows.skip(end),
            collect ==> picked@ == hits(rows.take(end)),
            forall|i:int| 0 <= i < picked.len() ==> map@.contains_key(*#[trigger] picked@[i]) && map@[*picked@[i]],
            forall|i:int| 0 <= i < end ==> #[trigger] unit_name(rows[i].0@),
        decreases entries.remaining().len(),
    {
        let (key, hit) = match entries.next() {
            None => {
                assert forall|k:String| #[trigger] map@.contains_key(k) implies unit_name(k@) by {
                    assert(rows.contains((&k,&map@[k])));
                    let i = choose|i:int| 0 <= i < rows.len() && rows[i] == (&k, &map@[k]);
                    assert(unit_name(rows[i].0@));
                }
                assert(rows.take(end) =~= rows);
                return Some(picked);
            },
            Some(row) => row,
        };
        assert((key,hit) == rows[end]);
        if !units::valid_id(key.as_str()) {
            assert(rows.unref()[end] == (*key,*hit));
            assert(map@.kv_pairs().contains((*key,*hit)));
            assert(map@.contains_key(*key));
            assert(!registry_ok(map@));
            return None;
        }
        if collect && *hit {
            assert(rows.unref()[end] == (*key,*hit));
            assert(map@.kv_pairs().contains((*key,*hit)));
            picked.push(key);
        }
        proof {
            assert(unit_name(rows[end].0@));
            let more = rows.take(end+1);
            assert(more.drop_last() =~= rows.take(end));
            assert(more.last() == (key,hit));
            assert(collect ==> picked@ == hits(more));
            end = end + 1;
            assert(entries.remaining() =~= rows.skip(end));
        }
    }
}

#[verifier::prophetic]
pub(crate) open spec fn encoded<'a,Encode:Fn(&'a Binding,&'a String)->Result<Vec<u8>,String>>(
    b:&'a Binding, units:Seq<&'a String>, encode:Encode, ids:Seq<Vec<u8>>,
) -> bool {
    ids.len() <= units.len() && forall|i:int| 0 <= i < ids.len() ==>
        #[trigger] encode.ensures((b,units[i]),Ok(ids[i]))
}

/// Check the entire registry before encoding the first selected unit.
pub(crate) fn expected_rows<'a,Encode:Fn(&'a Binding,&'a String)->Result<Vec<u8>,String>>(
    b:&'a Binding, map:&'a BTreeMap<String,bool>, encode:Encode,
) -> (out:Result<Vec<Vec<u8>>,String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(map),
        forall|k:&'a String| map@.contains_key(*k) && map@[*k] ==> #[trigger] encode.requires((b,k)),
    ensures match binding_error(b) {
        Some(e) => out matches Err(msg) && msg@ == e@,
        None => if !registry_ok(map@) {
            out matches Err(e) && e@ == "expected a nonempty CI unit registry"@
        } else {
            exists|rows:Seq<(&'a String,&'a bool)>, ids:Seq<Vec<u8>>|
                declared_entries(map@,rows) && #[trigger] encoded(b,hits(rows),encode,ids)
                && match out {
                    Ok(v) => v@ == ids && ids.len() == hits(rows).len(),
                    Err(e) => ids.len() < hits(rows).len()
                        && encode.ensures((b,hits(rows)[ids.len() as int]),Err(e)),
                }
        }
    },
{
    if let Err(e) = b.validate() { return Err(e.to_string()); }
    let Some(keys) = selection(map,true) else {
        return Err("expected a nonempty CI unit registry".to_string());
    };
    let ghost rows = choose|r:Seq<(&'a String,&'a bool)>| declared_entries(map@,r) && hits(r) == keys@;
    let mut ids = Vec::new();
    while ids.len() < keys.len()
        invariant
            binding_error(b) is None, registry_ok(map@),
            declared_entries(map@,rows), hits(rows) == keys@, encoded(b,hits(rows),encode,ids@),
            forall|k:&'a String| map@.contains_key(*k) && map@[*k] ==> #[trigger] encode.requires((b,k)),
            forall|i:int| 0 <= i < keys.len() ==> map@.contains_key(*#[trigger] keys@[i]) && map@[*keys@[i]],
        decreases keys.len() - ids.len(),
    {
        let k = keys[ids.len()];
        let id = encode(b,k);
        assert(encode.ensures((b,k),id));
        assert(encoded(b,hits(rows),encode,ids@));
        ids.push(id?);
    }
    Ok(ids)
}

#[verifier::prophetic]
pub(crate) open spec fn observed<'a,Encode:Fn(&'a Binding,&'a String)->Result<Vec<u8>,String>>(
    receipts:&'a [Receipt], encode:Encode, rows:Seq<(Vec<u8>,i32)>,
) -> bool {
    rows.len() <= receipts.len() && forall|i:int| 0 <= i < rows.len() ==>
        (#[trigger] encode.ensures((&receipts[i].binding,&receipts[i].unit),Ok(rows[i].0))
            && rows[i].1 == receipts[i].exit_code)
}

/// Ordering is supplied by the same native string sort as before. Never lose an exit.
pub(crate) fn compare_rows<'a,Encode:Fn(&'a Binding,&'a String)->Result<Vec<u8>,String>>(
    expected:&[Vec<u8>], receipts:&'a [Receipt], encode:Encode,
) -> (out:Result<String,String>)
    requires forall|i:int| 0 <= i < receipts.len() ==>
        #[trigger] encode.requires((&receipts[i].binding,&receipts[i].unit)),
    ensures exists|rows:Seq<(Vec<u8>,i32)>| #[trigger] observed(receipts,encode,rows)
        && if rows.len() < receipts.len() {
            let next = receipts[rows.len() as int];
            out matches Err(e) && encode.ensures((&next.binding,&next.unit),Err(e))
        } else if expected.len() == rows.len() && (forall|i:int| 0 <= i < rows.len()
                ==> #[trigger] expected@[i]@ == rows[i].0@ && rows[i].1 == 0) {
            out matches Ok(s) && s@ == "required CI receipts accepted\n"@
        } else {
            out matches Err(e) && e@ == "missing, extra, unsuccessful or mismatched CI unit receipt"@
        },
{
    let mut rows = Vec::new();
    while rows.len() < receipts.len()
        invariant observed(receipts,encode,rows@),
            forall|i:int| 0 <= i < receipts.len() ==>
                #[trigger] encode.requires((&receipts[i].binding,&receipts[i].unit)),
        decreases receipts.len() - rows.len(),
    {
        let row = &receipts[rows.len()];
        let id = encode(&row.binding,&row.unit);
        assert(encode.ensures((&row.binding,&row.unit),id));
        rows.push((id?,row.exit_code));
    }
    if !required_passes(expected,&rows) {
        return Err("missing, extra, unsuccessful or mismatched CI unit receipt".to_string());
    }
    Ok("required CI receipts accepted\n".to_string())
}

/// Missing output, present non-string, or text with the job's result.
pub(crate) enum Output<'a> { Absent, Invalid, Text(&'a str,Option<&'a str>) }

#[verifier::prophetic]
pub(crate) open spec fn admitted<'a,Decode:Fn(&'a str)->Result<Receipt,String>>(
    job:&String, output:Output<'a>, decode:Decode, out:Result<Option<Receipt>,String>,
) -> bool {
    match output {
        Output::Absent => out == Ok::<Option<Receipt>,String>(None),
        Output::Invalid => out matches Err(e) && e@ == "receipt must be JSON text"@,
        Output::Text(s,status) => if s@ == ""@ { out == Ok::<Option<Receipt>,String>(None) }
            else if !optional_text_is(status,"success") {
                out matches Err(e) && e@ == "receipt from unsuccessful job "@ + job@
            } else { match out {
                Ok(Some(r)) => decode.ensures((s,),Ok(r)),
                Ok(None) => false,
                Err(e) => decode.ensures((s,),Err(e)),
            } },
    }
}

pub(crate) fn admit<'a,Decode:Fn(&'a str)->Result<Receipt,String>>(
    job:&String, output:Output<'a>, decode:&Decode,
) -> (out:Result<Option<Receipt>,String>)
    requires forall|s:&'a str| s@ != ""@ ==> #[trigger] decode.requires((s,)),
    ensures admitted(job,output,*decode,out),
{
    let (s,status) = match output {
        Output::Absent => return Ok(None),
        Output::Invalid => return Err("receipt must be JSON text".to_string()),
        Output::Text(s,status) => (s,status),
    };
    match supplied_receipt(s,text_is(status,"success")) {
        Ok(None) => Ok(None),
        Err(()) => {
            let mut msg = "receipt from unsuccessful job ".to_string();
            msg.push_str(job.as_str());
            Err(msg)
        },
        Ok(Some(raw)) => {
            let decoded = decode(raw);
            assert(decode.ensures((raw,),decoded));
            Ok(Some(decoded?))
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn received<'a,V:'a,Read,Decode>(
    read:Read, decode:Decode, entry:(&'a String,&'a V), before:Seq<Receipt>, after:Seq<Receipt>,
) -> bool
    where Read:Fn(&'a V)->Output<'a>, Decode:Fn(&'a str)->Result<Receipt,String>,
{
    exists|o:Output<'a>,row:Option<Receipt>|
        #[trigger] read.ensures((entry.1,),o) && #[trigger] admitted(entry.0,o,decode,Ok(row))
        && after == match row { Some(r) => before.push(r), None => before }
}

#[verifier::prophetic]
pub(crate) open spec fn collected<'a,V:'a,Read,Decode>(
    jobs:Map<String,V>, read:Read, decode:Decode, entries:Seq<(&'a String,&'a V)>,
    end:int, trace:Seq<Seq<Receipt>>,
) -> bool
    where Read:Fn(&'a V)->Output<'a>, Decode:Fn(&'a str)->Result<Receipt,String>,
{
    &&& declared_entries(jobs,entries)
    &&& 0 <= end <= entries.len() && trace.len() == end+1 && trace[0] == seq![]
    &&& forall|i:int| 0 <= i < end ==>
        #[trigger] received(read,decode,entries[i],trace[i],trace[i+1])
}

pub(crate) fn receive<'a,V,Read,Decode>(jobs:&'a BTreeMap<String,V>,read:Read,decode:Decode)
    -> (out:Result<Vec<Receipt>,String>)
    where Read:Fn(&'a V)->Output<'a>, Decode:Fn(&'a str)->Result<Receipt,String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(jobs),
        forall|k:String| #[trigger] jobs@.contains_key(k) ==> read.requires((&jobs@[k],)),
        forall|s:&'a str| s@ != ""@ ==> #[trigger] decode.requires((s,)),
    ensures exists|entries:Seq<(&'a String,&'a V)>,end:int,trace:Seq<Seq<Receipt>>|
        #[trigger] collected(jobs@,read,decode,entries,end,trace) &&
        match out {
            Ok(v) => end == entries.len() && v@ == trace[end],
            Err(e) => end < entries.len() && exists|o:Output<'a>|
                #[trigger] read.ensures((entries[end].1,),o) && admitted(entries[end].0,o,decode,Err(e)),
        },
{
    let mut entries = jobs.iter();
    let mut receipts = Vec::new();
    let ghost rows = entries.remaining();
    let ghost mut trace = seq![receipts@];
    let ghost mut end = 0int;
    loop
        invariant
            forall|k:String| #[trigger] jobs@.contains_key(k) ==> read.requires((&jobs@[k],)),
            forall|s:&'a str| s@ != ""@ ==> #[trigger] decode.requires((s,)),
            collected(jobs@,read,decode,rows,end,trace), receipts@ == trace[end],
            entries.remaining() == rows.skip(end),
        decreases entries.remaining().len(),
    {
        let (job,v) = match entries.next() {
            None => return Ok(receipts),
            Some(row) => row,
        };
        assert((job,v) == rows[end]);
        assert(rows.unref()[end] == (*job,*v));
        assert(jobs@.kv_pairs().contains((*job,*v)));
        let output = read(v);
        assert(read.ensures((v,),output));
        let row = admit(job,output,&decode)?;
        if let Some(r) = row { receipts.push(r); }
        proof {
            assert(received(read,decode,rows[end],trace[end],receipts@));
            trace = trace.push(receipts@);
            assert(collected(jobs@,read,decode,rows,end+1,trace));
            end = end + 1;
            assert(entries.remaining() =~= rows.skip(end));
        }
    }
}

/// Keep the CLI arity, positional fields and the chosen operation's original result together.
pub(crate) fn route<'a,B,R,C>(args:&'a [String], bind_units:B, record_unit:R, check_units:C)
    -> (out:Result<String,String>)
    where B:FnOnce(&'a String,&'a String,&'a String,&'a String,&'a String,&'a String)->Result<String,String>,
        R:FnOnce(&'a String,&'a String)->Result<String,String>, C:FnOnce()->Result<String,String>,
    requires
        args.len() == 7 && args[0]@ == "bind-units"@ ==>
            bind_units.requires((&args[1],&args[2],&args[3],&args[4],&args[5],&args[6])),
        args.len() == 3 && args[0]@ == "record-unit"@ ==> record_unit.requires((&args[1],&args[2])),
        args.len() == 1 && args[0]@ == "check-unit-receipts"@ ==> check_units.requires(()),
    ensures if args.len() == 7 && args[0]@ == "bind-units"@ {
        bind_units.ensures((&args[1],&args[2],&args[3],&args[4],&args[5],&args[6]),out)
    } else if args.len() == 3 && args[0]@ == "record-unit"@ {
        record_unit.ensures((&args[1],&args[2]),out)
    } else if args.len() == 1 && args[0]@ == "check-unit-receipts"@ {
        check_units.ensures((),out)
    } else {
        out matches Err(e) && e@ == "invalid incremental CI receipt arguments"@
    },
{
    if args.len() == 7 && args[0].as_str() == "bind-units" {
        bind_units(&args[1],&args[2],&args[3],&args[4],
            &args[5],&args[6])
    } else if args.len() == 3 && args[0].as_str() == "record-unit" {
        record_unit(&args[1],&args[2])
    } else if args.len() == 1 && args[0].as_str() == "check-unit-receipts" {
        check_units()
    } else {
        Err("invalid incremental CI receipt arguments".to_string())
    }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::dispatch;
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        Binding, Output, Receipt, bind, compare_rows, expected_rows, receive, record, selection,
    };
    use crate::{codec, files};
    use serde_json::{Value, json};
    use std::path::Path;
    type Result<T> = std::result::Result<T, String>;
    use std::collections::BTreeMap;

    impl Binding {
        // verus-boundary 51c0c5284d13112d376cfafd480874c2836184b1be0496366f3d24342b3a1ad9 Serializes the exact unit and binding tuple for required_passes.
        fn identity(&self, unit: &str) -> Result<Vec<u8>> {
            serde_json::to_vec(&(self, unit)).map_err(|e| e.to_string())
        }
    }

    // verus-boundary 4ec10c1c2e6de61dae94465dd9b6bba4793eed7ade408bcde2dd3b6e4ce0fe35 Supplies JSON identity serialization and stable unit sorting between expected_rows and compare_rows.
    fn check(
        binding: &Binding,
        selected: &BTreeMap<String, bool>,
        mut receipts: Vec<Receipt>,
    ) -> Result<String> {
        let expected = expected_rows(binding, selected, |b, k| b.identity(k))?;
        receipts.sort_by(|a, b| a.unit.cmp(&b.unit));
        compare_rows(&expected, &receipts, |b, k| b.identity(k))
    }

    // verus-boundary 3305967f7f03d478c886669564f5b2cbe7bab7a1116a7170008a11c39262f464 Supplies files, environment, serde, hashing and i32 parsing to route, bind, record and receive.
    pub(crate) fn dispatch(args: &[String]) -> Result<String> {
        let env = |name: &str| std::env::var(name).map_err(|_| format!("missing {name}"));
        super::route(
            args,
            |contract, paths, base, candidate, run, selected| {
                let units: BTreeMap<String, bool> = codec::decode(selected.as_bytes())?;
                selection(&units, false).ok_or("invalid selected units")?;
                let plan = codec::digest(
                    &json!({"units":units,"contract":files::file_identity(Path::new(contract))?.0,"paths":files::file_identity(Path::new(paths))?.0}),
                )?;
                let binding = bind(base, candidate, run, plan)?;
                Ok(serde_json::to_string(&binding).map_err(|e| e.to_string())? + "\n")
            },
            |unit, code| {
                let binding: Binding = codec::decode(env("CHRONO_UNIT_BINDING")?.as_bytes())?;
                let receipt = record(binding, unit, code, |s| s.parse().ok())?;
                Ok(serde_json::to_string(&receipt).map_err(|e| e.to_string())? + "\n")
            },
            || {
                let binding: Binding = codec::decode(env("CHRONO_UNIT_BINDING")?.as_bytes())?;
                let selected: BTreeMap<String, bool> =
                    codec::decode(env("CHRONO_UNIT_SELECTION")?.as_bytes())?;
                let jobs: BTreeMap<String, Value> =
                    codec::decode(env("CHRONO_CI_NEEDS")?.as_bytes())?;
                let receipts = receive(
                    &jobs,
                    |row| match row.pointer("/outputs/receipt") {
                        None => Output::Absent,
                        Some(value) => match value.as_str() {
                            Some(text) => Output::Text(text, row["result"].as_str()),
                            None => Output::Invalid,
                        },
                    },
                    |text| codec::decode(text.as_bytes()),
                )?;
                check(&binding, &selected, receipts)
            },
        )
    }
}
