#[cfg(not(verus_keep_ghost))]
use regex::Regex;
#[cfg(not(verus_keep_ghost))]
use rustix::process::{Pid, Signal, kill_process_group};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::{self, Read, Seek},
    os::unix::process::CommandExt,
    process::{Command, Output, Stdio},
    sync::LazyLock,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use wait_timeout::ChildExt;

verus! {
pub fn decimal(bytes:&[u8],positive:bool) -> (ok:bool)
    ensures ok == (bytes.len() > 0 && (!positive || bytes[0] != 48)
        && forall|i:int| 0 <= i < bytes.len() ==> 48 <= #[trigger] bytes@[i] <= 57),
{
    if bytes.len() == 0 || positive && bytes[0] == 48 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(),forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len()-i,
    {
        if bytes[i] < 48 || bytes[i] > 57 { return false; }
        i += 1;
    }
    true
}

/// gh prints a major version or a dotted HTTP version before the status.
pub(crate) fn status_tokens(version:&[u8],code:&[u8]) -> (valid:bool)
    ensures valid == (
        (version.len() == 1 || (version.len() == 3 && version[1] == 46 && 48 <= version[2] <= 57))
        && 49 <= version[0] <= 57
        && code.len() == 3 && 49 <= code[0] <= 53 && 48 <= code[1] <= 57 && 48 <= code[2] <= 57),
{
    (version.len() == 1 || (version.len() == 3 && version[1] == b'.'
        && version[2] >= b'0' && version[2] <= b'9'))
        && version[0] >= b'1' && version[0] <= b'9'
        && code.len() == 3 && code[0] >= b'1' && code[0] <= b'5' && decimal(code,false)
}

/// Both the CRLF HTTP wire form and gh's LF output separate headers from the body.
pub(crate) fn end_of_headers(line:&[u8]) -> (end:bool)
    ensures end == (line@ == seq![10u8] || line@ == seq![13u8,10u8]),
{
    let end = (line.len() == 1 && line[0] == 10)
        || (line.len() == 2 && line[0] == 13 && line[1] == 10);
    proof {
        if end && line.len() == 1 { assert(line@ =~= seq![10u8]); }
        if end && line.len() == 2 { assert(line@ =~= seq![13u8,10u8]); }
    }
    end
}

/// Only 403 and 429 responses use these fields for rate-limit recovery.
/// The adapter lowercases names and trims values before comparing repeats.
pub(crate) fn conflicting_rate(status:u16, name:&str, prior:Option<&str>, value:&str) -> (conflict:bool)
    ensures conflict == ((status == 403 || status == 429) && (name@ == "retry-after"@ || name@ == "x-ratelimit-remaining"@
          || name@ == "x-ratelimit-reset"@) && prior is Some && prior.unwrap()@ != value@),
{
    if status != 403 && status != 429 { return false; }
    if let Some(previous) = prior {
        (str::eq(name,"retry-after") || str::eq(name,"x-ratelimit-remaining")
            || str::eq(name,"x-ratelimit-reset")) && !str::eq(previous,value)
    } else { false }
}

/// A nondecimal value is not an interval. Overflow of a syntactically valid
/// integer must never shorten the requested delay.
pub(crate) fn seconds_value(digits:bool, parsed:Option<u64>) -> (out:Option<u64>)
    ensures out == if !digits { None } else if parsed is Some { parsed } else { Some(u64::MAX) },
{
    if !digits { None } else { match parsed { Some(n) => Some(n), None => Some(u64::MAX) } }
}

/// Only a positive fraction requires waiting another whole second.
pub(crate) fn round_up(seconds:u64, fractional:bool) -> (out:u64)
    ensures out == if fractional && seconds < u64::MAX { seconds+1 } else { seconds as int },
{
    if fractional && seconds < u64::MAX { seconds+1 } else { seconds }
}

/// A reset applies only to an exhausted primary quota. A secondary limit
/// can specify a longer wait, so neither bound may shorten the other.
pub(crate) open spec fn rate_seconds(backoff:u64, after:Option<u64>, exhausted:bool,
    reset:Option<u64>, now:u64) -> int {
    let base = match after {
        Some(n) => if n == 0 { 1int } else { n as int },
        None => if backoff * 60 > u64::MAX { u64::MAX as int } else { backoff * 60 },
    };
    let deadline = if exhausted && reset is Some {
        if reset.unwrap() == u64::MAX { u64::MAX as int } else { reset.unwrap() + 1 }
    } else { 0int };
    if deadline - now > base { deadline - now } else { base }
}

pub(crate) fn rate_delay(backoff:u64, after:Option<u64>, exhausted:bool, reset:Option<u64>, now:u64)
    -> (out:u64)
    ensures out == rate_seconds(backoff, after, exhausted, reset, now),
{
    let delay = match after {
        Some(0) => 1,
        Some(n) => n,
        None => if backoff > u64::MAX / 60 { u64::MAX } else { backoff*60 },
    };
    if exhausted {
        if let Some(until) = reset {
            let end = if until == u64::MAX { until } else { until+1 };
            if end > now && end - now > delay { return end-now; }
        }
    }
    delay
}

pub enum Recovery { Limited, Temporary, Stop }

pub open spec fn limited(status:Option<u16>, exhausted:bool, after:bool, rate_message:bool) -> bool {
    status == Some(429u16) || status == Some(403u16) && (exhausted || after || rate_message)
}

pub open spec fn temporary(status:Option<u16>, network:bool) -> bool {
    match status {
        Some(s) => s == 404 || s == 408 || s == 500 || s == 502 || s == 503 || s == 504,
        None => network,
    }
}

pub fn recovery(status:Option<u16>,exhausted:bool,after:bool,rate_message:bool,network:bool)
    -> (choice:Recovery)
    ensures
        choice is Limited <==> limited(status, exhausted, after, rate_message),
        choice is Temporary <==> temporary(status, network),
{
    match status {
        Some(429) => Recovery::Limited,
        Some(403) if exhausted || after || rate_message => Recovery::Limited,
        Some(404 | 408 | 500 | 502 | 503 | 504) => Recovery::Temporary,
        None if network => Recovery::Temporary,
        _ => Recovery::Stop,
    }
}

/// A valid interval (including saturation on overflow) takes precedence over a date.
pub(crate) fn retry_after<'a,N,D>(value: Option<&'a str>, number: N, date: D)
    -> (out: Option<u64>)
    where N: FnOnce(&'a str) -> Option<u64>, D: FnOnce(&'a str) -> Option<(u64,bool)>,
    requires value is Some ==> number.requires((value.unwrap(),)),
        value is Some && number.ensures((value.unwrap(),),None) ==> date.requires((value.unwrap(),)),
    ensures match value {
        None => out is None,
        Some(text) => (out is Some && number.ensures((text,),out)) ||
            (number.ensures((text,),None) && exists|delta:Option<(u64,bool)>|
                #[trigger] date.ensures((text,),delta) && match delta {
                    None => out is None,
                    Some((secs,frac)) => out is Some && out.unwrap() ==
                        if frac && secs < u64::MAX { secs+1 } else { secs as int },
                }),
    },
{
    let text = match value { Some(v) => v, None => return None };
    if let Some(n) = number(text) { return Some(n); }
    let delta = date(text);
    assert(date.ensures((text,),delta));
    match delta { Some((secs,frac)) => Some(round_up(secs,frac)), None => None }
}

/// Only an exact zero exhausts the primary quota. Read reset time only for a rate limit.
pub(crate) fn retry_policy<R: FnOnce(&'static str) -> (Option<u64>, u64)>(
    status: Option<u16>, remaining: Option<&str>, after: Option<u64>,
    rate_message: bool, network: bool, backoff: u64, reset: R,
) -> (out: Option<(u64, bool)>)
    requires limited(status, remaining is Some && remaining.unwrap()@ == "0"@, after is Some,
        rate_message) ==> reset.requires(("x-ratelimit-reset",)),
    ensures ({
        let exhausted = remaining is Some && remaining.unwrap()@ == "0"@;
        if limited(status, exhausted, after is Some, rate_message) {
            exists|r: (Option<u64>, u64)| #[trigger] reset.ensures(("x-ratelimit-reset",), r)
                && out is Some && out.unwrap().1
                && out.unwrap().0 == rate_seconds(backoff, after, exhausted, r.0, r.1)
        } else if temporary(status, network) { out == Some((backoff, false)) }
        else { out is None }
    }),
{
    let exhausted = match remaining { Some(text) => str::eq(text, "0"), None => false };
    match recovery(status, exhausted, after.is_some(), rate_message, network) {
        Recovery::Temporary => Some((backoff, false)),
        Recovery::Stop => None,
        Recovery::Limited => {
            let observed = reset("x-ratelimit-reset");
            assert(reset.ensures(("x-ratelimit-reset",), observed));
            Some((rate_delay(backoff, after, exhausted, observed.0, observed.1), true))
        }
    }
}

pub enum Reply { Cached, Invalid(u16), Body, Failure }
pub fn classify(status:Option<u16>,success:bool) -> (reply:Reply)
    ensures reply is Cached <==> status == Some(304u16),
        reply is Body <==> success && (status is None || 200 <= status.unwrap() < 300),
        reply is Failure <==> !success && status != Some(304u16),
        reply is Invalid ==> status == Some(reply->Invalid_0),
{
    match status {
        Some(304) => Reply::Cached,
        _ if !success => Reply::Failure,
        Some(code) if code < 200 || code >= 300 => Reply::Invalid(code),
        _ => Reply::Body,
    }
}

pub fn retry_slot(attempt:u32,request:Option<(u64,bool)>) -> (slot:Option<(u64,bool)>)
    ensures slot == if attempt < 3 { request } else { None },
{
    if attempt >= 3 { None } else { request }
}

pub open spec fn delay_at(attempt:u32) -> Option<u64> {
    match attempt { 1 => Some(1u64), 2 => Some(2u64), 3 => Some(4u64), 4 => Some(8u64), _ => None }
}

pub fn backoff(attempt:u32) -> (delay:Option<u64>)
    ensures delay == delay_at(attempt),
{
    match attempt { 1 => Some(1), 2 => Some(2), 3 => Some(4), 4 => Some(8), _ => None }
}


pub(crate) fn retry_delay_fits(delay_ns: u128, remaining_ns: u128) -> (fits: bool)
    ensures fits == (delay_ns < remaining_ns),
{
    delay_ns < remaining_ns
}

#[verifier::prophetic]
pub(crate) open spec fn retry_result<E,C,D,W,S>(attempt:u32, retry:Option<(u64,bool)>, diagnostic:E,
    remaining:C, expired:D, warn:W, sleep:S, out:Result<(),E>) -> bool
    where C:FnOnce() -> u128, D:FnOnce(E) -> E, W:FnOnce(u64,E), S:FnOnce(u64),
{
    if attempt >= 3 || retry is None { out == Err::<(),E>(diagnostic) } else {
        let (seconds, rate) = retry.unwrap();
        exists|ns:u128| #[trigger] remaining.ensures((),ns) &&
            if seconds * 1_000_000_000 < ns {
                out is Ok && sleep.ensures((seconds,),())
                    && (rate ==> warn.ensures((seconds,diagnostic),()))
            } else { out is Err && expired.ensures((diagnostic,),out->Err_0) }
    }
}

/// Preserve the failed request's diagnostic. A new GET must have time left after sleeping.
pub(crate) fn wait_for_retry<E,C,D,W,S>(attempt: u32, retry: Option<(u64,bool)>, diagnostic: E,
    remaining: C, expired: D, warn: W, sleep: S) -> (out: Result<(),E>)
    where C: FnOnce() -> u128, D: FnOnce(E) -> E, W: FnOnce(u64,E), S: FnOnce(u64),
    requires
        attempt < 3 && retry is Some ==> remaining.requires(()),
        forall|ns:u128| attempt < 3 && retry is Some && #[trigger] remaining.ensures((),ns)
            ==> if retry.unwrap().0 * 1_000_000_000 < ns {
                sleep.requires((retry.unwrap().0,)) &&
                (retry.unwrap().1 ==> warn.requires((retry.unwrap().0,diagnostic)))
            } else { expired.requires((diagnostic,)) },
    ensures retry_result(attempt,retry,diagnostic,remaining,expired,warn,sleep,out),
{
    let (seconds, rate) = match retry_slot(attempt, retry) {
        Some(slot) => slot,
        None => return Err(diagnostic),
    };
    let ns = remaining();
    assert(remaining.ensures((),ns));
    if !retry_delay_fits((seconds as u128) * 1_000_000_000, ns) {
        return Err(expired(diagnostic));
    }
    if rate { warn(seconds, diagnostic); }
    sleep(seconds);
    Ok(())
}

pub(crate) enum Observation<T,E> { Timeout, Error(E), Response(Option<u16>,bool,T) }
pub(crate) enum Diagnostic { Expired, Timeout, Cached, Invalid(u16) }
type Failure<E> = (E,Option<(u64,bool)>);

pub(crate) open spec fn request_ns(left:u128) -> u64 {
    if left < 120_000_000_000 { left as u64 } else { 120_000_000_000u64 }
}

/// The native reader owns the wire response. Only return that very response, and
/// only after a successful command, an acceptable status and a fresh clock sample.
pub(crate) fn get_once<T,E,R,C,D,F>(left:u128, delay:u64, read:R, remaining:C, report:D, failed:F)
    -> (out:Result<T,Failure<E>>)
    where R:FnOnce(u64) -> Observation<T,E>, C:FnOnce() -> u128,
        D:FnOnce(Diagnostic) -> E, F:FnOnce(Option<u16>,T,u64) -> Failure<E>,
    requires
        left > 0 ==> read.requires((request_ns(left),)),
        remaining.requires(()),
        forall|d:Diagnostic| report.requires((d,)),
        forall|s:Option<u16>,v:T| failed.requires((s,v,delay)),
    ensures if left == 0 {
        out is Err && out->Err_0.1 is None && report.ensures((Diagnostic::Expired,),out->Err_0.0)
    } else {
        let cap = request_ns(left);
        exists|reply:Observation<T,E>| #[trigger] read.ensures((cap,),reply) && match reply {
            Observation::Error(e) => out == Err::<T,_>((e,None)),
            Observation::Timeout => out is Err && out->Err_0.1 == Some((delay,false))
                && report.ensures((Diagnostic::Timeout,),out->Err_0.0),
            Observation::Response(status,success,value) =>
                if status == Some(304u16) {
                    out is Err && out->Err_0.1 is None && report.ensures((Diagnostic::Cached,),out->Err_0.0)
                } else if !success {
                    out is Err && failed.ensures((status,value,delay),out->Err_0)
                } else if status is Some && !(200 <= status.unwrap() < 300) {
                    out is Err && out->Err_0.1 is None
                        && report.ensures((Diagnostic::Invalid(status.unwrap()),),out->Err_0.0)
                } else {
                    exists|ns:u128| #[trigger] remaining.ensures((),ns) &&
                        if ns > 0 { out == Ok::<T,Failure<E>>(value) }
                        else { out is Err && out->Err_0.1 is None && report.ensures((Diagnostic::Expired,),out->Err_0.0) }
                },
        }
    },
{
    if left == 0 { return Err((report(Diagnostic::Expired),None)); }
    let cap = if left < 120_000_000_000 { left as u64 } else { 120_000_000_000u64 };
    let reply = read(cap);
    assert(read.ensures((request_ns(left),),reply));
    match reply {
        Observation::Error(e) => return Err((e,None)),
        Observation::Timeout => return Err((report(Diagnostic::Timeout),Some((delay,false)))),
        Observation::Response(status,success,value) => match classify(status,success) {
            Reply::Cached => return Err((report(Diagnostic::Cached),None)),
            Reply::Invalid(code) => return Err((report(Diagnostic::Invalid(code)),None)),
            Reply::Failure => return Err(failed(status,value,delay)),
            Reply::Body => {
                let ns = remaining();
                assert(remaining.ensures((),ns));
                if ns == 0 { return Err((report(Diagnostic::Expired),None)) } else { Ok(value) }
            }
        },
    }
}

/// The witness links a request's successor state to the next GET. Only an
/// accepted retry can extend the trace, and only the terminal read can supply out.
#[verifier::prophetic]
pub(crate) open spec fn get_trace<S,T,E,F,C,D,W,L>(
    i:u32, state:S, read:F, remaining:C, expired:D, warn:W, sleep:L, out:Result<T,E>,
) -> bool
    where F:Fn(S,u64) -> (S,Result<T,Failure<E>>), C:Fn() -> u128,
        D:Fn(E) -> E, W:Fn(u64,E), L:Fn(u64),
    decreases 4 - i,
{
    i < 4 && exists|next:S, r:Result<T,Failure<E>>|
        #[trigger] read.ensures((state,delay_at((i+1) as u32).unwrap()),(next,r)) &&
        match r {
            Ok(value) => out == Ok::<T,E>(value),
            Err((message,retry)) => exists|wait:Result<(),E>|
                #[trigger] retry_result(i,retry,message,remaining,expired,warn,sleep,wait) &&
                match wait {
                    Err(e) => out == Err::<T,E>(e),
                    Ok(()) => i < 3 && get_trace((i+1) as u32,next,read,remaining,expired,warn,sleep,out),
                },
        }
}

pub(crate) fn get_until_final<S,T,E,F,C,D,W,L>(
    start:S, read:F, remaining:C, expired:D, warn:W, sleep:L,
) -> (out:Result<T,E>)
    where F:Fn(S,u64) -> (S,Result<T,Failure<E>>), C:Fn() -> u128 + Copy,
        D:Fn(E) -> E + Copy, W:Fn(u64,E) + Copy, L:Fn(u64) + Copy,
    requires remaining.requires(()),
        forall|s:S,n:u64| read.requires((s,n)),
        forall|e:E| expired.requires((e,)),
        forall|s:u64,e:E| warn.requires((s,e)),
        forall|s:u64| sleep.requires((s,)),
    ensures get_trace(0u32,start,read,remaining,expired,warn,sleep,out),
{
    let mut i = 0u32;
    let mut state = start;
    loop
        invariant
            i < 4, remaining.requires(()),
            forall|s:S,n:u64| read.requires((s,n)),
            forall|e:E| expired.requires((e,)),
            forall|s:u64,e:E| warn.requires((s,e)),
            forall|s:u64| sleep.requires((s,)),
            forall|out:Result<T,E>| #[trigger] get_trace(i,state,read,remaining,expired,warn,sleep,out)
                ==> get_trace(0u32,start,read,remaining,expired,warn,sleep,out),
        decreases 4-i,
    {
        let delay = backoff(i+1).unwrap();
        let (next,r) = read(state,delay);
        assert(read.ensures((state,delay),(next,r)));
        let (message,retry) = match r {
            Ok(value) => {
                assert(get_trace(i,state,read,remaining,expired,warn,sleep,Ok(value)));
                return Ok(value);
            }
            Err(failure) => failure,
        };
        let wait = wait_for_retry(i,retry,message,remaining,expired,warn,sleep);
        assert(retry_result(i,retry,message,remaining,expired,warn,sleep,wait));
        if let Err(e) = wait {
            assert(get_trace(i,state,read,remaining,expired,warn,sleep,Err(e)));
            return Err(e);
        }
        assert forall|out:Result<T,E>| #[trigger] get_trace((i+1) as u32,next,read,remaining,expired,warn,sleep,out)
            implies get_trace(0u32,start,read,remaining,expired,warn,sleep,out) by {
            assert(get_trace(i,state,read,remaining,expired,warn,sleep,out));
        }
        state = next;
        i += 1;
    }
}

#[verifier::prophetic]
pub(crate) open spec fn after_stop<C,S,E,Reap,Timeout>(
    stopped:Result<C,E>, waited:Result<Option<S>,E>, reap:Reap, timeout:Timeout, out:Result<S,E>,
) -> bool
    where Reap:FnOnce(C) -> Result<S,E>, Timeout:FnOnce() -> E,
{
    match stopped {
        Err(e) => out == Err::<S,E>(e),
        Ok(dead) => exists|joined:Result<S,E>| #[trigger] reap.ensures((dead,),joined)
            && match joined {
                Err(e) => out == Err::<S,E>(e),
                Ok(_) => match waited {
                    Err(e) => out == Err::<S,E>(e),
                    _ => out is Err && timeout.ensures((),out->Err_0),
                },
            },
    }
}

/// A failed wait leaves the child unreaped. Try the group first, fall back
/// only on failure, then reap. Cleanup errors precede the original wait error.
pub(crate) fn request_status<C,S,E,Start,Wait,Group,Kill,Reap,Timeout>(
    left_ns:u128, start:Start, wait:Wait, group:Group, kill:Kill, reap:Reap, timeout:Timeout,
) -> (out:Result<S,E>)
    where Start:FnOnce() -> Result<C,E>, Wait:FnOnce(C) -> (C,Result<Option<S>,E>),
        Group:FnOnce(C) -> (C,bool), Kill:FnOnce(C) -> Result<C,E>,
        Reap:FnOnce(C) -> Result<S,E>, Timeout:FnOnce() -> E,
    requires
        left_ns > 0 ==> start.requires(()),
        forall|c:C| wait.requires((c,)),
        forall|c:C| group.requires((c,)),
        forall|c:C| kill.requires((c,)),
        forall|c:C| reap.requires((c,)),
        timeout.requires(()),
    ensures if left_ns == 0 { out is Err && timeout.ensures((),out->Err_0) } else {
        exists|started:Result<C,E>| #[trigger] start.ensures((),started) && match started {
            Err(e) => out == Err::<S,E>(e),
            Ok(c) => exists|child:C, waited:Result<Option<S>,E>|
                #[trigger] wait.ensures((c,),(child,waited)) && match waited {
                    Ok(Some(status)) => out == Ok::<S,E>(status),
                    _ => exists|next:C, sent:bool| #[trigger] group.ensures((child,),(next,sent)) &&
                        if sent { after_stop(Ok(next),waited,reap,timeout,out) }
                        else { exists|fallback:Result<C,E>| #[trigger] kill.ensures((next,),fallback)
                            && after_stop(fallback,waited,reap,timeout,out) },
                },
        }
    },
{
    if left_ns == 0 { return Err(timeout()); }
    let started = start();
    assert(start.ensures((),started));
    let c = match started { Ok(c) => c, Err(e) => return Err(e) };
    let (child, waited) = wait(c);
    assert(wait.ensures((c,),(child,waited)));
    if let Ok(Some(status)) = waited { return Ok(status); }
    let (next,sent) = group(child);
    assert(group.ensures((child,),(next,sent)));
    let stopped = if sent { Ok(next) } else { kill(next) };
    let dead = match stopped { Ok(c) => c, Err(e) => return Err(e) };
    let joined = reap(dead);
    assert(reap.ensures((dead,),joined));
    if let Err(e) = joined { return Err(e); }
    match waited { Err(e) => Err(e), _ => Err(timeout()) }
}

/// Rewind both files before reading either. Bind each read to its own
/// rewound handle and preserve the exact status even on a nonzero exit.
pub(crate) fn request_streams<S,F,V,E,W,R>(exit:Result<S,E>, stdout:F, stderr:F, rewind:W, read:R)
    -> (out:Result<(S,V,V),E>)
    where W:Fn(F) -> Result<F,E>, R:Fn(F) -> Result<V,E>,
    requires forall|f:F| rewind.requires((f,)),
        forall|f:F| read.requires((f,)),
    ensures match exit {
        Err(e) => out == Err::<(S,V,V),E>(e),
        Ok(status) => exists|first:Result<F,E>| #[trigger] rewind.ensures((stdout,),first) && match first {
            Err(e) => out == Err::<(S,V,V),E>(e),
            Ok(a) => exists|second:Result<F,E>| #[trigger] rewind.ensures((stderr,),second) && match second {
                Err(e) => out == Err::<(S,V,V),E>(e),
                Ok(b) => exists|body:Result<V,E>| #[trigger] read.ensures((a,),body) && match body {
                    Err(e) => out == Err::<(S,V,V),E>(e),
                    Ok(v) => exists|message:Result<V,E>| #[trigger] read.ensures((b,),message)
                        && match message {
                            Err(e) => out == Err::<(S,V,V),E>(e),
                            Ok(m) => out == Ok::<(S,V,V),E>((status,v,m)),
                        },
                },
            },
        },
    },
{
    let status = match exit { Ok(s) => s, Err(e) => return Err(e) };
    let first = rewind(stdout);
    assert(rewind.ensures((stdout,),first));
    let a = match first { Ok(f) => f, Err(e) => return Err(e) };
    let second = rewind(stderr);
    assert(rewind.ensures((stderr,),second));
    let b = match second { Ok(f) => f, Err(e) => return Err(e) };
    let body = read(a);
    assert(read.ensures((a,),body));
    let v = match body { Ok(v) => v, Err(e) => return Err(e) };
    let message = read(b);
    assert(read.ensures((b,),message));
    match message { Ok(m) => Ok((status,v,m)), Err(e) => Err(e) }
}
}

#[cfg(not(verus_keep_ghost))]
const DEADLINE: Duration = Duration::from_secs(65 * 60);

#[cfg(not(verus_keep_ghost))]
// verus-boundary 02c2fb5c8a1dd9b7acf421ca4315dc8fecb176824eb7a38da9fcaa7d2066a0e8 Binds the current-run GET to the system clock, sleep and native command.
pub(super) fn read_current_run(endpoint: &str) -> Result<Vec<u8>, String> {
    let mut command = Command::new("gh");
    command
        .args([
            "api",
            "--hostname",
            "github.com",
            "--method",
            "GET",
            "--allow-escape-sequences",
            "--include",
            endpoint,
        ])
        .env("GH_PROMPT_DISABLED", "1");
    read_with_recovery(
        endpoint,
        Instant::now() + DEADLINE,
        Instant::now,
        std::thread::sleep,
        |until| request(&mut command, until),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f52b62f13e860b868021e0426f62e7c6aca6057591ba6878f74a75b840108ee9 Bind the monotonic deadline and OS child operations to request_status, and the file-backed streams to request_streams.
pub(super) fn request(command: &mut Command, until: Instant) -> io::Result<Output> {
    // File-backed streams can be captured without waiting for pipe EOF after killing gh.
    let stdout = tempfile::tempfile()?;
    let stderr = tempfile::tempfile()?;
    let exit = request_status(
        until.saturating_duration_since(Instant::now()).as_nanos(),
        || {
            command
                .process_group(0)
                .stdin(Stdio::null())
                .stdout(stdout.try_clone()?)
                .stderr(stderr.try_clone()?)
                .spawn()
        },
        |mut child| {
            let status = child.wait_timeout(until.saturating_duration_since(Instant::now()));
            (child, status)
        },
        |child| {
            // The timed wait leaves this group leader unreaped, preserving its identity.
            let sent = kill_process_group(Pid::from_child(&child), Signal::KILL).is_ok();
            (child, sent)
        },
        |mut child| {
            child.kill()?;
            Ok(child)
        },
        |mut child| child.wait(),
        || io::ErrorKind::TimedOut.into(),
    );
    let (status, stdout, stderr) = request_streams(
        exit,
        stdout,
        stderr,
        |mut file| {
            file.rewind()?;
            Ok(file)
        },
        |mut file| {
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            Ok(bytes)
        },
    )?;
    Ok(Output {
        status,
        stdout,
        stderr,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9be65799e29f2cf49324922d6f58a4fe5f4b7e2dabe303167765cfacf474af8f Supply monotonic time, gh observations and diagnostics to get_once, and pass its result unchanged to get_until_final.
pub(super) fn read_with_recovery<R: FnMut(Instant) -> io::Result<Output>>(
    endpoint: &str,
    deadline: Instant,
    now: impl Fn() -> Instant,
    sleep: impl Fn(Duration),
    request: R,
) -> Result<Vec<u8>, String> {
    let remaining = || deadline.saturating_duration_since(now()).as_nanos();
    get_until_final(
        request,
        |mut request: R, delay| {
            let started = now();
            let result = get_once(
                deadline.saturating_duration_since(started).as_nanos(),
                delay,
                |ns| match request(started + Duration::from_nanos(ns)) {
                    Err(error) if error.kind() == io::ErrorKind::TimedOut => Observation::Timeout,
                    Err(error) => Observation::Error(error.to_string()),
                    Ok(output) => match split_response(&output.stdout) {
                        Err(error) => Observation::Error(error),
                        Ok((status, headers, body)) => {
                            let offset = output.stdout.len() - body.len();
                            Observation::Response(
                                status,
                                output.status.success(),
                                (output, headers, offset),
                            )
                        }
                    },
                },
                remaining,
                |reason| match reason {
                    Diagnostic::Expired => "GitHub parent check deadline expired".into(),
                    Diagnostic::Timeout => "gh request timed out".into(),
                    Diagnostic::Cached => "unexpected HTTP 304 without a cached observation".into(),
                    Diagnostic::Invalid(status) => {
                        format!("unexpected HTTP {status} from successful gh command")
                    }
                },
                |status, (output, headers, _), backoff| {
                    static HTTP_STATUS: LazyLock<Regex> =
                        LazyLock::new(|| Regex::new(r"\bHTTP ([0-9]{3})\b").unwrap());
                    let message = String::from_utf8_lossy(&output.stderr);
                    let status = status.or_else(|| {
                        HTTP_STATUS
                            .captures(&message)?
                            .get(1)?
                            .as_str()
                            .parse()
                            .ok()
                    });
                    let mut diagnostic = vec![status.map_or_else(
                        || output.status.to_string(),
                        |status| format!("HTTP {status}"),
                    )];
                    for name in ["Retry-After", "X-GitHub-Request-Id"] {
                        if let Some(value) = headers.get(&name.to_ascii_lowercase()) {
                            diagnostic.push(format!("{name}: {value}"));
                        }
                    }
                    if !message.trim().is_empty() {
                        diagnostic.push(message.trim().into());
                    }
                    (
                        diagnostic.join(": "),
                        retry_delay(status, &headers, &message, backoff, SystemTime::now()),
                    )
                },
            );
            (request, result)
        },
        remaining,
        |message| format!("retry would reach the GitHub parent check deadline: {message}"),
        |seconds, message| {
            eprintln!("GitHub rate limit for {endpoint}; retry in {seconds}s ({message})")
        },
        |seconds| sleep(Duration::from_secs(seconds)),
    )
    .map(|(output, _, offset)| output.stdout[offset..].to_vec())
}

#[cfg(not(verus_keep_ghost))]
type Headers = BTreeMap<String, String>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 540b93f9d2d80705aa762b8293434aa0caf855a450fa84f7c38bf73d01d2ce90 Use status_tokens, end_of_headers and conflicting_rate on the original lines and normalized header values.
pub(super) fn split_response(stdout: &[u8]) -> Result<(Option<u16>, Headers, &[u8]), String> {
    if !stdout.starts_with(b"HTTP/") {
        // gh can fail before receiving an HTTP response.
        return Ok((None, Headers::new(), stdout));
    }
    let mut lines = stdout.split_inclusive(|byte| *byte == b'\n');
    let first = lines.next().ok_or("missing GitHub HTTP status line")?;
    let first_text = String::from_utf8_lossy(first);
    let mut fields = first_text.split_ascii_whitespace();
    let version = fields
        .next()
        .and_then(|v| v.strip_prefix("HTTP/"))
        .unwrap_or_default();
    let status = fields
        .next()
        .filter(|code| status_tokens(version.as_bytes(), code.as_bytes()))
        .and_then(|code| code.parse().ok())
        .ok_or("invalid GitHub HTTP status line")?;
    let mut body_start = first.len();
    let mut headers = Headers::new();
    for line in lines {
        body_start += line.len();
        if end_of_headers(line) {
            return Ok((Some(status), headers, &stdout[body_start..]));
        }
        if let Some((name, value)) = String::from_utf8_lossy(line).split_once(':') {
            let key = name.to_ascii_lowercase();
            let value = value.trim();
            if conflicting_rate(status, &key, headers.get(&key).map(String::as_str), value) {
                return Err("conflicting GitHub rate limit headers".into());
            }
            headers.insert(key, value.into());
        }
    }
    Err("missing GitHub HTTP header terminator".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 10e3bcbc36ed7bf96d0a6c8bf5e2fc0dc1ba51095cdc11aacf232fc7fb72fde7 Project normalized header values, native dates and message observations into retry_after and retry_policy.
pub(super) fn retry_delay(
    status: Option<u16>,
    headers: &Headers,
    message: &str,
    backoff: u64,
    now: SystemTime,
) -> Option<(u64, bool)> {
    let message = message.to_ascii_lowercase();
    let remaining = headers.get("x-ratelimit-remaining").map(String::as_str);
    let after = retry_after(
        headers.get("retry-after").map(String::as_str),
        decimal_seconds,
        |text| {
            let delta = httpdate::parse_http_date(text)
                .ok()?
                .duration_since(now)
                .unwrap_or_default();
            Some((delta.as_secs(), delta.subsec_nanos() != 0))
        },
    );
    let network = status.is_none()
        && [
            "timed out",
            "i/o timeout",
            "connection reset",
            "unexpected eof",
            "tls handshake",
        ]
        .into_iter()
        .any(|reason| message.contains(reason));
    retry_policy(
        status,
        remaining,
        after,
        message.contains("rate limit"),
        network,
        backoff,
        |key| {
            let reset = headers.get(key).and_then(|value| decimal_seconds(value));
            let epoch_seconds = now.duration_since(UNIX_EPOCH).unwrap_or_default().as_secs();
            (reset, epoch_seconds)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 194c36d9c66e68dc608ea4c1c8eaac8ff29b89ba1899a336c67aec6e8dcf3712 Report the native u64 parse and decimal validation to seconds_value for overflow handling.
fn decimal_seconds(value: &str) -> Option<u64> {
    seconds_value(decimal(value.as_bytes(), false), value.parse().ok())
}
