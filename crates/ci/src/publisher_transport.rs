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
pub(crate) fn rate_delay(backoff:u64, after:Option<u64>, exhausted:bool, reset:Option<u64>, now:u64)
    -> (out:u64)
    ensures ({
        let base = match after {
            Some(n) => if n == 0 { 1int } else { n as int },
            None => if backoff * 60 > u64::MAX { u64::MAX as int } else { backoff * 60 },
        };
        let deadline = if exhausted && reset is Some {
            if reset.unwrap() == u64::MAX { u64::MAX as int } else { reset.unwrap() + 1 }
        } else { 0int };
        out == if deadline - now > base { deadline - now } else { base }
    }),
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
pub fn recovery(status:Option<u16>,exhausted:bool,after:bool,rate_message:bool,network:bool)
    -> (choice:Recovery)
    ensures
        choice is Limited <==> status == Some(429u16) || status == Some(403u16) && (exhausted || after || rate_message),
        choice is Temporary <==> match status {
            Some(s) => s == 404 || s == 408 || s == 500 || s == 502 || s == 503 || s == 504,
            None => network,
        },
{
    match status {
        Some(429) => Recovery::Limited,
        Some(403) if exhausted || after || rate_message => Recovery::Limited,
        Some(404 | 408 | 500 | 502 | 503 | 504) => Recovery::Temporary,
        None if network => Recovery::Temporary,
        _ => Recovery::Stop,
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

pub fn backoff(attempt:u32) -> (delay:Option<u64>)
    ensures delay == match attempt { 1 => Some(1u64), 2 => Some(2u64), 3 => Some(4u64), 4 => Some(8u64), _ => None },
{
    match attempt { 1 => Some(1), 2 => Some(2), 3 => Some(4), 4 => Some(8), _ => None }
}


pub(crate) fn retry_delay_fits(delay_ns: u128, remaining_ns: u128) -> (fits: bool)
    ensures fits == (delay_ns < remaining_ns),
{
    delay_ns < remaining_ns
}

}

#[cfg(not(verus_keep_ghost))]
const ATTEMPTS: u32 = 4;
#[cfg(not(verus_keep_ghost))]
const REQUEST_TIMEOUT: Duration = Duration::from_secs(120);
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
// verus-boundary 16ad77df35b695c11db8e5e03e1dcff2a0008b27691e519a050dd393b062967e Starts the OS process group and drains temporary output files after wait or termination.
pub(super) fn request(command: &mut Command, until: Instant) -> io::Result<Output> {
    // File-backed streams can be captured without waiting for pipe EOF after killing gh.
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    if Instant::now() >= until {
        return Err(io::ErrorKind::TimedOut.into());
    }
    let mut child = command
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?)
        .spawn()?;
    let status = match child.wait_timeout(until.saturating_duration_since(Instant::now())) {
        Ok(Some(status)) => status,
        result => {
            // The timed wait leaves the child unreaped, so its process group still has
            // the same identity. Finish termination and reap before another GET.
            if kill_process_group(Pid::from_child(&child), Signal::KILL).is_err() {
                child.kill()?;
            }
            child.wait()?;
            return Err(result
                .err()
                .unwrap_or_else(|| io::ErrorKind::TimedOut.into()));
        }
    };
    stdout.rewind()?;
    stderr.rewind()?;
    let mut output = Output {
        status,
        stdout: Vec::new(),
        stderr: Vec::new(),
    };
    stdout.read_to_end(&mut output.stdout)?;
    stderr.read_to_end(&mut output.stderr)?;
    Ok(output)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c50cb79e973afd88dd454d549681c8bdc84e2ffbc01fae91dd4985f96a0fa61 Samples time, invokes the GET and delays according to classify, retry_slot and retry_delay_fits.
pub(super) fn read_with_recovery(
    endpoint: &str,
    deadline: Instant,
    now: impl Fn() -> Instant,
    sleep: impl Fn(Duration),
    mut request: impl FnMut(Instant) -> io::Result<Output>,
) -> Result<Vec<u8>, String> {
    for attempt in 0..ATTEMPTS {
        let started = now();
        if started >= deadline {
            return Err("GitHub parent check deadline expired".into());
        }
        let until = (started + REQUEST_TIMEOUT).min(deadline);
        let backoff = backoff(attempt + 1).ok_or("invalid GET attempt")?;
        let (diagnostic, retry) = match request(until) {
            Err(error) if error.kind() == io::ErrorKind::TimedOut => {
                ("gh request timed out".into(), Some((backoff, false)))
            }
            Err(error) => return Err(error.to_string()),
            Ok(output) => {
                let (status, headers, received_body) = split_response(&output.stdout)?;
                match classify(status, output.status.success()) {
                    Reply::Cached => {
                        return Err("unexpected HTTP 304 without a cached observation".into());
                    }
                    Reply::Invalid(status) => {
                        return Err(format!(
                            "unexpected HTTP {status} from successful gh command"
                        ));
                    }
                    Reply::Body => {
                        if now() >= deadline {
                            return Err("GitHub parent check deadline expired".into());
                        }
                        return Ok(received_body.to_vec());
                    }
                    Reply::Failure => {}
                }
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
            }
        };
        let Some((seconds, limited)) = retry_slot(attempt, retry) else {
            return Err(diagnostic);
        };
        let delay = Duration::from_secs(seconds);
        if !retry_delay_fits(
            delay.as_nanos(),
            deadline.saturating_duration_since(now()).as_nanos(),
        ) {
            return Err(format!(
                "retry would reach the GitHub parent check deadline: {diagnostic}"
            ));
        }
        if limited {
            eprintln!("GitHub rate limit for {endpoint}; retry in {seconds}s ({diagnostic})");
        }
        sleep(delay);
    }
    unreachable!("last attempt returns its result")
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
// verus-boundary c034c95600c93f665a61a066723793f67c570177c78987096d0cef7fb4e5f903 Pass native dates, reset values and message observations to recovery, round_up and rate_delay.
pub(super) fn retry_delay(
    status: Option<u16>,
    headers: &Headers,
    message: &str,
    backoff: u64,
    now: SystemTime,
) -> Option<(u64, bool)> {
    let message = message.to_ascii_lowercase();
    let exhausted = headers
        .get("x-ratelimit-remaining")
        .is_some_and(|value| value == "0");
    let after = headers.get("retry-after").and_then(|text| {
        decimal_seconds(text).or_else(|| {
            let delta = httpdate::parse_http_date(text)
                .ok()?
                .duration_since(now)
                .unwrap_or_default();
            Some(round_up(delta.as_secs(), delta.subsec_nanos() != 0))
        })
    });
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
    match recovery(
        status,
        exhausted,
        after.is_some(),
        message.contains("rate limit"),
        network,
    ) {
        Recovery::Temporary => Some((backoff, false)),
        Recovery::Stop => None,
        Recovery::Limited => {
            let reset = headers
                .get("x-ratelimit-reset")
                .and_then(|value| decimal_seconds(value));
            let epoch_seconds = now.duration_since(UNIX_EPOCH).unwrap_or_default().as_secs();
            Some((
                rate_delay(backoff, after, exhausted, reset, epoch_seconds),
                true,
            ))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 194c36d9c66e68dc608ea4c1c8eaac8ff29b89ba1899a336c67aec6e8dcf3712 Report the native u64 parse and decimal validation to seconds_value for overflow handling.
fn decimal_seconds(value: &str) -> Option<u64> {
    seconds_value(decimal(value.as_bytes(), false), value.parse().ok())
}
