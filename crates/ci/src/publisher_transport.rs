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
        let backoff = 1 << attempt;
        let (diagnostic, retry) = match request(until) {
            Err(error) if error.kind() == io::ErrorKind::TimedOut => {
                ("gh request timed out".into(), Some((backoff, false)))
            }
            Err(error) => return Err(error.to_string()),
            Ok(output) => {
                let (status, headers, received_body) = split_response(&output.stdout)?;
                if status == Some(304) {
                    return Err("unexpected HTTP 304 without a cached observation".into());
                }
                if output.status.success() {
                    if let Some(status) = status.filter(|status| !(200..300).contains(status)) {
                        return Err(format!(
                            "unexpected HTTP {status} from successful gh command"
                        ));
                    }
                    if now() >= deadline {
                        return Err("GitHub parent check deadline expired".into());
                    }
                    return Ok(received_body.to_vec());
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
        let Some((seconds, limited)) = retry.filter(|_| attempt + 1 < ATTEMPTS) else {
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
pub(super) fn split_response(stdout: &[u8]) -> Result<(Option<u16>, Headers, &[u8]), String> {
    if !stdout.starts_with(b"HTTP/") {
        // gh can fail before receiving an HTTP response.
        return Ok((None, Headers::new(), stdout));
    }
    let mut lines = stdout.split_inclusive(|byte| *byte == b'\n');
    let first = lines.next().ok_or("missing GitHub HTTP status line")?;
    let first_text = String::from_utf8_lossy(first);
    let status = first_text
        .split_ascii_whitespace()
        .nth(1)
        .filter(|code| code.len() == 3 && code.bytes().all(|byte| byte.is_ascii_digit()))
        .and_then(|code| code.parse().ok())
        .ok_or("invalid GitHub HTTP status line")?;
    let mut body_start = first.len();
    let mut headers = Headers::new();
    for line in lines {
        body_start += line.len();
        if matches!(line, b"\r\n" | b"\n") {
            return Ok((Some(status), headers, &stdout[body_start..]));
        }
        if let Some((name, value)) = String::from_utf8_lossy(line).split_once(':') {
            headers.insert(name.to_ascii_lowercase(), value.trim().into());
        }
    }
    Err("missing GitHub HTTP header terminator".into())
}

#[cfg(not(verus_keep_ghost))]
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
    let after = headers.get("retry-after");
    let limited = status == Some(429)
        || (status == Some(403)
            && (exhausted || after.is_some() || message.contains("rate limit")));
    if limited {
        let mut delay = 60 * backoff;
        if let Some(after) = after {
            if let Some(seconds) = decimal_seconds(after) {
                delay = seconds.max(1);
            } else if let Ok(date) = httpdate::parse_http_date(after) {
                let delta = date.duration_since(now).unwrap_or_default();
                delay = (delta.as_secs() + u64::from(delta.subsec_nanos() > 0)).max(1);
            }
        }
        if let Some(reset) = headers
            .get("x-ratelimit-reset")
            .filter(|_| exhausted)
            .and_then(|value| decimal_seconds(value))
        {
            let epoch_seconds = now.duration_since(UNIX_EPOCH).unwrap_or_default().as_secs();
            delay = delay.max(reset.saturating_add(1).saturating_sub(epoch_seconds));
        }
        return Some((delay, true));
    }
    let temporary = matches!(status, Some(404 | 408 | 500 | 502 | 503 | 504))
        || (status.is_none()
            && [
                "timed out",
                "i/o timeout",
                "connection reset",
                "unexpected eof",
                "tls handshake",
            ]
            .into_iter()
            .any(|reason| message.contains(reason)));
    temporary.then_some((backoff, false))
}

#[cfg(not(verus_keep_ghost))]
fn decimal_seconds(value: &str) -> Option<u64> {
    (!value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit()))
        .then(|| value.parse().unwrap_or(u64::MAX))
}
