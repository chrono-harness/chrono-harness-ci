#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

fn only_coherent_rate_fields_can_extend_the_delay() {
    use policy::active_publisher::transport::{conflicting_rate,rate_delay,round_up,seconds_value};
    use policy::active_publisher::transport::end_of_headers;
    let a:&[u8]=&[10u8];
    let b:&[u8]=&[13u8,10];
    let c:&[u8]=&[13u8];
    assert(a@ =~= seq![10u8]);
    assert(b@ =~= seq![13u8,10u8]);
    assert(c@[0] != seq![10u8][0] && c.len() != seq![13u8,10u8].len());
    let lf=end_of_headers(a);
    let crlf=end_of_headers(b);
    let truncated=end_of_headers(c);
    assert(lf && crlf && !truncated);
    let conflict = conflicting_rate(403,"retry-after",Some("5"),"1");
    let same = conflicting_rate(403,"retry-after",Some("5"),"5");
    let fresh = conflicting_rate(403,"retry-after",None,"5");
    let throttled = conflicting_rate(429,"retry-after",Some("5"),"1");
    let body = conflicting_rate(200,"retry-after",Some("5"),"1");
    assert(throttled && !body);
    assert(conflict && !same && !fresh);
    let from_date = round_up(1,true);
    let exact = round_up(2,false);
    assert(from_date == 2 && exact == 2);
    let primary=rate_delay(1,Some(30),true,Some(200),100);
    let secondary=rate_delay(1,Some(140),true,Some(200),100);
    let other=rate_delay(2,None,false,Some(500),100);
    let zero=rate_delay(1,Some(0),true,Some(99),101);
    let limit=rate_delay(u64::MAX,None,true,Some(u64::MAX),100);
    assert(primary==101 && secondary==140 && other==120 && zero==1 && limit==u64::MAX);
    let overflowing=seconds_value(true,None);
    let invalid=seconds_value(false,Some(8));
    assert(overflowing==Some(u64::MAX) && invalid is None);
}

fn only_an_explicit_limit_can_use_a_reset() {
    use policy::active_publisher::transport::{retry_after, retry_policy};
    let number = |s: &str| -> (n: Option<u64>)
        requires s@ == "8"@, ensures n == Some(8u64), { Some(8u64) };
    let skip_date = |_: &str| -> Option<(u64,bool)> requires false, { panic!() };
    let seconds = retry_after(Some("8"), number, skip_date);
    assert(seconds == Some(8u64));
    let missing = retry_after(None, number, skip_date);
    assert(missing is None);
    let not_decimal = |_: &str| -> (n: Option<u64>) ensures n is None, { None };
    let date = |s: &str| -> (d: Option<(u64,bool)>)
        requires s@ == "date"@, ensures d == Some((1u64,true)), { Some((1u64,true)) };
    let rounded = retry_after(Some("date"), not_decimal, date);
    assert(rounded == Some(2u64));

    proof { reveal_strlit("00"); reveal_strlit("0"); }
    assert("00"@.len() != "0"@.len());
    let skip = |_: &'static str| -> (Option<u64>,u64) requires false, { panic!() };
    let denied = retry_policy(Some(403), Some("00"), missing, false, true, 2, skip);
    let temporary = retry_policy(None, Some("0"), seconds, false, true, 2, skip);
    assert(denied is None && temporary == Some((2u64,false)));
    let reset = |key: &'static str| -> (r: (Option<u64>,u64))
        requires key@ == "x-ratelimit-reset"@,
        ensures r == (Some(110u64),100u64), { (Some(110u64),100u64) };
    let exhausted = retry_policy(Some(403), Some("0"), seconds, false, false, 2, reset);
    let secondary = retry_policy(Some(429), None, rounded, false, false, 2, reset);
    assert(exhausted == Some((11u64,true)) && secondary == Some((2u64,true)));
}

fn a_stopped_retry_never_reads_the_clock_or_replaces_the_last_error() {
    use policy::active_publisher::transport::wait_for_retry;
    let no_clock = || -> u128 requires false, { panic!() };
    let no_expiry = |_: u8| -> u8 requires false, { panic!() };
    let quiet = |_: u64, _: u8| requires false, {};
    let no_sleep = |_: u64| requires false, {};
    let final_error = wait_for_retry(3, Some((1u64,true)), 37u8, no_clock, no_expiry, quiet, no_sleep);
    let denied = wait_for_retry(0, None, 9u8, no_clock, no_expiry, quiet, no_sleep);
    assert(final_error == Err::<(),u8>(37) && denied == Err::<(),u8>(9));

    let exact = || -> (n:u128) ensures n == 1_000_000_000, { 1_000_000_000u128 };
    let expire = |e:u8| -> (d:u8) requires e == 37, ensures d == 41, { 41u8 };
    let failed = wait_for_retry(0, Some((1u64,true)), 37u8, exact, expire, quiet, no_sleep);
    assert(failed == Err::<(),u8>(41));
    let spare = || -> (n:u128) ensures n == 1_000_000_001, { 1_000_000_001u128 };
    let warn = |n:u64,e:u8| requires n == 1 && e == 37, {};
    let sleep = |n:u64| requires n == 1, {};
    let limited = wait_for_retry(2, Some((1u64,true)), 37u8, spare, no_expiry, warn, sleep);
    let ordinary = wait_for_retry(2, Some((1u64,false)), 9u8, spare, no_expiry, quiet, sleep);
    assert(limited is Ok && ordinary is Ok);
}

fn get_checks_the_return_time_and_keeps_the_received_value() {
    use policy::active_publisher::transport::{get_once,Observation,Diagnostic};
    let body = |ns:u64| -> (r:Observation<u8,u8>)
        requires ns == 120_000_000_000,
        ensures r == Observation::<u8,u8>::Response(Some(200u16),true,19),
        { Observation::Response(Some(200u16),true,19u8) };
    let expired = || -> (ns:u128) ensures ns == 0, { 0u128 };
    let fresh = || -> (ns:u128) ensures ns == 1, { 1u128 };
    let report = |d:Diagnostic| -> (code:u8)
        ensures code == if d is Expired { 11int } else { 12int },
        { match d { Diagnostic::Expired => 11u8, _ => 12u8 } };
    let failed = |_:Option<u16>,_:u8,_:u64| -> (u8,Option<(u64,bool)>) { (13u8,None) };
    let late = get_once(121_000_000_000,1,body,expired,report,failed);
    let ok = get_once(121_000_000_000,1,body,fresh,report,failed);
    assert(late == Err::<u8,_>((11u8,None)) && ok == Ok::<u8,(u8,Option<(u64,bool)>)>(19));
    let skip = |_:u64| -> Observation<u8,u8> requires false, { panic!() };
    let before = get_once(0,1,skip,fresh,report,failed);
    assert(before == late);
    let denied = |ns:u64| -> (r:Observation<u8,u8>)
        requires ns == 1, ensures r == Observation::<u8,u8>::Error(17), { Observation::Error(17u8) };
    let stopped = get_once(1,2,denied,fresh,report,failed);
    assert(stopped == Err::<u8,_>((17u8,None)));
}

fn get_continues_from_the_retry_and_stops_on_the_first_terminal_result() {
    use policy::active_publisher::transport::{get_until_final,get_trace};
    let read = |s:u8,n:u64| -> (r:(u8,Result<u8,(u8,Option<(u64,bool)>)>))
        ensures r == if s == 0 && n == 1 { (1u8,Err((3u8,Some((1u64,false))))) }
            else if s == 1 && n == 2 { (2u8,Err((9u8,None))) }
            else { (3u8,Ok(7u8)) },
    {
        if s == 0 && n == 1 { (1u8,Err((3u8,Some((1u64,false))))) }
        else if s == 1 && n == 2 { (2u8,Err((9u8,None))) }
        else { (3u8,Ok(7u8)) }
    };
    let clock = || -> (ns:u128) ensures ns == 1_000_000_001, { 1_000_000_001u128 };
    let expired = |_:u8| -> u8 { 5u8 };
    let warn = |_:u64,_:u8| {};
    let sleep = |_:u64| {};
    let stopped = get_until_final(0u8,read,clock,expired,warn,sleep);
    let first = get_until_final(2u8,read,clock,expired,warn,sleep);
    proof { reveal_with_fuel(get_trace,2); }
    assert(stopped == Err::<u8,u8>(9) && first == Ok::<u8,u8>(7));
}

fn cleanup_errors_precede_the_wait_error_but_never_replace_a_normal_exit() {
    use policy::active_publisher::transport::request_status;
    let start = || -> (r:Result<u8,u8>) ensures r == Ok::<u8,u8>(1), { Ok(1u8) };
    let failed = |c:u8| -> (r:(u8,Result<Option<u8>,u8>))
        ensures r == (c,Err::<Option<u8>,u8>(2)), { (c,Err(2u8)) };
    let exited = |c:u8| -> (r:(u8,Result<Option<u8>,u8>))
        ensures r == (c,Ok::<Option<u8>,u8>(Some(7u8))), { (c,Ok(Some(7u8))) };
    let sent = |c:u8| -> (r:(u8,bool)) ensures r == (c,true), { (c,true) };
    let missed = |c:u8| -> (r:(u8,bool)) ensures r == (c,false), { (c,false) };
    let kill = |c:u8| -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(3), { Err(3u8) };
    let reap = |c:u8| -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(4), { Err(4u8) };
    let done = |c:u8| -> (r:Result<u8,u8>) ensures r == Ok::<u8,u8>(c), { Ok(c) };
    let timeout = || -> (e:u8) ensures e == 5, { 5u8 };
    let normal = request_status(1,start,exited,missed,kill,reap,timeout);
    let original = request_status(1,start,failed,sent,kill,done,timeout);
    let fallback = request_status(1,start,failed,missed,kill,reap,timeout);
    let cleanup = request_status(1,start,failed,missed,done,reap,timeout);
    assert(normal == Ok::<u8,u8>(7) && original == Err::<u8,u8>(2));
    assert(fallback == Err::<u8,u8>(3) && cleanup == Err::<u8,u8>(4));
}

fn rewind_failures_precede_reads_and_streams_stay_in_order() {
    use policy::active_publisher::transport::request_streams;
    let rewind = |f:u8| -> (r:Result<u8,u8>) ensures r == Ok::<u8,u8>(f), { Ok(f) };
    let fail_second = |f:u8| -> (r:Result<u8,u8>)
        ensures r == if f == 2 { Err::<u8,u8>(9) } else { Ok(f) },
        { if f == 2 { Err(9u8) } else { Ok(f) } };
    let failed = |f:u8| -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(f), { Err(f) };
    let status:Result<u8,u8> = Ok(7u8);
    let ready = request_streams(status,1u8,2u8,rewind,rewind);
    let seek = request_streams(status,1u8,2u8,fail_second,failed);
    let read = request_streams(status,1u8,2u8,rewind,failed);
    let last = request_streams(status,1u8,2u8,rewind,fail_second);
    assert(ready == Ok::<_,u8>((7u8,1u8,2u8)));
    assert(seek == Err::<(u8,u8,u8),_>(9u8) && last == seek);
    assert(read == Err::<(u8,u8,u8),_>(1u8));
}

fn only_unambiguous_dispatch_responses_name_a_run() {
    use policy::active_publisher::dispatch_id;
    use policy::active_publisher::transport::status_tokens;
    let good = status_tokens(&[50u8,46,48], &[52u8,50,57]);
    let short = status_tokens(&[50u8], &[50u8,48,48]);
    let empty = status_tokens(&[], &[52u8,50,57]);
    let junk = status_tokens(&[50u8,120,48], &[52u8,50,57]);
    let wrong = status_tokens(&[50u8], &[52u8,50,120]);
    assert(good && short && !empty && !junk && !wrong);
    let absent = dispatch_id(None,None,None);
    let one = dispatch_id(None,None,Some(19));
    let same = dispatch_id(Some(19),Some(19),Some(19));
    let different = dispatch_id(Some(17),Some(29),None);
    let invalid = dispatch_id(None,Some(17),Some(0));
    assert(absent == 0 && one == 19 && same == 19 && different == 0 && invalid == 0);
}

fn denied_and_expired_requests_stop() {
    use policy::active_publisher::transport::{classify,recovery,retry_slot,backoff};
    let denied = recovery(Some(403),false,false,false,true);
    let limited = recovery(Some(403),true,false,false,false);
    let timeout = recovery(None,false,false,false,true);
    let cached = classify(Some(304),true);
    let wrong = classify(Some(500),true);
    let last = retry_slot(3,Some((1u64,true)));
    let invalid = backoff(0);
    assert(denied is Stop && limited is Limited && timeout is Temporary);
    assert(cached is Cached && wrong is Invalid && last is None && invalid is None);
}

fn a_retry_requires_time_for_a_new_read() {
    use policy::active_publisher::transport::retry_delay_fits;
    let expired = retry_delay_fits(0, 0);
    let exact = retry_delay_fits(1_000_000_000, 1_000_000_000);
    let fits = retry_delay_fits(1_000_000_000, 1_000_000_001);
    assert(!expired && !exact && fits);
}

fn checkpoint_requires_the_attempt_to_still_be_active(
    row: &policy::PublisherRun<'_>, policy: &policy::PublisherPolicy<'_>,
    repository: &str, run: u64, attempt: u64,
)
    requires
        row.attempt != Some(attempt)
            || (row.status is Some && row.status.unwrap()@ == "completed"@),
{
    proof {
        reveal_strlit("completed");
        reveal_strlit("in_progress");
        assert("completed"@.len() != "in_progress"@.len());
    }
    let admitted = policy::admits_publisher(row, policy, repository, run, attempt);
    assert(!admitted);
}

fn a_manual_publication_needs_both_actor_identities(
    row: &policy::PublisherRun<'_>, policy: &policy::PublisherPolicy<'_>,
    repository: &str, run: u64, attempt: u64, login: &str,
)
    requires
        row.event is Some && row.event.unwrap()@ == "workflow_dispatch"@,
        policy.manual_actor == Some(login),
        row.actor is None || row.actor.unwrap()@ != login@
            || row.triggering_actor is None || row.triggering_actor.unwrap()@ != login@,
{
    let admitted = policy::admits_publisher(row, policy, repository, run, attempt);
    assert(!admitted);
}

}

#[cfg(not(verus_keep_ghost))]
#[path = "../../ci/src/publisher_transport.rs"]
mod transport;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::transport;
    use serde_json::{Value, json};
    use std::{
        cell::{Cell, RefCell},
        fs, io,
        os::unix::{fs::symlink, process::ExitStatusExt},
        process::{Command, ExitStatus, Output},
        time::{Duration, Instant, UNIX_EPOCH},
    };

    struct Replay {
        root: tempfile::TempDir,
        fixture: Value,
    }

    #[test]
    fn dispatch_retries_only_confirmed_rate_rejections() {
        use std::io::Write;
        use std::process::Stdio;
        let root = tempfile::tempdir().unwrap();
        let classify = |success: bool, attempt: u32, stdout: &str, stderr: &str| {
            let mut child = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(root.path())
                .env("PATH", root.path())
                .arg("classify-workflow-dispatch")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            let input = json!({"success":success, "attempt":attempt, "stdout":stdout, "stderr":stderr, "now":100});
            child
                .stdin
                .take()
                .unwrap()
                .write_all(input.to_string().as_bytes())
                .unwrap();
            let result = child.wait_with_output().unwrap();
            assert!(result.status.success());
            serde_json::from_slice::<Value>(&result.stdout).unwrap()
        };
        for field in ["id", "run_id", "workflow_run_id"] {
            let reply = classify(true, 1, &json!({(field):19}).to_string(), "");
            assert_eq!(reply, json!({"action":"run", "id":19}));
        }
        for body in [
            "HTTP/2.0 204 OK\r\n\r\n",
            "{\"id\":",
            "{\"id\":true}",
            "{\"id\":0}",
            "{\"workflow_run_id\":null,\"run_id\":22}",
        ] {
            assert_eq!(classify(true, 1, body, "")["action"], "observe");
        }
        for output in ["", "HTTP/2.0 500 Failed\r\n\r\n", "HTTP/2.0 429 truncated"] {
            assert_eq!(
                classify(false, 1, output, "HTTP 429 rate limit")["action"],
                "observe"
            );
        }
        for (name, left, right) in [
            ("x-ratelimit-remaining", "5", "0"),
            ("retry-after", "15", "1"),
            ("x-ratelimit-reset", "111", "500"),
        ] {
            for (a, b) in [(left, right), (right, left)] {
                let wire = format!(
                    "HTTP/2 403 Forbidden\r\n{name}: {a}\r\n{}: {b}\r\n\r\n",
                    name.to_ascii_uppercase()
                );
                let actual = classify(false, 1, &wire, "");
                assert_eq!(actual["action"], "observe", "{wire:?} {actual}");
            }
        }
        // Quota exhaustion uses the exact header text, even when a reset is present.
        for (remaining, action) in [("0", "retry"), ("00", "reject"), ("+0", "reject")] {
            let wire = format!(
                "HTTP/2 403 Forbidden\nX-RateLimit-Remaining: {remaining}\nX-RateLimit-Reset: 200\n\n"
            );
            let answer = classify(false, 1, &wire, "");
            assert_eq!(answer["action"], action, "{wire:?}");
            if action == "retry" {
                assert_eq!(answer["seconds"], 101);
            }
        }
        for after in ["", "bogus", "-1"] {
            let wire = format!("HTTP/2 403 Forbidden\nRetry-After: {after}\n\n");
            assert_eq!(classify(false, 1, &wire, "")["action"], "reject");
        }
        for (headers, seconds) in [
            ("Retry-After: 13\nretry-after: 13\n", 13),
            ("Retry-After: Thu, 01 Jan 1970 00:01:42 GMT\n", 2),
            ("Link: first\nLink: second\nX-RateLimit-Remaining: 0\n", 60),
            (
                "Retry-After: invalid\nX-RateLimit-Remaining: 0\nX-RateLimit-Reset: 200\n",
                101,
            ),
        ] {
            let wire = format!("HTTP/2 403 Forbidden\n{headers}\n");
            let reply = classify(false, 1, &wire, "");
            assert_eq!(reply["action"], "retry", "{wire:?} {reply}");
            assert_eq!(reply["seconds"], seconds);
        }
        let delayed = classify(false, 1, "HTTP/2 429 Busy\nRetry-After: nope\n\n", "");
        assert_eq!(delayed["seconds"], 60);
        let limited = "HTTP/2.0 403 Forbidden\r\nRetry-After: 17\r\nX-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 500\r\nX-GitHub-Request-Id: A:B\r\n\r\n";
        let reply = classify(false, 3, limited, "truncated");
        assert_eq!(reply["action"], "retry");
        assert_eq!(reply["seconds"], 401);
        assert!(reply["diagnostic"].as_str().unwrap().contains("A:B"));
        assert_eq!(classify(false, 4, limited, "")["action"], "reject");
        assert_eq!(
            classify(false, 1, "HTTP/2 403 Forbidden\n\n", "")["action"],
            "reject"
        );
        assert_eq!(
            classify(false, 1, "HTTP/2 422 Invalid\n\n", "")["action"],
            "reject"
        );
        assert_eq!(
            classify(false, 2, "HTTP/2 429 Busy\n\n", "")["seconds"],
            120
        );
        let mut uncertain = Vec::new();
        for wire in [
            "HTTP/unknown 429 Busy\r\n\r\n",
            "HTTP/ 429 Busy\n\n",
            "HTTP/2x 403 Denied\nRetry-After: 3\n\n",
            "HTTP/2.0.0 429 Busy\n\n",
            "HTTP/2 0429 Busy\n\n",
        ] {
            uncertain.push(classify(false, 1, wire, ""));
        }
        for wire in [
            "HTTP/2 200 OK\r\n\r\n{\"id\":17,\"id\":29}",
            "HTTP/2 200 OK\r\n\r\n{\"id\":17,\"\\u0069d\":29}",
            "HTTP/2 429 Busy\r\n\r\n{\"id\":19}",
            "HTTP/2 204 No Content\r\n\r\n{\"id\":19}",
            "{\"workflow_run_id\":17,\"run_id\":29}",
            "{\"run_id\":17,\"id\":0}",
        ] {
            uncertain.push(classify(true, 1, wire, ""));
        }
        assert!(
            uncertain.iter().all(|reply| reply["action"] == "observe"),
            "{uncertain:?}"
        );
        for wire in [
            "HTTP/1.1 200 OK\r\n\r\n{\"workflow_run_id\":19,\"id\":19}",
            "HTTP/2.0 200 OK\n\n{\"id\":19,\"run_id\":19}",
            "HTTP/2 200 OK\r\n\r\n{\"run_id\":19}",
        ] {
            assert_eq!(classify(true, 1, wire, ""), json!({"action":"run","id":19}));
        }
    }

    impl Replay {
        fn new() -> Self {
            let root = tempfile::tempdir().unwrap();
            symlink(
                env!("CARGO_BIN_EXE_mock-publisher-gh"),
                root.path().join("gh"),
            )
            .unwrap();
            Self {
                root,
                fixture: serde_json::from_str(include_str!("fixtures/active-publisher.json"))
                    .unwrap(),
            }
        }

        fn set_response(&self, body: &Value) {
            fs::write(self.root.path().join("response.json"), body.to_string()).unwrap();
        }

        fn command(&self) -> Command {
            let mut command = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
            command
                .current_dir(self.root.path())
                .env("PATH", self.root.path())
                .env("GITHUB_REPOSITORY", self.input("repository"))
                .env(
                    "CHRONO_PUBLISHER_POLICY",
                    self.fixture["policy"].to_string(),
                )
                .env("PUBLISHER_FIXTURE_ENDPOINT", self.endpoint())
                .arg("verify-active-publisher");
            command
        }

        fn input(&self, field: &str) -> &str {
            self.fixture["inputs"][field].as_str().unwrap()
        }

        fn endpoint(&self) -> String {
            format!(
                "repos/{}/actions/runs/{}",
                self.input("repository"),
                self.input("run")
            )
        }

        fn args(&self) -> [&str; 4] {
            [
                self.input("run"),
                self.input("attempt"),
                self.input("source"),
                self.input("batch"),
            ]
        }

        fn verify(&self) -> Output {
            self.command().args(self.args()).output().unwrap()
        }

        fn request_count(&self) -> usize {
            let path = self.root.path().join("requests");
            if !path.exists() {
                return 0;
            }
            fs::read_to_string(path).unwrap().lines().count()
        }
    }

    fn expect(output: Output, code: i32, diagnostic: &str) {
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(code), "{stderr}");
        assert!(output.stdout.is_empty(), "{:?}", output.stdout);
        if code == 0 {
            assert!(stderr.is_empty(), "{stderr}");
        } else {
            assert!(stderr.contains(diagnostic), "{stderr}");
        }
    }

    #[test]
    fn original_download_and_checkpoint_checks_read_separately() {
        let replay = Replay::new();
        for observation in replay.fixture["original_observations"].as_array().unwrap() {
            replay.set_response(&observation["row"]);
            expect(replay.verify(), 0, "");
        }
        assert_eq!(replay.request_count(), 2);
    }

    #[test]
    fn checkpoint_gate_rejects_completion_or_a_new_attempt_after_download() {
        let replay = Replay::new();
        let original = &replay.fixture["original_observations"][0]["row"];
        let mut next_attempt = original.clone();
        next_attempt["run_attempt"] = json!(2);
        for second in [
            &replay.fixture["completed_observation"]["row"],
            &next_attempt,
        ] {
            replay.set_response(original);
            expect(replay.verify(), 0, "");
            replay.set_response(second);
            expect(
                replay.verify(),
                2,
                "is not the active protected publisher attempt 1",
            );
        }
        assert_eq!(replay.request_count(), 4);
    }

    #[test]
    fn both_cli_calls_recover_a_temporary_read_failure() {
        let replay = Replay::new();
        let transient = replay.root.path().join("transient-on-read");
        fs::write(&transient, "1").unwrap();
        replay.set_response(&replay.fixture["original_observations"][0]["row"]);
        expect(replay.verify(), 0, "");
        assert_eq!(replay.request_count(), 2);

        fs::write(&transient, "3").unwrap();
        replay.set_response(&replay.fixture["completed_observation"]["row"]);
        expect(replay.verify(), 2, "is not the active protected publisher");
        assert_eq!(replay.request_count(), 4);
    }

    #[test]
    fn policy_controls_events_and_the_dispatched_source_can_differ() {
        let replay = Replay::new();
        let mut row = replay.fixture["original_observations"][0]["row"].clone();
        row["event"] = json!("schedule");
        row["head_sha"] = json!("a".repeat(40));
        assert_ne!(row["head_sha"], replay.input("source"));
        replay.set_response(&row);
        expect(replay.verify(), 0, "");

        let manual_actor = &replay.fixture["policy"]["manual_actor"];
        row["event"] = json!("workflow_dispatch");
        row["actor"] = json!({"login": manual_actor});
        row["triggering_actor"] = row["actor"].clone();
        replay.set_response(&row);
        expect(replay.verify(), 0, "");
        let mut manual_disabled = replay.fixture["policy"].clone();
        manual_disabled
            .as_object_mut()
            .unwrap()
            .remove("manual_actor");
        expect(
            replay
                .command()
                .env("CHRONO_PUBLISHER_POLICY", manual_disabled.to_string())
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "is not the active protected publisher",
        );
        for key in ["actor", "triggering_actor"] {
            for wrong in [json!({"login":"someone-else"}), Value::Null] {
                let mut refused = row.clone();
                refused[key] = wrong;
                replay.set_response(&refused);
                expect(replay.verify(), 2, "is not the active protected publisher");
            }
        }
    }

    #[test]
    fn invalid_identity_and_transport_responses_fail_closed() {
        let replay = Replay::new();
        let row = &replay.fixture["original_observations"][0]["row"];
        for (key, wrong) in [
            ("id", json!(1)),
            ("id", Value::Null),
            ("run_attempt", json!("1")),
            ("path", json!(".github/workflows/other.yml")),
            ("head_branch", json!("topic")),
            ("repository", json!({"full_name":"other/trureturing"})),
            ("head_repository", json!({"full_name":"fork/trureturing"})),
            ("head_repository", Value::Null),
            ("event", json!("pull_request")),
            ("status", json!("queued")),
        ] {
            let mut refused = row.clone();
            refused[key] = wrong;
            replay.set_response(&refused);
            expect(replay.verify(), 2, "is not the active protected publisher");
        }
        replay.set_response(row);
        fs::write(
            replay.root.path().join("failure"),
            "HTTP 403 from offline fixture",
        )
        .unwrap();
        expect(replay.verify(), 2, "HTTP 403 from offline fixture");
        assert_eq!(replay.request_count(), 11);
        fs::remove_file(replay.root.path().join("failure")).unwrap();
        for malformed in ["", "{", r#"{"id":1,"id":2}"#] {
            fs::write(replay.root.path().join("response.json"), malformed).unwrap();
            expect(replay.verify(), 2, "invalid GitHub run");
        }
        fs::remove_file(replay.root.path().join("gh")).unwrap();
        expect(replay.verify(), 2, "read GitHub run");
    }

    #[test]
    fn last_nanosecond_allows_one_more_get_but_the_last_attempt_never_sleeps() {
        let start = Instant::now();
        let clock = Cell::new(start);
        let deadline = start + Duration::new(1, 1);
        let mut reads = 0;
        let body = transport::read_with_recovery(
            "fixture",
            deadline,
            || clock.get(),
            |delay| {
                assert_eq!(delay, Duration::from_secs(1));
                clock.set(clock.get() + delay);
            },
            |until| {
                assert_eq!(until, deadline);
                reads += 1;
                match reads {
                    1 => response(1, "HTTP/2 429\nRetry-After: 1\n\n", ""),
                    2 => {
                        assert_eq!(until - clock.get(), Duration::from_nanos(1));
                        response(0, "HTTP/2 200\n\nready", "")
                    }
                    _ => panic!("read again after success"),
                }
            },
        );
        assert_eq!(body, Ok(b"ready".to_vec()));
        assert_eq!(reads, 2);

        let mut reads = 0;
        let sleeps = Cell::new(0);
        let error = transport::read_with_recovery(
            "fixture",
            start + Duration::from_secs(120),
            || start,
            |delay| {
                assert_eq!(delay, Duration::from_secs(3));
                sleeps.set(sleeps.get() + 1);
            },
            |_| {
                reads += 1;
                response(1, "HTTP/2 403\nRetry-After: 3\n\n", &format!("try {reads}"))
            },
        );
        assert_eq!(error, Err("HTTP 403: Retry-After: 3: try 4".to_string()));
        assert_eq!((reads, sleeps.get()), (4, 3));
    }

    #[test]
    fn a_success_at_the_deadline_is_too_late() {
        let start = Instant::now();
        let clock = Cell::new(start);
        let deadline = start + Duration::from_secs(5);
        let result = transport::read_with_recovery(
            "fixture",
            deadline,
            || clock.get(),
            |_| panic!("late success must not retry"),
            |until| {
                assert_eq!(clock.replace(until), start);
                assert_eq!(until, deadline);
                response(0, "HTTP/2 200\n\nlate", "")
            },
        );
        assert_eq!(result, Err("GitHub parent check deadline expired".into()));
    }

    #[test]
    fn a_non_timeout_after_a_retry_is_final() {
        let start = Instant::now();
        let clock = Cell::new(start);
        let mut calls = 0;
        let result = transport::read_with_recovery(
            "fixture",
            start + Duration::from_secs(125),
            || clock.get(),
            |delay| {
                assert_eq!(delay, Duration::from_secs(1));
                assert_eq!(clock.replace(start + delay), start);
            },
            |until| {
                assert_eq!(until, clock.get() + Duration::from_secs(120));
                calls += 1;
                match calls {
                    1 => response(1, "HTTP/2 503\n\n", "retry"),
                    2 => Err(io::Error::new(
                        io::ErrorKind::PermissionDenied,
                        "read denied",
                    )),
                    _ => response(0, "HTTP/2 200\n\nwrong", ""),
                }
            },
        );
        assert_eq!(result, Err("read denied".into()));
        assert_eq!(calls, 2);
    }

    fn response(code: i32, stdout: &str, stderr: &str) -> io::Result<Output> {
        Ok(Output {
            status: ExitStatus::from_raw(code << 8),
            stdout: stdout.as_bytes().into(),
            stderr: stderr.as_bytes().into(),
        })
    }

    #[test]
    fn retry_classes_and_rate_limit_headers_match_the_original() {
        let now = UNIX_EPOCH + Duration::from_millis(100_500);
        let mut headers = std::collections::BTreeMap::new();
        let retry = |status, headers: &std::collections::BTreeMap<_, _>, message: &str| {
            transport::retry_delay(status, headers, message, 2, now)
        };

        for status in [404, 408, 500, 502, 503, 504] {
            assert_eq!(retry(Some(status), &headers, ""), Some((2, false)));
        }
        for status in [400, 401, 403, 405, 409, 501] {
            assert_eq!(retry(Some(status), &headers, "TLS handshake"), None);
        }
        for message in [
            "timed out",
            "i/o timeout",
            "connection reset",
            "unexpected EOF",
            "TLS handshake",
        ] {
            assert_eq!(retry(None, &headers, message), Some((2, false)));
        }
        assert_eq!(retry(None, &headers, "gh authentication failed"), None);
        assert_eq!(retry(Some(429), &headers, ""), Some((120, true)));
        assert_eq!(
            retry(Some(403), &headers, "API RATE LIMIT"),
            Some((120, true))
        );

        for (after, seconds) in [
            ("0", 1),
            ("8", 8),
            ("Thu, 01 Jan 1970 00:01:42 GMT", 2),
            ("Thu, 01 Jan 1970 00:01:00 GMT", 1),
            ("999999999999999999999999", u64::MAX),
        ] {
            headers.insert("retry-after".into(), after.into());
            assert_eq!(retry(Some(403), &headers, ""), Some((seconds, true)));
        }
        headers.insert("retry-after".into(), "invalid".into());
        assert_eq!(retry(Some(429), &headers, ""), Some((120, true)));
        assert_eq!(retry(Some(403), &headers, ""), None);
        headers.insert("retry-after".into(), "5".into());
        headers.insert("x-ratelimit-remaining".into(), "0".into());
        headers.insert("x-ratelimit-reset".into(), "110".into());
        assert_eq!(retry(Some(403), &headers, ""), Some((11, true)));
    }

    #[test]
    fn retry_attempts_and_deadline_use_one_monotonic_budget() {
        let start = Instant::now();
        let clock = Cell::new(start);
        let sleeps = RefCell::new(Vec::new());
        let mut cutoffs = Vec::new();
        let err = transport::read_with_recovery(
            "fixture",
            start + Duration::from_secs(130),
            || clock.get(),
            |delay| {
                sleeps.borrow_mut().push(delay.as_secs());
                clock.set(clock.get() + delay);
            },
            |until| {
                cutoffs.push((until - clock.get()).as_secs());
                if cutoffs.len() == 1 {
                    clock.set(until);
                    return Err(io::ErrorKind::TimedOut.into());
                }
                response(1, "HTTP/2 503\r\n\r\n{}", "unavailable")
            },
        )
        .unwrap_err();
        assert!(err.contains("HTTP 503"), "{err}");
        assert_eq!(cutoffs, [120, 9, 7, 3]);
        assert_eq!(sleeps.into_inner(), [1, 2, 4]);

        let err = transport::read_with_recovery(
            "fixture",
            start + Duration::from_secs(1),
            || start,
            |_| panic!("retry would reach the deadline"),
            |until| {
                assert_eq!(until, start + Duration::from_secs(1));
                response(1, "", "gh: unavailable (HTTP 503)")
            },
        )
        .unwrap_err();
        assert!(err.contains("deadline: HTTP 503"), "{err}");

        let err = transport::read_with_recovery(
            "fixture",
            start,
            || start,
            |_| panic!("unexpected sleep"),
            |_| panic!("unexpected read"),
        )
        .unwrap_err();
        assert!(err.contains("deadline expired"), "{err}");
    }

    #[test]
    fn retry_returns_the_first_successful_body_and_rejects_a_cached_response() {
        let start = Instant::now();
        let mut replies = [
            response(1, "HTTP/1.1 503 Service Unavailable\n\n{}", "HTTP 403"),
            response(
                0,
                "HTTP/2.0 200 OK\r\nDate: test\r\nRetry-After: 10\r\nRetry-After: 5\r\n\r\n{\"status\":\"completed\"}",
                "",
            ),
        ]
        .into_iter();
        assert_eq!(
            transport::read_with_recovery(
                "fixture",
                start + Duration::from_secs(120),
                || start,
                |delay| assert_eq!(delay.as_secs(), 1),
                |_| replies.next().unwrap(),
            )
            .unwrap(),
            br#"{"status":"completed"}"#,
        );
        let conflict = transport::read_with_recovery(
            "fixture",
            start + Duration::from_secs(120),
            || start,
            |_| panic!("conflicting rate headers must not retry"),
            |_| {
                response(
                    1,
                    "HTTP/2 403 Forbidden\nX-RateLimit-Remaining: 1\nX-Ratelimit-Remaining: 0\n\n",
                    "",
                )
            },
        );
        assert_eq!(
            conflict.unwrap_err(),
            "conflicting GitHub rate limit headers"
        );
        for (wire, diagnostic) in [
            (
                "HTTP/bogus 200 OK\r\n\r\n{}",
                "invalid GitHub HTTP status line",
            ),
            ("HTTP/2 304\r\n\r\n", "unexpected HTTP 304"),
            (
                "HTTP/2 503\r\nRetry-After: 5",
                "missing GitHub HTTP header terminator",
            ),
            ("HTTP/2 403\r\n\r\n{}", "unexpected HTTP 403"),
        ] {
            let result = transport::read_with_recovery(
                "fixture",
                start + Duration::from_secs(120),
                || start,
                |_| panic!("unexpected retry"),
                |_| response(0, wire, ""),
            );
            assert!(result.unwrap_err().contains(diagnostic));
        }
    }

    #[test]
    fn wait_cleanup_stops_at_the_first_failed_operation() {
        for (sent, fallback, reap, expected, steps) in [
            (true, Err(3), Ok(0), 2, "wgr"),
            (true, Ok(()), Err(4), 4, "wgr"),
            (false, Err(3), Err(4), 3, "wgk"),
            (false, Ok(()), Err(4), 4, "wgkr"),
            (false, Ok(()), Ok(0), 2, "wgkr"),
        ] {
            let calls = RefCell::new(String::new());
            let status = transport::request_status(
                1,
                || Ok(17),
                |child| {
                    assert_eq!(child, 17);
                    calls.borrow_mut().push('w');
                    (child, Err(2))
                },
                |child| {
                    assert_eq!(child, 17);
                    calls.borrow_mut().push('g');
                    (child, sent)
                },
                |child| {
                    assert_eq!(child, 17);
                    calls.borrow_mut().push('k');
                    fallback.map(|()| child)
                },
                |child| {
                    assert_eq!(child, 17);
                    calls.borrow_mut().push('r');
                    reap
                },
                || panic!("a wait error is not a timeout"),
            );
            assert_eq!(status, Err(expected));
            assert_eq!(calls.into_inner(), steps);
        }
    }

    #[test]
    fn a_failed_request_or_stream_stops_before_any_later_io() {
        for (exit, fail, expected, steps) in [
            (Err('x'), 'a', Err('x'), ""),
            (Ok(7), 'a', Err('a'), "a"),
            (Ok(7), 'b', Err('b'), "ab"),
            (Ok(7), 'A', Err('A'), "abA"),
            (Ok(7), 'B', Err('B'), "abAB"),
            (Ok(7), '-', Ok((7, 'A', 'B')), "abAB"),
        ] {
            let calls = RefCell::new(String::new());
            let visit = |file| {
                calls.borrow_mut().push(file);
                if file == fail { Err(file) } else { Ok(file) }
            };
            let output = transport::request_streams(
                exit,
                'a',
                'b',
                |file| visit(file).map(|f| f.to_ascii_uppercase()),
                visit,
            );
            assert_eq!(output, expected);
            assert_eq!(calls.into_inner(), steps);
        }
    }

    #[test]
    fn expired_request_stops_before_a_failing_spawn() {
        let replay = Replay::new();
        let mut command = Command::new(env!("CARGO_BIN_EXE_mock-publisher-gh"));
        // If spawned, the missing working directory would mask the deadline.
        command.current_dir(replay.root.path().join("absent"));
        let error = transport::request(&mut command, Instant::now()).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::TimedOut);
        assert_eq!(replay.request_count(), 0);
    }

    #[test]
    fn failed_get_keeps_the_entire_diagnostic() {
        let replay = Replay::new();
        replay.set_response(&replay.fixture["original_observations"][0]["row"]);
        let message = "publisher unavailable\nrequest was denied";
        fs::write(replay.root.path().join("failure"), message).unwrap();
        expect(replay.verify(), 2, message);
        assert_eq!(replay.request_count(), 1);
    }

    #[test]
    fn timed_out_gh_is_killed_and_reaped() {
        let replay = Replay::new();
        let mut command = Command::new(env!("CARGO_BIN_EXE_mock-publisher-gh"));
        command
            .current_dir(replay.root.path())
            .env("PUBLISHER_FIXTURE_ENDPOINT", replay.endpoint())
            .env("PUBLISHER_FIXTURE_HANG", "1")
            .env("GH_PROMPT_DISABLED", "1")
            .args([
                "api",
                "--hostname",
                "github.com",
                "--method",
                "GET",
                "--allow-escape-sequences",
                "--include",
                &replay.endpoint(),
            ]);
        let error =
            transport::request(&mut command, Instant::now() + Duration::from_secs(1)).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::TimedOut);
        let pid = fs::read_to_string(replay.root.path().join("gh-pid")).unwrap();
        let pid = rustix::process::Pid::from_raw(pid.parse().unwrap()).unwrap();
        assert!(matches!(
            rustix::process::waitpid(Some(pid), rustix::process::WaitOptions::NOHANG),
            Err(rustix::io::Errno::CHILD)
        ));
        assert_eq!(replay.request_count(), 1);
    }

    #[test]
    fn invalid_dispatch_values_and_policy_stop_before_transport() {
        let replay = Replay::new();
        let mut invalid = vec![
            (0, "+1"),
            (0, "18446744073709551616"),
            (1, "01"),
            (1, "0"),
            (1, "١"),
            (2, "deadbeef"),
            (3, ""),
            (3, "1\n"),
        ];
        let uppercase = replay.input("source").to_ascii_uppercase();
        invalid.push((2, &uppercase));
        for (position, replacement) in invalid {
            let mut args = replay.args();
            args[position] = replacement;
            expect(
                replay.command().args(args).output().unwrap(),
                2,
                "invalid publisher dispatch inputs",
            );
        }
        expect(
            replay.command().args(&replay.args()[..3]).output().unwrap(),
            2,
            "expected verify-active-publisher",
        );
        expect(
            replay
                .command()
                .env("GITHUB_REPOSITORY", "owner/repo?cache=1")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "invalid GITHUB_REPOSITORY",
        );
        expect(
            replay
                .command()
                .env_remove("GITHUB_REPOSITORY")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "missing GITHUB_REPOSITORY",
        );
        expect(
            replay
                .command()
                .env_remove("CHRONO_PUBLISHER_POLICY")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "missing CHRONO_PUBLISHER_POLICY",
        );
        expect(
            replay
                .command()
                .env("CHRONO_PUBLISHER_POLICY", "{}")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "invalid publisher policy",
        );
        let mut policy = replay.fixture["policy"].clone();
        policy["automatic_events"] = json!(["workflow_dispatch"]);
        expect(
            replay
                .command()
                .env("CHRONO_PUBLISHER_POLICY", policy.to_string())
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "invalid publisher branch, events or manual actor",
        );
        assert_eq!(replay.request_count(), 0);
    }
}
