#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy::text_is;
#[cfg(not(verus_keep_ghost))]
use chrono_ci::verified_literals::text_is;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn expected_arguments(grace: &str, command: &str) -> (accepted: bool)
    ensures accepted == (grace@ == "--kill-after=5s"@ && command@ == "subject"@),
{
    text_is(Some(grace), "--kill-after=5s") && text_is(Some(command), "subject")
}
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [grace, duration, command, status] = args.as_slice() else {
        panic!("unexpected timeout arguments: {args:?}");
    };
    assert!(expected_arguments(grace, command));
    assert_eq!(std::env::var("CHRONO_CI_TEST_NESTED_OWNER").unwrap(), "1");
    assert_eq!(std::fs::read_to_string("remaining").unwrap(), "0");
    let seconds: f64 = duration.strip_suffix('s').unwrap().parse().unwrap();
    match status.as_str() {
        "9" => assert_eq!(seconds, 10.25),
        "137" => assert!(seconds > 0.0 && seconds < 10.25),
        "124" => assert_eq!(seconds, 0.02),
        other => panic!("unexpected child status {other}"),
    }
    std::process::ExitCode::from(status.parse::<u8>().unwrap())
}
