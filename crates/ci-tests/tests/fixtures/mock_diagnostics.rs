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
fn accepts_version_events(protocol: &str, tool: &str, operation: &str) -> (accepted: bool)
    ensures accepted == (protocol@ == "cli-events-v1"@ && tool@ == "chrono-ci"@ && operation@ == "--version"@),
{
    text_is(Some(protocol), "cli-events-v1") && text_is(Some(tool), "chrono-ci")
        && text_is(Some(operation), "--version")
}
}

#[cfg(not(verus_keep_ghost))]
use std::{
    fs::File,
    io::{self, Write},
    process::ExitCode,
};

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(
        matches!(args.as_slice(), [protocol, _, tool, operation, pid]
        if accepts_version_events(protocol, tool, operation) && pid.parse::<u32>().is_ok())
    );
    let mut stdout = io::stdout().lock();
    stdout.write_all(b"{\"ready\":true}\n").unwrap();
    stdout.flush().unwrap();

    let mut events = File::create("diagnostics-events.jsonl").unwrap();
    io::copy(&mut io::stdin().lock(), &mut events).unwrap();
    ExitCode::from(
        std::env::var("MOCK_DIAGNOSTICS_EXIT")
            .unwrap()
            .parse::<u8>()
            .unwrap(),
    )
}
