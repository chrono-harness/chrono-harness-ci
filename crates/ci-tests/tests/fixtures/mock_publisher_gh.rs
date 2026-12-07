#![allow(unexpected_cfgs)]
#![cfg(not(verus_keep_ghost))]

use std::{
    env,
    fs::{self, OpenOptions},
    io::{self, Write},
    process::ExitCode,
};

fn main() -> ExitCode {
    let endpoint = env::var("PUBLISHER_FIXTURE_ENDPOINT").unwrap();
    let args: Vec<_> = env::args().skip(1).collect();
    assert_eq!(
        args,
        [
            "api",
            "--hostname",
            "github.com",
            "--method",
            "GET",
            &endpoint
        ]
    );
    assert_eq!(env::var("GH_PROMPT_DISABLED").unwrap(), "1");
    let mut requests = OpenOptions::new()
        .create(true)
        .append(true)
        .open("requests")
        .unwrap();
    writeln!(requests, "{endpoint}").unwrap();
    // Failed transports can return a body. The CLI must examine the exit status first.
    io::stdout()
        .write_all(&fs::read("response.json").unwrap())
        .unwrap();
    if let Ok(failure) = fs::read_to_string("failure") {
        eprintln!("{failure}");
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}
