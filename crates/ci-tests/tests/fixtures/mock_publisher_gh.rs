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
            "--allow-escape-sequences",
            "--include",
            &endpoint
        ]
    );
    assert_eq!(env::var("GH_PROMPT_DISABLED").unwrap(), "1");
    let read_number = fs::read_to_string("requests")
        .map(|previous| previous.lines().count() + 1)
        .unwrap_or(1);
    let mut requests = OpenOptions::new()
        .create(true)
        .append(true)
        .open("requests")
        .unwrap();
    writeln!(requests, "{endpoint}").unwrap();
    if env::var_os("PUBLISHER_FIXTURE_HANG").is_some() {
        fs::write("gh-pid", std::process::id().to_string()).unwrap();
        loop {
            std::thread::park();
        }
    }
    let body = fs::read("response.json").unwrap();
    let mut stdout = io::stdout().lock();
    if fs::read_to_string("transient-on-read").ok().as_deref() == Some(&read_number.to_string()) {
        write!(stdout, "HTTP/2 503 Service Unavailable\r\n\r\n{{}}").unwrap();
        eprintln!("gh: temporary error (HTTP 503)");
        return ExitCode::from(1);
    }
    if let Ok(failure) = fs::read_to_string("failure") {
        // An HTTP error can carry a body. It cannot be used for admission.
        write!(stdout, "HTTP/2 403 Forbidden\r\n\r\n").unwrap();
        stdout.write_all(&body).unwrap();
        eprintln!("{failure}");
        return ExitCode::from(1);
    }
    write!(stdout, "HTTP/2 200 OK\r\n\r\n").unwrap();
    stdout.write_all(&body).unwrap();
    ExitCode::SUCCESS
}
