#![allow(unexpected_cfgs)]
#![cfg(not(verus_keep_ghost))]

use std::{
    env,
    fs::{self, OpenOptions},
    io::{self, Write},
    process::ExitCode,
};

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    if args
        .first()
        .is_some_and(|s| s == "exec-with-descriptors-v1")
    {
        observed(&args);
        return ExitCode::SUCCESS;
    }
    let endpoint = env::var("PUBLISHER_FIXTURE_ENDPOINT").unwrap();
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

// Protected downloads send the gh command to the runner over stdin. The publisher
// above calls gh directly. Neither fixture starts a second executable.
fn observed(args: &[String]) {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    let digest = |bytes: &[u8]| {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let root = env::current_dir().unwrap();
    assert_eq!(
        args,
        [
            "exec-with-descriptors-v1",
            root.join("chrono-harness").to_str().unwrap(),
            "observed-command-v1"
        ]
    );
    let input = io::read_to_string(io::stdin()).unwrap();
    let line = input.strip_suffix('\n').unwrap();
    assert!(!line.contains('\n'));
    let request: Value = serde_json::from_str(line).unwrap();
    let command = &request["command"];
    let endpoint = command["args"][1].as_str().unwrap();
    let history = |head: &str, tip: &str| {
        format!(
            "compare/{}...{}?per_page=1&page=2",
            head.repeat(40),
            tip.repeat(40)
        )
    };
    let (name, exit) = match endpoint.strip_prefix("repos/example/project/").unwrap() {
        "actions/artifacts?name=results&per_page=100" => ("list", 0),
        "actions/artifacts?name=A-._~%20%2B%25%26%3D%C3%A9&per_page=100" => ("quoted-list", 0),
        "branches/dev" => ("branch", 0),
        "branches/release%2Fv2%2B%E4%B8%AD" => ("quoted-branch", 0),
        "branches/integration-one" => ("integration", 0),
        "actions/runs/7" => ("run", 0),
        "actions/runs/8" => ("unavailable", 2),
        "actions/runs/9" => ("run9", 0),
        path if path == history("a", "b") => ("history", 0),
        path if path == history("c", "b") => ("dev-history", 0),
        path if path == history("c", "d") => ("integration-history", 0),
        "actions/runs/7/attempts/2/jobs?per_page=100" => ("jobs", 0),
        "actions/runs/7/attempts/3/jobs?per_page=100" => ("missing-jobs", 2),
        "actions/runs/9/attempts/3/jobs?per_page=100" => ("jobs9", 0),
        "actions/artifacts/14/zip" => ("archive14", 0),
        "actions/artifacts/11/zip" | "actions/artifacts/12/zip" | "actions/artifacts/13/zip" => {
            ("archive", 0)
        }
        other => panic!("unexpected endpoint {other}"),
    };
    let archive = matches!(name, "archive" | "archive14");
    assert_eq!(
        request,
        json!({
            "command":{"program":root.join("gh"),"args":["api",endpoint],"env":{"PATH":root},
            "timeout_seconds":6,"output_limit_bytes":if archive{17}else{2048}},
            "expected_sha256":digest(b"fixture gh"),"timeout":{"secs":5,"nanos":0}
        })
    );
    // One append per call. Parallel provenance workers can complete in either order.
    let call = if archive {
        endpoint.split('/').nth_back(1).unwrap()
    } else {
        name
    };
    OpenOptions::new()
        .append(true)
        .open("calls")
        .unwrap()
        .write_all(format!("{call}\n").as_bytes())
        .unwrap();
    let (stdout, stderr) = if exit == 0 {
        (fs::read(name).unwrap(), &b""[..])
    } else {
        (Vec::new(), &b"run unavailable\n"[..])
    };
    // A nonzero ZIP command can still have returned the entire payload.
    let exit = if archive && fs::read_to_string("failed-zip").ok().as_deref() == Some(call) {
        1
    } else {
        exit
    };
    let terminal=serde_json::to_vec(&json!({
        "argv":command["args"],"cwd":root,"executable":command["program"],
        "sha256":request["expected_sha256"],"environment_digest":chrono_ci::value_digest(&command["env"]).unwrap(),
        "launcher_pid":std::process::id(),"child_pid":1,"exit_code":exit,"failure":null,
        "stdout_complete":true,"stderr_complete":true,"stdout_size":stdout.len(),"stderr_size":stderr.len(),
        "stdout_sha256":digest(&stdout),"stderr_sha256":digest(stderr)
    })).unwrap();
    let mut out = io::stdout().lock();
    for (tag, bytes) in [
        (b'O', stdout.as_slice()),
        (b'E', stderr),
        (b'T', terminal.as_slice()),
    ] {
        out.write_all(&[tag]).unwrap();
        out.write_all(&(bytes.len() as u64).to_be_bytes()).unwrap();
        out.write_all(bytes).unwrap();
    }
}
