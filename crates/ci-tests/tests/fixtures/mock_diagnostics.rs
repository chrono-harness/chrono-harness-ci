use std::{
    fs::File,
    io::{self, Write},
    process::ExitCode,
};

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(
        matches!(args.as_slice(), [protocol, _, tool, operation, pid]
        if protocol == "cli-events-v1" && tool == "chrono-ci"
            && operation == "--version" && pid.parse::<u32>().is_ok())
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
