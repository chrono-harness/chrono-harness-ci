//! Transfer the amount left by a compute job to another job.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn available_balance(bits:u64, cap:u64) -> (available:Option<bool>)
    requires cap < 0x7ff0_0000_0000_0000u64,
    ensures available.is_none() == (bits > cap && bits != 0x8000_0000_0000_0000u64),
        (available == Some(true)) == (0 < bits <= cap),
        (available == Some(false)) == (bits == 0 || bits == 0x8000_0000_0000_0000u64),
{
    if !admitted_seconds(bits, cap) { None }
    else { Some(bits != 0 && bits != 0x8000_0000_0000_0000u64) }
}

/// Nonnegative finite binary64 encodings are ordered by magnitude. Both zeroes
/// denote an exhausted allowance. The caller encodes an unsigned integral cap.
pub fn admitted_seconds(bits: u64, cap: u64) -> (accepted: bool)
    requires cap < 0x7ff0_0000_0000_0000u64,
    ensures accepted == (bits <= cap || bits == 0x8000_0000_0000_0000u64),
        accepted && bits != 0x8000_0000_0000_0000u64 ==> bits < 0x7ff0_0000_0000_0000u64,
{
    bits <= cap || bits == 0x8000_0000_0000_0000u64
}

/// Charge receipts contain whole seconds. The native boundary supplies the
/// floored timer encoding and the exact binary64 encoding of the u32 limit.
pub fn admitted_charge(whole: u64, encoded_limit: u64, limit: u32, cap: u32) -> (accepted: bool)
    requires encoded_limit < 0x7ff0_0000_0000_0000u64,
    ensures accepted == (0 < limit <= cap
        && (whole <= encoded_limit || whole == 0x8000_0000_0000_0000u64)),
        accepted && whole != 0x8000_0000_0000_0000u64 ==> whole < 0x7ff0_0000_0000_0000u64,
{
    limit > 0 && limit <= cap && admitted_seconds(whole, encoded_limit)
}
/// The runner supplies a monotonic elapsed-time measurement. A timeout consumes
/// the full allowance. Settlement can only keep or decrease the initial balance.
pub fn settle_balance(initial: u64, measured: u64, child: i32) -> (balance: u64)
    requires initial < 0x7ff0_0000_0000_0000u64,
    ensures balance <= initial,
        child == 124 || child == 137 ==> balance == 0,
        child != 124 && child != 137 && measured <= initial ==> balance == measured,
{
    if child == 124 || child == 137 { 0 }
    else if measured <= initial { measured }
    else { initial }
}

pub fn settled_status(child: i32, remaining: u64) -> (status: i32)
    ensures status == (if child == 0 && remaining == 0 { 124 } else { child }),
{
    if child == 0 && remaining == 0 { 124 } else { child }
}

/// Unix process status is either an exit byte or the negated terminating signal.
pub fn budget_exit_code(raw: i32, shell_status: bool) -> (code: u8)
    ensures
        !shell_status && -127 <= raw < 0 ==> code as int == 256 + raw as int,
        0 <= raw <= 255 ==> code as int == raw as int,
        shell_status && -127 <= raw < 0 ==> code as int == 128 - raw as int,
{
    if -127 <= raw && raw < 0 {
        if shell_status { (128 - raw) as u8 } else { (256 + raw) as u8 }
    } else {
        raw as u8
    }
}

}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96d9a4cfb649c746a7dc7248d36162860dc9d48458cbd4cb834445e36b993789 Acquires and explicitly releases a native file lock across the supplied IO transaction.
fn with_locked_allowance<T>(
    mut file: std::fs::File,
    operation: impl FnOnce(&mut std::fs::File) -> Result<T, String>,
) -> Result<T, String> {
    file.try_lock()
        .map_err(|e| format!("cannot lock allowance: {e}"))?;
    let result = operation(&mut file);
    // A concurrent fork can temporarily retain this open file description.
    file.unlock()
        .map_err(|e| format!("cannot unlock allowance: {e}"))?;
    result
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 317a7ddb94fea08b39d3c72afb72789b9a69363b83d588e0ef05d3daa416e3db Reads UTF-8 text through the locked file descriptor.
fn read_balance(path: &std::path::Path) -> Result<String, String> {
    use std::io::Read;

    let file = std::fs::File::open(path).map_err(|e| e.to_string())?;
    with_locked_allowance(file, |file| {
        let mut contents = String::new();
        file.read_to_string(&mut contents)
            .map_err(|e| e.to_string())?;
        Ok(contents)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d402f5d21a0bd10a3f19e1a77a1a776684b1559a46610a5235af0c73e114587c Parses decimal balances and limits, applying admitted_seconds and admitted_charge before file publication or display.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    use std::io::Write;
    use std::path::Path;

    let [_, operation, path, cap, values @ ..] = args else {
        return Err(
            "budget-seconds requires read FILE MAX_SECONDS, restore FILE MAX_SECONDS VALUE, or charge FILE MAX_SECONDS LIMIT_FILE"
                .into(),
        );
    };
    let cap: u32 = cap.parse().map_err(|_| "invalid maximum seconds")?;
    let validate = |input: &str| -> Result<(), String> {
        let seconds: f64 = input.parse().map_err(|_| "invalid remaining seconds")?;
        if !admitted_seconds(seconds.to_bits(), f64::from(cap).to_bits()) {
            return Err(format!(
                "remaining seconds must be finite and in [0, {cap}]"
            ));
        }
        Ok(())
    };

    let path = Path::new(path);
    match (operation.as_str(), values) {
        ("read", []) => {
            let contents = read_balance(path)?;
            let value = contents.trim();
            validate(value)?;
            Ok(format!("{value}\n"))
        }
        ("charge", [limit_path]) => {
            let limit: u32 = std::fs::read_to_string(limit_path)
                .map_err(|e| e.to_string())?
                .trim()
                .parse()
                .map_err(|_| "invalid assigned limit")?;
            let balance: f64 = read_balance(path)?
                .trim()
                .parse()
                .map_err(|_| "invalid remaining seconds")?;
            let whole = balance.floor();
            if !admitted_charge(whole.to_bits(), f64::from(limit).to_bits(), limit, cap) {
                return Err("whole remaining seconds exceed the assigned range".into());
            }
            Ok(format!("{{\"limit\":{limit},\"remaining\":{}}}\n", whole as u32))
        }
        ("restore", [input]) => {
            let value = input.trim();
            validate(value)?;
            let directory = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let mut staged =
                tempfile::NamedTempFile::new_in(directory).map_err(|e| e.to_string())?;
            staged
                .write_all(value.as_bytes())
                .map_err(|e| e.to_string())?;
            staged.persist_noclobber(path).map_err(|e| e.to_string())?;
            Ok(String::new())
        }
        _ => Err(
            "budget-seconds requires read FILE MAX_SECONDS, restore FILE MAX_SECONDS VALUE, or charge FILE MAX_SECONDS LIMIT_FILE"
                .into(),
        ),
    }
}

/// Run an inherited-stdio command on a shared allowance. GNU timeout owns the
/// child process group and its termination grace period on the host.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 704ef21c556557432fca2d3ec67ee2a72e2a14fdbb02e588a1e62f1150bd369d Holds the file lock over timer and child IO, applying available_balance, settle_balance and settled_status to OS measurements.
pub fn run_budget(args: &[std::ffi::OsString]) -> Result<u8, String> {
    use std::io::{Read, Seek, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::{env, fs::OpenOptions, process::Command, time::Instant};

    let usage =
        "usage: run-budget FILE MAX_SECONDS ACTIVE_ENV [--shell-status] -- PROGRAM [ARG...]";
    let [path, cap, marker, tail @ ..] = args else {
        return Err(usage.into());
    };
    let shell_status = tail.first().is_some_and(|a| a == "--shell-status");
    let [separator, program, command_args @ ..] = &tail[usize::from(shell_status)..] else {
        return Err(usage.into());
    };
    if separator != "--"
        || path.is_empty()
        || marker.is_empty()
        || marker.as_encoded_bytes().contains(&b'=')
    {
        return Err("invalid budget path, nesting variable or command separator".into());
    }
    let max_seconds: u32 = cap
        .to_str()
        .and_then(|s| s.parse().ok())
        .ok_or("invalid maximum seconds")?;
    let child_status = |command: &mut Command| -> Result<i32, String> {
        let status = command.status().map_err(|e| e.to_string())?;
        Ok(status
            .code()
            .unwrap_or_else(|| -status.signal().unwrap_or(1)))
    };
    if env::var_os(marker).as_deref() == Some("1".as_ref()) {
        let raw = child_status(Command::new(program).args(command_args))?;
        return Ok(budget_exit_code(raw, shell_status));
    }
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    with_locked_allowance(file, |file| {
        let mut seconds = String::new();
        file.read_to_string(&mut seconds)
            .map_err(|e| e.to_string())?;
        let remaining: f64 = seconds
            .trim()
            .parse()
            .map_err(|_| "invalid remaining seconds")?;
        let available = available_balance(remaining.to_bits(), f64::from(max_seconds).to_bits())
            .ok_or_else(|| format!("remaining seconds must be finite and in [0, {max_seconds}]"))?;
        if !available {
            eprintln!("CI_COMPUTE_BUDGET_EXHAUSTED");
            return Ok(124);
        }
        // The file stays locked through settlement. Invalidate the old balance
        // before starting work so an interrupted owner cannot spend it again.
        let mut save = |value: f64| -> std::io::Result<()> {
            file.rewind()?;
            file.set_len(0)?;
            write!(file, "{value}")?;
            file.flush()
        };
        save(0.0).map_err(|e| e.to_string())?;
        let started = Instant::now();
        let timer = if cfg!(target_os = "macos") {
            "gtimeout"
        } else {
            "timeout"
        };
        let status = child_status(
            Command::new(timer)
                .arg("--kill-after=5s")
                .arg(format!("{remaining}s"))
                .arg(program)
                .args(command_args)
                .env(marker, "1"),
        )?;
        let elapsed = started.elapsed().as_secs_f64();
        let measured = (remaining - elapsed).max(0.0);
        let balance = settle_balance(remaining.to_bits(), measured.to_bits(), status);
        let left = f64::from_bits(balance);
        save(left).map_err(|e| e.to_string())?;
        let code = settled_status(status, balance);
        eprintln!(
            "CI_COMPUTE elapsed_seconds={elapsed:.3} remaining_seconds={left:.3} exit={code}"
        );
        Ok(budget_exit_code(code, shell_status))
    })
}
