//! Transfer the amount left by a compute job to another job.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
}

#[cfg(not(verus_keep_ghost))]
fn read_balance(path: &std::path::Path) -> Result<String, String> {
    use std::io::Read;

    let mut file = std::fs::File::open(path).map_err(|e| e.to_string())?;
    file.try_lock()
        .map_err(|e| format!("cannot lock allowance: {e}"))?;
    let mut contents = String::new();
    file.read_to_string(&mut contents)
        .map_err(|e| e.to_string())?;
    Ok(contents)
}

#[cfg(not(verus_keep_ghost))]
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
