//! Reject repeated JSON members before binding event data or CI configuration.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{hex_content, hex_digit};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::hex_content;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn is_digest(s:&str) -> (ok:bool)
    ensures ok == (s.spec_bytes().len() == 64 && forall|i:int| 0 <= i < 64 ==> hex_digit(#[trigger] s.spec_bytes()[i])),
{
    let b = s.as_bytes();
    b.len() == 64 && hex_content(b).is_some()
}

/// RFC 8785's interoperable integer range ends at 2^53 - 1.
/// Larger JSON integers use the runner's binary64 number representation.
pub fn needs_binary64(magnitude: u64) -> (convert: bool)
    ensures convert == (magnitude > 9007199254740991int),
{
    magnitude > 9_007_199_254_740_991
}
}
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8fe5d51b1b2680f0dba4ad3bf29f03c45b669990ed6ef2bc37fa5beb62a83ae5 Uses duplicate-rejecting YAML values for serde_json and renders key diagnostics from parser errors.
pub fn json(bytes: &[u8]) -> Result<Value, String> {
    let value: serde_yaml_ng::Value =
        serde_json::from_slice(bytes).map_err(|error: serde_json::Error| {
            let message = error.to_string();
            if let Some((quoted, location)) = message
                .strip_prefix("duplicate entry with key ")
                .and_then(|tail| tail.rsplit_once(" at line "))
            {
                if let Ok(key) = litrs::StringLit::parse(quoted) {
                    return format!("duplicate JSON member {} at line {location}", key.value());
                }
            }
            message
        })?;
    serde_json::to_value(value).map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5bd7746f1a397ad2e0bf7a3c1b8aa1c9c6570446fb877c461dfc4a408395c350 Rejects duplicate JSON keys before invoking the typed deserializer.
pub fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    from_json(json(bytes)?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 370e0c3eabcf1afc9f4968bd71d2b65b5610ecbeac69b19ee32af76cb1e8eee6 Converts one duplicate-checked JSON value to the selected serde type and preserves its error text.
pub fn from_json<T: serde::de::DeserializeOwned>(value: Value) -> Result<T, String> {
    serde_json::from_value(value).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 14f04dfb1251e849451f3f32a63f34783c98581ebbf6038be24e82f89cabca0c Hashes canonical bytes from the JCS serializer.
pub fn digest<T: serde::Serialize>(value: &T) -> Result<String, String> {
    Ok(crate::files::sha256(
        &serde_jcs::to_vec(value).map_err(|e| e.to_string())?,
    ))
}

/// Present the same IEEE 754 numbers to JCS as the registered runner, including
/// integers that round when represented in binary64. Object keys remain strings.
#[cfg(not(verus_keep_ghost))]
struct WireValue<'a>(&'a Value);

#[cfg(not(verus_keep_ghost))]
impl serde::Serialize for WireValue<'_> {
    // verus-boundary 91bd3886a50ce6848e2d8661417e65e681bea4c76be1d5c146121a801cb4dba4 Implements serde visitor calls for JSON types with needs_binary64 governing number conversion.
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            Value::Number(n) => {
                let magnitude = n.as_u64().or_else(|| n.as_i64().map(i64::unsigned_abs));
                if magnitude.is_some_and(needs_binary64) {
                    let number = n.as_f64().ok_or_else(|| {
                        serde::ser::Error::custom("expected a binary64 JSON number")
                    })?;
                    return serializer.serialize_f64(number);
                }
                n.serialize(serializer)
            }
            Value::Array(values) => serializer.collect_seq(values.iter().map(WireValue)),
            Value::Object(values) => {
                serializer.collect_map(values.iter().map(|(key, value)| (key, WireValue(value))))
            }
            value => value.serialize(serializer),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c41268cd191482b14c9328e494ad5c6f0e3f427c5187b172d00e3d8f74e3c80 Wraps serde JSON numbers for the runner's canonical JCS wire representation.
pub fn value_digest(value: &Value) -> Result<String, String> {
    digest(&WireValue(value))
}
