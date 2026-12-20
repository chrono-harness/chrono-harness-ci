//! The optional initial inventory embedded in an offline workflow projection.
#[cfg(not(verus_keep_ghost))]
use crate::{codec::is_digest, files::relative_path};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    pub schema: String,
    pub host_config: String,
    pub judges: Vec<Binding>,
    pub timeout_seconds: u64,
    pub stdout_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub id: String,
    pub executable: String,
    pub version: String,
    pub sha256: Option<String>,
    pub argv: Vec<String>,
    pub selector: String,
    pub after: Vec<String>,
    pub modes: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
impl Profile {
    // verus-boundary 78d486396925bc5e9da8102f466c1d092bc1d5af7bae830aef23ad1f7bd0713a Projects initial configuration to inventory_header and judge_input, visiting each registered ID and each dependency removal in order.
    pub fn validate(&self) -> Result<(), String> {
        relative_path(&self.host_config)?;
        if !inventory_header(
            &self.schema,
            self.host_config.starts_with(".chrono-harness/"),
            self.timeout_seconds,
            self.stdout_limit_bytes,
        ) {
            return Err("invalid initial profile/config/limits".into());
        }
        let pending = crate::verified_literals::visit(
            BTreeMap::new(),
            self.judges.len(),
            |mut pending, i| {
                let b = &self.judges[i];
                relative_path(&b.executable)?;
                judge_input(
                    !b.version.is_empty(),
                    b.sha256.as_deref().is_some_and(is_digest),
                    !b.id.is_empty(),
                    pending.insert(&b.id, &b.after).is_none(),
                    &b.selector,
                    b.modes == ["inventory"],
                    b.after.iter().collect::<BTreeSet<_>>().len() == b.after.len(),
                )?;
                Ok::<_, String>(pending)
            },
        )?;
        if pending.is_empty() {
            return Err("no configured judges".into());
        }
        for predecessor in self.judges.iter().flat_map(|b| &b.after) {
            if !pending.contains_key(predecessor) {
                return Err(format!("missing predecessor {predecessor}"));
            }
        }
        let count = pending.len();
        crate::verified_literals::visit(pending, count, |mut pending, _| {
            let (&id, _) = pending
                .iter()
                .find(|(_, after)| after.iter().all(|id| !pending.contains_key(id)))
                .ok_or("judge dependency cycle")?;
            pending.remove(id);
            Ok::<_, String>(pending)
        })?;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub fn judge_input(version:bool,digest:bool,id:bool,unique:bool,selector:&str,inventory:bool,distinct:bool)
    -> (result:Result<(),&'static str>)
    ensures (result is Ok) == (version && digest && id && unique && selector@ == "every-initial"@ && inventory && distinct),
        result is Err ==> result->Err_0@ == if !version || !digest {
            "initial judge requires an explicit version and executable digest"@
        } else if !id || !unique { "duplicate/empty judge ID"@ }
        else if selector@ != "every-initial"@ || !inventory { "unsupported judge transport selection/mode"@ }
        else { "duplicate predecessor"@ },
{
    if !version || !digest { return Err("initial judge requires an explicit version and executable digest"); }
    if !id || !unique { return Err("duplicate/empty judge ID"); }
    if selector != "every-initial" || !inventory { return Err("unsupported judge transport selection/mode"); }
    if !distinct { return Err("duplicate predecessor"); }
    Ok(())
}

pub fn inventory_header(schema: &str, host_path: bool, timeout: u64, limit: usize) -> (valid: bool)
    ensures valid == (schema@ == "chrono-initial-check/v1"@ && host_path && timeout > 0 && 1 <= limit <= 67108864),
{
    str::eq(schema,"chrono-initial-check/v1") && host_path && timeout > 0
        && limit > 0 && limit <= 67108864
}
}
