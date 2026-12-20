//! Resolve the two unit workflow actions from GitHub's native dependency lock.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn locked_reference(valid:bool, hostname:bool, same_ref:bool, sha1:bool, checkout:bool,
    owner:Option<u64>, repo:Option<u64>) -> (ok:bool)
    ensures ok == (valid && hostname && same_ref && sha1 && owner == Some(44036562u64)
        && repo == Some(if checkout { 197814629u64 } else { 192625955u64 })),
{
    match (owner,repo) {
        (Some(o),Some(r)) => valid && hostname && same_ref && sha1 && repository_identity(checkout,o,r),
        _ => false,
    }
}

pub fn choose_action(alias:bool, exact:bool, seen:bool) -> (choice:Option<bool>)
    ensures choice == if !alias { Some(false) } else if exact && !seen { Some(true) } else { None },
{
    if !alias { Some(false) } else if seen || !exact { None } else { Some(true) }
}

pub fn repository_identity(checkout: bool, owner: u64, repo: u64) -> (valid: bool)
    ensures valid == (owner == 44036562 && ((checkout && repo == 197814629)
        || (!checkout && repo == 192625955))),
{
    owner == 44036562 && repo == (if checkout { 197814629 } else { 192625955 })
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) const PATH: &str = ".github/workflows/actions.lock";

#[cfg(not(verus_keep_ghost))]
// verus-boundary acda1d09ec7d5d05325f82c9d5cdd3fafe1ab19d3728cf0ea0f3c708fe911622 Decodes YAML keys and dependency rows for visit, choose_action and locked_reference.
pub(crate) fn resolve(bytes: &[u8], workflow: &str) -> Result<(String, String), String> {
    use serde_yaml_ng::Value;
    // Value rejects duplicate mapping keys, including repeated dependency records.
    let lock: Value = serde_yaml_ng::from_slice(bytes).map_err(|e| format!("{PATH}: {e}"))?;
    if lock["version"].as_str() != Some("v0.0.3") {
        return Err(format!("{PATH}: unsupported workflow lock version"));
    }
    let uses = lock["workflows"][workflow]
        .as_sequence()
        .ok_or_else(|| format!("{PATH}: no dependencies for {workflow}"))?;
    let resolve_action = |repo: &str, checkout: bool| -> Result<String, String> {
        let matched = crate::verified_literals::visit(
            None,
            uses.len(),
            |matched: Option<(&str, &str)>, i| {
                let item = &uses[i];
                let name = item
                    .as_str()
                    .ok_or_else(|| format!("{PATH}: invalid entry in {workflow}"))?;
                let Some((source, reference)) = name.split_once('@') else {
                    return Err(format!("{PATH}: invalid dependency key in {workflow}"));
                };
                match choose_action(
                    source.eq_ignore_ascii_case(repo),
                    source == repo,
                    matched.is_some(),
                ) {
                    Some(true) => Ok(Some((name, reference))),
                    Some(false) => Ok(matched),
                    None => Err(format!(
                        "{PATH}: ambiguous or noncanonical {repo} in {workflow}"
                    )),
                }
            },
        )?;
        let (name, reference) =
            matched.ok_or_else(|| format!("{PATH}: missing {repo} in {workflow}"))?;
        let dep = &lock["dependencies"][name];
        let sha = dep["commit"].as_str().and_then(|v| v.strip_prefix("sha1-"));
        if !locked_reference(
            crate::verified_literals::identifier(reference.as_bytes(), true),
            dep.get("hostname")
                .is_none_or(|host| host.as_str() == Some("github.com")),
            dep["ref"].as_str() == Some(reference),
            sha.is_some_and(|v| v.len() == 40 && crate::verified_literals::full_oid(v)),
            checkout,
            dep["owner_id"].as_u64(),
            dep["repo_id"].as_u64(),
        ) {
            return Err(format!(
                "{PATH}: invalid locked reference, commit or repository identity for {name}"
            ));
        }
        Ok(name.to_string())
    };
    Ok((
        resolve_action("actions/checkout", true)?,
        resolve_action("actions/upload-artifact", false)?,
    ))
}
