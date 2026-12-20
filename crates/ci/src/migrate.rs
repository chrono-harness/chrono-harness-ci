//! Migrate explicit owned projections while preserving the host's next configuration.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum Output { Keep, Write, Collision }
pub fn preflight(existing:Option<bool>,owned:bool) -> (change:Output)
    ensures change is Write <==> existing is None || existing == Some(false) && owned,
        change is Collision <==> existing == Some(false) && !owned,
        change is Keep <==> existing == Some(true),
{
    match existing { Some(true) => Output::Keep,Some(false) if !owned => Output::Collision,_ => Output::Write }
}

pub fn retired_source<'a>(old:&'a str,new:&str) -> (retired:Option<&'a str>)
    ensures retired == if old@ == new@ { None } else { Some(old) },
{
    if old == new { None } else { Some(old) }
}

pub fn target(units:bool,standalone:bool,inventory:bool) -> (allowed:bool)
    ensures allowed == ((units && !inventory) || (standalone && inventory)),
{
    if inventory { standalone } else { units }
}

pub fn previous_bytes_match(actual: &[u8], expected: &[u8]) -> (matches: bool)
    ensures matches == (actual@ == expected@),
{
    super::incremental_receipts::equal_bytes(actual, expected)
}
}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 966b7495cb47d105e17c6a7f246173e956cdc931832be7640bc3137f888867a9 Requires a relative path below the host CI configuration directory.
fn source_path(path: &str) -> Result<(), String> {
    relative_path(path)?;
    if !path.starts_with(".chrono-harness/ci/") {
        return Err("CI source must be an explicit host CI path".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3a634374e4e40125282b4d24a264c1976f89a1e7e6d5924a1caf797a2321a5a7 Decodes the prior projection kind and renders the supported unit or standalone wire format.
fn previous(
    root: &Path,
    projection: &Projection,
    source: &str,
) -> Result<BTreeMap<String, String>, String> {
    match projection {
        Projection::Units(c) => units::render_from(c, source, |path| units::read_lock(root, path)),
        Projection::Check(c) => {
            Ok(BTreeMap::from([(c.workflow_path.clone(), render(c, source)?)]))
        }
        _ => Err("migration supports current scoped standalone and unit sources; full/release contracts require their own explicit migration".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 356369fec092f4e3f9eb07f26b71aecbc7b928e9999e624cf1e59423bbe5f80f Reads a previous output and requires previous_bytes_match before retirement.
fn exact(root: &Path, path: &str, expected: &[u8]) -> Result<(), String> {
    let actual = fs::read(no_symlink_parents(root, path)?).map_err(|e| format!("{path}: {e}"))?;
    if !previous_bytes_match(&actual, expected) {
        return Err(format!(
            "previous projection differs; preserve host edits: {path}"
        ));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6983b5e43d1c8a2e2ebd6ffbb0db65ed9c051bbd4cca5ffe4e8f7480a0300cac Uses target, preflight, retired_source and ordered visits to guard native projection writes and removals.
pub fn migrate(root: &Path, input: &str, old_source: &str, source: &str) -> Result<String, String> {
    relative_path(input)?;
    source_path(old_source)?;
    source_path(source)?;
    if !input.starts_with(".chrono-harness/") {
        return Err("previous input must be an explicit host harness path".into());
    }
    let old_bytes = fs::read(no_symlink_parents(root, input)?).map_err(|e| e.to_string())?;
    let source_bytes = fs::read(no_symlink_parents(root, source)?).map_err(|e| e.to_string())?;
    let old_projection = decode_projection(&old_bytes)?;
    let old = previous(root, &old_projection, old_source)?;
    let prior_inventory = match &old_projection {
        Projection::Check(c) => inventory_output(c)?.map(|(p, b)| (p.to_owned(), b)),
        _ => None,
    };
    let new = match decode_projection(&source_bytes)? {
        Projection::Units(next) if target(true, false, prior_inventory.is_some()) => {
            units::profile(root, &next)?;
            units::render_from(&next, source, |path| units::read_lock(root, path))?
        }
        Projection::Check(next) if target(false, true, prior_inventory.is_some()) => {
            let inventory = inventory_output(&next)?.map(|(p, b)| (p.to_owned(), b));
            if inventory != prior_inventory {
                return Err("standalone short migration must preserve the exact initial inventory declaration".into());
            }
            let (path, bytes) = inventory.as_ref().unwrap();
            exact(root, path, bytes)?;
            BTreeMap::from([(next.workflow_path.clone(), render(&next, source)?)])
        }
        _ => return Err(
            "migration target must be explicit units or standalone v4 preserving initial inventory"
                .into(),
        ),
    };

    // A prior declaration is authority only for its exact still-present projection.
    // Check the complete old and new output sets before the first write or removal.
    crate::verified_literals::visit(old.iter(), old.len(), |mut rows, _| {
        let (path, text) = rows.next().ok_or("missing old workflow")?;
        exact(root, path, text.as_bytes())?;
        Ok::<_, String>(rows)
    })?;
    let (writes, _) = crate::verified_literals::visit(
        (Vec::new(), new.iter()),
        new.len(),
        |(mut writes, mut rows), _| {
            let (path, text) = rows.next().ok_or("missing new workflow")?;
            let path_on_disk = no_symlink_parents(root, path)?;
            let existing = match fs::read(&path_on_disk) {
                Ok(bytes) => Some(previous_bytes_match(&bytes, text.as_bytes())),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(format!("{path}: {e}")),
            };
            match preflight(existing, old.contains_key(path)) {
                Output::Keep => {}
                Output::Write => writes.push((path, text)),
                Output::Collision => {
                    return Err(format!(
                        "new workflow collision; preserve host file: {path}"
                    ));
                }
            }
            Ok((writes, rows))
        },
    )?;
    let retire: Vec<_> = old
        .keys()
        .filter(|p| !new.contains_key(*p))
        .cloned()
        .collect();
    let retire_source = retired_source(old_source, source);
    if let Some(path) = retire_source {
        exact(root, path, &old_bytes)?;
    }
    exact(root, source, &source_bytes)?;
    exact(root, input, &old_bytes)?;

    let mut written = vec![];
    let mut removed = vec![];
    let result: Result<(), String> = (|| {
        crate::verified_literals::visit(&mut written, writes.len(), |written, i| {
            let (path, text) = writes[i];
            write_file(root, path, text.as_bytes())?;
            written.push(path.clone());
            Ok::<_, String>(written)
        })?;
        crate::verified_literals::visit(&mut removed, retire.len(), |removed, i| {
            let path = &retire[i];
            exact(root, path, old[path].as_bytes())?;
            fs::remove_file(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
            removed.push(path.clone());
            Ok::<_, String>(removed)
        })?;
        if let Some(path) = retire_source {
            exact(root, path, &old_bytes)?;
            fs::remove_file(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
        }
        Ok(())
    })();
    result.map_err(|e| {
        format!("migration stopped after writing {written:?} and retiring {removed:?}: {e}")
    })?;
    Ok(serde_json::to_string(&json!({
        "schema":"chrono-ci-migration/v1", "status":"migrated",
        "previous_input":input,"previous_config":old_source,"config":source,
        "previous_input_sha256":crate::files::sha256(&old_bytes),
        "config_sha256":crate::files::sha256(&source_bytes),
        "written_workflows":written,"retired_workflows":removed,"retired_source":retire_source,
        "governance":"not-evaluated","atomicity":"not-a-multifile-transaction"
    }))
    .map_err(|e| e.to_string())?
        + "\n")
}
