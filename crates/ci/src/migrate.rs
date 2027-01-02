//! Migrate explicit owned projections while preserving the host's next configuration.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::{cache_action, files};
#[cfg(not(verus_keep_ghost))]
use crate::{cache_action, files};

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

pub(crate) fn require_previous_bytes(path: &str, actual: &[u8], expected: &[u8])
    -> (out: Result<(),String>)
    ensures if actual@ == expected@ { out is Ok }
        else { out matches Err(e) && e@ == "previous projection differs; preserve host edits: "@ + path@ },
{
    if previous_bytes_match(actual,expected) { Ok(()) }
    else { Err(String::from_str("previous projection differs; preserve host edits: ").concat(path)) }
}

pub(crate) enum SourcePath { Relative, Outside, Owned }

pub(crate) fn classify_source(path: &str) -> (kind: SourcePath)
    ensures if !files::lexical_path_spec(path.spec_bytes()) { kind is Relative }
        else if cache_action::path_part(path.spec_bytes(),0,".chrono-harness/ci/".spec_bytes()) {
            kind is Owned
        } else { kind is Outside },
{
    if !files::lexical_path(path.as_bytes()) { SourcePath::Relative }
    else if cache_action::has_part(path.as_bytes(),0,".chrono-harness/ci/".as_bytes()) {
        SourcePath::Owned
    } else { SourcePath::Outside }
}

pub(crate) fn retire_exact<C,D>(
    path: &str, expected: &[u8], check: C, delete: D,
) -> (out: Result<(),String>)
    where C: FnOnce(&str,&[u8]) -> Result<(),String>, D: FnOnce(&str) -> Result<(),String>,
    requires check.requires((path,expected)),
        check.ensures((path,expected),Ok(())) ==> delete.requires((path,)),
    ensures
        check.ensures((path,expected),Ok(())) && delete.ensures((path,),out)
        || (out is Err && check.ensures((path,expected),out)),
{
    let checked = check(path,expected);
    assert(check.ensures((path,expected),checked));
    checked?;
    delete(path)
}

/// Only a fully checked installation may retire the old workflows and source.
pub(crate) fn migration_apply<S,W,R,D>(state: S, install: W, retire: R, retire_source: D)
    -> (out: (S,Result<(),String>))
    where W: FnOnce(S) -> (S,Result<(),String>), R: FnOnce(S) -> (S,Result<(),String>),
        D: FnOnce() -> Result<(),String>,
    requires install.requires((state,)), forall|s:S| retire.requires((s,)),
        retire_source.requires(()),
    ensures exists|s:S, installed:Result<(),String>|
        #[trigger] install.ensures((state,),(s,installed)) &&
        if installed is Err { out == (s,installed) }
        else { exists|t:S, retired:Result<(),String>|
            #[trigger] retire.ensures((s,),(t,retired)) && out.0 == t &&
            if retired is Err { out.1 == retired } else { retire_source.ensures((),out.1) }
        },
{
    let (s,installed) = install(state);
    assert(install.ensures((state,),(s,installed)));
    if installed.is_err() { return (s,installed); }
    let (t,retired) = retire(s);
    assert(retire.ensures((s,),(t,retired)));
    if retired.is_err() { return (t,retired); }
    (t,retire_source())
}

}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
// verus-boundary bd117c6c94a42f5114eeabb02fba0c4a93fbfc1fdcc75880045a499fbed32307 Formats classify_source rejection for a native host CI path.
fn source_path(path: &str) -> Result<(), String> {
    match classify_source(path) {
        SourcePath::Relative => Err(format!("invalid relative path: {path:?}")),
        SourcePath::Outside => Err("CI source must be an explicit host CI path".into()),
        SourcePath::Owned => Ok(()),
    }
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
// verus-boundary 85a427fbbfafc99f81c34a3038b4619ac4bdfda87c22f5322bfde6ca658f2641 Reads a previously generated path and passes both byte slices to require_previous_bytes.
fn exact(root: &Path, path: &str, expected: &[u8]) -> Result<(), String> {
    let actual = fs::read(no_symlink_parents(root, path)?).map_err(|e| format!("{path}: {e}"))?;
    require_previous_bytes(path, &actual, expected)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d4929af781ec1dc2ac43ce5cfb797cdfa287c1081aa2b741d134b3559a2bda18 Observes old and new files for preflight, then supplies the ordered native writes and deletions to migration_apply.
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
    let check = |path: &str, bytes: &[u8]| exact(root, path, bytes);
    let delete =
        |path: &str| fs::remove_file(no_symlink_parents(root, path)?).map_err(|e| e.to_string());
    let (_, result) = migration_apply(
        (&mut written, &mut removed),
        |(written, removed)| {
            let result =
                crate::verified_literals::visit(&mut *written, writes.len(), |written, i| {
                    let (path, text) = writes[i];
                    write_file(root, path, text.as_bytes())?;
                    written.push(path.clone());
                    Ok::<_, String>(written)
                })
                .map(drop);
            ((written, removed), result)
        },
        |(written, removed)| {
            let result =
                crate::verified_literals::visit(&mut *removed, retire.len(), |removed, i| {
                    let path = &retire[i];
                    retire_exact(path, old[path].as_bytes(), check, delete)?;
                    removed.push(path.clone());
                    Ok::<_, String>(removed)
                })
                .map(drop);
            ((written, removed), result)
        },
        || match retire_source {
            Some(path) => retire_exact(path, &old_bytes, check, delete),
            None => Ok(()),
        },
    );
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
