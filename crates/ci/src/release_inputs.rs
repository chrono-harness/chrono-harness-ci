//! Read selected baseline data from verified compiler distribution archives.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub(crate) fn release_member_length_matches(expected: Option<u64>, size: u64) -> (matches: bool)
    ensures matches == (expected is None || expected == Some(size)),
{
    match expected {
        Some(length) => length == size,
        None => true,
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::files::{copy_hashed, no_symlink_parents};
#[cfg(not(verus_keep_ghost))]
use crate::{Value, codec};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File};
#[cfg(not(verus_keep_ghost))]
use std::io::Read;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, PartialEq, Eq)]
struct Member {
    digest: String,
    length: Option<u64>,
}

#[cfg(not(verus_keep_ghost))]
type Members = BTreeMap<String, Member>;

#[cfg(not(verus_keep_ghost))]
fn pin(row: &Value) -> Result<Member> {
    let digest = row["sha256"]
        .as_str()
        .filter(|v| codec::is_digest(v))
        .ok_or("baseline release member lacks SHA-256")?;
    Ok(Member {
        digest: digest.into(),
        length: row["length"].as_u64(),
    })
}

#[cfg(not(verus_keep_ghost))]
fn select(members: &mut Members, name: &str, row: &Value) -> Result<()> {
    crate::files::relative_path(name)?;
    if name.split('/').any(|part| part.is_empty() || part == ".") {
        return Err(format!("invalid release member path: {name}"));
    }
    let identity = pin(row)?;
    if members
        .insert(name.into(), identity.clone())
        .is_some_and(|prior| prior != identity)
    {
        return Err(format!("conflicting release member declarations: {name}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn extract(root: &Path, name: &str, expected: &Member, size: u64, input: impl Read) -> Result<()> {
    if !release_member_length_matches(expected.length, size) {
        return Err(format!("release member length differs: {name}"));
    }
    let path = no_symlink_parents(root, name)?;
    fs::create_dir_all(path.parent().ok_or("missing release member parent")?)
        .map_err(|e| e.to_string())?;
    let output = File::create_new(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let identity = copy_hashed(input.take(size.saturating_add(1)), output)?;
    if identity != (expected.digest.clone(), size) {
        return Err(format!("release member digest or length differs: {name}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn unzip(archive: &Path, root: &Path, members: &Members) -> Result<()> {
    let input = File::open(archive).map_err(|e| e.to_string())?;
    let mut zip = zip::ZipArchive::new(input).map_err(|e| e.to_string())?;
    let mut found = BTreeSet::new();
    for index in 0..zip.len() {
        let member = zip.by_index(index).map_err(|e| e.to_string())?;
        let member_path = member.name().map_err(|e| e.to_string())?.into_owned();
        let Some((prefix, name)) = member_path.split_once('/') else {
            continue;
        };
        let Some(expected) = members.get(name) else {
            continue;
        };
        if prefix.is_empty()
            || matches!(prefix, "." | "..")
            || !member.is_file()
            || member
                .unix_mode()
                .is_some_and(|mode| mode & 0o170000 == 0o120000)
            || !found.insert(name.to_owned())
        {
            return Err(format!("ambiguous release ZIP member: {name}"));
        }
        let name = name.to_owned();
        extract(root, &name, expected, member.size(), member)?;
    }
    if let Some(name) = members.keys().find(|name| !found.contains(*name)) {
        return Err(format!("release ZIP member missing: {name}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn verus(
    recipe: &toml::Table,
    platform: &str,
    selected: &[Value],
    tool_id: &str,
    launcher: &str,
    root: &Path,
    mut download: impl FnMut(&str, &str) -> Result<PathBuf>,
) -> Result<PathBuf> {
    let tool = recipe
        .get("tools")
        .and_then(|t| t.get("http:verus"))
        .ok_or("missing Verus release recipe")?;
    if tool
        .get("strip_components")
        .and_then(toml::Value::as_integer)
        != Some(1)
        || tool.get("bin_path").and_then(toml::Value::as_str) != Some(".")
    {
        return Err("unsupported Verus ZIP layout".into());
    }
    let asset = tool
        .get("platforms")
        .and_then(|p| p.get(platform))
        .ok_or("missing Verus platform")?;
    let url = asset
        .get("url")
        .and_then(toml::Value::as_str)
        .filter(|v| {
            v.starts_with("https://github.com/verus-lang/verus/releases/download/")
                && v.ends_with(".zip")
        })
        .ok_or("missing official Verus ZIP URL")?;
    let digest = asset
        .get("checksum")
        .and_then(toml::Value::as_str)
        .and_then(|v| v.strip_prefix("sha256:"))
        .filter(|v| codec::is_digest(v))
        .ok_or("missing Verus ZIP SHA-256")?;
    let mut members = Members::new();
    for row in selected {
        if row["relative_to_tool"] == tool_id {
            select(
                &mut members,
                row["location"]
                    .as_str()
                    .ok_or("missing Verus member path")?,
                row,
            )?;
        } else if row["location"] == launcher {
            select(&mut members, "verus", row)?;
        }
    }
    if !members.contains_key("verus") {
        return Err("missing baseline Verus launcher pin".into());
    }
    let archive = download(url, digest)?;
    unzip(&archive, root, &members)?;
    Ok(root.join("verus"))
}

#[cfg(not(verus_keep_ghost))]
fn unpack_component(
    archive: &Path,
    root: &Path,
    members: &Members,
    found: &mut BTreeSet<String>,
) -> Result<()> {
    let file = File::open(archive).map_err(|e| e.to_string())?;
    let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(file));
    for entry in tar.entries().map_err(|e| e.to_string())? {
        let member = entry.map_err(|e| e.to_string())?;
        let path = member.path().map_err(|e| e.to_string())?;
        let Some(name) = path.to_str().and_then(|p| p.splitn(3, '/').nth(2)) else {
            continue;
        };
        let Some(expected) = members.get(name) else {
            continue;
        };
        if !member.header().entry_type().is_file() || !found.insert(name.into()) {
            return Err(format!("ambiguous Rust release member: {name}"));
        }
        let name = name.to_owned();
        extract(root, &name, expected, member.size(), member)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn rust_target() -> Result<&'static str> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => Ok("aarch64-apple-darwin"),
        ("linux", "x86_64") => Ok("x86_64-unknown-linux-gnu"),
        _ => Err("unsupported native Rust release target".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
fn fixed_version(version: &str) -> Result<&str> {
    if version.split('.').count() != 3
        || !version
            .split('.')
            .all(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()))
    {
        return Err("unsupported baseline Rust release or target".into());
    }
    Ok(version)
}

#[cfg(not(verus_keep_ghost))]
fn component_asset<'a>(
    catalog: &'a toml::Table,
    target: &str,
    component: &str,
) -> Result<(&'a str, &'a str)> {
    let package = catalog
        .get("pkg")
        .and_then(|p| p.get(component))
        .and_then(|c| c.get("target"))
        .and_then(|t| t.get(target))
        .ok_or_else(|| format!("missing official Rust component: {component} for {target}"))?;
    let url = package
        .get("url")
        .and_then(toml::Value::as_str)
        .filter(|v| v.starts_with("https://static.rust-lang.org/dist/") && v.ends_with(".tar.gz"))
        .ok_or("missing official Rust archive URL")?;
    let hash = package
        .get("hash")
        .and_then(toml::Value::as_str)
        .filter(|v| codec::is_digest(v))
        .ok_or("missing Rust component SHA-256")?;
    Ok((url, hash))
}

/// Direct launcher pins need only their own component, even without a sysroot selector.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn rust_launcher(
    catalog: &toml::Table,
    name: &str,
    row: &Value,
    root: &Path,
    download: impl FnOnce(&str, &str) -> Result<PathBuf>,
) -> Result<PathBuf> {
    let member = format!("bin/{name}");
    let mut members = Members::new();
    select(&mut members, &member, row)?;
    let (url, hash) = component_asset(catalog, rust_target()?, name)?;
    let mut found = BTreeSet::new();
    unpack_component(&download(url, hash)?, root, &members, &mut found)?;
    if !found.contains(&member) {
        return Err(format!("Rust official release member missing: {member}"));
    }
    Ok(root.join(member))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn recipe_version(recipe: &toml::Table) -> Result<&str> {
    let version = recipe
        .get("tools")
        .and_then(|tools| tools.get("rust"))
        .and_then(|rust| rust.get("version"))
        .and_then(toml::Value::as_str)
        .ok_or("missing baseline tools.rust.version")?;
    fixed_version(version)
}

/// Return tool links for native rustc and a directory containing all selected sysroots.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn rust(
    baseline: &Value,
    directory: &Path,
    mut manifest: impl FnMut(&str) -> Result<toml::Table>,
    mut download: impl FnMut(&str, &str) -> Result<PathBuf>,
) -> Result<BTreeMap<String, PathBuf>> {
    let inputs = baseline["environment"]["inputs"]
        .as_array()
        .ok_or("missing baseline inputs")?;
    let tools = baseline["tools"]
        .as_array()
        .ok_or("missing baseline tools")?;
    let target = rust_target()?;
    let mut versions: BTreeMap<String, Members> = BTreeMap::new();
    let mut links = BTreeMap::new();
    for input in inputs {
        let Some(selector) = input.get("relative_to_sysroot") else {
            continue;
        };
        let tc = selector["toolchain"]
            .as_str()
            .ok_or("missing baseline Rust toolchain")?;
        let version = tc
            .strip_suffix(&format!("-{target}"))
            .ok_or("baseline Rust toolchain target differs")?;
        fixed_version(version)?;
        if selector["target"] != target {
            return Err("unsupported baseline Rust release or target".into());
        }
        let members = versions.entry(version.into()).or_default();
        select(
            members,
            input["location"]
                .as_str()
                .ok_or("missing Rust member path")?,
            input,
        )?;
        let id = selector["tool"]
            .as_str()
            .ok_or("missing baseline compiler ID")?;
        let compiler = tools
            .iter()
            .find(|t| t["id"] == id)
            .ok_or("missing baseline compiler")?;
        if compiler["program"] == ".chrono-harness/bin/rustc" {
            let row = inputs
                .iter()
                .find(|r| r["relative_to_tool"] == id && r["location"] == "rustc")
                .ok_or("missing native rustc launcher identity")?;
            select(members, "bin/rustc", row)?;
            let path = directory.join(tc).join("bin/rustc");
            if links
                .insert("rustc".into(), path.clone())
                .is_some_and(|prior| prior != path)
            {
                return Err("multiple baseline native rustc toolchains".into());
            }
        }
    }
    for (version, members) in versions {
        let catalog = manifest(&version)?;
        let root = directory.join(format!("{version}-{target}"));
        let mut found = BTreeSet::new();
        for component in ["rustc", "rust-std", "cargo", "rustfmt-preview"] {
            if found.len() == members.len() {
                break;
            }
            let (url, hash) = component_asset(&catalog, target, component)?;
            unpack_component(&download(url, hash)?, &root, &members, &mut found)?;
        }
        if let Some(name) = members.keys().find(|n| !found.contains(*n)) {
            return Err(format!(
                "Rust {version} official release member missing: {name}"
            ));
        }
    }
    Ok(links)
}
