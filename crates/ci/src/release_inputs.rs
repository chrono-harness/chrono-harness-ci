//! Read selected baseline data from verified compiler distribution archives.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn archive_member(prefix:&str, file:bool, link:bool, fresh:bool) -> (admit:bool)
    ensures admit == (prefix@.len() > 0 && prefix@ != "."@ && prefix@ != ".."@ && file && !link && fresh),
{
    !prefix.is_empty() && !str::eq(prefix,".") && !str::eq(prefix,"..") && file && !link && fresh
}

pub fn version_part(bytes:&[u8]) -> (ok:bool)
    ensures ok == (bytes.len() > 0 && forall|i:int| 0 <= i < bytes.len() ==> 48 <= #[trigger] bytes@[i] <= 57),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len()-i,
    {
        if bytes[i] < 48 || bytes[i] > 57 {
            assert(!(48 <= bytes@[i as int] <= 57));
            return false;
        }
        i += 1;
    }
    !bytes.is_empty()
}

pub fn member_identity(expected:u64, actual:u64, digest:bool) -> (ok:bool)
    ensures ok == (expected == actual && digest),
{ expected == actual && digest }

pub(crate) fn member_segment(part: &str) -> (ok: bool)
    ensures ok == (part@.len() != 0 && part@ != "."@),
{
    !part.is_empty() && !str::eq(part, ".")
}

pub(crate) fn member_declaration(
    prior: Option<(&str, Option<u64>)>, digest: &str, length: Option<u64>,
) -> (ok: bool)
    ensures ok == match prior {
        None => true,
        Some((sha, size)) => sha@ == digest@ && size == length,
    },
{
    match prior {
        None => true,
        Some((sha, size)) => str::eq(sha, digest) && size == length,
    }
}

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
// verus-boundary 71856724b0e1f7f7531c37461eb993e6bf2708dad36b3eec8643adf4e4a07a64 Decodes the release member digest and optional byte count from the environment row.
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
// verus-boundary abbfbf816e6649dd605389211f3994cafc103fb6ab8fe6e4074fe995f4234021 Splits the path for member_segment and passes the prior native map entry to member_declaration.
fn select(members: &mut Members, name: &str, row: &Value) -> Result<()> {
    crate::files::relative_path(name)?;
    if !name.split('/').all(member_segment) {
        return Err(format!("invalid release member path: {name}"));
    }
    let identity = pin(row)?;
    let prior = members.insert(name.into(), identity.clone());
    if !member_declaration(
        prior.as_ref().map(|p| (p.digest.as_str(), p.length)),
        &identity.digest,
        identity.length,
    ) {
        return Err(format!("conflicting release member declarations: {name}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3136581a84471b77a09411171abba615c608a01d5e842ea1b7c01a41caa48055 Streams archive contents into a fresh file, checking release_member_length_matches and member_identity.
fn extract(root: &Path, name: &str, expected: &Member, size: u64, input: impl Read) -> Result<()> {
    if !release_member_length_matches(expected.length, size) {
        return Err(format!("release member length differs: {name}"));
    }
    let path = no_symlink_parents(root, name)?;
    fs::create_dir_all(path.parent().ok_or("missing release member parent")?)
        .map_err(|e| e.to_string())?;
    let output = File::create_new(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let identity = copy_hashed(input.take(size.saturating_add(1)), output)?;
    if !member_identity(size, identity.1, identity.0 == expected.digest) {
        return Err(format!("release member digest or length differs: {name}"));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1523b6d71be0bff015caef1ed20e334bbf6b191295db8ed19af06dd06a4d527f Feeds native ZIP filenames, modes and uniqueness to archive_member and extracts every selected pin.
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
        if !archive_member(
            prefix,
            member.is_file(),
            member
                .unix_mode()
                .is_some_and(|mode| mode & 0o170000 == 0o120000),
            found.insert(name.to_owned()),
        ) {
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
// verus-boundary 37bc3ce6613c0063e0c2651229be0551badd03821cfbd38cc0f1c0d28d29c564 Reads the platform ZIP recipe and selected tool members including the Verus launcher.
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
// verus-boundary 91f5b89d5c04994c6a4c1e26b9bb2a7a95447c2e987f9a998fa8c43cfdd33a1e Reads regular TAR entries and extracts selected members against their expected byte identities.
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
// verus-boundary c62d1daf39aee26dbddab9f056d4f8c3581e8d9c7fe60441aea3efa3c42698fa Maps native OS and architecture to the Rust distribution target.
fn rust_target() -> Result<&'static str> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => Ok("aarch64-apple-darwin"),
        ("linux", "x86_64") => Ok("x86_64-unknown-linux-gnu"),
        _ => Err("unsupported native Rust release target".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c705b5868b2df4f0d4ce21fc12ebda70af4eaec24ffa2e217a19422bac31254 Splits a Rust release string into three decimal fields for version_part.
fn fixed_version(version: &str) -> Result<&str> {
    if version.split('.').count() != 3 || !version.split('.').all(|n| version_part(n.as_bytes())) {
        return Err("unsupported baseline Rust release or target".into());
    }
    Ok(version)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 78f91f8c835fd947bf11cad848a67c5ca48fcfede88e7a681d80c2259d5b622a Resolves a component URL and expected digest from the pinned Rust channel table.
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
// verus-boundary 53c30c9016085ea6d5308bde99494c2d6b444f53914a51cdbb99aceafff3cf67 Extracts the selected launcher from a fetched Rust component and returns its location.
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
// verus-boundary aa2033fca521966e6e299c0766394069dcb51343ea139d7f3d93624e721b04ed Reads the configured Rust version from TOML and checks fixed_version.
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
// verus-boundary 01ec9a59f30b8a0dcabc9ad141f2794162ae6328b351a16a3c2f1ff74819bb57 Resolves target and version specific sysroot members, extracting only declared pins from Rust component archives.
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
