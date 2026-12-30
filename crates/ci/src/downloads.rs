//! 编译 planner 之前恢复下载资料；执行和传输仍由原生 cache action 负责。
#[cfg(verus_keep_ghost)]
use super as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn fallback(required:bool,present:bool,same:bool,paths:bool,compatibility:bool,layout:bool) -> (ok:bool)
    ensures ok == (!required || present && !same && paths && compatibility && layout),
{
    if !required { true } else { present && !same && paths && compatibility && layout }
}

pub fn distinct(count:usize,set:usize) -> (valid:bool)
    ensures valid == (count == set),
{
    count == set
}

// Relative paths are checked without trailing slashes. Literal checks and
// their diagnostics must use the original spelling.
fn admit_path(value: &str, relative: Result<(), String>) -> (out: Result<(), String>)
    ensures match relative {
        Err(error) => out == Err(error),
        Ok(()) => if policy::literal_download_path(value.spec_bytes()) {
            out is Ok
        } else {
            out is Err && out.unwrap_err()@ == "invalid literal download cache path: "@ + value@
        },
    },
{
    relative?;
    if !policy::valid_download_path(value.as_bytes()) {
        let mut message = "invalid literal download cache path: ".to_string();
        message.push_str(value);
        return Err(message);
    }
    Ok(())
}

#[verifier::prophetic]
spec fn accepted<'a, F: Fn(&'a String) -> Result<(), String>>(
    inspect: F, name: &'a String,
) -> bool {
    exists|r: Result<(), String>| #[trigger] inspect.ensures((name,), r) && r is Ok
}

#[verifier::prophetic]
spec fn group_result<'a, F: Fn(&'a String) -> Result<(), String>>(
    names: &'a [String], inspect: F, result: Result<(), String>,
) -> bool {
    match result {
        Ok(()) => forall|i: int| 0 <= i < names.len() ==>
            #[trigger] accepted(inspect, &names[i]),
        Err(error) => exists|i: int| 0 <= i < names.len()
            && #[trigger] inspect.ensures((&names[i],), Err(error))
            && forall|j: int| 0 <= j < i ==> #[trigger] accepted(inspect, &names[j]),
    }
}

fn check_group<'a, F: Fn(&'a String) -> Result<(), String>>(
    names: &'a [String], inspect: &F,
) -> (out: Result<(), String>)
    requires forall|s: &'a String| #[trigger] (*inspect).requires((s,)),
    ensures group_result(names, *inspect, out),
{
    let mut i = 0;
    while i < names.len()
        invariant
            i <= names.len(),
            forall|s: &'a String| #[trigger] (*inspect).requires((s,)),
            forall|j: int| 0 <= j < i ==> #[trigger] accepted(*inspect, &names[j]),
        decreases names.len() - i,
    {
        let result = (*inspect)(&names[i]);
        assert((*inspect).ensures((&names[i as int],), result));
        match result {
            Err(error) => {
                assert((*inspect).ensures((&names[i as int],), Err(error)));
                assert(group_result(names, *inspect, result));
                return Err(error);
            },
            Ok(()) => assert(accepted(*inspect, &names[i as int])),
        }
        i += 1;
    }
    Ok(())
}

/// Both spelling checks and registry checks visit outputs first, then
/// compatibility files, then source files. Stop at the first failure.
fn check_files<'a, O, I>(
    paths: &'a [String], compatibility: &'a [String], sources: &'a [String],
    output: O, input: I,
) -> (out: Result<(), String>)
    where O: Fn(&'a String) -> Result<(), String>, I: Fn(&'a String) -> Result<(), String>,
    requires
        forall|s: &'a String| #[trigger] output.requires((s,)),
        forall|s: &'a String| #[trigger] input.requires((s,)),
    ensures
        (out is Err && group_result(paths, output, out)) ||
        (group_result(paths, output, Ok(())) && (
            (out is Err && group_result(compatibility, input, out)) ||
            (group_result(compatibility, input, Ok(())) && group_result(sources, input, out)))),
{
    check_group(paths, &output)?;
    check_group(compatibility, &input)?;
    check_group(sources, &input)
}

fn bound_output<F: FnOnce() -> Result<(), String>>(
    id: &str, path: &str, matches: usize, inspect: F,
) -> (out: Result<(), String>)
    requires matches == 1 ==> inspect.requires(()),
    ensures if matches == 1 { inspect.ensures((), out) }
        else { out matches Err(message) && message@ == "download cache "@ + id@
            + " needs one registered non-evidence artifact: "@ + path@ },
{
    if !policy::single_download_binding(matches) {
        let mut message = "download cache ".to_string();
        message.push_str(id);
        message.push_str(" needs one registered non-evidence artifact: ");
        message.push_str(path);
        return Err(message);
    }
    inspect()
}

pub enum DownloadDomain {
    Files,
    InstallLayout,
    Invalid,
}

pub fn download_domain(use_layout: bool, files: usize) -> (domain: DownloadDomain)
    ensures
        (domain is Files) == !use_layout,
        (domain is InstallLayout) == (use_layout && files == 1),
        (domain is Invalid) == (use_layout && files != 1),
{
    if !use_layout { DownloadDomain::Files }
    else if files == 1 { DownloadDomain::InstallLayout }
    else { DownloadDomain::Invalid }
}

pub fn saves_download(producer: Option<&str>, job: &str) -> (save: bool)
    ensures save == policy::optional_text_is(producer, job),
{
    policy::text_is(producer, job)
}

pub enum DownloadProjection {
    Unchanged,
    Reject,
    Insert,
}

pub fn download_projection(selected: usize, checkouts: usize, steps: usize)
    -> (projection: DownloadProjection)
    ensures
        (projection is Unchanged) == (selected == 0),
        (projection is Reject) == (selected > 0 && (checkouts != 1 || steps != 1)),
        (projection is Insert) == (selected > 0 && checkouts == 1 && steps == 1),
{
    if selected == 0 { DownloadProjection::Unchanged }
    else if !policy::single_download_binding(checkouts)
        || !policy::single_download_binding(steps)
    { DownloadProjection::Reject }
    else { DownloadProjection::Insert }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{cache, scalar, shell, verified_literals as policy};
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::decode,
    files::{no_symlink_parents, relative_path},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Config {
    pub schema: String,
    pub namespace: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub artifact_registry: Option<String>,
    pub environment: BTreeMap<String, String>,
    pub entries: BTreeMap<String, Entry>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Entry {
    pub owner: String,
    pub need: String,
    pub output_use: String,
    pub paths: Vec<String>,
    pub compatibility_files: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub release_install_layout: bool,
    pub source_files: Vec<String>,
    pub consumers: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub save_job: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub restore_from: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cbc649c168cf2592699735b5702f1c3a28e621ec52085bc4b0e22916ef4e2ee1 Supplies the original spelling and the relative-path result after trimming trailing slashes.
fn path(value: &str) -> Result<(), String> {
    admit_path(value, relative_path(value.trim_end_matches('/')))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5026998a30d6ef45354e1f71c5e41e6bb0c57804a6ff5613da45aa9b44b70758 Supplies native string-set cardinality to distinct.
fn unique(values: &[String]) -> bool {
    distinct(values.len(), values.iter().collect::<BTreeSet<_>>().len())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cd9df0d9a6dc457aa1195d735ae6d4a3491c35505f2533dc04d5725322f239b5 Supplies map and set facts to valid_download_entry, download_domain and fallback and the three path lists to check_files.
pub(crate) fn validate(c: &Config, jobs: &BTreeSet<String>) -> Result<(), String> {
    if !policy::valid_download_config(&c.schema, c.entries.len()) {
        return Err("download caches require nonempty chrono-github-downloads/v1".into());
    }
    path(&c.namespace)?;
    for (key, value) in &c.environment {
        if !policy::valid_download_environment(key) {
            return Err(format!("unsupported download environment: {key}"));
        }
        path(value)?;
    }
    for (id, entry) in &c.entries {
        path(id)?;
        let other = entry.restore_from.as_ref().and_then(|id| c.entries.get(id));
        let valid = policy::valid_download_entry(
            entry.paths.len(),
            entry.compatibility_files.len(),
            entry.source_files.len(),
            entry.consumers.len(),
            !matches!(
                download_domain(
                    entry.release_install_layout,
                    entry.compatibility_files.len()
                ),
                DownloadDomain::Invalid
            ) && unique(&entry.paths)
                && unique(&entry.compatibility_files)
                && unique(&entry.source_files)
                && unique(&entry.consumers),
            entry.consumers.iter().all(|id| jobs.contains(id))
                && entry
                    .save_job
                    .as_ref()
                    .is_none_or(|writer| entry.consumers.contains(writer)),
            fallback(
                entry.restore_from.is_some(),
                other.is_some(),
                entry.restore_from.as_ref() == Some(id),
                other.is_some_and(|e| e.paths == entry.paths),
                other.is_some_and(|e| e.compatibility_files == entry.compatibility_files),
                other.is_some_and(|e| e.release_install_layout == entry.release_install_layout),
            ),
            !entry.owner.trim().is_empty()
                && !entry.need.trim().is_empty()
                && !entry.output_use.trim().is_empty(),
        );
        if !valid {
            return Err(format!("invalid download cache contract: {id}"));
        }
        check_files(
            &entry.paths,
            &entry.compatibility_files,
            &entry.source_files,
            |value| path(value),
            |value| path(value),
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e2874e206d4ebecf5481cbbd21455ae194be5214bf7bc207ac7c7a093888e470 Supplies artifact matches and file observations to bound_output and check_files.
pub(crate) fn validate_registry(
    root: &Path,
    c: &Config,
    registry_path: &str,
) -> Result<(), String> {
    let artifacts: Value =
        decode(&fs::read(no_symlink_parents(root, registry_path)?).map_err(|e| e.to_string())?)?;
    let artifacts = artifacts["artifacts"]
        .as_array()
        .ok_or("download cache artifact registry needs artifacts")?;
    for (id, entry) in &c.entries {
        check_files(
            &entry.paths,
            &entry.compatibility_files,
            &entry.source_files,
            |path| {
                let matches = artifacts
                    .iter()
                    .filter(|a| {
                        policy::valid_download_artifact(
                            a["path"].as_str(),
                            path,
                            a["owner"].as_str(),
                            &entry.owner,
                            a["tracked"].as_bool(),
                            a["kind"].as_str(),
                        )
                    })
                    .count();
                bound_output(id, path, matches, || {
                    no_symlink_parents(root, path.trim_end_matches('/')).map(|_| ())
                })
            },
            |input| {
                let path = no_symlink_parents(root, input)?;
                // hashFiles is a provider interface; every explicit input must be present.
                fs::read(path)
                    .map(|_| ())
                    .map_err(|error| format!("download cache {id} input {input}: {error}"))
            },
        )?;
    }
    Ok(())
}

verus! {
// The caller has already checked the literal paths. Preserve their declared order.
spec fn hash_arguments(files: Seq<String>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 || n > files.len() { Seq::empty() }
    else if n == 1 { "'"@ + files[0]@ + "'"@ }
    else { hash_arguments(files, n - 1) + ", '"@ + files[n - 1]@ + "'"@ }
}

fn hash(files: &[String]) -> (expression: String)
    ensures expression@ == "${{ hashFiles("@ + hash_arguments(files@, files.len() as int) + ") }}"@,
{
    let mut text = "${{ hashFiles(".to_owned();
    let mut i = 0;
    while i < files.len()
        invariant i <= files.len(), text@ == "${{ hashFiles("@ + hash_arguments(files@, i as int),
        decreases files.len() - i,
    {
        text.push_str(if i == 0 { "'" } else { ", '" });
        text.push_str(files[i].as_str());
        text.push_str("'");
        assert(text@ =~= "${{ hashFiles("@ + hash_arguments(files@, i + 1)) by {
            reveal_with_fuel(hash_arguments, 2);
        }
        i += 1;
    }
    text.push_str(") }}");
    text
}

fn prefix(namespace: &str, id: &str, domain: &str) -> (stem: String)
    ensures stem@ == "chrono-download-v1-"@ + namespace@ + "-"@ + id@
        + "-${{ runner.os }}-${{ runner.arch }}-"@ + domain@ + "-"@,
{
    let mut text = "chrono-download-v1-".to_owned();
    text.push_str(namespace);
    text.push_str("-");
    text.push_str(id);
    text.push_str("-${{ runner.os }}-${{ runner.arch }}-");
    text.push_str(domain);
    text.push_str("-");
    text
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7782f882108176abbf3feb8611a53d116e80309dc291cdffeff82f22149fc652 Supplies declared files, namespace, IDs and domain to hash and prefix and renders the YAML steps with the protected save guard.
pub(crate) fn project(
    parent: &cache::Config,
    job: &str,
    body: String,
    checkout_end: &str,
) -> Result<String, String> {
    let Some(c) = &parent.downloads else {
        return Ok(body);
    };
    let selected: Vec<_> = c
        .entries
        .iter()
        .filter(|(_, e)| e.consumers.iter().any(|s| s == job))
        .collect();
    let steps = "    steps:\n";
    let (checkouts, sections) = if selected.is_empty() {
        (0, 0)
    } else {
        (
            body.matches(checkout_end).count(),
            body.matches(steps).count(),
        )
    };
    match download_projection(selected.len(), checkouts, sections) {
        DownloadProjection::Unchanged => return Ok(body),
        DownloadProjection::Reject => {
            return Err(
                "download cache projection requires one checkout and one steps section".into(),
            );
        }
        DownloadProjection::Insert => {}
    }
    let mut environment = String::new();
    if !c.environment.is_empty() {
        environment.push_str("    env:\n");
    }
    for (key, path) in &c.environment {
        environment.push_str(&format!(
            "      {key}: {}\n",
            scalar(&format!("${{{{ github.workspace }}}}/{path}"))
        ));
    }
    let mut restore = String::new();
    let mut save = String::new();
    let has_writer = selected
        .iter()
        .any(|(_, entry)| saves_download(entry.save_job.as_deref(), job));
    let event_guard = if let Some(source) = parent.protected_save.as_ref().filter(|_| has_writer) {
        let guard = cache::protected_save_guard(&source.repository_id.to_string(), &source.branch);
        let expected = shell(&format!("refs/heads/{}", source.branch));
        let exact_ref = cache::download_ref_guard(&expected);
        // GitHub expression string comparisons fold case.
        save.push_str(&format!(
            "      - name: Confirm protected download cache writer\n        id: chrono_download_writer\n        if: ${{{{ {guard}success() }}}}\n        shell: bash\n        run: |\n{exact_ref}"
        ));
        format!("{guard}steps.chrono_download_writer.outputs.allowed == 'true' && ")
    } else {
        policy::cache_save_event_guard(parent.save_on_push_only).to_owned()
    };
    for (index, (id, entry)) in selected.iter().enumerate() {
        let compatibility = hash(&entry.compatibility_files);
        let (domain, restore_guard, pin, save_status) = match download_domain(
            entry.release_install_layout,
            entry.compatibility_files.len(),
        ) {
            DownloadDomain::InstallLayout => {
                let lock = shell(&entry.compatibility_files[0]);
                let step = format!("chrono_layout_{index}");
                restore.push_str(&format!(
                    r#"      - name: Read release install layout {id}
        id: {step}
        continue-on-error: true
        shell: bash
        run: |
          set -eo pipefail
          digest=$(jq -sceS '
            select(length == 1) | .[0]
            | select(.schema == "chrono-install/v1")
            | select(.install | type == "object" and length > 0 and all(.[]; type == "string" and length > 0))
            | [.schema, .install]
          ' < {lock} | shasum -a 256)
          printf 'digest=%s\n' "${{digest%% *}}" >> "$GITHUB_OUTPUT"
"#
                ));
                (
                    format!("layout-v1-${{{{ steps.{step}.outputs.digest }}}}"),
                    format!("        if: ${{{{ steps.{step}.outcome == 'success' }}}}\n"),
                    format!("{compatibility}-"),
                    "success()",
                )
            }
            DownloadDomain::Files => (compatibility, String::new(), String::new(), "always()"),
            DownloadDomain::Invalid => {
                return Err(format!(
                    "release install layout requires one lock file: {id}"
                ));
            }
        };
        let save_status = if parent.protected_save.is_some() {
            "success()"
        } else {
            save_status
        };
        let stem = prefix(&c.namespace, id, &domain);
        let key = format!("{stem}{pin}{}", hash(&entry.source_files));
        let paths = entry
            .paths
            .iter()
            .map(|s| format!("            {s}\n"))
            .collect::<String>();
        let fallback = entry
            .restore_from
            .as_ref()
            .map(|id| format!("            {}\n", prefix(&c.namespace, id, &domain)))
            .unwrap_or_default();
        restore.push_str(&format!("      - name: Restore download cache {id}\n        id: chrono_download_{index}\n{restore_guard}        continue-on-error: true\n        uses: {}\n        with:\n          key: {}\n          path: |\n{paths}          restore-keys: |\n            {stem}\n{fallback}          fail-on-cache-miss: false\n", parent.restore_action, scalar(&key)));
        if saves_download(entry.save_job.as_deref(), job) {
            save.push_str(&format!("      - name: Save download cache {id}\n        if: ${{{{ {event_guard}{save_status} && !cancelled() && steps.chrono_download_{index}.outcome == 'success' && steps.chrono_download_{index}.outputs.cache-hit != 'true' }}}}\n        continue-on-error: true\n        uses: {}\n        with:\n          key: {}\n          path: |\n{paths}", parent.save_action, scalar(&key)));
        }
    }
    let mut body = body
        .replacen(steps, &format!("{environment}{steps}"), 1)
        .replacen(checkout_end, &format!("{checkout_end}{restore}"), 1);
    body.push_str(&save);
    Ok(body)
}
