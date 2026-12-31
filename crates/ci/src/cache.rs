//! Native cache transport projection. Cache identities remain the planner's output.
#[cfg(verus_keep_ghost)]
use super::cache_action::{has_part, path_part};
#[cfg(verus_keep_ghost)]
use super::identifier;
#[cfg(verus_keep_ghost)]
use super::visit;
#[cfg(not(verus_keep_ghost))]
use crate::cache_action::has_part;
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::{identifier, visit};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::string::StringExecFns;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn nonempty_cache_registration(schema: &str, build_jobs: usize, downloads: bool)
    -> (valid: bool)
    ensures valid == (schema@ == "chrono-github-cache/v1"@ && (build_jobs > 0 || downloads)),
{
    str::eq(schema, "chrono-github-cache/v1") && (build_jobs > 0 || downloads)
}

pub open spec fn forbidden_cache_path_byte(path: Seq<u8>, offset: int) -> bool {
    path[offset] == 0 || path[offset] == 13 || path[offset] == 10
        || path_part(path, offset, "${{".spec_bytes())
}

pub fn host_cache_path(path: &[u8]) -> (valid: bool)
    ensures valid == (path_part(path@, 0, ".chrono-harness/".spec_bytes())
        && forall|i: int| 0 <= i < path.len() ==> !forbidden_cache_path_byte(path@, i)),
{
    if !has_part(path, 0, ".chrono-harness/".as_bytes()) {
        return false;
    }
    let mut i = 0;
    while i < path.len()
        invariant
            i <= path.len(),
            path_part(path@, 0, ".chrono-harness/".spec_bytes()),
            forall|j: int| 0 <= j < i ==> !forbidden_cache_path_byte(path@, j),
        decreases path.len() - i,
    {
        let byte = path[i];
        if byte == 0 || byte == 13 || byte == 10 || has_part(path, i, "${{".as_bytes()) {
            assert(forbidden_cache_path_byte(path@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

pub fn writer<'a>(save:bool,early:bool,bootstrap:&'a str,work:&'a str) -> (id:Option<&'a str>)
    ensures id == if save { Some(if early { bootstrap } else { work }) } else { None },
{
    if !save { None } else if early { Some(bootstrap) } else { Some(work) }
}

pub fn cache_steps(bootstrap:usize,work:usize) -> (ok:bool)
    ensures ok == (bootstrap == 1 && work == 1),
{
    bootstrap == 1 && work == 1
}

pub fn registered_caches(selected:usize,declared:usize,subset:bool) -> (same:bool)
    ensures same == (selected == declared && subset),
{
    subset && selected == declared
}

pub fn single_check_saves(saves: usize, protected: bool) -> (allowed: bool)
    ensures allowed == (saves == 0 || protected),
{
    saves == 0 || protected
}

pub open spec fn restore_allowed(
    mode: Option<&str>, verified: bool, failed: bool, unconfirmed: bool, refresh: bool,
) -> bool {
    mode matches Some(name) && verified && failed && unconfirmed
        && (name@ == "exact"@ || (name@ == "compatible"@ && refresh))
}

pub fn verified_restore(
    mode: Option<&str>, verified: bool, failed: bool, unconfirmed: bool, refresh: bool,
) -> (allowed: bool)
    ensures allowed == restore_allowed(mode, verified, failed, unconfirmed, refresh),
{
    match mode {
        Some(name) => verified && failed && unconfirmed
            && (str::eq(name, "exact") || (str::eq(name, "compatible") && refresh)),
        None => false,
    }
}

pub(crate) struct RestoreFields<'a> {
    pub(crate) mode: Option<&'a str>,
    pub(crate) verified: bool,
    pub(crate) refresh: bool,
}

#[verifier::prophetic]
pub(crate) open spec fn restore_step<'a, S, N: Fn(S) -> (S, Option<&'a str>),
    R: Fn(&'a str) -> RestoreFields<'a>>(
    cursor: S, next: N, read: R, failed: bool, unconfirmed: bool,
    out: Result<S, Option<&'a str>>,
) -> bool {
    exists|following: S, id: Option<&'a str>|
        #[trigger] next.ensures((cursor,), (following, id)) && match id {
            None => out == Err::<S, _>(None),
            Some(cache) => exists|row: RestoreFields<'a>| #[trigger] read.ensures((cache,), row)
                && out == if restore_allowed(row.mode, row.verified, failed, unconfirmed, row.refresh) {
                    Ok(following)
                } else {
                    Err(Some(cache))
                },
        }
}

#[verifier::prophetic]
pub(crate) open spec fn restore_trace<'a, S, N: Fn(S) -> (S, Option<&'a str>),
    R: Fn(&'a str) -> RestoreFields<'a>>(
    path: Seq<S>, start: S, count: usize, next: N, read: R, failed: bool, unconfirmed: bool,
    out: Result<S, Option<&'a str>>,
) -> bool {
    0 < path.len() && path[0] == start
        && (forall|i: int| 0 <= i < path.len()-1 ==>
            #[trigger] restore_step(path[i], next, read, failed, unconfirmed, Ok(path[i+1])))
        && match out {
            Ok(last) => path.len() == count+1 && last == path.last(),
            Err(id) => path.len() <= count
                && restore_step(path.last(), next, read, failed, unconfirmed, Err(id)),
        }
}

/// Carry the original cursor and use its key for both lookup and rejection.
/// An absent key fails the traversal before any registry fields are looked up.
pub(crate) fn check_selected_restores<'a, S, N: Fn(S) -> (S, Option<&'a str>) + Copy,
    R: Fn(&'a str) -> RestoreFields<'a> + Copy>(
    start: S, count: usize, next: N, read: R, failed: bool, unconfirmed: bool,
) -> (out: Result<S, Option<&'a str>>)
    requires
        forall|cursor: S| #[trigger] next.requires((cursor,)),
        forall|cursor: S, following: S, id: &'a str|
            #[trigger] next.ensures((cursor,), (following, Some(id))) ==> read.requires((id,)),
    ensures exists|path: Seq<S>| #[trigger] restore_trace(path, start, count, next, read, failed, unconfirmed, out),
{
    let step = |cursor: S, _: usize| -> (out: Result<S, Option<&'a str>>)
        ensures restore_step(cursor, next, read, failed, unconfirmed, out),
    {
        let (following, id) = next(cursor);
        assert(next.ensures((cursor,), (following, id)));
        let Some(cache) = id else { return Err(None); };
        let row = read(cache);
        assert(read.ensures((cache,), row));
        if verified_restore(row.mode, row.verified, failed, unconfirmed, row.refresh) {
            Ok(following)
        } else {
            Err(Some(cache))
        }
    };
    let out = visit(start, count, step);
    proof {
        let path = choose|path: Seq<S>| #[trigger] super::visited(step, start, path) && match out {
            Ok(last) => path.len() == count+1 && last == path.last(),
            Err(id) => path.len() <= count && step.ensures((path.last(), (path.len()-1) as usize), Err(id)),
        };
        assert forall|i: int| 0 <= i < path.len()-1 implies
            #[trigger] restore_step(path[i], next, read, failed, unconfirmed, Ok(path[i+1])) by {
            assert(step.ensures((path[i], i as usize), Ok(path[i+1])));
        }
        assert(restore_trace(path, start, count, next, read, failed, unconfirmed, out));
    }
    out
}

pub fn valid_protected_save(repository_id: u64, branch: &[u8]) -> (allowed: bool)
    ensures allowed == (repository_id != 0 && branch.len() > 0
        && forall|i: int| 0 <= i < branch.len() ==> super::identifier_byte(#[trigger] branch@[i], true)),
{
    repository_id != 0 && identifier(branch, true)
}

pub fn protected_save_guard(repository_id: &str, branch: &str) -> (guard: String)
    ensures guard@ == "github.event_name == 'push' && github.ref_protected == true && github.repository_id == '"@
        + repository_id@ + "' && github.ref == 'refs/heads/"@ + branch@ + "' && "@,
{
    String::from_str("github.event_name == 'push' && github.ref_protected == true && github.repository_id == '")
        .concat(repository_id)
        .concat("' && github.ref == 'refs/heads/")
        .concat(branch)
        .concat("' && ")
}

/// The shell tests the full ref case-sensitively before the seal command.
pub(crate) fn seal_ref_guard(quoted_ref: &str) -> (guard: String)
    ensures guard@ == "          if [ \"$GITHUB_REF\" != "@ + quoted_ref@
        + " ]; then exit 0; fi\n"@,
{
    String::from_str("          if [ \"$GITHUB_REF\" != ")
        .concat(quoted_ref)
        .concat(" ]; then exit 0; fi\n")
}

/// Publish the writer output only on an exact shell match.
pub(crate) fn download_ref_guard(quoted_ref: &str) -> (guard: String)
    ensures guard@ == "          if [ \"$GITHUB_REF\" = "@ + quoted_ref@
        + " ]; then\n            printf 'allowed=true\\n' >> \"$GITHUB_OUTPUT\"\n          fi\n"@,
{
    String::from_str("          if [ \"$GITHUB_REF\" = ")
        .concat(quoted_ref)
        .concat(" ]; then\n            printf 'allowed=true\\n' >> \"$GITHUB_OUTPUT\"\n          fi\n")
}

pub fn valid_cache_sources(builds: usize, program: bool, config: bool, direct_registry: bool) -> (valid: bool)
    ensures valid == if builds == 0 { !program && !config && direct_registry }
                     else { program && config && !direct_registry },
{
    if builds == 0 { !program && !config && direct_registry }
    else { program && config && !direct_registry }
}

pub fn claim_cache_writer<'a>(
    writers: &mut std::collections::BTreeMap<&'a str, &'a str>, cache: &'a str, job: &'a str,
) -> (prior: Option<&'a str>)
    requires
        vstd::laws_cmp::obeys_cmp::<&'a str>(),
        vstd::laws_cmp::obeys_cmp_concrete_eq::<&'a str>(),
        vstd::std_specs::btree::btree_map_inv(old(writers)),
    ensures
        prior == if old(writers)@.contains_key(cache) { Some(old(writers)@[cache]) } else { None },
        final(writers)@ == old(writers)@.insert(cache, job),
        vstd::std_specs::btree::btree_map_inv(final(writers)),
{
    broadcast use vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq;
    writers.insert(cache, job)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{action, shell};
#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::decode,
    files::{no_symlink_parents, relative_path},
    verified_literals::{optional, text_is},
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub program: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub config: Option<String>,
    pub restore_action: String,
    pub save_action: String,
    pub save_on_push_only: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub protected_save: Option<ProtectedSave>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub downloads: Option<crate::downloads::Config>,
    pub jobs: BTreeMap<String, Consumer>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct ProtectedSave {
    pub repository_id: u64,
    pub branch: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Consumer {
    pub need: String,
    pub output_use: String,
    pub prepare: Vec<String>,
    pub consumer: String,
    pub caches: Vec<String>,
    /// Omitted preserves all-cache saving; an empty list is restore-only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub save_caches: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub save_after_bootstrap: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f9115214150cc6239e6ea6499bd2e2ca80cb1f7304f929d5da43c9e1172d75b Projects native planner, protected source and job settings into the verified registration predicates.
pub(crate) fn validate(c: &Config, jobs: &BTreeSet<String>) -> Result<(), String> {
    if !nonempty_cache_registration(&c.schema, c.jobs.len(), c.downloads.is_some()) {
        return Err("persistent cache requires nonempty chrono-github-cache/v1".into());
    }
    let registry = c
        .downloads
        .as_ref()
        .and_then(|d| d.artifact_registry.as_ref());
    if !valid_cache_sources(
        c.jobs.len(),
        c.program.is_some(),
        c.config.is_some(),
        registry.is_some(),
    ) {
        return Err("build caches need a planner and its config; download-only caches need their artifact registry".into());
    }
    for path in c.program.iter().chain(&c.config).chain(registry) {
        relative_path(path)?;
        if !host_cache_path(path.as_bytes()) {
            return Err("persistent cache paths must belong to host .chrono-harness".into());
        }
    }
    action(&c.restore_action, "actions/cache/restore")?;
    action(&c.save_action, "actions/cache/save")?;
    if c.protected_save
        .as_ref()
        .is_some_and(|source| !valid_protected_save(source.repository_id, source.branch.as_bytes()))
    {
        return Err("protected_save requires a repository ID and literal branch".into());
    }
    if let Some(downloads) = &c.downloads {
        crate::downloads::validate(downloads, jobs)?;
    }
    let mut saving_jobs = BTreeMap::new();
    for (job, consumer) in &c.jobs {
        let saves = consumer.save_caches.as_ref().unwrap_or(&consumer.caches);
        let preparation: Vec<_> = consumer.prepare.iter().map(String::as_str).collect();
        let caches: Vec<_> = consumer.caches.iter().map(String::as_str).collect();
        let saved: Vec<_> = saves.iter().map(String::as_str).collect();
        let after_bootstrap: Vec<_> = consumer
            .save_after_bootstrap
            .iter()
            .map(String::as_str)
            .collect();
        if !crate::verified_literals::valid_cache_consumer(
            jobs.contains(job),
            &consumer.consumer,
            consumer.need.trim(),
            consumer.output_use.trim(),
            &preparation,
            &caches,
            &saved,
            &after_bootstrap,
        ) {
            return Err(format!("invalid persistent cache consumer for job {job}"));
        }
        for cache in saves {
            if let Some(previous) = claim_cache_writer(&mut saving_jobs, cache, job) {
                return Err(format!(
                    "E_CACHE_SAVE_OWNERSHIP: cache {cache} has multiple saving jobs: {previous}, {job}; select one writer with save_caches"
                ));
            }
        }
    }
    Ok(())
}

/// Resolve references against the host's single cache registry before projecting.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 200de3f2851ce9f230c44e24165967c1f400a4f6d821a8db6551098925c7b4cd Reads the planner registry and supplies the original ordered cache keys and corresponding fields to the restore check after validating the consumer cache set.
pub(crate) fn validate_registry(
    root: &Path,
    c: Option<&Config>,
    require_verified: bool,
) -> Result<(), String> {
    let Some(c) = c else {
        return Ok(());
    };
    if let Some(downloads) = &c.downloads {
        if let Some(path) = &downloads.artifact_registry {
            return crate::downloads::validate_registry(root, downloads, path);
        }
    }
    let path = c.config.as_deref().ok_or("missing build cache config")?;
    let registry: Value =
        decode(&fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?)?;
    if !crate::verified_literals::valid_cache_registry(
        registry["schema"].as_str(),
        registry["require_primary_checkout"] == true,
    ) {
        return Err(
            "native persistent cache needs the planner schema and explicit primary-checkout guard"
                .into(),
        );
    }
    let caches = registry["caches"]
        .as_object()
        .ok_or("persistent cache registry needs caches")?;
    if let Some(downloads) = &c.downloads {
        let path = registry["artifact_registry"]
            .as_str()
            .ok_or("download cache needs artifact registry")?;
        crate::downloads::validate_registry(root, downloads, path)?;
    }
    for consumer in c.jobs.values() {
        let selected = caches
            .iter()
            .filter(|(_, c)| {
                c["consumers"].as_array().is_some_and(|ids| {
                    ids.iter()
                        .any(|id| text_is(id.as_str(), &consumer.consumer))
                })
            })
            .map(|(id, _)| id.as_str())
            .collect::<BTreeSet<_>>();
        let declared = consumer
            .caches
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        if !registered_caches(
            selected.len(),
            declared.len(),
            selected.is_subset(&declared),
        ) {
            return Err(format!(
                "persistent cache references differ from consumer {}",
                consumer.consumer
            ));
        }
        optional(require_verified.then_some(selected), |selected| {
            let count = selected.len();
            check_selected_restores(
                selected.into_iter(),
                count,
                |mut cursor| {
                    let id = cursor.next();
                    (cursor, id)
                },
                |id| {
                    let row = &caches[id];
                    RestoreFields {
                        mode: row["restore"].as_str(),
                        verified: row["verify_contents"] == true,
                        refresh: row["refresh_sources"] == true,
                    }
                },
                registry["recover_failed_restores"] == true,
                registry["recover_unconfirmed_restores"] == true,
            )
            .map_err(|failure| match failure {
                Some(id) => format!(
                    "single-check cache {id} requires verified restores with failed and unconfirmed recovery, and source refresh for compatible restores"
                ),
                None => "selected cache iterator ended early".into(),
            })
        })?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary bb36f8a96d24b85a8a930054bb4bbabfa7a3a5865463432f9748b656c5f914cb Formats native cache steps using registered producers, verified event guards and the original step anchors.
pub(crate) fn project(
    c: Option<&Config>,
    job: &str,
    body: String,
    checkout_end: &str,
    before: &str,
    work: &str,
    existing_work_id: Option<&str>,
    existing_bootstrap_id: Option<&str>,
    after: Option<&str>,
) -> Result<String, String> {
    let Some(c) = c else {
        return Ok(body);
    };
    let body = crate::downloads::project(c, job, body, checkout_end)?;
    let Some(consumer) = c.jobs.get(job) else {
        return Ok(body);
    };
    let program = c.program.as_deref().ok_or("missing build cache program")?;
    let config = c.config.as_deref().ok_or("missing build cache config")?;
    let work_id = existing_work_id.unwrap_or("chrono_cache_work");
    let bootstrap_id = existing_bootstrap_id.unwrap_or("chrono_cache_bootstrap");
    if before == work && !consumer.save_after_bootstrap.is_empty() {
        return Err("bootstrap cache saving requires a separate original bootstrap step".into());
    }
    let prepare = consumer
        .prepare
        .iter()
        .map(|s| shell(s))
        .collect::<Vec<_>>()
        .join(" ");
    // Release commands own their output directory; preparation stays in state.
    let plan_path = format!(
        ".chrono-harness/state/cache/{}/plan.json",
        consumer.consumer
    );
    let mut prefix = format!(
        "      - name: Prepare registered caches\n        id: chrono_cache_prepare\n        shell: bash\n        run: |\n          {prepare}\n      - name: Plan registered caches\n        id: chrono_cache_plan\n        shell: bash\n        run: |\n          {} plan --host-root . --config {} --consumer {} --plan-output {} --github-output \"$GITHUB_OUTPUT\"\n",
        shell(program),
        shell(config),
        shell(&consumer.consumer),
        shell(&plan_path)
    );
    let mut suffix = String::new();
    // Compact references keep large native workflows within the provider limit.
    // Registry validation guarantees the same selected set as the planner.
    let selected: BTreeSet<_> = consumer.caches.iter().collect();
    let saves = consumer.save_caches.as_ref().unwrap_or(&consumer.caches);
    let (event_guard, exact_ref_guard) = if let Some(source) = &c.protected_save {
        // Actions compares strings case-insensitively. Only an exact ref may seal.
        let expected = shell(&format!("refs/heads/{}", source.branch));
        (
            protected_save_guard(&source.repository_id.to_string(), &source.branch),
            seal_ref_guard(&expected),
        )
    } else {
        (
            crate::verified_literals::cache_save_event_guard(c.save_on_push_only).to_owned(),
            String::new(),
        )
    };
    for (index, id) in selected.into_iter().enumerate() {
        let key = format!("cache_{index}");
        let step = &key;
        prefix.push_str(&format!("      - name: Restore registered cache {id}\n        id: {step}_restore\n        continue-on-error: true\n        uses: {}\n        with:\n          key: ${{{{ steps.chrono_cache_plan.outputs.{key}_key }}}}\n          path: ${{{{ steps.chrono_cache_plan.outputs.{key}_paths }}}}\n          restore-keys: ${{{{ steps.chrono_cache_plan.outputs.{key}_restore }}}}\n          fail-on-cache-miss: false\n", c.restore_action));
        let Some(producer_step) = writer(
            saves.contains(id),
            consumer.save_after_bootstrap.contains(id),
            bootstrap_id,
            work_id,
        ) else {
            continue;
        };
        let success = format!("steps.{producer_step}.outcome == 'success'");
        let sealed = format!("steps.chrono_cache_seal.outputs.{key}_sealed == 'true'");
        let (producer, contents) = if c.protected_save.is_some() {
            (
                success,
                format!("steps.chrono_cache_seal.outcome == 'success' && {sealed}"),
            )
        } else {
            (
                format!(
                    "({success} || (steps.chrono_cache_plan.outputs.{key}_save_on_failure == 'true' && steps.{producer_step}.outcome == 'failure'))"
                ),
                format!(
                    "(steps.chrono_cache_plan.outputs.{key}_verification != 'producer-manifest/v1' || {sealed})"
                ),
            )
        };
        suffix.push_str(&format!("      - name: Save registered cache {id}\n        id: {step}_save\n        if: ${{{{ {event_guard}always() && !cancelled() && steps.chrono_cache_plan.outcome == 'success' && {producer} && steps.{step}_restore.outputs.cache-matched-key != steps.chrono_cache_plan.outputs.{key}_key && {contents} }}}}\n        continue-on-error: true\n        uses: {}\n        with:\n          key: ${{{{ steps.chrono_cache_plan.outputs.{key}_key }}}}\n          path: ${{{{ steps.chrono_cache_plan.outputs.{key}_paths }}}}\n", c.save_action));
    }
    prefix.push_str(&format!("      - name: Recover failed cache restores\n        if: ${{{{ steps.chrono_cache_plan.outputs.cache_recovery == 'discard-failed-host-restores' }}}}\n        shell: bash\n        env:\n          CHRONO_CACHE_RESTORE_STEPS: ${{{{ toJSON(steps) }}}}\n        run: |\n          {} recover --host-root . --config {} --plan {} --steps-env CHRONO_CACHE_RESTORE_STEPS\n", shell(program), shell(config), shell(&plan_path)));
    let saves_arg = consumer
        .save_caches
        .as_ref()
        .map(|saves| {
            format!(
                " --save-caches {}",
                shell(&serde_json::to_string(saves).unwrap())
            )
        })
        .unwrap_or_default();
    let bootstrap_seal_arg = if consumer.save_after_bootstrap.is_empty() {
        String::new()
    } else {
        format!(
            " --bootstrap {bootstrap_id} --save-after-bootstrap {}",
            shell(&serde_json::to_string(&consumer.save_after_bootstrap).unwrap())
        )
    };
    let seal = format!(
        "      - name: Seal producer cache contents\n        id: chrono_cache_seal\n        if: ${{{{ {event_guard}always() && !cancelled() && steps.chrono_cache_plan.outputs.cache_content_verification == 'producer-manifest/v1' }}}}\n        shell: bash\n        env:\n          CHRONO_CACHE_PRODUCER_STEPS: ${{{{ toJSON(steps) }}}}\n        run: |\n{exact_ref_guard}          {} seal --host-root . --config {} --plan {} --steps-env CHRONO_CACHE_PRODUCER_STEPS --work {}{bootstrap_seal_arg}{saves_arg} --github-output \"$GITHUB_OUTPUT\"\n",
        shell(program),
        shell(config),
        shell(&plan_path),
        shell(work_id)
    );
    suffix.insert_str(0, &seal);
    let marker = format!("      - name: {before}\n");
    let work_marker = format!("      - name: {work}\n");
    if !cache_steps(
        body.matches(&marker).count(),
        body.matches(&work_marker).count(),
    ) {
        return Err("persistent cache requires one original bootstrap/work step".into());
    }
    let mut body = if existing_work_id.is_none() {
        body.replacen(
            &work_marker,
            &format!("{work_marker}        id: {work_id}\n"),
            1,
        )
    } else {
        body
    };
    if !consumer.save_after_bootstrap.is_empty() && existing_bootstrap_id.is_none() {
        body = body.replacen(
            &marker,
            &format!("{marker}        id: chrono_cache_bootstrap\n"),
            1,
        );
    }
    body = body.replacen(&marker, &format!("{prefix}{marker}"), 1);
    if let Some(after) = after {
        let marker = format!("      - name: {after}\n");
        if body.matches(&marker).count() != 1 {
            return Err("persistent cache requires one original evidence step".into());
        }
        body = body.replacen(&marker, &format!("{suffix}{marker}"), 1);
    } else {
        body.push_str(&suffix);
    }
    Ok(body)
}
