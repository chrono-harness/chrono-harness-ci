//! Explicit startup transfer; hosts own production, identity and installation.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn startup_input(schema:&str,host:bool,slash:bool,doubled:bool,unsafe_name:bool,expression:bool,
    width:usize,id:bool,count:usize) -> (ok:bool)
    ensures ok == (schema@ == "chrono-shared-startup/v1"@ && host && slash && !doubled &&
        !unsafe_name && !expression && width <= 128 && id && count > 0),
{
    schema == "chrono-shared-startup/v1" && host && slash && !(doubled || unsafe_name || expression)
        && width <= 128 && id && count != 0
}

pub fn distinct_artifact(name:&str,unit:bool) -> (ok:bool)
    ensures ok == (name@ != "chrono-collection"@ && name@ != "chrono-detector-evidence"@ && !unit),
{
    !unit && name != "chrono-collection" && name != "chrono-detector-evidence"
}

pub fn consumer_binding(job:bool,need:bool,usage:bool,install:bool,unsafe_arg:bool) -> (ok:bool)
    ensures ok == (job && need && usage && install && !unsafe_arg),
{
    job && need && usage && install && !unsafe_arg
}

pub fn steps(first:usize,second:Option<usize>) -> (valid:bool)
    ensures valid == (first == 1 && (second is Some ==> second.unwrap() == 1)),
{
    first == 1 && match second { None => true, Some(count) => count == 1 }
}

pub fn retention_days_valid(days: Option<u16>) -> (valid: bool)
    ensures valid == (days != Some(0u16)),
{
    match days {
        Some(value) => value > 0,
        None => true,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::files::relative_path;
#[cfg(not(verus_keep_ghost))]
use crate::{action, gating, overlap, scalar, shell, units};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub directory: String,
    pub artifact: String,
    pub download_action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub retention_days: Option<u16>,
    pub consumers: BTreeMap<String, Consumer>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Consumer {
    pub need: String,
    pub output_use: String,
    pub install: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 45b4a952fc1cf84d9ec123b5efba1e9c671db0771650c63c74458a19ff626779 Maps host path, job and command registrations to startup_input, distinct_artifact and consumer_binding.
pub(crate) fn validate(c: &units::Config, s: &Config) -> Result<(), String> {
    let directory = s.directory.trim_end_matches('/');
    relative_path(directory)?;
    if !startup_input(
        &s.schema,
        s.directory.starts_with(".chrono-harness/"),
        s.directory.ends_with('/'),
        s.directory.ends_with("//"),
        s.directory
            .contains(['\0', '\r', '\n', '*', '?', '[', ']', '!']),
        s.directory.contains("${{"),
        s.artifact.len(),
        crate::units::valid_id(&s.artifact),
        s.consumers.len(),
    ) {
        return Err(
            "startup requires a literal host transfer directory, artifact and consumers".into(),
        );
    }
    if !retention_days_valid(s.retention_days) {
        return Err("startup artifact retention_days must be positive".into());
    }
    action(&s.download_action, "actions/download-artifact")?;
    if !distinct_artifact(
        &s.artifact,
        c.units
            .keys()
            .any(|unit| s.artifact == format!("chrono-unit-{unit}")),
    ) {
        return Err("startup artifact collides with an evidence artifact".into());
    }
    let g = &c.job_gating;
    let mut evidence = vec![
        ".chrono-harness/state/",
        c.collection.artifact_directory.as_str(),
        c.gather.download_directory.as_str(),
    ];
    evidence.extend(c.units.values().map(|u| u.artifact_directory.as_str()));
    evidence.extend(g.detector.evidence_directory.as_deref());
    if evidence
        .into_iter()
        .any(|path| overlap(directory, path.trim_end_matches('/')))
    {
        return Err("startup transfer must not overlap evidence directories".into());
    }
    let jobs: BTreeSet<_> = c
        .units
        .keys()
        .map(|id| gating::job_id(id))
        .chain(["aggregate".into()])
        .collect();
    crate::verified_literals::visit(s.consumers.iter(), s.consumers.len(), |mut rows, _| {
        let (job, consumer) = rows.next().ok_or("missing startup consumer")?;
        if !consumer_binding(
            jobs.contains(job),
            !consumer.need.trim().is_empty(),
            !consumer.output_use.trim().is_empty(),
            consumer
                .install
                .first()
                .is_some_and(|s| !s.trim().is_empty()),
            consumer
                .install
                .iter()
                .any(|s| s.contains(['\0', '\r', '\n']) || s.contains("${{")),
        ) {
            return Err(format!("invalid startup consumer for job {job}"));
        }
        Ok(rows)
    })?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2672d527850e4f5597454ced3823d1cc70722cf4762add83cefbdbcd7521db65 Emits YAML upload fields at the two producer anchors accepted by steps.
pub(crate) fn producer(c: &units::Config, s: &Config, body: String) -> Result<String, String> {
    let marker = "      - name: Bootstrap registered detector tools\n";
    let detection = "      - name: Detect required units from fixed Git endpoints\n";
    if !steps(
        body.matches(marker).count(),
        Some(body.matches(detection).count()),
    ) {
        return Err("startup requires one detector bootstrap and detection step".into());
    }
    let mut upload = format!(
        "      - name: Publish registered startup artifact\n        id: chrono_startup_upload\n        uses: {}\n        with:\n          name: {}-${{{{ github.run_id }}}}-${{{{ github.run_attempt }}}}\n          path: {}\n          if-no-files-found: error\n          include-hidden-files: true\n",
        c.collection.upload_artifact_action,
        s.artifact,
        scalar(&s.directory)
    );
    if let Some(days) = s.retention_days {
        upload.push_str(&format!("          retention-days: {days}\n"));
    }
    Ok(body
        .replacen(marker, &format!("{marker}        id: chrono_startup\n"), 1)
        .replacen(detection, &format!("{upload}{detection}"), 1))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6768d4fc62ae347198779fff39db6fa1fbb868041859ea3ca71dc5bd37116e34 Escapes registered install arguments at the unique consumer anchor checked by steps.
pub(crate) fn consumer(
    s: &Config,
    job: &str,
    body: String,
    before: &str,
) -> Result<String, String> {
    let Some(consumer) = s.consumers.get(job) else {
        return Ok(body);
    };
    let marker = format!("      - name: {before}\n");
    if !steps(body.matches(&marker).count(), None) {
        return Err("startup requires one original consumer step".into());
    }
    let command = consumer
        .install
        .iter()
        .map(|s| shell(s))
        .collect::<Vec<_>>()
        .join(" ");
    let prefix = format!(
        "      - name: Download registered startup artifact\n        if: ${{{{ needs.detect.result == 'success' && needs.detect.outputs.startup_artifact != '' }}}}\n        uses: {}\n        with:\n          artifact-ids: ${{{{ needs.detect.outputs.startup_artifact }}}}\n          path: {}\n          merge-multiple: true\n      - name: Install registered startup tools\n        shell: bash\n        env:\n          CHRONO_STARTUP_BINDING: ${{{{ needs.detect.outputs.startup_binding }}}}\n        run: |\n          {command}\n",
        s.download_action,
        scalar(&s.directory)
    );
    Ok(body.replacen(&marker, &format!("{prefix}{marker}"), 1))
}
