//! Explicit units scheduled as jobs within one parent workflow.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{identifier, identifier_byte};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::identifier;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn valid_id(s:&str) -> (ok:bool)
    ensures ok == (s.spec_bytes().len() > 0 && forall|i:int| 0 <= i < s.spec_bytes().len()
        ==> identifier_byte(#[trigger] s.spec_bytes()[i],false)),
{
    identifier(s.as_bytes(),false)
}

pub fn lock_selected(path: Option<&str>, checkout: &str, upload: &str) -> (result: Result<bool, &'static str>)
    ensures
        result == Ok::<bool, &str>(false) <==> path.is_none(),
        result == Ok::<bool, &str>(true) <==> path.is_some() && path.unwrap()@ == ".github/workflows/actions.lock"@
                    && checkout@.len() == 0 && upload@.len() == 0,
{
    match path {
        None => Ok(false),
        Some(p) => {
            if str::eq(p, ".github/workflows/actions.lock") && checkout.is_empty() && upload.is_empty() {
                Ok(true)
            } else {
                Err("actions_lock requires the GitHub workflow lockfile as the sole checkout/upload source")
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::files::file_identity;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Scope {
    Unit { unit: String },
    Collect { manifest: String },
}

#[cfg(not(verus_keep_ghost))]
impl Scope {
    // verus-boundary f8158e437a0757d502c9ac1fb66e7f216238609d3bb1e2d395b05bc5320a3d9c Formats the runner arguments for the declared unit or collector.
    pub(crate) fn short_argv(&self) -> Vec<String> {
        match self {
            Self::Unit { unit } => vec!["--unit".into(), unit.clone()],
            Self::Collect { .. } => vec!["--collect".into()],
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Unit {
    pub tests: Vec<String>,
    pub report_path: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6b21cc36b4a37643d0e22e3b0dbf6dd7c9506be86b740db9348814e08b45baa Renders the invalid unit spelling on valid_id failure.
pub(crate) fn id(s: &str) -> Result<(), String> {
    valid_id(s)
        .then_some(())
        .ok_or_else(|| format!("invalid CI unit ID: {s:?}"))
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn artifact_path(path: &str) -> Result<(), String> {
    relative_path(path)?;
    if !path.starts_with(".chrono-harness/state/") {
        return Err(
            "unit reports and collection manifests must reside in .chrono-harness/state/".into(),
        );
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn path_overlap(a: &str, b: &str) -> bool {
    let (a, b) = (Path::new(a), Path::new(b));
    a.starts_with(b) || b.starts_with(a)
}

#[cfg(not(verus_keep_ghost))]
pub const SCHEMA: &str = "chrono-github-units/v1";
#[cfg(not(verus_keep_ghost))]
pub const FULL_SCHEMA: &str = "chrono-github-units/v2";

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BranchSource {
    GithubBranchPublication,
    GithubFixedHeadPublication,
}

/// Locate the configured runner, including a file linked to the host's package manager.
/// Parent directories are part of the host checkout and must be real directories.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn installed_runner_path(root: &Path, runner: &str) -> Result<PathBuf, String> {
    crate::files::relative_path(runner)?;
    let path = Path::new(runner);
    if let Some(parent) = path
        .parent()
        .and_then(Path::to_str)
        .filter(|p| !p.is_empty())
    {
        no_symlink_parents(root, parent)?;
    }
    Ok(root.join(path))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f1bd366dd63f18957d2b13c3f0c4fc667f25bc112939eb279b9afe528f0d47a7 Obtains the SHA-256 of the resolved runner from file_identity.
pub fn installed_runner_sha256(root: &Path, runner: &str) -> Result<String, String> {
    Ok(file_identity(&installed_runner_path(root, runner)?)?.0)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FullContexts {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub worktree_origin: Option<NativeOriginInputs>,
    pub collection: String,
    pub units: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeOriginInputs {
    /// Explicit host selection for the origin of GitHub integration rounds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<BranchSource>,
    pub retained_inputs: String,
    /// Fixed baseline mise HTTP recipe for direct executable inputs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub baseline_tool_recipe: Option<String>,
    /// A protected push may supply its measured candidate inputs for a later toolchain migration.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub baseline_unit_originals: BTreeMap<String, BaselineUnitOriginal>,
    pub integration_evidence: Option<String>,
    /// Registered GitHub identities for the first publication on a generated repository.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_publication: Option<InitialPublication>,
    /// Stable target -> development source for verified repository promotions.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub promotions: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineUnitOriginal {
    pub commit: String,
    pub branch: String,
    pub run: u64,
    pub attempt: u64,
    pub artifact_id: u64,
    pub archive_sha256: String,
    pub download_action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub protected_registration: Option<ProtectedBaselineRegistration>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detector_artifact: Option<BaselineDetectorArtifact>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineDetectorArtifact {
    pub artifact_id: u64,
    pub archive_sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProtectedBaselineRegistration {
    pub branch: String,
    pub commit: String,
    pub path: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct InitialPublication {
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub registration_path: Option<String>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub correction_path: Option<String>,
    pub owner_id: u64,
    pub template_id: u64,
    pub actor_id: u64,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 207677bcacb77f56d67579b75fc0abe74fd44c36d630a32173fd7df8e9e64673 Deserializes an explicit full context configuration.
fn full_contexts_present<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<FullContexts>, D::Error> {
    FullContexts::deserialize(d).map(Some)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reusable_caller: Option<ReusableCaller>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub template_branch_binding: Option<TemplateBranchBinding>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub actions_lock: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requirements_program: Option<String>,
    /// Scoped profile for a branch creation or a manually supplied commit range.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub standalone_profile: Option<String>,
    /// Compare a generated GitHub root with the checked commit of its source template.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub generated_template_baseline: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub persistent_cache: Option<super::cache::Config>,
    pub job_gating: super::gating::Config,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "full_contexts_present"
    )]
    pub full_contexts: Option<FullContexts>,
    pub schema: String,
    pub collection: super::Config,
    pub units: BTreeMap<String, Workflow>,
    pub gather: Gather,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TemplateBranchBinding {
    pub answers: String,
    pub template_repository: String,
}

#[cfg(not(verus_keep_ghost))]
impl TemplateBranchBinding {
    fn project(&self, config: &mut super::Config, bytes: &[u8]) -> Result<(), String> {
        #[derive(Deserialize)]
        struct Answers {
            repository: String,
            dev_branch: String,
        }
        let answers: Answers = serde_yaml_ng::from_slice(bytes)
            .map_err(|error| format!("{}: {error}", self.answers))?;
        if answers
            .repository
            .eq_ignore_ascii_case(&self.template_repository)
        {
            return Ok(());
        }
        if answers.repository.is_empty()
            || answers.dev_branch.is_empty()
            || answers
                .dev_branch
                .chars()
                .any(|ch| ch.is_control() || " ~^:?*[\\".contains(ch))
            || answers.dev_branch.contains("..")
            || answers.dev_branch.contains("@{")
        {
            return Err(
                "template answers require a bound repository and valid default branch".into(),
            );
        }
        // Git ref names can contain literal Actions filter operators such as '+' and '!'.
        let literal = answers
            .dev_branch
            .replace('!', "\\!")
            .replace('+', "\\+")
            .replace(']', "\\]");
        for branches in [&mut config.push_branches, &mut config.pull_request_branches] {
            if !super::Config::selects_event_default(branches) {
                continue;
            }
            let mut resolved = Vec::new();
            for branch in branches.iter() {
                let branch = if branch == super::EVENT_DEFAULT {
                    &literal
                } else {
                    branch
                };
                if !resolved.contains(branch) {
                    resolved.push(branch.clone());
                }
            }
            *branches = resolved;
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Workflow {
    /// Fixed host configuration selected by a unit running on a different platform.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub judge_config: Option<String>,
    pub name: String,
    pub runs_on: String,
    pub timeout_minutes: u32,
    pub bootstrap: Vec<String>,
    pub context_path: String,
    pub artifact_directory: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DownloadRetry {
    pub max_attempts: u32,
    pub delay_seconds: u64,
    pub http_statuses: Vec<u16>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 29762f21870d6ad839ad77c7755ee1f1720fc77106b91836f0032a39ce8195c4 Decodes the explicit download retry configuration.
fn download_retry_present<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<DownloadRetry>, D::Error> {
    DownloadRetry::deserialize(d).map(Some)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Gather {
    pub program: String,
    pub inherit_environment: Vec<String>,
    pub credential_environment: Vec<String>,
    pub environment: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
    pub manifest_path: String,
    pub download_directory: String,
    pub report_path: String,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "download_retry_present"
    )]
    pub download_retry: Option<DownloadRetry>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReusableCaller {
    pub workflow: String,
    pub job: String,
}

#[cfg(not(verus_keep_ghost))]
impl Config {
    pub(crate) fn has_promotions(&self) -> bool {
        self.full_contexts
            .as_ref()
            .and_then(|ctx| ctx.worktree_origin.as_ref())
            .is_some_and(|origin| !origin.promotions.is_empty())
    }
    // verus-boundary ba1780d770030d0605dca22dfbdde210a7cea0b9ce16775d3172fe98080693ed Borrows the optional publication setting from the decoded worktree origin.
    pub(crate) fn initial_publication(&self) -> Option<&InitialPublication> {
        self.full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .initial_publication
            .as_ref()
    }

    pub fn initial_publication_event(
        &self,
        event: &str,
        payload: &Value,
        repository: &str,
    ) -> Option<&InitialPublication> {
        let policy = self.initial_publication()?;
        let reference = &self.collection.branch_creation_base_ref;
        let repo = &payload["repository"];
        (event == "push"
            && payload["created"] == false
            && payload["deleted"] == false
            && payload["forced"] == false
            && repo["id"].as_u64().is_some_and(|id| id > 0)
            && repo["full_name"] == repository
            && repo["owner"]["id"] == policy.owner_id
            && payload["sender"]["id"] == policy.actor_id
            && payload["ref"] == *reference
            && reference
                .strip_prefix("refs/heads/")
                .is_some_and(|branch| repo["default_branch"] == branch))
        .then_some(policy)
    }

    pub(crate) fn standalone_detection_output(&self) -> Option<&'static str> {
        if self.generated_template_baseline || self.initial_publication().is_some() {
            Some("standalone")
        } else {
            self.has_promotions().then_some("promotion")
        }
    }

    pub fn promotion_branches<'a>(
        &'a self,
        event: &str,
        payload: &Value,
        repository: &str,
    ) -> Option<(&'a str, &'a str)> {
        let branches = &self
            .full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .promotions;
        if payload["repository"]["full_name"] != repository {
            return None;
        }
        let pr = &payload["pull_request"];
        let target = match event {
            "push" if payload["created"] == false && payload["deleted"] == false => {
                payload["ref"].as_str()?.strip_prefix("refs/heads/")?
            }
            "pull_request"
                if pr["base"]["repo"]["full_name"] == repository
                    && pr["head"]["repo"]["full_name"] == repository =>
            {
                pr["base"]["ref"].as_str()?
            }
            _ => return None,
        };
        let (target, source) = branches.get_key_value(target)?;
        (event == "push" || pr["head"]["ref"] == source.as_str()).then_some((target, source))
    }
    pub(crate) fn baseline_unit_original(
        &self,
        unit: &str,
        base: Option<&str>,
    ) -> Option<&BaselineUnitOriginal> {
        self.full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .baseline_unit_originals
            .get(unit)
            .filter(|source| Some(source.commit.as_str()) == base)
    }

    pub fn run_workflow(&self) -> &str {
        self.reusable_caller
            .as_ref()
            .map_or(&self.collection.workflow_path, |caller| &caller.workflow)
    }

    // verus-boundary 9186a6a1bf2ff07447b0f75a6e85b1afce8797db10b18dbf0b46cb93bddf6b35 Formats the native job name with an optional reusable caller prefix.
    pub fn run_job_name(&self, name: &str) -> String {
        match &self.reusable_caller {
            Some(caller) => format!("{} / {name}", caller.job),
            None => name.to_owned(),
        }
    }

    pub fn workflow(&self, unit: Option<&str>) -> Result<super::Config, String> {
        let mut c = self.collection.clone();
        if let Some(unit) = unit {
            let u = self.units.get(unit).ok_or("unregistered workflow unit")?;
            c.name = u.name.clone();
            c.runs_on = u.runs_on.clone();
            c.timeout_minutes = u.timeout_minutes;
            c.bootstrap = u.bootstrap.clone();
            c.context_path = u.context_path.clone();
            c.artifact_directory = u.artifact_directory.clone();
        }
        Ok(c)
    }

    pub fn scope(&self, unit: Option<&str>) -> Scope {
        match unit {
            Some(unit) => Scope::Unit { unit: unit.into() },
            None => Scope::Collect {
                manifest: self.gather.manifest_path.clone(),
            },
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn validate(c: &Config) -> Result<(), String> {
    if c.generated_template_baseline && c.standalone_profile.is_none() {
        return Err("generated template comparison requires a standalone profile".into());
    }
    if let Some(path) = &c.standalone_profile {
        relative_path(path)?;
        if c.schema != FULL_SCHEMA
            || !path.starts_with(".chrono-harness/ci/")
            || path == &c.collection.check_config
        {
            return Err(
                "standalone profile must name a separate scoped CI policy for full units".into(),
            );
        }
    }
    if c.collection.workflow_call_only != c.reusable_caller.is_some() {
        return Err(
            "unit workflow_call_only and reusable_caller must be configured together".into(),
        );
    }
    if let Some(caller) = &c.reusable_caller {
        relative_path(&caller.workflow)?;
        let file = Path::new(&caller.workflow);
        if file.parent() != Some(Path::new(".github/workflows"))
            || !matches!(
                file.extension().and_then(|ext| ext.to_str()),
                Some("yml" | "yaml")
            )
            || caller.workflow == c.collection.workflow_path
            || caller.job.trim().is_empty()
            || caller.job.chars().any(char::is_control)
        {
            return Err(
                "reusable_caller requires a distinct workflow path and its displayed job name"
                    .into(),
            );
        }
    }
    if let Some(cache) = &c.persistent_cache {
        let mut jobs: BTreeSet<_> = c.units.keys().map(|id| super::gating::job_id(id)).collect();
        jobs.insert("aggregate".into());
        jobs.insert("detect".into());
        super::cache::validate(cache, &jobs)?;
    }
    if !matches!(c.schema.as_str(), SCHEMA | FULL_SCHEMA)
        || c.units.is_empty()
        || c.collection.initial_inventory.is_some()
    {
        return Err("unit workflows require explicit units and the scoped initial contract".into());
    }
    match (&c.full_contexts, c.schema.as_str()) {
        (None, SCHEMA) => {}
        (Some(contexts), FULL_SCHEMA)
            if contexts.units.keys().collect::<Vec<_>>() == c.units.keys().collect::<Vec<_>>() =>
        {
            if let Some(origin) = &contexts.worktree_origin {
                artifact_path(&origin.retained_inputs)?;
                if let Some(recipe) = &origin.baseline_tool_recipe {
                    crate::files::relative_path(recipe)?;
                }
                for (unit, source) in &origin.baseline_unit_originals {
                    if let Some(registration) = &source.protected_registration {
                        crate::files::relative_path(&registration.path)?;
                        if !c.collection.push_branches.contains(&registration.branch)
                            || !super::full_oid(&registration.commit)
                            || registration.branch == source.branch
                        {
                            return Err(format!(
                                "invalid protected baseline registration for unit {unit}"
                            ));
                        }
                    }
                    if let Some(detector) = &source.detector_artifact {
                        if detector.artifact_id == 0
                            || detector.artifact_id == source.artifact_id
                            || !crate::codec::is_digest(&detector.archive_sha256)
                        {
                            return Err(format!(
                                "invalid protected detector artifact for unit {unit}"
                            ));
                        }
                    }
                    if !c.units.contains_key(unit)
                        || !super::full_oid(&source.commit)
                        || !c.collection.push_branches.contains(&source.branch)
                        || source.run == 0
                        || source.attempt == 0
                        || source.artifact_id == 0
                        || !crate::codec::is_digest(&source.archive_sha256)
                        || !source
                            .download_action
                            .strip_prefix("actions/download-artifact@")
                            .is_some_and(|pin| pin.len() == 40 && super::full_oid(pin))
                    {
                        return Err(format!(
                            "invalid protected baseline artifact for unit {unit}"
                        ));
                    }
                }
                if let Some(policy) = &origin.initial_publication {
                    if let Some(path) = &policy.registration_path {
                        crate::files::relative_path(path)?;
                    }
                    if let Some(path) = &policy.correction_path {
                        crate::files::relative_path(path)?;
                        if policy.registration_path.as_ref() == Some(path) {
                            return Err(
                                "publication correction cannot edit the registration".into()
                            );
                        }
                    }
                    let reference = &c.collection.branch_creation_base_ref;
                    if policy.actor_id == 0
                        || policy.owner_id == 0
                        || policy.template_id == 0
                        || c.standalone_profile.is_none()
                        || !reference.strip_prefix("refs/heads/").is_some_and(|branch| {
                            c.collection
                                .push_branches
                                .iter()
                                .any(|registered| registered == branch)
                        })
                        || c.collection
                            .push_baselines
                            .iter()
                            .any(|rule| reference.starts_with(&rule.ref_prefix))
                    {
                        return Err("initial publication requires positive GitHub identities, a registered default branch push and a standalone profile".into());
                    }
                }
                for (target, source) in &origin.promotions {
                    let literal = |branch: &str| {
                        !branch.starts_with('-')
                            && !branch.contains("..")
                            && !branch.ends_with('.')
                            && branch.split('/').all(|part| {
                                !part.is_empty()
                                    && !part.starts_with('.')
                                    && !part.ends_with(".lock")
                            })
                            && branch.bytes().all(|b| {
                                b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'/')
                            })
                    };
                    if c.standalone_profile.is_none()
                        || target == source
                        || !literal(target)
                        || !literal(source)
                        || !c.collection.push_branches.contains(target)
                        || !c.collection.push_branches.contains(source)
                        || !c.collection.pull_request_branches.contains(target)
                        || c.collection.push_baselines.iter().any(|rule| {
                            format!("refs/heads/{target}").starts_with(&rule.ref_prefix)
                        })
                    {
                        return Err("promotion requires separate registered development and target branches and a standalone profile".into());
                    }
                }
                if let Some(path) = &origin.integration_evidence {
                    artifact_path(path)?;
                }
                if c.job_gating.detector.evidence_directory.is_none()
                    || !c
                        .gather
                        .credential_environment
                        .iter()
                        .any(|name| name == "GH_TOKEN")
                    || !c
                        .gather
                        .inherit_environment
                        .iter()
                        .any(|name| name == "GH_TOKEN")
                {
                    return Err("automatic worktree origin requires detector evidence and its registered GH_TOKEN transport".into());
                }
            }
            let mut inputs = vec![(&contexts.collection, c.workflow(None)?)];
            for (id, path) in &contexts.units {
                inputs.push((path, c.workflow(Some(id))?));
            }
            for (path, workflow) in inputs {
                crate::units::artifact_path(path)?;
                if !Path::new(path).starts_with(&workflow.artifact_directory)
                    || crate::units::path_overlap(path, &workflow.context_path)
                {
                    return Err("full context must be a separate declared upload input".into());
                }
            }
        }
        _ => {
            return Err(
                "v1 units are scoped; v2 requires exact full context mappings and short workflows"
                    .into(),
            );
        }
    }
    if let Some(contexts) = &c.full_contexts {
        let outputs: Vec<_> = std::iter::once(&c.collection.context_path)
            .chain(c.units.values().map(|u| &u.context_path))
            .chain([
                &c.gather.manifest_path,
                &c.gather.report_path,
                &c.gather.download_directory,
            ])
            .collect();
        for input in std::iter::once(&contexts.collection).chain(contexts.units.values()) {
            if outputs
                .iter()
                .any(|output| crate::units::path_overlap(input, output))
            {
                return Err("full context overlaps provider publication".into());
            }
        }
        if let Some(origin) = &contexts.worktree_origin {
            if outputs
                .iter()
                .copied()
                .chain(std::iter::once(&contexts.collection))
                .chain(contexts.units.values())
                .chain(origin.integration_evidence.iter())
                .any(|path| path_overlap(&origin.retained_inputs, path))
            {
                return Err(
                    "native retained input path overlaps provider input or publication".into(),
                );
            }
        }
        let mut roots = vec![&c.collection.artifact_directory];
        for unit in c.units.values() {
            if roots
                .iter()
                .any(|root| crate::units::path_overlap(&unit.artifact_directory, root))
            {
                return Err("full units require separate upload ownership".into());
            }
            roots.push(&unit.artifact_directory);
        }
    }
    super::gating::validate(c, &c.job_gating)?;
    if !lock_selected(
        c.actions_lock.as_deref(),
        &c.collection.checkout_action,
        &c.collection.upload_artifact_action,
    )? {
        super::validate_action_pins(&c.collection)?;
    }
    super::validate_policy(&c.collection, c.schema == FULL_SCHEMA)?;
    let mut names = BTreeSet::from([c.collection.name.clone()]);
    let mut contexts = BTreeSet::from([c.collection.context_path.clone()]);
    for (id, unit) in &c.units {
        crate::units::id(id)?;
        if let Some(config) = &unit.judge_config {
            if c.schema != FULL_SCHEMA {
                return Err("unit judge_config requires full contexts".into());
            }
            relative_path(config)?;
        }
        super::validate_policy(&c.workflow(Some(id))?, c.schema == FULL_SCHEMA)?;
        if !names.insert(unit.name.clone()) || !contexts.insert(unit.context_path.clone()) {
            return Err("unit job name/context collision".into());
        }
    }
    crate::observed::CommandSpec {
        program: c.gather.program.clone(),
        args: vec![],
        env: BTreeMap::new(),
        timeout_seconds: c.gather.timeout_seconds,
        output_limit_bytes: c.gather.output_limit_bytes,
    }
    .validate()?;
    let inherited: BTreeSet<_> = c.gather.inherit_environment.iter().collect();
    let credentials: BTreeSet<_> = c.gather.credential_environment.iter().collect();
    if inherited.len() != c.gather.inherit_environment.len()
        || credentials.len() != c.gather.credential_environment.len()
        || c.gather
            .inherit_environment
            .iter()
            .chain(c.gather.environment.keys())
            .any(|s| s.is_empty() || s.contains(['=', '\0']))
        || c.gather.environment.values().any(|s| s.contains('\0'))
        || credentials.iter().any(|s| !inherited.contains(s))
        || c.gather.environment.keys().any(|s| credentials.contains(s))
        || ["GH_TOKEN", "GITHUB_TOKEN"].iter().any(|key| {
            inherited.iter().any(|s| s.as_str() == *key)
                && !credentials.iter().any(|s| s.as_str() == *key)
        })
    {
        return Err("invalid transport environment or credential omission declaration".into());
    }
    if let Some(retry) = &c.gather.download_retry {
        let statuses: BTreeSet<_> = retry.http_statuses.iter().copied().collect();
        if !(1..=10).contains(&retry.max_attempts)
            || retry.delay_seconds == 0
            || retry.delay_seconds > 60
            || retry.delay_seconds >= c.gather.timeout_seconds
            || statuses.is_empty()
            || statuses.len() != retry.http_statuses.len()
            || statuses.iter().any(|status| !(400..=599).contains(status))
        {
            return Err("invalid bounded artifact download retry policy".into());
        }
    }
    for path in [&c.gather.manifest_path, &c.gather.report_path] {
        crate::units::artifact_path(path)?;
        if !path.starts_with(&c.collection.artifact_directory) || !contexts.insert(path.clone()) {
            return Err(
                "collection output collision or outside uploaded artifact directory".into(),
            );
        }
    }
    if !c.gather.download_directory.ends_with('/') {
        return Err("download_directory must end /".into());
    }
    crate::units::artifact_path(c.gather.download_directory.trim_end_matches('/'))?;
    if !c
        .gather
        .download_directory
        .starts_with(&c.collection.artifact_directory)
        || contexts
            .iter()
            .any(|p| p.starts_with(&c.gather.download_directory))
    {
        return Err("download directory overlaps context/collection outputs".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub(super) struct ScopedProfile {
    pub schema: String,
    pub judge: crate::observed::CommandSpec,
    pub units: Value,
    pub report_path: String,
    pub retained_reference: bool,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 745775462d5220b1b18278891908591eec642bb8e8c8ffa23be41c1a2b47f7d6 Requests the scoped profile through the retained-artifacts-v1 capability.
pub(super) fn scoped_profile(root: &Path, c: &Config) -> Result<ScopedProfile, String> {
    crate::runtime_session::Session::query(
        root,
        &c.collection.runner,
        "retained-artifacts-v1",
        json!({"operation":"scoped-check-profile","path":c.collection.check_config}),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Profile {
    pub units: BTreeMap<String, Unit>,
    pub report_path: String,
    pub judge: Option<crate::observed::CommandSpec>,
}
#[cfg(not(verus_keep_ghost))]
pub(super) fn profile(root: &Path, c: &Config) -> Result<Profile, String> {
    if let Some(path) = &c.standalone_profile {
        let scoped: ScopedProfile = crate::runtime_session::Session::query(
            root,
            &c.collection.runner,
            "retained-artifacts-v1",
            json!({"operation":"scoped-check-profile","path":path}),
        )?;
        if scoped.schema != "chrono-ci-check/v3"
            || scoped
                .units
                .as_object()
                .is_none_or(|units| units.is_empty())
            || !Path::new(&scoped.report_path).starts_with(&c.collection.artifact_directory)
            || path_overlap(&scoped.report_path, &c.collection.context_path)
        {
            return Err(
                "standalone branch inventory requires declared scoped units and an uploaded report"
                    .into(),
            );
        }
    }
    let profile = if c.schema == FULL_SCHEMA {
        let raw = crate::runtime_session::Session::selected_config(
            root,
            &c.collection.runner,
            &c.collection.check_config,
        )?;
        let block: Option<Value> = crate::runtime_session::Session::query(
            root,
            &c.collection.runner,
            "judge-evidence-v1",
            json!({"operation":"full-execution-units","profile":raw}),
        )?;
        let block = block.ok_or("full provider requires registered full units")?;
        Profile {
            units: serde_json::from_value(block["units"].clone()).map_err(|e| e.to_string())?,
            report_path: block["report_path"]
                .as_str()
                .ok_or("full collection report path")?
                .into(),
            judge: None,
        }
    } else {
        let profile = scoped_profile(root, c)?;
        if profile.schema != "chrono-ci-check/v3" {
            return Err("v1 unit provider requires chrono-ci-check/v3".into());
        }
        Profile {
            units: serde_json::from_value(profile.units).map_err(|e| e.to_string())?,
            report_path: profile.report_path,
            judge: Some(profile.judge),
        }
    };
    let units = &profile.units;
    if units.keys().collect::<Vec<_>>() != c.units.keys().collect::<Vec<_>>() {
        return Err("workflow units differ from check profile assignments".into());
    }
    for (id, unit) in units {
        crate::units::artifact_path(&unit.report_path)?;
        if !Path::new(&unit.report_path).starts_with(&c.units[id].artifact_directory)
            || crate::units::path_overlap(&unit.report_path, &c.units[id].context_path)
        {
            return Err("unit report must be uploaded and separate from context".into());
        }
    }
    if !Path::new(&profile.report_path).starts_with(&c.collection.artifact_directory)
        || [
            &c.collection.context_path,
            &c.gather.manifest_path,
            &c.gather.report_path,
            &c.gather.download_directory,
        ]
        .iter()
        .any(|path| crate::units::path_overlap(path, &profile.report_path))
    {
        return Err("collection report collides with provider outputs".into());
    }
    if let Some(contexts) = &c.full_contexts {
        for input in std::iter::once(&contexts.collection)
            .chain(contexts.units.values())
            .chain(
                contexts
                    .worktree_origin
                    .iter()
                    .map(|origin| &origin.retained_inputs),
            )
        {
            if crate::units::path_overlap(input, &profile.report_path)
                || units
                    .values()
                    .any(|u| crate::units::path_overlap(input, &u.report_path))
            {
                return Err("full context overlaps check report publication".into());
            }
        }
    }
    Ok(profile)
}

#[cfg(not(verus_keep_ghost))]
pub fn render(c: &Config, config_path: &str) -> Result<BTreeMap<String, String>, String> {
    render_from(c, config_path, |_| {
        Err("unit rendering requires the registered actions_lock input".into())
    })
}

#[cfg(not(verus_keep_ghost))]
pub fn render_from(
    c: &Config,
    config_path: &str,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<BTreeMap<String, String>, String> {
    validate(c)?;
    relative_path(config_path)?;
    if !config_path.starts_with(".chrono-harness/ci/") {
        return Err("unit source must belong to host CI configuration".into());
    }
    let mut resolved = c.clone();
    if let Some(binding) = &c.template_branch_binding {
        relative_path(&binding.answers)?;
        if binding.template_repository.split('/').count() != 2
            || binding.template_repository.split('/').any(str::is_empty)
        {
            return Err("template branch binding requires the template owner/repository".into());
        }
        binding.project(&mut resolved.collection, &read(&binding.answers)?)?;
    }
    if let Some(path) = &c.actions_lock {
        let (checkout, upload) =
            super::actions_lock::resolve(&read(path)?, &c.collection.workflow_path)?;
        resolved.collection.checkout_action = checkout;
        resolved.collection.upload_artifact_action = upload;
    }
    super::gating::render(&resolved, config_path)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c6abf2ead3e720b1dfea2af31e87bc9f433a897e88bb1b0284658dd86b8dfbae Reads the lock after native symlink checks.
pub(crate) fn read_lock(root: &Path, path: &str) -> Result<Vec<u8>, String> {
    fs::read(no_symlink_parents(root, path)?).map_err(|e| format!("{path}: {e}"))
}

#[cfg(not(verus_keep_ghost))]
fn projection_changes(
    root: &Path,
    path: &str,
    c: &Config,
    verify: bool,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Vec<(String, String)>, String> {
    profile(root, c)?;
    super::cache::validate_registry(root, c.persistent_cache.as_ref())?;
    let outputs = render_from(c, path, read)?;
    let mut writes = vec![];
    for (path, bytes) in &outputs {
        let same = output_preflight(root, path, bytes, super::gating::MARKER)?;
        match output_change(same, verify) {
            OutputChange::Keep => {}
            OutputChange::Drift => return Err(format!("generated unit workflow drift: {path}")),
            OutputChange::Write => writes.push((path.clone(), bytes.clone())),
        }
    }
    Ok(writes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9e789368146443dc9a81d5168fd4cb443b6b41bd48cd01656aa3d86b53fa333c Invokes projection verification with the caller's fixed byte reader.
pub(crate) fn verify_fixed(
    root: &Path,
    path: &str,
    c: &Config,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    projection_changes(root, path, c, true, read).map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
pub fn generate(root: &Path, path: &str, c: &Config, verify: bool) -> Result<bool, String> {
    let writes = projection_changes(root, path, c, verify, |input| read_lock(root, input))?;
    // Preflight every output before modifying any of them; I/O failure is reported, never atomicity claimed.
    for (path, bytes) in &writes {
        write_file(root, path, bytes.as_bytes())?;
    }
    Ok(!writes.is_empty())
}

#[cfg(not(verus_keep_ghost))]
pub fn init(root: &Path, incoming: Config) -> Result<bool, String> {
    let path = ".chrono-harness/ci/units.json";
    let existing = no_symlink_parents(root, path)?.exists();
    let c: Config = if existing {
        decode(&fs::read(root.join(path)).map_err(|e| e.to_string())?)?
    } else {
        incoming
    };
    if !existing {
        projection_changes(root, path, &c, false, |input| read_lock(root, input))?;
        write_file(
            root,
            path,
            &serde_json::to_vec_pretty(&c).map_err(|e| e.to_string())?,
        )?;
    }
    Ok(generate(root, path, &c, false)? || !existing)
}

#[cfg(not(verus_keep_ghost))]
pub fn prepare(
    root: &Path,
    path: &str,
    c: &Config,
    unit: Option<&str>,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    prepare_scope(
        root,
        path,
        c,
        unit,
        Some(c.scope(unit)),
        event,
        payload,
        revision,
    )
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn prepare_all(
    root: &Path,
    path: &str,
    c: &Config,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    prepare_scope(root, path, c, None, None, event, payload, revision)
}
#[cfg(not(verus_keep_ghost))]
#[allow(clippy::too_many_arguments)]
fn prepare_scope(
    root: &Path,
    path: &str,
    c: &Config,
    unit: Option<&str>,
    scope: Option<Scope>,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    generate(root, path, c, true)?;
    let profile = profile(root, c)?;
    let w = c.workflow(unit)?;
    let detection = super::gating::native_detection(root, path, c, event, payload, revision)?;
    let mut context = super::prepare_policy_fixed(
        root,
        &w,
        event,
        payload,
        revision,
        c.schema == FULL_SCHEMA,
        Some(&detection),
        false,
    )?;
    context["detection"] = detection;
    context["native_run"] =
        serde_json::to_value(super::gating::native_run(unit)?).map_err(|e| e.to_string())?;
    let argv = context["canonical_argv"]
        .as_array_mut()
        .ok_or("missing canonical command")?;
    if let Some(scope) = &scope {
        match scope {
            Scope::Unit { unit } => argv.extend([json!("--unit"), json!(unit)]),
            Scope::Collect { .. } => argv.push(json!("--collect")),
        }
    }
    context["scope"] = serde_json::to_value(scope).map_err(|e| e.to_string())?;
    context["provider_sha256"] = json!(file_identity(&root.join(path))?.0);
    context["check_config_sha256"] = json!(file_identity(&root.join(&w.check_config))?.0);
    let candidate_owned = context["candidate"]
        .as_str()
        .ok_or("candidate missing")?
        .to_string();
    let candidate = candidate_owned.as_str();
    let facts = event_git::EventGit::new(root, &w, candidate)?;
    for input in [path, w.check_config.as_str(), w.workflow_path.as_str()]
        .into_iter()
        .chain(c.actions_lock.as_deref())
    {
        if facts.show(candidate, input)?.as_bytes()
            != fs::read(root.join(input)).map_err(|e| e.to_string())?
        {
            return Err(format!(
                "unit provider input differs from fixed candidate: {input}"
            ));
        }
    }
    let pins = if let Some(judge) = &profile.judge {
        let judge = crate::files::resolve_program(root, &judge.program, None)?;
        json!({"runner_sha256":installed_runner_sha256(root, &w.runner)?,"judge_sha256":file_identity(&judge)?.0})
    } else {
        super::full::executable_pins(root, &w.check_config, &w.runner)?
    };
    context["executables"] = pins;
    if let Some(contexts) = &c.full_contexts {
        let path = match unit {
            Some(unit) => &contexts.units[unit],
            None => &contexts.collection,
        };
        if let Some(inputs) = &contexts.worktree_origin {
            let base = context["base"]
                .as_str()
                .ok_or("full automatic round requires a base")?;
            let round = match event {
                "push" => json!({
                    "schema_version":2, "run_kind":"push", "operation":"validate.delta",
                    "base":base, "dev_tip":base, "candidate":candidate,
                    "retained_inputs":inputs.retained_inputs
                }),
                "pull_request" => {
                    let observation: super::full::OriginObservation = serde_json::from_value(
                        context["detection"]["worktree_observation"].clone(),
                    )
                    .map_err(|error| format!("missing GitHub publication: {error}"))?;
                    observation.context(base, candidate, inputs)?
                }
                _ => return Err("unsupported automatic context event".into()),
            };
            let raw = serde_json::to_vec(&round).map_err(|error| error.to_string())?;
            write_file(root, path, &raw)?;
        }
        let raw = fs::read(no_symlink_parents(root, path)?)
            .map_err(|e| format!("missing registered exact full context {path}: {e}"))?;
        let ctx = super::full::automatic_context(&raw, event, payload, &context)?;
        context["full_context"] = json!({"path":path,"sha256":crate::files::sha256(&raw),"semantic_digest":crate::value_digest(&ctx)?});
    }
    Ok(context)
}
