//! CI produces the current preparation wire response; the installed owner validates it and retains its originals.
#[cfg(not(verus_keep_ghost))]
use crate::storage::Storage;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
pub const RESPONSE: &str = "chrono-check-inputs/v1";
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Selection {
    All,
    Unit { unit: String },
    Collect,
}
#[cfg(not(verus_keep_ghost))]
impl Selection {
    // verus-boundary 50ec4dbfa072346b5f76daefe785fe024f328a1f58313be1601d9d644bad4532 Constructs the exact runner arguments for the deserialized selection.
    pub fn argv(&self) -> Vec<String> {
        match self {
            Self::All => vec![],
            Self::Unit { unit } => vec!["--unit".into(), unit.clone()],
            Self::Collect => vec!["--collect".into()],
        }
    }
    // verus-boundary 087a00434d3046e2507ca75a5f907d52766e8cf7cbf0b3c4ae82b66e287207f2 Projects the two native scope enums for same_scope.
    pub fn matches(&self, scope: &Option<crate::units::Scope>) -> bool {
        same_scope(
            match self {
                Self::All => RequestScope::All,
                Self::Unit { unit } => RequestScope::Unit(unit),
                Self::Collect => RequestScope::Collect,
            },
            match scope {
                None => RequestScope::All,
                Some(crate::units::Scope::Unit { unit }) => RequestScope::Unit(unit),
                Some(crate::units::Scope::Collect { .. }) => RequestScope::Collect,
            },
        )
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InputRequest {
    pub schema: String,
    pub host_root: PathBuf,
    pub source: String,
    pub host_config: String,
    pub host_config_sha256: String,
    pub effective_config: String,
    pub effective_config_sha256: String,
    pub profile: String,
    pub profile_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_profile: Option<ProfileBinding>,
    pub selection: Selection,
    pub native_artifacts: Option<NativeArtifacts>,
    // Local collection uses the CI collection owner after local endpoints were observed.
    pub prepared: Option<PreparedCheck>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileBinding {
    pub path: String,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub path: String,
    pub raw: Vec<u8>,
    pub sha256: String,
    pub semantic_digest: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreparedCheck {
    pub schema: String,
    pub request_sha256: String,
    pub source: String,
    pub profile: String,
    pub base: Option<String>,
    pub candidate: String,
    pub initial: bool,
    pub context: Option<Context>,
    pub scope: Option<crate::units::Scope>,
    pub evidence: Value,
    pub originals: Vec<Original>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeArtifacts {
    pub config_path: String,
    pub config_sha256: String,
    pub directory: String,
}
verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct Original {
    pub path: String,
    pub sha256: String,
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Originals(Storage);
#[cfg(not(verus_keep_ghost))]
impl Originals {
    // verus-boundary 615a6e5510d0bf34a8e6289059ca30c440fcf7d68c63479d0d42d87892f8fb26 Opens retained storage through the installed runner.
    pub(crate) fn open(root: &Path, runner: &str) -> Result<Self, String> {
        let path = crate::units::installed_runner_path(root, runner)?;
        Storage::open(root, &path).map(Self)
    }
    // verus-boundary 6a1505e5078433548b332f3ccaa88226e5b3fc8de0b2f54b95cff948b2712b0e Submits the preparation request to the registered storage owner.
    pub(crate) fn request_directory(&mut self, request: &InputRequest) -> Result<String, String> {
        self.0
            .call(json!({"operation":"validate-preparation-request","request":request}))
    }
    // verus-boundary 1f54a050dde232dea05bc6ef14dc201ab20d3c3c33a4bcbb94859dd139e7a7e1 Sends original request and response together for runner validation.
    pub(crate) fn validate_result(
        &mut self,
        request: &InputRequest,
        result: &PreparedCheck,
    ) -> Result<(), String> {
        self.0.call(
            json!({"operation":"validate-preparation-result","request":request,"result":result}),
        )
    }
    // verus-boundary b9c06aa52e7e9fafee35f245e5c72dc89e740ba48fd7b025735c8c666c33f443 Transfers UTF-8 bytes and their destination to the retained-original producer.
    pub(crate) fn retain(
        &mut self,
        directory: &str,
        prefix: &str,
        bytes: &[u8],
    ) -> Result<Original, String> {
        let text = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
        self.0.call(json!({"operation":"retain-original-text","directory":directory,"prefix":prefix,"text":text}))
    }
    // verus-boundary 1038a8efe3fd7ace7d349d87ac13657e16c1dcde90d7fa9237e7bf55b3140fcd Asks storage for the identity of the original at this path.
    pub(crate) fn identify(&mut self, path: &str) -> Result<Original, String> {
        self.0
            .call(json!({"operation":"identify-original","path":path}))
    }
    // verus-boundary a18c8ff5f90581512c1f6dbd06412c98aba8df552af9ee74d6f508ad436b82ea Submits the original wire object to storage for verification.
    pub(crate) fn verify(&mut self, original: &Original) -> Result<(), String> {
        self.0
            .call(json!({"operation":"verify-original","original":original}))
    }
    // verus-boundary 7dba2e2bc2c7fd2de42836bbcfb4d1a80d9d46f52c9009ab94ee078efc0f88cc Closes the storage channel and propagates its exit status.
    pub(crate) fn close(self) -> Result<(), String> {
        self.0.close()
    }
}

#[cfg(not(verus_keep_ghost))]
impl InputRequest {
    // verus-boundary dd62035ad209825b882e2301a843fb59abc713d99bb8027e6477aa28662358fe Supplies borrowed native bindings to selected_profile and formats its error.
    pub fn profile_for(&self, initial: bool) -> Result<&str, String> {
        selected_profile(
            initial,
            self.selection == Selection::All,
            &self.profile,
            self.initial_profile
                .as_ref()
                .map(|binding| binding.path.as_str()),
        )
        .ok_or_else(|| "initial inventory requires the standalone bare check".into())
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub enum RequestScope<'a> { All, Unit(&'a str), Collect }

pub fn same_scope(selection:RequestScope,scope:RequestScope) -> (ok:bool)
    ensures ok == match (selection,scope) {
        (RequestScope::All,RequestScope::All) | (RequestScope::Collect,RequestScope::Collect) => true,
        (RequestScope::Unit(a),RequestScope::Unit(b)) => a@ == b@,
        _ => false,
    },
{
    match (selection,scope) {
        (RequestScope::All,RequestScope::All) | (RequestScope::Collect,RequestScope::Collect) => true,
        (RequestScope::Unit(a),RequestScope::Unit(b)) => a == b,
        _ => false,
    }
}

pub fn selected_profile<'a>(initial: bool, bare: bool, regular: &'a str, alternate: Option<&'a str>)
    -> (selected: Option<&'a str>)
    ensures selected == if initial && alternate.is_some() {
        if bare { alternate } else { None }
    } else { Some(regular) },
{
    if initial {
        if let Some(profile) = alternate { return if bare { Some(profile) } else { None }; }
    }
    Some(regular)
}
}
