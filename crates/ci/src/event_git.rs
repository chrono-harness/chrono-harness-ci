//! Bound event acquisition; the selected reader owns process evidence.
#[cfg(not(verus_keep_ghost))]
use crate::Config;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct EventGit {
    runtime: std::cell::RefCell<crate::runtime_session::Session>,
    pub bound: bool,
}
#[cfg(not(verus_keep_ghost))]
impl EventGit {
    pub(crate) fn open(
        root: &Path,
        program: &str,
        config: &str,
        candidate: &str,
        observe_failure: bool,
    ) -> Result<Self, String> {
        crate::units::installed_runner_sha256(root, program)?;
        let mut runtime =
            crate::runtime_session::Session::open(root, &root.join(program), "git-facts-v1")?;
        #[derive(serde::Deserialize)]
        struct Header {
            bound: bool,
        }
        let header:Header=runtime.call(json!({"mode":"config","config":config,"base":candidate,"candidate":candidate,"observe_failure":observe_failure}))?;
        Ok(Self {
            runtime: std::cell::RefCell::new(runtime),
            bound: header.bound,
        })
    }
    pub(crate) fn new(root: &Path, c: &Config, candidate: &str) -> Result<Self, String> {
        if !full_oid(candidate) {
            return Err("invalid full candidate OID".into());
        }
        let config = c
            .facts_config
            .as_deref()
            .ok_or("CI requires facts_config")?;
        let facts = Self::open(root, &c.runner, config, candidate, false)?;
        if !facts.bound {
            return Err("CI requires a full v3 facts_config".into());
        }
        facts.verify_config(candidate)?;
        if facts.head().map_err(|e| facts.error(e))?.trim() != candidate {
            return Err(facts.error("checkout is not exact event candidate".into()));
        }
        Ok(facts)
    }
    fn request<T: serde::de::DeserializeOwned>(&self, request: Value) -> Result<T, String> {
        self.runtime.borrow_mut().call(request)
    }
    pub(crate) fn head(&self) -> Result<String, String> {
        self.request(json!({"op":"head"}))
    }
    pub(crate) fn check_ref(&self, reference: &str) -> Result<(), String> {
        self.request(json!({"op":"check-reference","reference":reference}))
    }
    pub(crate) fn verify_config(&self, candidate: &str) -> Result<(), String> {
        self.request(json!({"op":"verify-config","candidate":candidate}))
    }
    pub(crate) fn blob(&self, commit: &str, path: &str) -> Result<Vec<u8>, String> {
        self.request(json!({"op":"blob-bytes","commit":commit,"path":path}))
    }
    pub(crate) fn show(&self, commit: &str, path: &str) -> Result<String, String> {
        self.request(json!({"op":"show-text","commit":commit,"path":path}))
    }
    pub(crate) fn available(&self, commit: &str) -> Result<bool, String> {
        self.request(json!({"op":"commit-available","commit":commit}))
    }
    pub(crate) fn fetch(&self, commit: &str, shallow: bool) -> Result<String, String> {
        self.request(json!({"op":"fetch-commit","commit":commit,"shallow":shallow}))
    }
    pub(crate) fn require_commit(&self, oid: &str) -> Result<(), String> {
        if !self.available(oid)? {
            self.fetch(oid, true)?;
            if !self.available(oid)? {
                return Err("fetched commit remains missing".into());
            }
        }
        if self
            .request::<String>(json!({"op":"resolve-commit","commit":oid}))?
            .trim()
            != oid
        {
            return Err("commit identity mismatch".into());
        }
        Ok(())
    }
    pub(crate) fn remote_baseline(&self, reference: &str) -> Result<String, String> {
        self.check_ref(reference)?;
        let observed: String =
            self.request(json!({"op":"remote-reference","reference":reference}))?;
        let fields: Vec<_> = observed.split_whitespace().collect();
        if fields.len() != 2 || fields[1] != reference || !full_oid(fields[0]) {
            return Err(format!(
                "missing or ambiguous remote baseline ref: {reference}"
            ));
        }
        let base = fields[0].to_owned();
        self.require_commit(&base)?;
        Ok(base)
    }
    pub(crate) fn changed_paths(
        &self,
        base: Option<&str>,
        candidate: &str,
    ) -> Result<Vec<String>, String> {
        self.request(json!({"op":"changed-paths","base":base,"candidate":candidate}))
    }
    pub(crate) fn parents(&self, commit: &str) -> Result<Vec<String>, String> {
        self.request(json!({"op":"parents","commit":commit}))
    }
    pub(crate) fn pull_request_baseline(
        &self,
        workflow_revision: &str,
        head: &str,
    ) -> Result<String, String> {
        self.require_commit(workflow_revision)?;
        let parents = self.parents(workflow_revision)?;
        pull_request_base(&parents, head)
            .map(str::to_owned)
            .ok_or_else(|| "pull-request workflow revision must have exactly two parents and the event head as second parent".into())
    }
    pub(crate) fn close(self) -> Result<(), String> {
        self.runtime.into_inner().close()
    }
    pub(crate) fn observation(&self) -> Result<Value, String> {
        self.request(json!({"op":"observation"}))
    }
    pub(crate) fn record(&self, context: &mut Value) -> Result<(), String> {
        context["git_facts"] = self.observation()?;
        Ok(())
    }
    pub(crate) fn error(&self, message: String) -> String {
        match self.observation() {
            Ok(observation) => format!(
                "E_CI_GIT: {}",
                json!({"message":message,"git_facts":observation})
            ),
            Err(error) => format!(
                "E_CI_GIT: {}",
                json!({"message":message,"observation_error":error})
            ),
        }
    }
}

#[cfg(verus_keep_ghost)]
use super::{full_oid, object_id};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::full_oid;
use vstd::contrib::exec_spec::ExecSpecEq;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Git returns parents in order; the event head must be the second parent.
pub fn pull_request_base<'a>(parents: &'a [String], head: &str) -> (base: Option<&'a str>)
    ensures
        (base is Some) == (parents.len() == 2 && object_id(vstd::utf8::encode_utf8(parents@[0]@))
            && object_id(head.spec_bytes()) && parents@[1]@ == head@),
        base is Some ==> base.unwrap()@ == parents@[0]@,
{
    if parents.len() != 2 { return None; }
    let base = parents[0].as_str();
    if full_oid(base) && full_oid(head) && <&str>::exec_eq(parents[1].as_str(), head) {
        Some(base)
    } else {
        None
    }
}


}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn git_text(root: &std::path::Path, args: &[&str]) -> Result<String, String> {
    let output = std::process::Command::new("git")
        .current_dir(root)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(args)
        .output()
        .map_err(|error| error.to_string())?;
    if !output.status.success() {
        return Err(format!(
            "git {}: {}",
            args[0],
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout).map_err(|error| error.to_string())
}
