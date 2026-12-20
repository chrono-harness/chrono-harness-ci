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
    // verus-boundary 3f32f14efa7591aa4d7310ee417d2ea3f9b08769116651effaec4a8e1fd7c858 Spawns git-facts-v1 and reads the config binding header from the installed runner.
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
    // verus-boundary d0745498430c475349499d2a98addec8c938c1bb8252acb8cc0d2dd927bdd953 Observes config, checkout and runner binding for full_oid and pinned_checkout.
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
        if !pinned_checkout(candidate, facts.head().map_err(|e| facts.error(e))?.trim()) {
            return Err(facts.error("checkout is not exact event candidate".into()));
        }
        Ok(facts)
    }
    // verus-boundary 84e3dbbd1fc4f8f9e49dd5978816a1e032559f1a3280f2ff761615647278ad2d Borrows the native runner session for one serde request and reply.
    fn request<T: serde::de::DeserializeOwned>(&self, request: Value) -> Result<T, String> {
        self.runtime.borrow_mut().call(request)
    }
    // verus-boundary 6d8ca83a7bddc2b01ce7e5c5a04e69cd6d70ab4c2c8b2f400a0bd87fe7fdceee Sends the head request over the installed git-facts-v1 session.
    pub(crate) fn head(&self) -> Result<String, String> {
        self.request(json!({"op":"head"}))
    }
    // verus-boundary 9cff718a0c832ec9744120a9c4ed695666a46c592ddb75b1d2ada6a28bd66a99 Sends the check-reference request over the installed git-facts-v1 session.
    pub(crate) fn check_ref(&self, reference: &str) -> Result<(), String> {
        self.request(json!({"op":"check-reference","reference":reference}))
    }
    // verus-boundary 3e7f1410471e2f8a8e45573e0c49d72172d1a05bf7b0a231d0d65f5aa7fc539e Sends the verify-config request over the installed git-facts-v1 session.
    pub(crate) fn verify_config(&self, candidate: &str) -> Result<(), String> {
        self.request(json!({"op":"verify-config","candidate":candidate}))
    }
    // verus-boundary f3a988bdccc7146f88de231ba8d9f7f24f5d653804df98cb4cc88d93ae251929 Sends the blob-bytes request over the installed git-facts-v1 session.
    pub(crate) fn blob(&self, commit: &str, path: &str) -> Result<Vec<u8>, String> {
        self.request(json!({"op":"blob-bytes","commit":commit,"path":path}))
    }
    // verus-boundary 68e537e977d13c512cc86efec9a153fe450aeb6235c5105e737a053ac12445aa Sends the show-text request over the installed git-facts-v1 session.
    pub(crate) fn show(&self, commit: &str, path: &str) -> Result<String, String> {
        self.request(json!({"op":"show-text","commit":commit,"path":path}))
    }
    // verus-boundary e1c2289608df818b52a189107659d1a57c46751e72f044d897e0abf4a4c98ec5 Sends the commit-available request over the installed git-facts-v1 session.
    pub(crate) fn available(&self, commit: &str) -> Result<bool, String> {
        self.request(json!({"op":"commit-available","commit":commit}))
    }
    // verus-boundary 8a8c94bacedad7b506e167b9fff878a23f5f2e65a86c9e05f901998f661dbe7b Sends the fetch-commit request over the installed git-facts-v1 session.
    pub(crate) fn fetch(&self, commit: &str, shallow: bool) -> Result<String, String> {
        self.request(json!({"op":"fetch-commit","commit":commit,"shallow":shallow}))
    }
    // verus-boundary f2e6ab5d68e45cdea9b45b823b87e97b2d36f3927001a9d4a2da38423ecad620 Supplies Git fetch and resolve calls to ensure_available and the exact identity check.
    pub(crate) fn require_commit(&self, oid: &str) -> Result<(), String> {
        let available = ensure_available(self.available(oid)?, || {
            self.fetch(oid, true)?;
            self.available(oid)
        })?;
        crate::verified_literals::require_all(&[available], "fetched commit remains missing")?;
        let resolved: String = self.request(json!({"op":"resolve-commit","commit":oid}))?;
        crate::verified_literals::require_all(
            &[resolved.trim() == oid],
            "commit identity mismatch",
        )?;
        Ok(())
    }
    // verus-boundary 095e60c06f5efb3c29917326ff8627f9674c2a371faf20cd56a621c141c6e471 Parses a Git reference reply through resolve_base and requests the resolved object.
    pub(crate) fn remote_baseline(&self, reference: &str) -> Result<String, String> {
        self.check_ref(reference)?;
        let observed: String =
            self.request(json!({"op":"remote-reference","reference":reference}))?;
        let fields: Vec<_> = observed.split_whitespace().collect();
        let base = resolve_base(&fields, reference)
            .ok_or_else(|| format!("missing or ambiguous remote baseline ref: {reference}"))?
            .to_owned();
        self.require_commit(&base)?;
        Ok(base)
    }
    // verus-boundary d2d38bf467d29974b481dc454db682996f103c40841dd1dd9cfab2cbdf8fe1ef Sends the changed-paths request over the installed git-facts-v1 session.
    pub(crate) fn changed_paths(
        &self,
        base: Option<&str>,
        candidate: &str,
    ) -> Result<Vec<String>, String> {
        self.request(json!({"op":"changed-paths","base":base,"candidate":candidate}))
    }
    // verus-boundary 29b96f88a86bfd580b97c3d1735d5ebe84b9dcec55dcca3dbf6653bc4feaa203 Sends the parents request over the installed git-facts-v1 session.
    pub(crate) fn parents(&self, commit: &str) -> Result<Vec<String>, String> {
        self.request(json!({"op":"parents","commit":commit}))
    }
    // verus-boundary 92dd889cbdd8aed7b72c64e9786e4b1db1b00fe58f9d47380bc076f5d04bb20f Reads ordered Git parents for pull_request_base with the event head.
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
    // verus-boundary 8286a93e1f0c990e3809947a64025cc28755b799a8f1aafcccf466f09d15bfa9 Consumes and reaps the Git provider session.
    pub(crate) fn close(self) -> Result<(), String> {
        self.runtime.into_inner().close()
    }
    // verus-boundary 27641151f1a4044f521651d65c919415c8ff65e70244a71a7c58461222d3b98f Sends the observation request over the installed git-facts-v1 session.
    pub(crate) fn observation(&self) -> Result<Value, String> {
        self.request(json!({"op":"observation"}))
    }
    // verus-boundary 180f9db2787db238f4dcc300bca6162b998cb9cce064ea85a8c160263e38c9e5 Retains the provider observation in the caller's JSON object.
    pub(crate) fn record(&self, context: &mut Value) -> Result<(), String> {
        context["git_facts"] = self.observation()?;
        Ok(())
    }
    // verus-boundary 22800bd4d2b4aaf78b50ced62b8ce0ad798e4730a619c50068512dc61b80d0fb Formats the native provider message and observation or observation error as JSON.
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
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
pub fn pinned_checkout(expected:&str,actual:&str) -> (ok:bool)
    ensures ok == (expected@ == actual@ && object_id(expected.spec_bytes())),
{
    expected == actual && full_oid(expected)
}

pub fn resolve_base<'a>(fields:&[&'a str],reference:&str) -> (base:Option<&'a str>)
    ensures base is Some <==> fields.len() == 2 && fields[1]@ == reference@ && object_id(fields[0].spec_bytes()),
        base is Some ==> base.unwrap() == fields[0],
{
    if fields.len() == 2 && fields[1] == reference && full_oid(fields[0]) { Some(fields[0]) } else { None }
}

pub fn ensure_available<E,F:FnOnce()->Result<bool,E>>(present:bool,fetch:F) -> (out:Result<bool,E>)
    requires !present ==> fetch.requires(()),
    ensures present ==> out == Ok::<bool,E>(true), !present ==> fetch.ensures((),out),
{
    if present { Ok(true) } else { fetch() }
}

/// Git returns parents in order; the event head must be the second parent.
pub fn pull_request_base<'a>(parents: &'a [String], head: &str) -> (base: Option<&'a str>)
    ensures
        (base is Some) == (parents.len() == 2 && object_id(vstd::utf8::encode_utf8(parents@[0]@))
            && object_id(head.spec_bytes()) && parents@[1]@ == head@),
        base is Some ==> base.unwrap()@ == parents@[0]@,
{
    if parents.len() != 2 { return None; }
    let base = parents[0].as_str();
    if full_oid(base) && full_oid(head) && str::eq(parents[1].as_str(), head) {
        Some(base)
    } else {
        None
    }
}


}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e14115742f05cdcc3e48851c6f97996278214c9e3cf14ae297c183787244d14 Runs git with optional locks disabled and decodes successful stdout as UTF-8.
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
