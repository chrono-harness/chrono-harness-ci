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
    // verus-boundary b69ef39efacfc77a689c25fbc03350b3a326f16a26714823d4850139b7ce2765 Supplies the registered config and opens the Git session; verifies the candidate and maps HEAD read errors to the session's original diagnostic.
    pub(crate) fn new(root: &Path, c: &Config, candidate: &str) -> Result<Self, String> {
        let config = event_configuration(candidate, c.facts_config.as_deref())?;
        let facts = Self::open(root, &c.runner, config, candidate, false)?;
        match bound_checkout(
            candidate,
            verify_bound_config(candidate, facts.bound, |id| facts.verify_config(id)),
            |id| facts.head().map(|head| pinned_checkout(id, head.trim())),
        ) {
            Checkout::Ready => Ok(facts),
            Checkout::Config(error) => Err(error),
            Checkout::Head(error) => Err(facts.error("E_CI_GIT", error)),
        }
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
    // verus-boundary 4eefab6964951067cbd4da41eb54781ce3e17c1e749a6671e42dd3532399d602 Projects the event probe, fetch, recheck and resolve replies into ensure_available, after_check and identity.
    pub(crate) fn require_commit(&self, oid: &str) -> Result<(), String> {
        let ready = ensure_available(
            oid,
            true,
            self.available(oid),
            |id, shallow| self.fetch(id, shallow),
            |id| self.available(id),
        );
        let resolved: String = after_check(oid, ready, |id| {
            self.request(json!({"op":"resolve-commit","commit":id}))
        })?;
        identity(oid, resolved.trim())
    }
    // verus-boundary feec01d98f089f47e12b0f3a284e364afa883cecd2afdd69d29dc3746c841075 Projects the checked reference and tokenizes the remote reply for checked_base.
    pub(crate) fn remote_baseline(&self, reference: &str) -> Result<String, String> {
        let observed: String = after_check(reference, self.check_ref(reference), |name| {
            self.request(json!({"op":"remote-reference","reference":name}))
        })?;
        let fields: Vec<_> = observed.split_whitespace().collect();
        checked_base(&fields, reference, |id| self.require_commit(id))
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
    // verus-boundary 1af1eefd2f8b9f340a2c247681f90b6b7b28f65abb5d1fc8e870514f7a039dd4 Serializes failure_fields with the caller’s diagnostic prefix.
    pub(crate) fn error(&self, prefix: &str, message: String) -> String {
        let (message, key, data) = failure_fields(message, self.observation(), Value::String);
        format!("{prefix}: {}", json!({"message":message,(key):data}))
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
pub(crate) fn event_configuration<'a>(
    candidate: &str, declared: Option<&'a str>,
) -> (out: Result<&'a str, &'static str>)
    ensures if !object_id(candidate.spec_bytes()) {
        out matches Err(e) && e@ == "invalid full candidate OID"@
    } else {
        match declared {
            None => out matches Err(e) && e@ == "CI requires facts_config"@,
            Some(path) => out == Ok::<_, &str>(path),
        }
    },
{
    if !full_oid(candidate) {
        return Err("invalid full candidate OID");
    }
    match declared {
        Some(path) => Ok(path),
        None => Err("CI requires facts_config"),
    }
}

pub(crate) fn verify_bound_config<'a, Check>(
    candidate: &'a str, bound: bool, check: Check,
) -> (out: Result<(), String>)
    where Check: FnOnce(&'a str) -> Result<(), String>,
    requires bound ==> check.requires((candidate,)),
    ensures if bound { check.ensures((candidate,), out) }
        else { out matches Err(e) && e@ == "CI requires a full v3 facts_config"@ },
{
    if !bound {
        return Err("CI requires a full v3 facts_config".to_owned());
    }
    check(candidate)
}

pub(crate) enum Checkout {
    Ready,
    Config(String),
    Head(String),
}

pub(crate) fn bound_checkout<'a, Head: FnOnce(&'a str) -> Result<bool, String>>(
    candidate: &'a str, config: Result<(), String>, head: Head,
) -> (out: Checkout)
    requires config.is_ok() ==> head.requires((candidate,)),
    ensures match config {
        Err(error) => out matches Checkout::Config(e) && e == error,
        Ok(()) => (out matches Checkout::Head(e) && head.ensures((candidate,), Err(e))) ||
            (head.ensures((candidate,), Ok(true)) && out is Ready) ||
            (head.ensures((candidate,), Ok(false)) && (out matches Checkout::Head(e)
                && e@ == "checkout is not exact event candidate"@)),
    },
{
    if let Err(error) = config { return Checkout::Config(error); }
    let seen = head(candidate);
    assert(head.ensures((candidate,), seen));
    match seen {
        Err(error) => Checkout::Head(error),
        Ok(true) => Checkout::Ready,
        Ok(false) => Checkout::Head("checkout is not exact event candidate".to_owned()),
    }
}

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

/// A cache hit is final for event inputs. Full dispatch always performs a
/// second probe. A successful fetch alone never establishes availability.
pub(crate) fn ensure_available<'a,
    F:FnOnce(&'a str,bool)->Result<String,String>,
    R:FnOnce(&'a str)->Result<bool,String>>(
    oid:&'a str, shallow:bool, seen:Result<bool,String>, fetch:F, recheck:R,
) -> (out:Result<(),String>)
    requires
        seen == Ok::<bool,String>(false) ==> fetch.requires((oid,shallow)),
        ((seen == Ok::<bool,String>(true) && !shallow) ||
            (seen == Ok::<bool,String>(false) &&
                exists|s:String| #[trigger] fetch.ensures((oid,shallow),Ok(s))))
            ==> recheck.requires((oid,)),
    ensures match seen {
        Err(e) => out == Err::<(),String>(e),
        Ok(present) => if shallow && present { out is Ok } else {
            (!present && exists|e:String| #[trigger] fetch.ensures((oid,shallow), Err(e))
                && out == Err::<(),String>(e))
            || ((present || exists|reply:String| #[trigger] fetch.ensures((oid,shallow),Ok(reply)))
                && exists|again:Result<bool,String>| #[trigger] recheck.ensures((oid,),again)
                && match again {
                    Err(e) => out == Err::<(),String>(e),
                    Ok(true) => out is Ok,
                    Ok(false) => out matches Err(e) && e@ == if shallow {
                        "fetched commit remains missing"@
                    } else { "full CI fixed commit remains missing"@ },
                })
        },
    },
{
    let present = seen?;
    if !present {
        let fetched = fetch(oid,shallow);
        assert(fetch.ensures((oid,shallow),fetched));
        fetched?;
    } else if shallow {
        return Ok(());
    }
    let again = recheck(oid);
    assert(recheck.ensures((oid,),again));
    if !again? {
        return Err(if shallow { "fetched commit remains missing".to_owned() }
            else { "full CI fixed commit remains missing".to_owned() });
    }
    Ok(())
}

/// Only the checked name may be submitted to the next Git operation.
pub(crate) fn after_check<'a,T,F:FnOnce(&'a str)->Result<T,String>>(
    name:&'a str, checked:Result<(),String>, submit:F,
) -> (out:Result<T,String>)
    requires checked is Ok ==> submit.requires((name,)),
    ensures match checked {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => submit.ensures((name,),out),
    },
{
    checked?;
    submit(name)
}

pub(crate) fn identity(expected:&str, observed:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (expected@ == observed@),
        out is Err ==> out->Err_0@ == "commit identity mismatch"@,
{
    if observed != expected { return Err("commit identity mismatch".to_owned()); }
    Ok(())
}

pub(crate) fn checked_base<'a,F:FnOnce(&'a str)->Result<(),String>>(
    fields:&[&'a str], reference:&str, require:F,
) -> (out:Result<String,String>)
    requires fields.len() == 2 && fields[1]@ == reference@ && object_id(fields[0].spec_bytes())
        ==> require.requires((fields[0],)),
    ensures if fields.len() == 2 && fields[1]@ == reference@
        && object_id(fields[0].spec_bytes()) {
        exists|r:Result<(),String>| #[trigger] require.ensures((fields[0],),r) &&
            match r {
                Err(e) => out == Err::<String,String>(e),
                Ok(()) => out matches Ok(base) && base@ == fields[0]@,
            }
    } else {
        out matches Err(e) && e@ == "missing or ambiguous remote baseline ref: "@ + reference@
    },
{
    let base = match resolve_base(fields, reference) {
        Some(oid) => oid,
        None => {
            let mut error = "missing or ambiguous remote baseline ref: ".to_owned();
            error.push_str(reference);
            return Err(error);
        }
    };
    let result = require(base);
    assert(require.ensures((base,),result));
    result?;
    Ok(base.to_owned())
}

/// The observation can fail independently. It never replaces the first error.
pub(crate) fn failure_fields<T,F:FnOnce(String)->T>(
    message:String, observation:Result<T,String>, encode:F,
) -> (out:(String,&'static str,T))
    requires observation is Err ==> encode.requires((observation->Err_0,)),
    ensures out.0 == message, match observation {
        Ok(v) => out.1@ == "git_facts"@ && out.2 == v,
        Err(e) => out.1@ == "observation_error"@ && encode.ensures((e,),out.2),
    },
{
    match observation {
        Ok(v) => (message,"git_facts",v),
        Err(e) => (message,"observation_error",encode(e)),
    }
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
