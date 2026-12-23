//! Admission of the current attempt of a GitHub Actions publisher.
#[cfg(verus_keep_ghost)]
use super::gather::{original_field, run_attempt_matches};
#[cfg(not(verus_keep_ghost))]
use crate::gather::{original_field, run_attempt_matches};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "publisher_transport.rs"]
pub(crate) mod transport;

verus! {
pub fn dispatch_inputs(run:&[u8],attempt:&[u8],batch:&[u8],width:usize,hex:bool) -> (ok:bool)
    ensures ok == (width == 40 && hex && run.len() > 0 && attempt.len() > 0 && batch.len() > 0 &&
        run[0] != 48 && attempt[0] != 48 && batch[0] != 48 &&
        (forall|i:int| 0 <= i < run.len() ==> 48 <= #[trigger] run@[i] <= 57) &&
        (forall|i:int| 0 <= i < attempt.len() ==> 48 <= #[trigger] attempt@[i] <= 57) &&
        (forall|i:int| 0 <= i < batch.len() ==> 48 <= #[trigger] batch@[i] <= 57)),
{
    width == 40 && hex && transport::decimal(run,true) && transport::decimal(attempt,true) && transport::decimal(batch,true)
}

pub fn policy_valid(branch:bool,invalid_event:bool,invalid_actor:bool) -> (ok:bool)
    ensures ok == (branch && !invalid_event && !invalid_actor),
{
    branch && !(invalid_event || invalid_actor)
}


pub struct PublisherPolicy<'a> {
    pub workflow: &'a str,
    pub default_branch: &'a str,
    pub automatic_events: &'a [&'a str],
    pub manual_actor: Option<&'a str>,
}

pub struct PublisherRun<'a> {
    pub run: Option<u64>,
    pub attempt: Option<u64>,
    pub workflow: Option<&'a str>,
    pub branch: Option<&'a str>,
    pub repository: Option<&'a str>,
    pub head_repository: Option<&'a str>,
    pub status: Option<&'a str>,
    pub event: Option<&'a str>,
    pub actor: Option<&'a str>,
    pub triggering_actor: Option<&'a str>,
}

pub open spec fn field_is(observed: Option<&str>, expected: &str) -> bool {
    observed is Some && observed.unwrap()@ == expected@
}

/// A missing field makes no claim. A present but invalid field supplies zero.
/// A reply can identify one run only when all supplied fields agree.
pub(crate) fn dispatch_id(workflow:Option<u64>,run:Option<u64>,id:Option<u64>) -> (out:u64)
    ensures
        out > 0 ==> (workflow == Some(out) || run == Some(out) || id == Some(out)),
        out > 0 ==> (workflow is None || workflow == Some(out))
            && (run is None || run == Some(out)) && (id is None || id == Some(out)),
        out == match (workflow,run,id) {
            (Some(n),b,c) => if (b is None || b == Some(n)) && (c is None || c == Some(n)) {n} else {0u64},
            (None,Some(n),c) => if c is None || c == Some(n) {n} else {0u64},
            (None,None,Some(n)) => n,
            _ => 0u64,
        },
{
    let chosen = match (workflow,run,id) {
        (Some(n),_,_) => n,
        (_,Some(n),_) => n,
        (_,_,Some(n)) => n,
        _ => return 0,
    };
    if let Some(n) = run { if n != chosen { return 0; } }
    if let Some(n) = id { if n != chosen { return 0; } }
    chosen
}

enum DispatchDecision {
    Run,
    Observe,
    Retry,
    Reject,
}

fn dispatch_decision(success: bool, run: u64, status: u16, limited: bool, attempt: u32)
    -> (decision: DispatchDecision)
    ensures
        decision is Run <==> success && run > 0
            && (status == 0 || (200 <= status < 300 && status != 204 && status != 205)),
        decision is Retry <==> !success && (status == 403 || status == 429)
            && limited && 1 <= attempt < 4,
        decision is Reject <==> !success && !(decision is Retry)
            && (status == 400 || status == 401 || status == 403 || status == 404
                || status == 405 || status == 410 || status == 413 || status == 415
                || status == 422 || status == 429),
        decision is Observe <==> !(decision is Run || decision is Retry || decision is Reject),
{
    if success {
        if run > 0 && (status == 0 || (status >= 200 && status < 300 && status != 204 && status != 205)) {
            DispatchDecision::Run
        } else { DispatchDecision::Observe }
    } else if (status == 403 || status == 429) && limited && attempt >= 1 && attempt < 4 {
        DispatchDecision::Retry
    } else if matches!(status, 400 | 401 | 403 | 404 | 405 | 410 | 413 | 415 | 422 | 429) {
        DispatchDecision::Reject
    } else {
        DispatchDecision::Observe
    }
}

fn allowed_event(row: &PublisherRun<'_>, policy: &PublisherPolicy<'_>) -> (allowed: bool)
    ensures allowed == if field_is(row.event, "workflow_dispatch") {
        policy.manual_actor is Some && field_is(row.actor, policy.manual_actor.unwrap())
            && field_is(row.triggering_actor, policy.manual_actor.unwrap())
    } else {
        exists|i: int| 0 <= i < policy.automatic_events@.len()
            && #[trigger] field_is(row.event, policy.automatic_events@[i])
    },
{
    if original_field(row.event, "workflow_dispatch") {
        return match policy.manual_actor {
            Some(login) => original_field(row.actor, login) && original_field(row.triggering_actor, login),
            None => false,
        };
    }
    let mut i = 0;
    while i < policy.automatic_events.len()
        invariant i <= policy.automatic_events.len(),
            !field_is(row.event, "workflow_dispatch"),
            forall|j: int| 0 <= j < i ==> !#[trigger] field_is(row.event, policy.automatic_events@[j]),
        decreases policy.automatic_events.len() - i,
    {
        if original_field(row.event, policy.automatic_events[i]) {
            assert(exists|j: int| 0 <= j < policy.automatic_events@.len()
                && #[trigger] field_is(row.event, policy.automatic_events@[j])) by {
                assert(0 <= (i as int) < policy.automatic_events@.len());
                assert(field_is(row.event, policy.automatic_events@[i as int]));
            }
            return true;
        }
        i += 1;
    }
    false
}

// The dispatched source is the selected build target. The run's head SHA is outside this identity.
pub fn admits(row: &PublisherRun<'_>, policy: &PublisherPolicy<'_>, repository: &str,
    run: u64, attempt: u64) -> (allowed: bool)
    ensures allowed == (
        run > 0 && attempt > 0 && row.run == Some(run) && row.attempt == Some(attempt)
        && field_is(row.workflow, policy.workflow) && field_is(row.branch, policy.default_branch)
        && field_is(row.repository, repository) && field_is(row.head_repository, repository)
        && field_is(row.status, "in_progress")
        && (if field_is(row.event, "workflow_dispatch") {
            policy.manual_actor is Some && field_is(row.actor, policy.manual_actor.unwrap())
                && field_is(row.triggering_actor, policy.manual_actor.unwrap())
        } else {
            exists|i: int| 0 <= i < policy.automatic_events@.len()
                && #[trigger] field_is(row.event, policy.automatic_events@[i])
        })
    ),
{
    run > 0 && attempt > 0 && run_attempt_matches(row.run, row.attempt, run, attempt)
        && original_field(row.workflow, policy.workflow)
        && original_field(row.branch, policy.default_branch)
        && original_field(row.repository, repository)
        && original_field(row.head_repository, repository)
        && original_field(row.status, "in_progress")
        && allowed_event(row, policy)
}

}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    workflow: String,
    default_branch: String,
    automatic_events: Vec<String>,
    manual_actor: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 933a9a598a08a5db2da3c76538efc94e2b7b22ef407baef58433b83b5acef5f5 Read unique JSON fields via codec, pass supplied IDs to dispatch_id, then encode the dispatch_decision and native delay.
pub(crate) fn classify_dispatch() -> Result<String, String> {
    use serde_json::json;
    use std::time::{Duration, UNIX_EPOCH};

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Observation {
        success: bool,
        attempt: u32,
        now: u64,
        stdout: String,
        stderr: String,
    }
    let data: Observation = serde_json::from_reader(std::io::stdin().lock())
        .map_err(|error| format!("invalid dispatch observation: {error}"))?;
    let backoff =
        transport::backoff(data.attempt).ok_or("expected a dispatch attempt from 1 through 4")?;
    let now = UNIX_EPOCH
        .checked_add(Duration::from_secs(data.now))
        .ok_or("invalid observation time")?;
    // The POST may have succeeded. Only a complete response header can authorize a retry.
    let Ok((status, headers, body)) = transport::split_response(data.stdout.as_bytes()) else {
        return Ok(format!("{}\n", json!({"action":"observe"})));
    };
    let run = crate::codec::json(body).ok().map_or(0, |reply| {
        let number = |name: &str| reply.get(name).map(|v| v.as_u64().unwrap_or(0));
        dispatch_id(number("workflow_run_id"), number("run_id"), number("id"))
    });
    let limited = transport::retry_delay(status, &headers, &data.stderr, backoff, now)
        .filter(|(_, limited)| *limited);
    let decision = dispatch_decision(
        data.success,
        run,
        status.unwrap_or(0),
        limited.is_some(),
        data.attempt,
    );
    let mut diagnostic = status
        .map(|code| format!("HTTP {code}"))
        .unwrap_or_default();
    for name in ["Retry-After", "X-GitHub-Request-Id"] {
        if let Some(value) = headers.get(&name.to_ascii_lowercase()) {
            diagnostic.push_str(&format!(", {name}: {value}"));
        }
    }
    let response = match decision {
        DispatchDecision::Run => json!({"action":"run","id":run}),
        DispatchDecision::Retry => json!({"action":"retry","diagnostic":diagnostic,
            "seconds":limited.ok_or("missing rate limit delay")?.0}),
        DispatchDecision::Reject => json!({"action":"reject","diagnostic":diagnostic}),
        DispatchDecision::Observe => json!({"action":"observe","diagnostic":diagnostic}),
    };
    Ok(format!("{response}\n"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f7570c3d315c6ac8e837ff62791dd6de6ee67f167236875217ab841b034f5ed0 Reads policy, repository and publisher API fields for dispatch_inputs, policy_valid and admits.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    use crate::{codec, verified_literals::hex_content};

    let [run, attempt, source, batch] = args else {
        return Err("expected verify-active-publisher RUN ATTEMPT SOURCE BATCH".into());
    };
    let invalid_inputs = "invalid publisher dispatch inputs";
    if !dispatch_inputs(
        run.as_bytes(),
        attempt.as_bytes(),
        batch.as_bytes(),
        source.len(),
        hex_content(source.as_bytes()).is_some(),
    ) {
        return Err(invalid_inputs.into());
    }
    let run = run.parse::<u64>().map_err(|_| invalid_inputs)?;
    let attempt = attempt.parse::<u64>().map_err(|_| invalid_inputs)?;
    let repository = std::env::var("GITHUB_REPOSITORY").map_err(|_| "missing GITHUB_REPOSITORY")?;
    let segment = |part: &str| {
        !matches!(part, "" | "." | "..")
            && crate::verified_literals::identifier(part.as_bytes(), false)
    };
    if !repository
        .split_once('/')
        .is_some_and(|(owner, name)| segment(owner) && segment(name))
    {
        return Err("invalid GITHUB_REPOSITORY, expected OWNER/REPO".into());
    }
    let config =
        std::env::var("CHRONO_PUBLISHER_POLICY").map_err(|_| "missing CHRONO_PUBLISHER_POLICY")?;
    let config: Config = codec::decode(config.as_bytes())
        .map_err(|error| format!("invalid publisher policy: {error}"))?;
    crate::files::relative_path(&config.workflow)?;
    if !policy_valid(
        !config.default_branch.trim().is_empty(),
        config
            .automatic_events
            .iter()
            .any(|event| event.trim().is_empty() || event == "workflow_dispatch"),
        config
            .manual_actor
            .as_ref()
            .is_some_and(|login| login.trim().is_empty()),
    ) {
        return Err("invalid publisher branch, events or manual actor".into());
    }
    let automatic_events: Vec<_> = config.automatic_events.iter().map(String::as_str).collect();
    let policy = PublisherPolicy {
        workflow: &config.workflow,
        default_branch: &config.default_branch,
        automatic_events: &automatic_events,
        manual_actor: config.manual_actor.as_deref(),
    };

    // Read the current run, since an attempt-specific endpoint may serve superseded data.
    let endpoint = format!("repos/{repository}/actions/runs/{run}");
    let body = transport::read_current_run(&endpoint)
        .map_err(|error| format!("read GitHub run {run}: {error}"))?;
    let observation = codec::json(&body)
        .map_err(|error| format!("invalid GitHub run {run} response: {error}"))?;
    let row = PublisherRun {
        run: observation["id"].as_u64(),
        attempt: observation["run_attempt"].as_u64(),
        workflow: observation["path"].as_str(),
        branch: observation["head_branch"].as_str(),
        repository: observation["repository"]["full_name"].as_str(),
        head_repository: observation["head_repository"]["full_name"].as_str(),
        status: observation["status"].as_str(),
        event: observation["event"].as_str(),
        actor: observation["actor"]["login"].as_str(),
        triggering_actor: observation["triggering_actor"]["login"].as_str(),
    };
    if !admits(&row, &policy, &repository, run, attempt) {
        return Err(format!(
            "run {run} is not the active protected publisher attempt {attempt}"
        ));
    }
    Ok(String::new())
}
