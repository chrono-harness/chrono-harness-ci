//! Admission of the current attempt of a GitHub Actions publisher.
#[cfg(verus_keep_ghost)]
use super::gather::{original_field, run_attempt_matches};
#[cfg(not(verus_keep_ghost))]
use crate::gather::{original_field, run_attempt_matches};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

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
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    use crate::{codec, verified_literals::hex_content};
    use std::process::{Command, Stdio};

    let [run, attempt, source, batch] = args else {
        return Err("expected verify-active-publisher RUN ATTEMPT SOURCE BATCH".into());
    };
    let invalid_inputs = "invalid publisher dispatch inputs";
    let positive_decimal = |text: &str| {
        matches!(text.as_bytes().first(), Some(b'1'..=b'9'))
            && text.bytes().all(|byte| byte.is_ascii_digit())
    };
    if !positive_decimal(run)
        || !positive_decimal(attempt)
        || !positive_decimal(batch)
        || source.len() != 40
        || hex_content(source.as_bytes()).is_none()
    {
        return Err(invalid_inputs.into());
    }
    let run = run.parse::<u64>().map_err(|_| invalid_inputs)?;
    let attempt = attempt.parse::<u64>().map_err(|_| invalid_inputs)?;
    let repository = std::env::var("GITHUB_REPOSITORY").map_err(|_| "missing GITHUB_REPOSITORY")?;
    let segment = |part: &str| {
        !matches!(part, "" | "." | "..")
            && part
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || b"-_.".contains(&byte))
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
    if config.default_branch.trim().is_empty()
        || config
            .automatic_events
            .iter()
            .any(|event| event.trim().is_empty() || event == "workflow_dispatch")
        || config
            .manual_actor
            .as_ref()
            .is_some_and(|login| login.trim().is_empty())
    {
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
    let response = Command::new("gh")
        .args([
            "api",
            "--hostname",
            "github.com",
            "--method",
            "GET",
            &endpoint,
        ])
        .env("GH_PROMPT_DISABLED", "1")
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("read GitHub run {run}: {error}"))?;
    if !response.status.success() {
        return Err(format!(
            "GitHub run {run} read failed ({}): {}",
            response.status,
            String::from_utf8_lossy(&response.stderr).trim_end()
        ));
    }
    let observation = codec::json(&response.stdout)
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
