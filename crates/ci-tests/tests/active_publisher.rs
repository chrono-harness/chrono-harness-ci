#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

fn checkpoint_requires_the_attempt_to_still_be_active(
    row: &policy::PublisherRun<'_>, policy: &policy::PublisherPolicy<'_>,
    repository: &str, run: u64, attempt: u64,
)
    requires
        row.attempt != Some(attempt)
            || (row.status is Some && row.status.unwrap()@ == "completed"@),
{
    proof {
        reveal_strlit("completed");
        reveal_strlit("in_progress");
        assert("completed"@.len() != "in_progress"@.len());
    }
    let admitted = policy::admits_publisher(row, policy, repository, run, attempt);
    assert(!admitted);
}

fn a_manual_publication_needs_both_actor_identities(
    row: &policy::PublisherRun<'_>, policy: &policy::PublisherPolicy<'_>,
    repository: &str, run: u64, attempt: u64, login: &str,
)
    requires
        row.event is Some && row.event.unwrap()@ == "workflow_dispatch"@,
        policy.manual_actor == Some(login),
        row.actor is None || row.actor.unwrap()@ != login@
            || row.triggering_actor is None || row.triggering_actor.unwrap()@ != login@,
{
    let admitted = policy::admits_publisher(row, policy, repository, run, attempt);
    assert(!admitted);
}

}

#[cfg(not(verus_keep_ghost))]
mod native {
    use serde_json::{Value, json};
    use std::{
        fs,
        os::unix::fs::symlink,
        process::{Command, Output},
    };

    struct Replay {
        root: tempfile::TempDir,
        fixture: Value,
    }

    impl Replay {
        fn new() -> Self {
            let root = tempfile::tempdir().unwrap();
            symlink(
                env!("CARGO_BIN_EXE_mock-publisher-gh"),
                root.path().join("gh"),
            )
            .unwrap();
            Self {
                root,
                fixture: serde_json::from_str(include_str!("fixtures/active-publisher.json"))
                    .unwrap(),
            }
        }

        fn set_response(&self, body: &Value) {
            fs::write(self.root.path().join("response.json"), body.to_string()).unwrap();
        }

        fn command(&self) -> Command {
            let mut command = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
            command
                .current_dir(self.root.path())
                .env("PATH", self.root.path())
                .env("GITHUB_REPOSITORY", self.input("repository"))
                .env(
                    "CHRONO_PUBLISHER_POLICY",
                    self.fixture["policy"].to_string(),
                )
                .env("PUBLISHER_FIXTURE_ENDPOINT", self.endpoint())
                .arg("verify-active-publisher");
            command
        }

        fn input(&self, field: &str) -> &str {
            self.fixture["inputs"][field].as_str().unwrap()
        }

        fn endpoint(&self) -> String {
            format!(
                "repos/{}/actions/runs/{}",
                self.input("repository"),
                self.input("run")
            )
        }

        fn args(&self) -> [&str; 4] {
            [
                self.input("run"),
                self.input("attempt"),
                self.input("source"),
                self.input("batch"),
            ]
        }

        fn verify(&self) -> Output {
            self.command().args(self.args()).output().unwrap()
        }

        fn request_count(&self) -> usize {
            let path = self.root.path().join("requests");
            if !path.exists() {
                return 0;
            }
            fs::read_to_string(path).unwrap().lines().count()
        }
    }

    fn expect(output: Output, code: i32, diagnostic: &str) {
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(code), "{stderr}");
        assert!(output.stdout.is_empty(), "{:?}", output.stdout);
        if code == 0 {
            assert!(stderr.is_empty(), "{stderr}");
        } else {
            assert!(stderr.contains(diagnostic), "{stderr}");
        }
    }

    #[test]
    fn original_download_and_checkpoint_checks_read_separately() {
        let replay = Replay::new();
        for observation in replay.fixture["original_observations"].as_array().unwrap() {
            replay.set_response(&observation["row"]);
            expect(replay.verify(), 0, "");
        }
        assert_eq!(replay.request_count(), 2);
    }

    #[test]
    fn checkpoint_gate_rejects_completion_or_a_new_attempt_after_download() {
        let replay = Replay::new();
        let original = &replay.fixture["original_observations"][0]["row"];
        let mut next_attempt = original.clone();
        next_attempt["run_attempt"] = json!(2);
        for second in [
            &replay.fixture["completed_observation"]["row"],
            &next_attempt,
        ] {
            replay.set_response(original);
            expect(replay.verify(), 0, "");
            replay.set_response(second);
            expect(
                replay.verify(),
                2,
                "is not the active protected publisher attempt 1",
            );
        }
        assert_eq!(replay.request_count(), 4);
    }

    #[test]
    fn policy_controls_events_and_the_dispatched_source_can_differ() {
        let replay = Replay::new();
        let mut row = replay.fixture["original_observations"][0]["row"].clone();
        row["event"] = json!("schedule");
        row["head_sha"] = json!("a".repeat(40));
        assert_ne!(row["head_sha"], replay.input("source"));
        replay.set_response(&row);
        expect(replay.verify(), 0, "");

        let manual_actor = &replay.fixture["policy"]["manual_actor"];
        row["event"] = json!("workflow_dispatch");
        row["actor"] = json!({"login": manual_actor});
        row["triggering_actor"] = row["actor"].clone();
        replay.set_response(&row);
        expect(replay.verify(), 0, "");
        let mut manual_disabled = replay.fixture["policy"].clone();
        manual_disabled
            .as_object_mut()
            .unwrap()
            .remove("manual_actor");
        expect(
            replay
                .command()
                .env("CHRONO_PUBLISHER_POLICY", manual_disabled.to_string())
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "is not the active protected publisher",
        );
        for key in ["actor", "triggering_actor"] {
            for wrong in [json!({"login":"someone-else"}), Value::Null] {
                let mut refused = row.clone();
                refused[key] = wrong;
                replay.set_response(&refused);
                expect(replay.verify(), 2, "is not the active protected publisher");
            }
        }
    }

    #[test]
    fn invalid_identity_and_transport_responses_fail_closed() {
        let replay = Replay::new();
        let row = &replay.fixture["original_observations"][0]["row"];
        for (key, wrong) in [
            ("id", json!(1)),
            ("id", Value::Null),
            ("run_attempt", json!("1")),
            ("path", json!(".github/workflows/other.yml")),
            ("head_branch", json!("topic")),
            ("repository", json!({"full_name":"other/trureturing"})),
            ("head_repository", json!({"full_name":"fork/trureturing"})),
            ("head_repository", Value::Null),
            ("event", json!("pull_request")),
            ("status", json!("queued")),
        ] {
            let mut refused = row.clone();
            refused[key] = wrong;
            replay.set_response(&refused);
            expect(replay.verify(), 2, "is not the active protected publisher");
        }
        replay.set_response(row);
        fs::write(
            replay.root.path().join("failure"),
            "HTTP 503 from offline fixture",
        )
        .unwrap();
        expect(replay.verify(), 2, "HTTP 503 from offline fixture");
        fs::remove_file(replay.root.path().join("failure")).unwrap();
        for malformed in ["", "{", r#"{"id":1,"id":2}"#] {
            fs::write(replay.root.path().join("response.json"), malformed).unwrap();
            expect(replay.verify(), 2, "invalid GitHub run");
        }
        fs::remove_file(replay.root.path().join("gh")).unwrap();
        expect(replay.verify(), 2, "read GitHub run");
    }

    #[test]
    fn invalid_dispatch_values_and_policy_stop_before_transport() {
        let replay = Replay::new();
        let mut invalid = vec![
            (0, "+1"),
            (0, "18446744073709551616"),
            (1, "01"),
            (1, "0"),
            (1, "١"),
            (2, "deadbeef"),
            (3, ""),
            (3, "1\n"),
        ];
        let uppercase = replay.input("source").to_ascii_uppercase();
        invalid.push((2, &uppercase));
        for (position, replacement) in invalid {
            let mut args = replay.args();
            args[position] = replacement;
            expect(
                replay.command().args(args).output().unwrap(),
                2,
                "invalid publisher dispatch inputs",
            );
        }
        expect(
            replay.command().args(&replay.args()[..3]).output().unwrap(),
            2,
            "expected verify-active-publisher",
        );
        expect(
            replay
                .command()
                .env("GITHUB_REPOSITORY", "owner/repo?cache=1")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "invalid GITHUB_REPOSITORY",
        );
        expect(
            replay
                .command()
                .env_remove("GITHUB_REPOSITORY")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "missing GITHUB_REPOSITORY",
        );
        expect(
            replay
                .command()
                .env_remove("CHRONO_PUBLISHER_POLICY")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "missing CHRONO_PUBLISHER_POLICY",
        );
        expect(
            replay
                .command()
                .env("CHRONO_PUBLISHER_POLICY", "{}")
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "invalid publisher policy",
        );
        let mut policy = replay.fixture["policy"].clone();
        policy["automatic_events"] = json!(["workflow_dispatch"]);
        expect(
            replay
                .command()
                .env("CHRONO_PUBLISHER_POLICY", policy.to_string())
                .args(replay.args())
                .output()
                .unwrap(),
            2,
            "invalid publisher branch, events or manual actor",
        );
        assert_eq!(replay.request_count(), 0);
    }
}
