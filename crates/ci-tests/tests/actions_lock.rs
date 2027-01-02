#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
fn pin_contract(name:&str, wanted:&str, pin:&str) {
    let result = super::policy::single_projection::check_action(Some((name,pin)),wanted);
    let bytes = pin.as_bytes();
    assert(result.is_ok() == (name@ == wanted@ && bytes.len() == 40
        && (forall|i:int| 0 <= i < bytes.len() ==> (48 <= (#[trigger] bytes@[i]) <= 57 || 97 <= bytes@[i] <= 102))
        && (exists|i:int| 0 <= i < bytes.len() && (#[trigger] bytes@[i]) != 48)));
}

fn pins_before_preparation(a:&str,b:&str,reply:Result<u8,String>)
    requires a.spec_bytes().len() == 40 && super::policy::object_id(a.spec_bytes()),
        b.spec_bytes().len() == 40 && super::policy::object_id(b.spec_bytes()),
{
    use super::policy::single_projection::checked_pins;
    proof {
        reveal_strlit("expected pinned ");
        reveal_strlit("actions/checkout");
        reveal_strlit("actions/upload-artifact");
        reveal_strlit("@full-commit");
        reveal_strlit("expected pinned actions/checkout@full-commit");
        reveal_strlit("expected pinned actions/upload-artifact@full-commit");
        assert("expected pinned actions/checkout@full-commit"@ =~= "expected pinned "@ + "actions/checkout"@ + "@full-commit"@);
        assert("expected pinned actions/upload-artifact@full-commit"@ =~= "expected pinned "@ + "actions/upload-artifact"@ + "@full-commit"@);
    }
    let first = checked_pins(None,None,|| -> Result<u8,String> requires false, { Ok(1) });
    assert(first matches Err(e) && e@ == "expected pinned actions/checkout@full-commit"@);
    let second = checked_pins(Some(("actions/checkout",a)),None,
        || -> Result<u8,String> requires false, { Ok(1) });
    assert(second matches Err(e) && e@ == "expected pinned actions/upload-artifact@full-commit"@);
    let ready = checked_pins(Some(("actions/checkout",a)),Some(("actions/upload-artifact",b)),
        || -> (r:Result<u8,String>) ensures r == reply, { reply });
    assert(ready == reply);
}

#[cfg(verus_keep_ghost)]
fn required_unit_lock_source(path: Option<&str>, checkout: &str, upload: &str) {
    let source = super::policy::units::lock_selected(path, checkout, upload);
    assert((source == Ok::<bool, &str>(false)) == path.is_none());
    if path.is_some() {
        assert((source == Ok::<bool, &str>(true)) == (path.unwrap()@ == ".github/workflows/actions.lock"@ && checkout@.len() == 0 && upload@.len() == 0));
    }
}
#[cfg(verus_keep_ghost)]
fn required_detection_output(template: bool, initial: bool, promotions: bool) {
    let key = super::policy::units::detector_output(template, initial, promotions);
    if initial || template {
        assert(key is Some && key.unwrap()@ == "standalone"@);
    } else if promotions {
        assert(key is Some && key.unwrap()@ == "promotion"@);
    } else {
        assert(key is None);
    }
}
#[cfg(verus_keep_ghost)]
fn required_migration_preserves_local_work(actual: &[u8], expected: &[u8]) {
    let matched = super::policy::migrate::previous_bytes_match(actual, expected);
    assert(matched == (actual@ == expected@));
}
#[cfg(verus_keep_ghost)]
fn required_workflow_action_owners(owner: u64, repository: u64) {
    let checkout = super::policy::actions_lock::repository_identity(true, owner, repository);
    let upload = super::policy::actions_lock::repository_identity(false, owner, repository);
    assert(checkout == (repository == 197814629 && owner == 44036562));
    assert(upload == (repository == 192625955 && owner == 44036562));
    assert(!(checkout && upload));
}

fn escaped_dot_is_distinct_from_a_literal_escape() {
    let dot = super::policy::gating::job_id(".");
    let literal = super::policy::gating::job_id("_2e");
    proof {
        reveal_strlit(".");
        reveal_strlit("_2e");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(".") && vstd::string::is_ascii("_2e"));
        assert(".".spec_bytes() =~= seq![46u8]);
        assert("_2e".spec_bytes() =~= seq![95u8, 50u8, 101u8]);
        reveal_with_fuel(super::policy::gating::job_prefix, 4);
        assert(dot@ == "unit_"@.push('_').push('2').push('e'));
        assert(literal@ == "unit_"@.push('_').push('5').push('f').push('2').push('e'));
        assert(dot@ != literal@);
    }
}

fn detector_deadline_requires_a_directory(path: &str) {
    let no_path = super::policy::gating::detector_upload(None, Some(10));
    let default = super::policy::gating::detector_upload(Some(path), None);
    let explicit = super::policy::gating::detector_upload(Some(path), Some(10));
    proof {
        reveal_with_fuel(super::policy::gating::day_digits, 2);
        assert(no_path.is_none());
        assert(default.is_some() && default.unwrap().0 == path && default.unwrap().1@.len() == 0);
        assert(explicit.is_some() && explicit.unwrap().0 == path);
        assert(explicit.unwrap().1@ =~= "          retention-days: "@.push('1').push('0').push('\n'));
    }
}

fn unit_deadline_preserves_all_fragments(dir: &str, failure: &str, parts: &[&str])
    requires failure@ != dir@,
{
    let pair = super::policy::gating::unit_uploads(dir, Some(failure), 3, parts);
    let same = super::policy::gating::unit_uploads(dir, Some(dir), 3, parts);
    let single = super::policy::gating::unit_uploads(dir, None, 3, parts);
    proof {
        let line = "          if-no-files-found: error\n"@
            + "          retention-days: "@.push('3').push('\n');
        assert(same.is_ok() == single.is_ok());
        assert(single.is_ok() == (parts.len() == 2));
        assert(pair.is_ok() == (parts.len() == 3));
        if parts.len() == 2 {
            assert(single.unwrap()@ =~= parts[0]@ + line + parts[1]@);
        }
        if parts.len() == 3 {
            assert(pair.unwrap()@ =~= parts[0]@ + line + parts[1]@ + line + parts[2]@);
        }
    }
}


}

#[cfg(verus_keep_ghost)]
verus! {
fn workflow_trigger_uses_its_own_branch() {
    use super::policy::single_projection::workflow_event_condition;
    let push = vec![":default".to_owned()];
    let pull = Vec::<String>::new();
    let condition = workflow_event_condition(&push,&pull);
    proof {
        use super::policy::single_projection::{event_clause, event_default, branch_predicate, branch_predicates};
        reveal_with_fuel(branch_predicates, 2);
        reveal_strlit(":default");
        assert(push@[0]@ == ":default"@);
        assert(event_default(push@)) by { assert(0 <= 0 < push@.len()); }
        assert(pull@.len() == 0);
        assert(!event_default(pull@));
        assert(event_clause(false,pull@) =~= Seq::<char>::empty());
        assert(branch_predicate("github.ref_name"@,push@[0]@)
               =~= "github.ref_name"@ + " == "@ + "github.event.repository.default_branch"@);
        assert(branch_predicates("github.ref_name"@,push@,1) =~=
            "github.ref_name"@ + " == "@ + "github.event.repository.default_branch"@);
        assert(condition@ =~= "github.event.deleted != true"@ +
            " && (github.event_name != 'push' || "@ +
            "github.ref_name"@ + " == "@ + "github.event.repository.default_branch"@ + ")"@);
    }
}

fn workflow_scope_overrides_manual_checkout(manifest: String) {
    use super::policy::{single_projection::{workflow_checkout_ref,workflow_command,workflow_credential,WorkflowCommand},units::Scope};
    let collect = Scope::Collect { manifest };
    let scoped = workflow_checkout_ref(true,true);
    let direct = workflow_checkout_ref(false,false);
    let command = workflow_command(Some(&collect),Some("promotion"));
    let credential = workflow_credential(None);
    assert(scoped@ == "github.sha"@);
    assert(direct@ == "inputs.candidate || github.sha"@);
    assert(command matches WorkflowCommand::CollectWhen(name) && name@ == "promotion"@);
    assert(credential@ == ""@);
}

fn artifact_path_retains_the_native_lexical_failure(path: &str, original: String) {
    use super::policy::units::artifact_path_policy;
    let observed = artifact_path_policy(path, |argument:&str| -> (r:Result<(),String>)
        requires argument == path,
        ensures r == Err::<(),String>(original),
        { Err(original.clone()) });
    assert(observed == Err::<(),String>(original));
}

fn artifact_path_rejects_lookalike_prefix() {
    use super::policy::units::artifact_path_policy;
    let path = ".chrono-harness/state-other/example";
    let checked = artifact_path_policy(path, |_:&str| -> (res:Result<(),String>)
        ensures res is Ok,
        { Ok(()) });
    proof {
        reveal_strlit(".chrono-harness/state-other/example");
        reveal_strlit(".chrono-harness/state/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(path) && vstd::string::is_ascii(".chrono-harness/state/"));
        assert(path.spec_bytes()[21] != ".chrono-harness/state/".spec_bytes()[21]);
        assert(checked is Err);
    }
}

fn reusable_header_omits_registered_trigger_lists(branches:&[String]) {
    use super::policy::single_projection::workflow_header_text;
    let rendered = workflow_header_text("# marker\n", "check", true, false, true, branches, branches,
        |_:&[String]| -> String requires false, { String::new() });
    assert(rendered@ =~= "# marker\n"@ + "name: "@ + "check"@ + "\non:\n  workflow_call:\n"@ +
        "permissions:\n  contents: read\n  actions: read\n"@);
}

fn report_admission_stops_before_observing_placement(error: String, path: &str) {
    use super::policy::units::{profile_report_owner, standalone_report_admission};
    let result = profile_report_owner(
        path,
        |seen:&str| -> (out:Result<(),String>) requires seen==path,
            ensures out==Err::<(),String>(error), { Err(error.clone()) },
        || -> bool requires false, { true },
        || -> bool requires false, { false },
    );
    assert(result == Err::<(),String>(error));
    let result = standalone_report_admission(
        "chrono-ci-check/v3",
        || -> (r:bool) ensures !r, { false },
        || -> bool requires false, { true },
        || -> bool requires false, { false },
    );
    assert(result == Err::<(),&str>("standalone branch inventory requires declared scoped units and an uploaded report"));
}

fn collection_output_inserts_only_a_path_owned_by_the_collection() {
    use super::policy::units::collection_output_owner;
    proof {
        reveal_strlit(".chrono-harness/state/other/report.json");
        reveal_strlit(".chrono-harness/state/collection/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(".chrono-harness/state/other/report.json"));
        assert(vstd::string::is_ascii(".chrono-harness/state/collection/"));
        assert(".chrono-harness/state/other/report.json".spec_bytes()[22]
               != ".chrono-harness/state/collection/".spec_bytes()[22]);
    }
    let result = collection_output_owner(
        ".chrono-harness/state/other/report.json", ".chrono-harness/state/collection/",
        || -> bool requires false, { true },
    );
    assert(result == Err::<(),&str>("collection output collision or outside uploaded artifact directory"));
}
fn failed_render_input_never_calls_the_lock(error:String) {
    use super::policy::units::load_render_inputs;
    let locked = load_render_inputs(
        1u8,
        Some(".chrono-harness/template-answers.yml"),
        Some((".github/workflows/actions.lock", ".github/workflows/check.yml")),
        |_:u8, path:&str| -> (out:Result<u8,String>)
            requires path == ".chrono-harness/template-answers.yml",
            ensures out == Err::<u8,String>(error), { Err(error.clone()) },
        |_:u8, _:(&str,&str)| -> Result<u8,String> requires false, { Ok(0) },
    );
    assert(locked == Err::<u8,String>(error));
}

fn bound_template_answer_selects_only_its_literal_branch() {
    use super::policy::units::{
        template_answer_branch, template_branch_character, template_branch_pair,
        template_repository_matches, valid_template_branch,
    };
    proof {
        reveal_strlit("A");
        reveal_strlit("a");
        reveal_strlit("b");
        reveal_strlit("");
        reveal_strlit("\u{85}");
        reveal_strlit("x..y");
        reveal_strlit("x@{y");
        reveal_strlit("x.y@q{");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("A"));
        assert(vstd::string::is_ascii("a"));
        assert(vstd::string::is_ascii("b"));
        assert("A".spec_bytes()[0] == 65 && "a".spec_bytes()[0] == 97 && "b".spec_bytes()[0] == 98);
        assert(template_repository_matches("A", "a"));
        assert(!template_repository_matches("b", "a"));
        assert(!template_branch_character("\u{85}"@[0]));
        assert(!valid_template_branch("\u{85}"@));
        assert(!template_branch_pair("x..y"@[1], "x..y"@[2]));
        assert(!valid_template_branch("x..y"@));
        assert(!template_branch_pair("x@{y"@[1], "x@{y"@[2]));
        assert(!valid_template_branch("x@{y"@));
        assert(valid_template_branch("x.y@q{"@));
    }
    let same = template_answer_branch("A", "a", "\u{85}");
    assert(same == Ok::<Option<&str>,&str>(None));
    let empty = template_answer_branch("", "a", "x.y@q{");
    let control = template_answer_branch("b", "a", "\u{85}");
    let dots = template_answer_branch("b", "a", "x..y");
    let reflog = template_answer_branch("b", "a", "x@{y");
    let different = template_answer_branch("b", "a", "x.y@q{");
    assert(empty is Err && control is Err && dots is Err && reflog is Err);
    assert(different == Ok::<Option<&str>,&str>(Some("x.y@q{")));
}
}

#[cfg(not(verus_keep_ghost))]
mod projection {
    use chrono_ci::units::{Config, render, render_from};

    const V1_UNITS: &str = include_str!("fixtures/github-units-v1.json");
    const SOURCE: &str = ".chrono-harness/ci/units.json";
    const WORKFLOW: &str = ".github/workflows/check.yml";
    const LOCK_PATH: &str = ".github/workflows/actions.lock";
    const LOCK: &str = include_str!("fixtures/github-actions.lock");
    const CHECKOUT: &str = "actions/checkout@11d5960a326750d5838078e36cf38b85af677262";
    const UPLOAD: &str = "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02";

    fn host(locked: bool) -> Config {
        let mut config: Config = serde_json::from_str(V1_UNITS).unwrap();
        config.collection.workflow_path = WORKFLOW.into();
        config.actions_lock = locked.then(|| LOCK_PATH.into());
        config.collection.checkout_action = if locked { "" } else { CHECKOUT }.into();
        config.collection.upload_artifact_action = if locked { "" } else { UPLOAD }.into();
        config
    }

    #[test]
    fn escaped_job_keys_connect_detection_to_distinct_units_and_aggregate() {
        use chrono_ci::gating::job_id;
        assert_eq!(job_id("A0-z._"), "unit_A0-z_2e_5f");
        assert_eq!(job_id("\0é"), "unit__00_c3_a9");
        let mut config = host(false);
        config.job_gating.component_actions.remove("unit_ci");
        let first = config.units.remove("ci").unwrap();
        let mut second = first.clone();
        second.name = "Literal escape".into();
        second.artifact_directory = ".chrono-harness/state/literal/".into();
        second.context_path = ".chrono-harness/state/literal/event.json".into();
        config.units.insert("a.b".into(), first);
        config.units.insert("a_2eb".into(), second);
        let generated = render(&config, SOURCE).unwrap();
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&generated[WORKFLOW]).unwrap();
        let jobs = &yaml["jobs"];
        for (key, name) in [
            ("unit_a_2eb", "CI / proofs and consumers"),
            ("unit_a_5f2eb", "Literal escape"),
        ] {
            assert_eq!(jobs[key]["name"], name);
            assert_eq!(
                jobs["detect"]["outputs"][key].as_str().unwrap(),
                format!("${{{{ steps.detect.outputs.{key} }}}}")
            );
            assert_eq!(
                jobs[key]["if"].as_str().unwrap(),
                format!("${{{{ needs.detect.outputs.{key} == 'true' }}}}")
            );
        }
        assert_eq!(
            jobs["aggregate"]["needs"],
            serde_yaml_ng::to_value(["detect", "unit_a_2eb", "unit_a_5f2eb"]).unwrap()
        );
    }

    #[test]
    fn evidence_days_reach_each_registered_upload_but_not_collection() {
        let mut config = host(false);
        config.collection.include_hidden_files = true;
        config.job_gating.detector.evidence_directory =
            Some(".chrono-harness/state/detection/".into());
        config.job_gating.evidence_retention_days = Some(0);
        assert_eq!(
            render(&config, SOURCE).unwrap_err(),
            "CI job evidence retention days must be positive"
        );
        for (days, failure, count) in [
            (Some(3), ".chrono-harness/state/diagnostics/", 2),
            (Some(u16::MAX), ".chrono-harness/state/diagnostics/", 2),
            (Some(1), ".chrono-harness/state/ci/", 1),
            (None, ".chrono-harness/state/diagnostics/", 2),
        ] {
            config.job_gating.evidence_retention_days = days;
            config.collection.failure_artifact_directory = Some(failure.into());
            let generated = render(&config, SOURCE).unwrap();
            let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&generated[WORKFLOW]).unwrap();
            for (job, expected, window) in [
                ("detect", 1, days),
                ("unit_ci", count, days),
                ("aggregate", 2, None),
            ] {
                let uploads: Vec<_> = yaml["jobs"][job]["steps"]
                    .as_sequence()
                    .unwrap()
                    .iter()
                    .filter(|step| step["uses"] == UPLOAD)
                    .map(|step| {
                        step["with"]
                            .get("retention-days")
                            .map(|n| n.as_u64().unwrap())
                    })
                    .collect();
                assert_eq!(uploads, vec![window.map(u64::from); expected], "{job}");
            }
        }
    }

    #[test]
    fn default_branch_registration_tracks_event_identity_before_starting_jobs() {
        let mut config = host(false);
        config.collection.push_branches = vec![":default".into(), "dev".into()];
        config.collection.pull_request_branches = vec![":default".into()];
        config.collection.branch_creation_base_ref = ":default".into();
        let generated = render(&config, SOURCE).unwrap();
        let workflow = &generated[WORKFLOW];
        assert!(workflow.contains("branches: [\"**\"]"));
        assert!(workflow.contains("github.ref_name == github.event.repository.default_branch"));
        assert!(workflow.contains("github.base_ref == github.event.repository.default_branch"));
        assert!(workflow.contains("github.ref_name == 'dev'"));
        assert!(!workflow.contains("github.base_ref == 'dev'"));
        assert!(workflow.contains("needs.detect.result != 'skipped'"));
        let event = serde_json::json!({"repository":{"default_branch":"trunk"}});
        assert_eq!(
            config.collection.branch_creation_reference(&event).unwrap(),
            "refs/heads/trunk"
        );
        assert!(
            config
                .collection
                .branch_creation_reference(&serde_json::Value::Null)
                .is_err()
        );
        assert_eq!(
            host(false)
                .collection
                .branch_creation_reference(&event)
                .unwrap(),
            "refs/heads/dev"
        );
    }

    #[test]
    fn long_lived_targets_require_landing_checks_and_exclude_feature_targets() {
        let mut single = host(false).collection;
        single.pull_request_branches.push("integration/**".into());
        let project = |config: &chrono_ci::Config| chrono_ci::render(config, SOURCE);
        assert!(project(&single).is_err());
        single.push_branches.push("integration/**".into());
        single.pull_request_branches.push("dependabot/**".into());
        let yaml: serde_yaml_ng::Value =
            serde_yaml_ng::from_str(&project(&single).unwrap()).unwrap();
        assert_eq!(yaml["on"]["push"]["branches"][2], "integration/**");
        assert_eq!(yaml["on"]["pull_request"]["branches"][2], "integration/**");
        assert_eq!(yaml["on"]["pull_request"]["branches"][3], "dependabot/**");
        assert_eq!(yaml["jobs"].as_mapping().unwrap().len(), 1);
        single.workflow_call_only = true;
        assert!(project(&single).unwrap().contains("  workflow_call:"));
        for pattern in [
            "feature/**",
            "feature/one",
            "**",
            "*/**",
            "f*/**",
            "f[e]ature/**",
            "integration/",
            "!integration/old/**",
        ] {
            let mut bad = single.clone();
            bad.pull_request_branches.push(pattern.into());
            assert!(project(&bad).is_err(), "accepted {pattern}");
        }
        single.push_branches.push("!integration/private/**".into());
        assert!(project(&single).is_err());
        single.push_branches.pop();
        single.push_branches.push("feature/**".into());
        single.pull_request_branches.push("!feature/**".into());
        single.pull_request_branches.push("feature-tools/**".into());
        single.push_baselines.push(chrono_ci::PushBaseline {
            ref_prefix: "refs/heads/feature/".into(),
            base_ref: "refs/heads/dev".into(),
        });
        assert!(project(&single).is_ok());
        for prefix in [
            "refs/heads/integration/",
            "refs/heads/integration/release/",
            "refs/heads/Integration/",
        ] {
            single.push_baselines[0].ref_prefix = prefix.into();
            assert!(project(&single).is_err(), "accepted {prefix}");
        }
    }

    #[test]
    fn configured_host_projects_case_sensitive_native_branch_filters() {
        let mut config = host(false);
        config.collection.push_branches = vec!["dev".into(), ":default".into()];
        config.collection.pull_request_branches = vec![":default".into()];
        config.template_branch_binding = Some(chrono_ci::units::TemplateBranchBinding {
            answers: ".chrono-harness/template-answers.yml".into(),
            template_repository: "org/template".into(),
        });
        let render = |repo: &str, branch: &str| {
            render_from(&config, SOURCE, |path| {
                assert_eq!(path, ".chrono-harness/template-answers.yml");
                Ok(format!("repository: {repo}\ndev_branch: {branch}\n").into_bytes())
            })
            .map(|outputs| outputs[WORKFLOW].clone())
        };
        let source = render("Org/Template", "main").unwrap();
        assert!(source.contains("branches: [\"**\"]"));
        let bound = render("org/consumer", "Trunk").unwrap();
        assert!(bound.contains("push:\n    branches: [\"dev\",\"Trunk\"]"));
        assert!(bound.contains("pull_request:\n    branches: [\"Trunk\"]"));
        assert!(!bound.contains("github.ref_name =="));
        assert!(!bound.contains("branches: [\"**\"]"));
        assert!(
            render("org/consumer", "dev")
                .unwrap()
                .contains("push:\n    branches: [\"dev\"]")
        );
        assert!(
            render("org/consumer", "Release+1")
                .unwrap()
                .contains(r#"branches: ["Release\\+1"]"#)
        );
        assert!(render("org/consumer", "''").is_err());
    }

    #[test]
    fn first_publication_requires_the_two_original_activities_and_registered_identities() {
        use chrono_ci::units::{InitialPublication, NativeOriginInputs};
        use serde_json::{Value, json};

        let mut config = host(false);
        let repo = "topics/example";
        let base = "a".repeat(40);
        let head = "b".repeat(40);
        let reference = "refs/heads/main";
        let policy = InitialPublication {
            registration_path: None,
            correction_path: None,
            owner_id: 5,
            template_id: 8,
            actor_id: 13,
        };
        config.collection.branch_creation_base_ref = reference.into();
        config.full_contexts = Some(chrono_ci::units::FullContexts {
            collection: "collection.json".into(),
            units: Default::default(),
            worktree_origin: Some(NativeOriginInputs {
                source: None,
                retained_inputs: "inputs.json".into(),
                baseline_unit_originals: Default::default(),
                integration_evidence: None,
                initial_publication: Some(policy.clone()),
                promotions: Default::default(),
            }),
        });
        let event = json!({"repository":{"id":21,"full_name":repo,"owner":{"id":5},"default_branch":"main"},"sender":{"id":13},
            "ref":reference,"before":base,"after":head,"created":false,"deleted":false,"forced":false});
        assert_eq!(
            config.initial_publication_event("push", &event, repo),
            Some(&policy)
        );
        assert!(
            config
                .initial_publication_event("pull_request", &event, repo)
                .is_none()
        );
        for (path, bad) in [
            ("/created", json!(true)),
            ("/deleted", json!(true)),
            ("/forced", json!(true)),
            ("/repository/owner/id", json!(6)),
            ("/sender/id", json!(14)),
            ("/repository/id", Value::Null),
            ("/repository/full_name", json!("elsewhere/example")),
            ("/ref", json!("refs/heads/feature/example")),
        ] {
            let mut different = event.clone();
            *different.pointer_mut(path).unwrap() = bad;
            assert!(
                config
                    .initial_publication_event("push", &different, repo)
                    .is_none(),
                "{path}"
            );
        }

        let metadata =
            json!({"id":21,"owner":{"id":5},"template_repository":{"id":8},"full_name":repo});
        let activities = json!([
            {"activity_type":"branch_creation","ref":reference,"actor":{"id":13},"id":101,"before":"0".repeat(40),"after":base},
            {"activity_type":"push","ref":reference,"actor":{"id":13},"id":102,"before":base,"after":head}]);
        let root = json!({"sha":base,"parents":[]});
        let commands = vec![
            vec!["api".to_owned(), format!("repos/{repo}")],
            [
                "api",
                "--method",
                "GET",
                "repos/topics/example/activity",
                "-f",
                "ref=refs/heads/main",
                "-f",
                "direction=asc",
                "-f",
                "per_page=2",
            ]
            .map(str::to_owned)
            .to_vec(),
            vec!["api".to_owned(), format!("repos/{repo}/git/commits/{base}")],
        ];
        let resolve = |replies: Vec<Value>| {
            let mut calls = commands.iter().zip(replies);
            let verdict = policy.resolve(
                repo,
                &event,
                &base,
                &head,
                || panic!("first publication has no registration lookup"),
                |_| panic!("first publication has no correction lookup"),
                |args| {
                    let (expected, response) = calls.next().expect("unexpected transport call");
                    assert_eq!(args, expected);
                    Ok(serde_json::to_vec(&response).unwrap())
                },
            );
            assert!(calls.next().is_none());
            verdict
        };
        let accepted = resolve(vec![metadata.clone(), activities.clone(), root.clone()])
            .unwrap()
            .unwrap();
        assert_eq!(accepted["creation_activity"], 101);
        assert_eq!(accepted["publication_activity"], 102);
        for (path, bad) in [
            ("/template_repository/id", json!(9)),
            ("/owner/id", json!(6)),
            ("/id", json!(55)),
        ] {
            let mut other = metadata.clone();
            *other.pointer_mut(path).unwrap() = bad;
            assert_eq!(resolve(vec![other]).unwrap(), None, "{path}");
        }
        for (path, bad) in [
            ("/0/activity_type", json!("push")),
            ("/0/before", json!(head)),
            ("/0/actor/id", json!(14)),
            ("/1/actor/id", json!(14)),
            ("/1/activity_type", json!("pr_merge")),
            ("/1/ref", json!("refs/heads/other")),
            ("/1/after", json!("d".repeat(40))),
            ("/1/before", json!(head)),
        ] {
            let mut other = activities.clone();
            *other.pointer_mut(path).unwrap() = bad;
            assert_eq!(
                resolve(vec![metadata.clone(), other]).unwrap(),
                None,
                "{path}"
            );
        }
        let mut not_root = root.clone();
        not_root["parents"] = json!([{"sha":"d".repeat(40)}]);
        assert!(resolve(vec![metadata.clone(), activities.clone(), not_root]).is_err());
        let registry = "lean/targets.json";
        let next = "f".repeat(40);
        let registration = json!({"activity_type":"push","ref":reference,"actor":{"id":13},"id":103,"before":head,"after":next});
        let extended = InitialPublication {
            registration_path: Some(registry.into()),
            ..policy.clone()
        };
        let second_event = |row: Value, changed: &str, parent: &str| {
            let mut response = activities.clone();
            response.as_array_mut().unwrap().push(row);
            extended.resolve(
                repo,
                &event,
                &head,
                &next,
                || Ok(vec![changed.to_owned()]),
                |_| panic!("registration has no correction lookup"),
                |args| {
                    let value = if args == commands[0] {
                        metadata.clone()
                    } else if args.contains(&"per_page=3".to_owned()) {
                        response.clone()
                    } else if args == ["api", &format!("repos/{repo}/git/commits/{head}")] {
                        json!({"sha":head,"parents":[{"sha":parent}]})
                    } else {
                        assert_eq!(args, commands[2]);
                        root.clone()
                    };
                    Ok(serde_json::to_vec(&value).unwrap())
                },
            )
        };
        let receipt = second_event(registration.clone(), registry, &base)
            .unwrap()
            .unwrap();
        assert_eq!(receipt["registration_activity"], 103);
        assert_eq!(receipt["registration_path"], registry);
        assert!(
            second_event(registration.clone(), "README.md", &base)
                .unwrap()
                .is_none()
        );
        assert!(second_event(registration.clone(), registry, &next).is_err());
        for (path, other) in [
            ("/activity_type", json!("pr_merge")),
            ("/before", json!(base)),
            ("/actor/id", json!(14)),
            ("/after", json!("d".repeat(40))),
        ] {
            let mut mismatch = registration.clone();
            *mismatch.pointer_mut(path).unwrap() = other;
            assert!(
                second_event(mismatch, registry, &base).unwrap().is_none(),
                "{path}"
            );
        }
        let correction = InitialPublication {
            correction_path: Some("problem.json".into()),
            ..extended.clone()
        };
        let prepared = "c".repeat(40);
        let mut update = event.clone();
        update["before"] = json!(prepared);
        update["after"] = json!(next);
        let commit = json!({
            "sha": next, "parents": [{"sha":prepared}], "author":{"id":13,"type":"Bot"},
            "commit":{"verification":{"verified":true,"reason":"valid"}}
        });
        let diff = format!(":100644 100644 {base} {head} M\0problem.json\0");
        let correct = |selection: &InitialPublication, changes: &str, signed: &Value| {
            selection.resolve(
                repo,
                &update,
                &prepared,
                &next,
                || panic!("not the immediate registration push"),
                |args| {
                    assert_eq!(
                        args,
                        [
                            "diff-tree",
                            "--raw",
                            "--no-abbrev",
                            "--no-renames",
                            "-r",
                            "-z",
                            &prepared,
                            &next,
                            "--"
                        ]
                    );
                    Ok(changes.into())
                },
                |args| {
                    let value = if args == commands[0] {
                        &metadata
                    } else if args.contains(&"per_page=3".to_owned()) {
                        &activities
                    } else if args == ["api", &format!("repos/{repo}/commits/{next}")] {
                        signed
                    } else {
                        assert_eq!(args, commands[2]);
                        &root
                    };
                    Ok(serde_json::to_vec(value).unwrap())
                },
            )
        };
        let receipt = correct(&correction, &diff, &commit).unwrap().unwrap();
        assert!(correction.matches_receipt(&receipt, &update));
        assert!(!extended.matches_receipt(&receipt, &update));
        assert!(!correction.matches_receipt(&receipt, &event));
        assert!(correct(&extended, &diff, &commit).unwrap().is_none());
        for changes in [
            diff.replace("problem.json", "README.md"),
            diff.replace("100644", "120000"),
            diff.replace("100644", "100755"),
            diff.replace(" M", " D"),
            diff.replace(" M", " A"),
            format!("{diff}{diff}"),
            String::new(),
        ] {
            assert!(correct(&correction, &changes, &commit).unwrap().is_none());
        }
        for (path, bad) in [
            ("/commit/verification/verified", json!(false)),
            ("/commit/verification/reason", json!("unsigned")),
            ("/author/id", json!(14)),
            ("/author/type", json!("User")),
            ("/sha", json!(head)),
            ("/parents", json!([{"sha":head}])),
            ("/parents", json!([{"sha":prepared},{"sha":head}])),
        ] {
            let mut wrong = commit.clone();
            *wrong.pointer_mut(path).unwrap() = bad;
            assert!(
                correct(&correction, &diff, &wrong).unwrap().is_none(),
                "{path}"
            );
        }
        let failed = policy.resolve(
            repo,
            &event,
            &base,
            &head,
            || panic!("failed metadata before registration lookup"),
            |_| panic!("failed metadata before correction lookup"),
            |_| Err("transport unavailable".into()),
        );
        assert_eq!(failed.unwrap_err(), "transport unavailable");
    }

    #[test]
    fn branch_creation_and_dispatch_keep_a_bare_check_separate_from_delta_units() {
        let mut config = host(false);
        let ordinary = render(&config, SOURCE).unwrap();
        assert!(!ordinary[WORKFLOW].contains("workflow_dispatch:"));
        config.standalone_profile = Some(".chrono-harness/ci/check.json".into());
        assert!(render(&config, SOURCE).is_err());
        config.schema = "chrono-github-units/v2".into();
        config.collection.check_config = ".chrono-harness/config.json".into();
        config.full_contexts = Some(chrono_ci::units::FullContexts {
            collection: ".chrono-harness/state/collection/full.json".into(),
            units: config
                .units
                .iter()
                .map(|(id, unit)| (id.clone(), format!("{}full.json", unit.artifact_directory)))
                .collect(),
            worktree_origin: None,
        });
        let rendered = render(&config, SOURCE).unwrap();
        let (header, standalone) = rendered[WORKFLOW].split_once("  standalone:\n").unwrap();
        assert!(!standalone.contains("retention-days:"));
        let assert_collect = |gated: &str| {
            assert!(!gated.contains("steps.detect.outputs.promotion"));
            assert!(!gated.contains("steps.detect.outputs.standalone"));
            let aggregate = gated.split_once("  aggregate:\n").unwrap().1;
            assert!(aggregate.contains("'check' '--collect'"));
            assert!(
                aggregate.contains("CHRONO_CI_DETECTION: ${{ needs.detect.outputs.detection }}")
            );
        };
        assert_collect(header);
        assert!(standalone.contains("Install registered Chrono components"));
        let mut direct = config.clone();
        direct.job_gating.component_actions.remove("aggregate");
        let direct = render(&direct, SOURCE).unwrap();
        let standalone_direct = direct[WORKFLOW].split_once("  standalone:\n").unwrap().1;
        assert!(!standalone_direct.contains("Install registered Chrono components"));
        for field in ["base", "candidate", "initial"] {
            assert!(header.contains(&format!("      {field}:\n")));
        }
        let event = "github.event_name == 'workflow_dispatch' || (github.event_name == 'push' && github.event.created == true)";
        assert!(header.contains(&format!("&& !({event})")));
        assert!(header.contains("always() && needs.detect.result != 'skipped'"));
        assert!(standalone.contains(&format!("&& ({event})")));
        assert!(standalone.contains("ref: ${{ inputs.candidate || github.sha }}"));
        assert!(standalone.contains("'.chrono-harness/bin/chrono-harness' 'check'\n"));
        let mut reusable = config.clone();
        reusable.collection.workflow_call_only = true;
        reusable.reusable_caller = Some(chrono_ci::units::ReusableCaller {
            workflow: ".github/workflows/verify-files.yml".into(),
            job: "files".into(),
        });
        let called = render(&reusable, SOURCE).unwrap();
        let (automatic, called_standalone) =
            called[WORKFLOW].split_once("  standalone:\n").unwrap();
        let manual_candidate =
            "github.event_name == 'workflow_dispatch' && github.event.inputs.candidate";
        assert!(called_standalone.contains(manual_candidate));
        assert!(!automatic.contains(manual_candidate));
        config.full_contexts.as_mut().unwrap().worktree_origin =
            Some(chrono_ci::units::NativeOriginInputs {
                source: None,
                baseline_unit_originals: Default::default(),
                retained_inputs: ".chrono-harness/state/inputs/retained.json".into(),
                integration_evidence: None,
                initial_publication: None,
                promotions: Default::default(),
            });
        config.job_gating.detector.evidence_directory =
            Some(".chrono-harness/state/detection/".into());
        config.collection.include_hidden_files = true;
        config.collection.push_baselines = vec![chrono_ci::PushBaseline {
            ref_prefix: "refs/heads/integration/".into(),
            base_ref: "refs/heads/dev".into(),
        }];
        let generated = render(&config, SOURCE).unwrap();
        let (header, standalone) = generated[WORKFLOW].split_once("  standalone:\n").unwrap();
        assert_collect(header);
        let branch = " || (github.event_name == 'push' && (startsWith(github.ref, 'refs/heads/integration/')))";
        assert!(header.contains(&format!("&& !({event}{branch})")));
        assert!(standalone.contains(&format!("&& ({event}{branch})")));
        let mut target = config.clone();
        target
            .collection
            .push_branches
            .push("integration/**".into());
        assert!(render(&target, SOURCE).is_ok());
        target
            .collection
            .pull_request_branches
            .push("integration/**".into());
        assert!(render(&target, SOURCE).is_err());
        target.collection.push_baselines.clear();
        let landed = render(&target, SOURCE).unwrap();
        let (header, standalone) = landed[WORKFLOW].split_once("  standalone:\n").unwrap();
        assert_collect(header);
        assert!(header.contains(&format!("&& !({event})")));
        assert!(standalone.contains(&format!("&& ({event})")));
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&landed[WORKFLOW]).unwrap();
        assert_eq!(yaml["jobs"].as_mapping().unwrap().len(), 4);
        config.collection.push_branches = vec!["dev".into(), "main".into()];
        config.collection.pull_request_branches = vec!["dev".into(), "main".into()];
        // Both layers share the managed workflow that owns book-test sharding.
        let mut generated = config.clone();
        generated.generated_template_baseline = true;
        let root_workflow = render(&generated, SOURCE).unwrap();
        generated
            .full_contexts
            .as_mut()
            .unwrap()
            .worktree_origin
            .as_mut()
            .unwrap()
            .initial_publication = Some(chrono_ci::units::InitialPublication {
            owner_id: 1,
            template_id: 2,
            actor_id: 3,
            registration_path: Some("lean/targets.json".into()),
            correction_path: Some("problem.json".into()),
        });
        assert_eq!(root_workflow, render(&generated, SOURCE).unwrap());
        let assert_standalone = |workflow: &str| {
            let gated = workflow.split_once("  standalone:\n").unwrap().0;
            assert!(gated.contains("standalone: ${{ steps.detect.outputs.standalone }}"));
            assert!(!gated.contains("steps.detect.outputs.promotion"));
            let aggregate = gated.split_once("  aggregate:\n").unwrap().1;
            assert!(aggregate.contains(
                "'check' ${{ needs.detect.outputs.standalone == '' && '--collect' || '' }}"
            ));
            assert!(aggregate.contains("CHRONO_CI_DETECTION: ${{ needs.detect.outputs.standalone || needs.detect.outputs.detection }}"));
        };
        assert_standalone(&root_workflow[WORKFLOW]);
        generated.generated_template_baseline = false;
        assert_standalone(&render(&generated, SOURCE).unwrap()[WORKFLOW]);
        generated
            .full_contexts
            .as_mut()
            .unwrap()
            .worktree_origin
            .as_mut()
            .unwrap()
            .promotions
            .insert("main".into(), "dev".into());
        assert_standalone(&render(&generated, SOURCE).unwrap()[WORKFLOW]);
        let promotions = &mut config
            .full_contexts
            .as_mut()
            .unwrap()
            .worktree_origin
            .as_mut()
            .unwrap()
            .promotions;
        promotions.insert("main".into(), "dev".into());
        config.collection.retention_delivery = true;
        let generated = render(&config, SOURCE).unwrap();
        let (gated, standalone) = generated[WORKFLOW].split_once("  standalone:\n").unwrap();
        assert!(gated.contains("promotion: ${{ steps.detect.outputs.promotion }}"));
        let aggregate = gated.split_once("  aggregate:\n").unwrap().1;
        assert!(aggregate.contains("always() && needs.detect.result != 'skipped' }}"));
        assert!(
            aggregate.contains(
                "'check' ${{ needs.detect.outputs.promotion == '' && '--collect' || '' }}"
            )
        );
        assert!(aggregate.contains("CHRONO_CI_DETECTION: ${{ needs.detect.outputs.promotion || needs.detect.outputs.detection }}"));
        assert!(
            aggregate.contains("--delivered-check '.chrono-harness/ci/check.json' --scope 'all'")
        );
        assert!(
            aggregate.contains("--delivered-check '.chrono-harness/config.json' --scope 'collect'")
        );
        assert!(!standalone.contains("needs.detect.outputs.promotion"));
        assert!(standalone.contains("Install registered Chrono components"));
        assert!(!standalone.contains("GH_TOKEN:"));
        config
            .full_contexts
            .as_mut()
            .unwrap()
            .worktree_origin
            .as_mut()
            .unwrap()
            .promotions
            .insert("dev".into(), "dev".into());
        assert!(render(&config, SOURCE).is_err());
    }

    #[test]
    fn generated_root_requires_original_source_publication_tree_and_native_check() {
        use serde_json::{Value, json};
        let mut config = host(false);
        let repo = "books/generated";
        let source = "books/template";
        let candidate = "a".repeat(40);
        let base = "b".repeat(40);
        let tree = "e".repeat(40);
        let zero = "0".repeat(40);
        let template = json!({"id":2,"full_name":source,"default_branch":"main"});
        let destination = json!({"id":1,"full_name":repo,"default_branch":"main","created_at":"2026-12-06T16:59:47Z","template_repository":template});
        let event = json!({"repository":{"id":1,"full_name":repo,"default_branch":"main"},"ref":"refs/heads/main","created":true,"deleted":false,"after":candidate,"before":zero});
        assert!(
            config
                .generated_template_source(repo, &event, &candidate, &tree, |_| panic!("disabled"))
                .unwrap()
                .is_none()
        );
        config.generated_template_baseline = true;
        assert!(render(&config, SOURCE).is_err());
        let birth = json!({"id":10,"ref":"refs/heads/main","timestamp":"2026-12-06T16:59:53Z","activity_type":"branch_creation","before":zero,"after":candidate});
        let tip =
            json!({"id":9,"ref":"refs/heads/main","timestamp":"2026-12-06T16:29:25Z","after":base});
        let run = json!({"id":12,"run_attempt":1,"repository":{"id":2},"head_repository":{"id":2},"event":"push","head_branch":"main","path":WORKFLOW,"status":"completed","conclusion":"success","head_sha":base,"head_commit":{"id":base,"tree_id":tree}});
        let job = json!({"id":14,"run_id":12,"run_attempt":1,"head_sha":base,"name":config.collection.name,"status":"completed","conclusion":"success","steps":[{"name":"Canonical harness check","status":"completed","conclusion":"success"}]});
        let decide = |event: &Value,
                      dest: &Value,
                      births: &[Value],
                      activity: &[Value],
                      runs: &[Value],
                      jobs: &[Value]| {
            let mut requests = 0;
            config.generated_template_source(repo, event, &candidate, &tree, |args| {
                requests += 1;
                let reply = match requests {
                    1 => {
                        assert_eq!(args, ["api", "repositories/1"]);
                        dest.clone()
                    }
                    2 => {
                        assert_eq!(
                            args,
                            [
                                "api",
                                "--method",
                                "GET",
                                "repos/books/generated/activity",
                                "-f",
                                "ref=refs/heads/main",
                                "-f",
                                "direction=desc",
                                "-f",
                                "activity_type=branch_creation",
                                "-f",
                                "per_page=2"
                            ]
                        );
                        json!(births)
                    }
                    3 => {
                        assert_eq!(
                            args,
                            [
                                "api",
                                "--method",
                                "GET",
                                "repos/books/template/activity",
                                "-f",
                                "ref=refs/heads/main",
                                "-f",
                                "direction=desc",
                                "-f",
                                "per_page=100",
                                "--include"
                            ]
                        );
                        return Ok(
                            format!("HTTP/2.0 200 OK\r\n\r\n{}", json!(activity)).into_bytes()
                        );
                    }
                    4 => {
                        assert_eq!(
                            args,
                            [
                                "api",
                                "--method",
                                "GET",
                                "repositories/2/actions/workflows/check.yml/runs",
                                "-f",
                                "event=push",
                                "-f",
                                "branch=main",
                                "-f",
                                &format!("head_sha={base}"),
                                "-f",
                                "per_page=1"
                            ]
                        );
                        json!({"workflow_runs":runs})
                    }
                    5 => {
                        assert_eq!(
                            args,
                            [
                                "api",
                                "repositories/2/actions/runs/12/attempts/1/jobs?per_page=100",
                                "--paginate",
                                "--slurp"
                            ]
                        );
                        json!([{"jobs":jobs}])
                    }
                    _ => panic!("unexpected GitHub request"),
                };
                Ok(reply.to_string().into_bytes())
            })
        };
        let births = std::slice::from_ref(&birth);
        let prior = std::slice::from_ref(&tip);
        let runs = std::slice::from_ref(&run);
        let jobs = std::slice::from_ref(&job);
        let proof = decide(&event, &destination, births, prior, runs, jobs)
            .unwrap()
            .unwrap();
        assert_eq!(
            proof,
            json!({"repository_id":1,"created_at":"2026-12-06T16:59:47Z","source_repository_id":2,"source_repository":source,"source_branch":"main","source_commit":base,"tree":tree,"workflow":WORKFLOW,"run":12,"attempt":1,"job":14,"publication":10,"source_activity":9})
        );
        for (field, value) in [
            ("created", json!(false)),
            ("deleted", json!(true)),
            ("ref", json!("refs/heads/other")),
            ("before", json!(base)),
        ] {
            let mut other = event.clone();
            other[field] = value;
            assert!(
                config
                    .generated_template_source(repo, &other, &candidate, &tree, |_| panic!(
                        "unrelated event"
                    ))
                    .unwrap()
                    .is_none()
            );
        }
        let mut no_template = destination.clone();
        no_template["template_repository"] = Value::Null;
        assert!(
            decide(&event, &no_template, &[], &[], &[], &[])
                .unwrap()
                .is_none()
        );
        assert!(
            decide(
                &event,
                &destination,
                &[birth.clone(), birth.clone()],
                prior,
                runs,
                jobs
            )
            .unwrap()
            .is_none()
        );
        let mut ambiguous = tip.clone();
        ambiguous["timestamp"] = json!("2026-12-06T16:59:50Z");
        assert!(decide(&event, &destination, births, &[ambiguous], runs, jobs).is_err());
        assert!(
            decide(&event, &destination, births, prior, &[], &[])
                .unwrap()
                .is_none()
        );
        for (pointer, value) in [
            ("/head_commit/tree_id", json!(candidate)),
            ("/head_repository/id", json!(1)),
            ("/head_sha", json!(candidate)),
            ("/event", json!("pull_request")),
            ("/conclusion", json!("failure")),
        ] {
            let mut wrong = run.clone();
            *wrong.pointer_mut(pointer).unwrap() = value;
            assert!(
                decide(&event, &destination, births, prior, &[wrong], &[])
                    .unwrap()
                    .is_none()
            );
        }
        for (pointer, value) in [
            ("/steps/0/conclusion", json!("skipped")),
            ("/steps/0/name", json!("Set up job")),
            ("/run_attempt", json!(2)),
            ("/name", json!("wrong job")),
        ] {
            let mut wrong = job.clone();
            *wrong.pointer_mut(pointer).unwrap() = value;
            assert!(
                decide(&event, &destination, births, prior, runs, &[wrong])
                    .unwrap()
                    .is_none()
            );
        }
    }

    #[test]
    fn promotion_checks_complete_ranges_and_keeps_regular_delivery_receipts() {
        use serde_json::{Value, json};
        let repo = "example/host";
        let base = "a".repeat(40);
        let dev_head = "b".repeat(40);
        let after = "c".repeat(40);
        let parent = "d".repeat(40);
        let branch = |name: &str| json!({"repo":{"full_name":repo},"ref":name});
        let mut config = host(false);
        config.full_contexts = Some(chrono_ci::units::FullContexts {
            collection: ".chrono-harness/state/collection/full.json".into(),
            units: Default::default(),
            worktree_origin: Some(chrono_ci::units::NativeOriginInputs {
                source: None,
                baseline_unit_originals: Default::default(),
                retained_inputs: ".chrono-harness/state/inputs/retained.json".into(),
                integration_evidence: None,
                initial_publication: None,
                promotions: [("main".into(), "dev".into())].into(),
            }),
        });
        let push = json!({"repository":{"full_name":repo},"ref":"refs/heads/main","created":false,"deleted":false});
        let mut pr = json!({"head":branch("dev"),"base":branch("main"),"number":8});
        pr["head"]["sha"] = json!(dev_head);
        let event = |pull: &Value| json!({"repository":{"full_name":repo},"pull_request":pull});
        let runs = |head: &str| {
            format!(
                "repos/{repo}/actions/workflows/check.yml/runs?branch=dev&event=push&head_sha={head}&per_page=100"
            )
        };
        let jobs = format!("repos/{repo}/actions/runs/38/jobs?filter=all&per_page=100");
        let pulls = format!("repos/{repo}/commits/{after}/pulls?per_page=100");
        let successful_run = |head: &str| {
            json!({"id":38,"run_attempt":1,"repository":{"full_name":repo},"head_repository":{"full_name":repo},
            "head_sha":head,"head_branch":"dev","path":WORKFLOW,"event":"push","status":"completed","conclusion":"success"})
        };
        let success_job = |head: &str| json!({"id":302,"name":config.collection.name,"run_id":38,"run_attempt":1,"head_sha":head,"status":"completed","conclusion":"success"});
        let empty = json!([{"total_count":0,"workflow_runs":[]}]);
        let page = |run: Value| json!([{"total_count":1,"workflow_runs":[run]}]);
        let job_page = |row: Value| json!([{"jobs":[row]}]);
        let decide = |event: &str,
                      payload: &Value,
                      parents: &[String],
                      answers: Vec<(String, bool, Value)>| {
            let mut answers = answers.into_iter();
            let result = config.promotion_source(
                event,
                payload,
                repo,
                &base,
                &after,
                parents,
                |endpoint, paginate| {
                    let (expected, pages, response) =
                        answers.next().expect("unexpected GitHub request");
                    assert_eq!((endpoint, paginate), (expected.as_str(), pages));
                    Ok(response)
                },
            );
            assert!(answers.next().is_none());
            result
        };
        let accepted = |head: &str| {
            vec![
                (runs(head), true, page(successful_run(head))),
                (jobs.clone(), true, job_page(success_job(head))),
            ]
        };
        let parents = [base.clone(), dev_head.clone()];
        let different_parents = [parent.clone(), dev_head.clone()];
        let range = decide("push", &push, &different_parents, accepted(&after))
            .unwrap()
            .unwrap();
        assert_eq!(range["kind"], "fast_forward");
        assert_eq!(range["development"]["head"], after);
        assert_eq!(range["development"]["aggregate_job"], 302);
        let pull = decide("pull_request", &event(&pr), &parents, accepted(&dev_head))
            .unwrap()
            .unwrap();
        assert_eq!(pull["kind"], "pull_request");
        assert!(decide("pull_request", &event(&pr), &different_parents, vec![]).is_err());
        assert!(
            decide(
                "push",
                &push,
                &different_parents,
                vec![(runs(&after), true, empty.clone())]
            )
            .is_err()
        );
        let mut merged = pr.clone();
        merged["merged_at"] = json!("2026-12-03T01:00:00Z");
        merged["merge_commit_sha"] = json!(after);
        let merge_query = |pull: &Value| {
            vec![
                (runs(&after), true, empty.clone()),
                (pulls.clone(), true, json!([[], [pull]])),
            ]
        };
        let mut merge = merge_query(&merged);
        merge.extend(accepted(&dev_head));
        assert_eq!(
            decide("push", &push, &parents, merge).unwrap().unwrap()["kind"],
            "delivery_merge"
        );
        merged["head"]["ref"] = json!("delivery/8");
        assert_eq!(
            decide("push", &push, &parents, merge_query(&merged)).unwrap(),
            None
        );
        let mut foreign = pr.clone();
        foreign["head"]["repo"]["full_name"] = json!("another/host");
        assert!(decide("pull_request", &event(&foreign), &parents, vec![]).is_err());
        // The first success wins, but the whole response still has to be complete.
        let mut other = successful_run(&after);
        other["id"] = json!(47);
        let first = successful_run(&after);
        let two = json!([
            {"total_count":3,"workflow_runs":[first,other]},
            {"total_count":3,"workflow_runs":[]},
            {"total_count":3,"workflow_runs":[other]}
        ]);
        let accepted_first = decide(
            "push",
            &push,
            &different_parents,
            vec![
                (runs(&after), true, two.clone()),
                (jobs.clone(), true, job_page(success_job(&after))),
            ],
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            accepted_first,
            json!({
                "kind":"fast_forward","development":{"branch":"dev","head":after,
                "run":38,"attempt":1,"workflow":WORKFLOW,"aggregate_job":302}
            })
        );
        let mut invalid = two.clone();
        invalid[0]["workflow_runs"][0]["head_sha"] = json!(dev_head);
        let mut changed = invalid.clone();
        changed[2]["total_count"] = json!(4);
        let mut missing = changed.clone();
        missing[2]["workflow_runs"] = json!(false);
        for (pages, error) in [
            (missing, "promotion source workflow runs missing"),
            (changed, "inconsistent promotion source workflow count"),
            (
                invalid,
                "accepted promotion source differs from declared development check",
            ),
            (json!([]), "promotion source workflow pages missing"),
            (json!([{}]), "promotion source workflow count missing"),
            (
                json!([{"total_count":1,"workflow_runs":[]}]),
                "incomplete promotion source workflow runs",
            ),
        ] {
            assert_eq!(
                decide("push", &push, &parents, vec![(runs(&after), true, pages)]).unwrap_err(),
                error
            );
        }
        for (id, attempt, error) in [
            (0, 0, "development run ID missing"),
            (38, 0, "development attempt missing"),
        ] {
            let mut run = first.clone();
            run["id"] = json!(id);
            run["run_attempt"] = json!(attempt);
            assert_eq!(
                decide(
                    "push",
                    &push,
                    &parents,
                    vec![(runs(&after), true, page(run))]
                )
                .unwrap_err(),
                error
            );
        }
        // Exact parents and the matched pull's own number must survive the handoff.
        assert_eq!(pull["pull"], 8);
        assert_eq!(pull["development"]["head"], dev_head);
        let mut promoted = merged.clone();
        promoted["head"]["ref"] = json!("dev");
        promoted["number"] = json!(74);
        let mut query = merge_query(&promoted);
        query.extend(accepted(&dev_head));
        assert_eq!(
            decide("push", &push, &parents, query).unwrap().unwrap(),
            json!({
                "kind":"delivery_merge","pull":74,"development":pull["development"]
            })
        );
        let mut foreign_delivery = promoted.clone();
        foreign_delivery["head"]["repo"]["full_name"] = json!("another/host");
        assert_eq!(
            decide("push", &push, &parents, merge_query(&foreign_delivery)).unwrap(),
            None
        );
        let mut malformed = promoted.clone();
        malformed["number"] = json!(0);
        for (items, error) in [
            (
                json!([[promoted], [], [promoted]]),
                "delivery merge needs one matching merged pull request",
            ),
            (
                json!([[promoted], [malformed], null]),
                "invalid landed pull request identity",
            ),
            (
                json!([[promoted], null, [malformed]]),
                "invalid delivery pull request page",
            ),
        ] {
            assert_eq!(
                decide(
                    "push",
                    &push,
                    &parents,
                    vec![
                        (runs(&after), true, empty.clone()),
                        (pulls.clone(), true, items)
                    ]
                )
                .unwrap_err(),
                error
            );
        }
        let mut no_source = merge_query(&promoted);
        no_source.push((runs(&dev_head), true, empty.clone()));
        assert_eq!(
            decide("push", &push, &parents, no_source).unwrap_err(),
            "delivery merge source has no successful development check"
        );
        assert_eq!(
            decide(
                "pull_request",
                &event(&pr),
                &parents,
                vec![(runs(&dev_head), true, empty.clone())]
            )
            .unwrap_err(),
            "promotion PR source has no successful development check"
        );
        let mut calls = [runs(&after), pulls.clone()].into_iter();
        let error = config
            .promotion_source(
                "push",
                &push,
                repo,
                &base,
                &after,
                &parents,
                |endpoint, paginate| {
                    assert_eq!(endpoint, calls.next().unwrap());
                    assert!(paginate);
                    if endpoint == pulls {
                        Err("pull lookup failed".into())
                    } else {
                        Ok(empty.clone())
                    }
                },
            )
            .unwrap_err();
        assert_eq!(error, "pull lookup failed");
        assert_eq!(calls.next(), None);
        let mut named = config.clone();
        named.job_gating.aggregate_name_by_event = true;
        let mut rerun = first.clone();
        rerun["run_attempt"] = json!(2);
        let mut later = success_job(&after);
        later["name"] = json!(format!("{} / push", config.collection.name));
        later["run_attempt"] = json!(2);
        later["id"] = json!(304);
        let responses = json!([{"jobs":[success_job(&after)]},{"jobs":[later]}]);
        let mut calls = [(runs(&after), page(rerun)), (jobs.clone(), responses)].into_iter();
        let result = named
            .promotion_source(
                "push",
                &push,
                repo,
                &base,
                &after,
                &parents,
                |endpoint, paginate| {
                    let (path, doc) = calls.next().unwrap();
                    assert_eq!(endpoint, path);
                    assert!(paginate);
                    Ok(doc)
                },
            )
            .unwrap()
            .unwrap();
        assert!(calls.next().is_none());
        assert_eq!(result["development"]["attempt"], 2);
        assert_eq!(result["development"]["aggregate_job"], 304);
        let mut failed = successful_run(&after);
        failed["conclusion"] = json!("failure");
        let prior_success = json!([
            {"total_count":2,"workflow_runs":[failed.clone()]},
            {"total_count":2,"workflow_runs":[successful_run(&after)]}
        ]);
        let result = decide(
            "push",
            &push,
            &different_parents,
            vec![
                (runs(&after), true, prior_success),
                (jobs.clone(), true, job_page(success_job(&after))),
            ],
        )
        .unwrap()
        .unwrap();
        assert_eq!(result["development"]["run"], 38);
        for observed in [
            page(failed),
            json!([{"total_count":2,"workflow_runs":[successful_run(&after)]}]),
        ] {
            assert!(
                decide(
                    "push",
                    &push,
                    &different_parents,
                    vec![(runs(&after), true, observed)],
                )
                .is_err()
            );
        }
        let mut forged = successful_run(&after);
        forged["head_repository"]["full_name"] = json!("another/host");
        assert!(
            decide(
                "push",
                &push,
                &parents,
                vec![(runs(&after), true, page(forged))]
            )
            .is_err()
        );
        let mut skipped = success_job(&after);
        skipped["conclusion"] = json!("skipped");
        assert!(
            decide(
                "push",
                &push,
                &parents,
                vec![
                    (runs(&after), true, page(successful_run(&after))),
                    (jobs, true, job_page(skipped))
                ]
            )
            .is_err()
        );
    }

    #[test]
    fn reusable_check_runs_once_under_its_caller_and_keeps_the_same_job() {
        let config = host(false);
        let ordinary = chrono_ci::render(&config.collection, SOURCE).unwrap();
        let mut json = serde_json::to_value(config).unwrap();
        json["collection"]["workflow_call_only"] = true.into();
        let reusable: Config = serde_json::from_value(json.clone()).unwrap();
        let rendered = chrono_ci::render(&reusable.collection, SOURCE).unwrap();
        let (header, jobs) = rendered.split_once("jobs:\n").unwrap();
        assert!(header.contains("on:\n  workflow_call:\npermissions:\n  contents: read\n"));
        assert!(!header.contains("  push:") && !header.contains("  pull_request:"));
        assert!(!header.contains("workflow_dispatch:"));
        assert_eq!(
            jobs,
            ordinary.split_once("jobs:\n").unwrap().1.replace(
                "inputs.candidate || github.sha",
                "github.event_name == 'workflow_dispatch' && github.event.inputs.candidate || github.sha"
            )
        );
        assert!(
            render(&reusable, SOURCE)
                .unwrap_err()
                .contains("workflow_call_only")
        );
        json["reusable_caller"] = serde_json::json!({
            "workflow": ".github/workflows/verify-files.yml", "job": "files"
        });
        let caller: Config = serde_json::from_value(json.clone()).unwrap();
        assert_eq!(caller.run_workflow(), ".github/workflows/verify-files.yml");
        assert_eq!(
            caller.run_job_name("Detect registered DELTA"),
            "files / Detect registered DELTA"
        );
        assert_eq!(host(false).run_job_name("Copier"), "Copier");
        let nested = render(&caller, SOURCE).unwrap();
        let direct = render(&host(false), SOURCE).unwrap();
        let (header, jobs) = nested[WORKFLOW].split_once("jobs:\n").unwrap();
        assert!(
            header.contains(
                "on:\n  workflow_call:\npermissions:\n  contents: read\n  actions: read\n"
            )
        );
        assert!(!header.contains("  push:") && !header.contains("  pull_request:"));
        assert_eq!(jobs, direct[WORKFLOW].split_once("jobs:\n").unwrap().1);
        json["collection"]["workflow_call_only"] = false.into();
        let direct_with_caller: Config = serde_json::from_value(json).unwrap();
        assert!(render(&direct_with_caller, SOURCE).is_err());
    }

    #[test]
    fn official_lock_changes_only_action_references_and_requires_its_single_source() {
        let pins = render_from(&host(false), SOURCE, |_| panic!("direct SHA read a lock")).unwrap();
        let config = host(true);
        let output = render_from(&config, SOURCE, |path| {
            assert_eq!(path, LOCK_PATH);
            Ok(LOCK.as_bytes().to_vec())
        })
        .unwrap();
        assert_eq!(
            output[WORKFLOW],
            pins[WORKFLOW]
                .replace(CHECKOUT, "actions/checkout@v4.4.0")
                .replace(UPLOAD, "actions/upload-artifact@v4.6.2")
        );
        assert!(render(&config, SOURCE).is_err());
        assert!(
            render_from(&config, SOURCE, |_| Err("missing fixed blob".into()))
                .unwrap_err()
                .contains("missing fixed blob")
        );
        let mut mixed = config;
        mixed.collection.checkout_action = CHECKOUT.into();
        assert!(render_from(&mixed, SOURCE, |_| panic!("duplicate authority")).is_err());
        mixed.collection.checkout_action.clear();
        mixed.actions_lock = Some(".github/other.lock".into());
        assert!(render_from(&mixed, SOURCE, |_| panic!("wrong lock source")).is_err());
    }

    #[test]
    fn invalid_checkout_precedes_invalid_upload() {
        let config = host(true);
        let both = LOCK.replace("197814629", "1").replace("192625955", "2");
        let invalid = |contents: &str| {
            render_from(&config, SOURCE, |_| Ok(contents.as_bytes().to_vec())).unwrap_err()
        };
        let first = invalid(&both);
        assert!(first.ends_with("for actions/checkout@v4.4.0"), "{first}");
        let upload = invalid(&LOCK.replace("192625955", "2"));
        assert!(
            upload.ends_with("for actions/upload-artifact@v4.6.2"),
            "{upload}"
        );
    }

    #[test]
    fn fixed_projection_consumes_answers_then_the_named_lock() {
        use std::cell::RefCell;

        const ANSWERS: &str = ".chrono-harness/template-answers.yml";
        let mut config = host(true);
        config.collection.push_branches = vec!["dev".into(), ":default".into()];
        config.collection.pull_request_branches = vec![":default".into()];
        config.template_branch_binding = Some(chrono_ci::units::TemplateBranchBinding {
            answers: ANSWERS.into(),
            template_repository: "org/template".into(),
        });

        let reads = RefCell::new(Vec::new());
        let refused = render_from(&config, SOURCE, |path| {
            reads.borrow_mut().push(path.to_owned());
            if path == ANSWERS {
                Err("original answers read failure".into())
            } else {
                panic!("lock read after answers failure: {path}")
            }
        });
        assert_eq!(refused.unwrap_err(), "original answers read failure");
        assert_eq!(reads.take(), [ANSWERS]);

        // Both workflow keys resolve to valid, different actions.
        let alternate = LOCK
            .replace(WORKFLOW, ".github/workflows/alternate.yml")
            .replace("v4.4.0", "v4.4.1")
            .replace("v4.6.2", "v4.6.3");
        let lock = LOCK.replace(
            "dependencies:\n",
            &format!(
                "{}dependencies:\n",
                alternate
                    .split("workflows:\n")
                    .nth(1)
                    .unwrap()
                    .split("dependencies:")
                    .next()
                    .unwrap()
            ),
        );
        let dependencies = alternate.split_once("dependencies:\n").unwrap().1;
        let lock = format!("{lock}{dependencies}");
        let render_bound = |config: &Config| {
            render_from(config, SOURCE, |path| {
                reads.borrow_mut().push(path.to_owned());
                match path {
                    ANSWERS => Ok(b"repository: org/consumer\ndev_branch: 'Release+1'\n".to_vec()),
                    LOCK_PATH => Ok(lock.as_bytes().to_vec()),
                    _ => panic!("unexpected input {path}"),
                }
            })
        };
        let output = render_bound(&config).unwrap();
        assert_eq!(reads.take(), [ANSWERS, LOCK_PATH]);
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&output[WORKFLOW]).unwrap();
        assert_eq!(yaml["on"]["push"]["branches"][0], "dev");
        assert_eq!(yaml["on"]["push"]["branches"][1], "Release\\+1");
        assert_eq!(yaml["on"]["pull_request"]["branches"][0], "Release\\+1");
        assert!(yaml["on"].get("workflow_dispatch").is_none());
        assert_eq!(yaml["permissions"]["actions"], "read");
        let detect = yaml["jobs"]["detect"]["steps"].as_sequence().unwrap();
        assert!(
            detect
                .iter()
                .any(|step| step["uses"] == "actions/checkout@v4.4.0")
        );
        let aggregate = yaml["jobs"]["aggregate"]["steps"].as_sequence().unwrap();
        assert!(
            aggregate
                .iter()
                .any(|step| step["uses"] == "actions/upload-artifact@v4.6.2")
        );
        assert!(!output[WORKFLOW].contains("actions/checkout@v4.4.1"));
        assert!(!output[WORKFLOW].contains("actions/upload-artifact@v4.6.3"));
        let checkout = aggregate
            .iter()
            .find(|step| step["name"] == "Check out exact candidate")
            .unwrap();
        assert_eq!(checkout["with"]["ref"], "${{ github.sha }}");
        let core = aggregate
            .iter()
            .find(|step| step["name"] == "Canonical harness check")
            .unwrap();
        assert_eq!(core["env"]["GH_TOKEN"], "${{ github.token }}");
        assert!(
            core["run"]
                .as_str()
                .unwrap()
                .contains("'check' '--collect'")
        );

        config.collection.workflow_call_only = true;
        config.reusable_caller = Some(chrono_ci::units::ReusableCaller {
            workflow: ".github/workflows/caller.yml".into(),
            job: "files".into(),
        });
        let output = render_bound(&config).unwrap();
        assert_eq!(reads.take(), [ANSWERS, LOCK_PATH]);
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&output[WORKFLOW]).unwrap();
        assert!(yaml["on"].get("workflow_call").is_some());
        assert!(yaml["on"].get("push").is_none());
        assert!(yaml["on"].get("pull_request").is_none());
        assert_eq!(yaml["permissions"]["actions"], "read");
        assert!(output[WORKFLOW].contains("actions/checkout@v4.4.0"));
        assert!(output[WORKFLOW].contains("actions/upload-artifact@v4.6.2"));

        config.template_branch_binding = None;
        let unbound = render_bound(&config).unwrap();
        assert_eq!(reads.take(), [LOCK_PATH]);
        assert!(unbound[WORKFLOW].contains("github.event.repository.default_branch"));
        assert!(!output[WORKFLOW].contains("github.event.repository.default_branch"));
        assert!(unbound[WORKFLOW].contains("actions/checkout@v4.4.0"));
    }

    #[test]
    fn standalone_projection_distinguishes_push_and_pull_guards() {
        let mut config = host(false).collection;
        config.push_branches = vec![":default".into(), "O'Neil".into(), "dev".into()];
        config.pull_request_branches = vec!["review".into(), ":default".into()];
        config.include_hidden_files = true;
        let direct = chrono_ci::render(&config, SOURCE).unwrap();
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&direct).unwrap();
        assert_eq!(yaml["on"]["push"]["branches"][0], "**");
        assert_eq!(yaml["on"]["pull_request"]["branches"][0], "**");
        assert_eq!(
            yaml["on"]["workflow_dispatch"]["inputs"]["candidate"]["required"],
            true
        );
        assert_eq!(yaml["permissions"]["contents"], "read");
        assert!(yaml["permissions"].get("actions").is_none());
        assert_eq!(
            yaml["jobs"]["check"]["if"],
            "${{ github.event.deleted != true && (github.event_name != 'push' || github.ref_name == github.event.repository.default_branch || github.ref_name == 'O''Neil' || github.ref_name == 'dev') && (github.event_name != 'pull_request' || github.base_ref == 'review' || github.base_ref == github.event.repository.default_branch) }}"
        );
        assert_eq!(
            yaml["jobs"]["check"]["steps"][0]["with"]["ref"],
            "${{ inputs.candidate || github.sha }}"
        );
        let steps = yaml["jobs"]["check"]["steps"].as_sequence().unwrap();
        assert_eq!(steps.last().unwrap()["with"]["include-hidden-files"], true);
    }

    #[test]
    fn inventory_and_baselines_keep_their_first_error() {
        use serde_json::json;

        let mut config = host(false).collection;
        config.initial_inventory = Some(
            serde_json::from_value(json!({
                "path":".chrono-harness/ci/../output.json",
                "profile":{"schema":"unsupported","host_config":".chrono-harness/config.json",
                    "judges":[{"id":"inventory","executable":"bin/inventory","argv":[],
                        "selector":"every-initial","after":[],"modes":["inventory"]}],
                    "timeout_seconds":1,"stdout_limit_bytes":1}
            }))
            .unwrap(),
        );
        config.bootstrap = vec!["line\rbreak".into()];
        let reject = |c: &chrono_ci::Config| chrono_ci::render(c, SOURCE).unwrap_err();
        assert_eq!(
            reject(&config),
            "invalid relative path: \".chrono-harness/ci/../output.json\""
        );
        config.initial_inventory.as_mut().unwrap().path = config.check_config.clone();
        assert_eq!(reject(&config), "invalid initial profile/config/limits");
        let inventory = config.initial_inventory.as_mut().unwrap();
        inventory.profile.schema = "chrono-initial-check/v2".into();
        assert_eq!(
            reject(&config),
            "initial inventory output must have separate CI-owned path"
        );
        config.initial_inventory = None;
        config.push_baselines = vec![
            chrono_ci::PushBaseline {
                ref_prefix: "refs/heads/development/".into(),
                base_ref: "refs/heads/main".into(),
            },
            chrono_ci::PushBaseline {
                ref_prefix: "refs/heads/development/sub/".into(),
                base_ref: "refs/heads/development/sub/parent".into(),
            },
        ];
        assert_eq!(reject(&config), "missing/invalid CI settings");
        config.bootstrap = vec!["bootstrap".into()];
        assert_eq!(
            reject(&config),
            "invalid push baseline: literal branch prefix and separate baseline ref required"
        );
        config.push_baselines[1].base_ref = "refs/heads/dev".into();
        assert_eq!(
            reject(&config),
            "ambiguous overlapping push baseline prefixes"
        );
        config.push_baselines[1].ref_prefix = "refs/heads/Development/sub/".into();
        assert!(chrono_ci::render(&config, SOURCE).is_ok());
        config.push_baselines.clear();
        config.pull_request_branches = vec![":default".into(), "\u{85}".into()];
        assert_eq!(
            reject(&config),
            "default branch selection takes literal additional branch names"
        );
    }

    #[test]
    fn template_reads_one_bound_answer_before_the_action_lock() {
        use std::cell::RefCell;

        const ANSWERS: &str = ".chrono-harness/ci/bound-answers.yml";
        let mut config = host(true);
        config.template_branch_binding = Some(chrono_ci::units::TemplateBranchBinding {
            answers: ANSWERS.into(),
            template_repository: "org/template".into(),
        });
        config.collection.push_branches = vec![
            "HEADS".into(),
            ":default".into(),
            "Trunk".into(),
            "HEADS".into(),
        ];
        config.collection.pull_request_branches = vec!["review".into(), ":default".into()];
        let reads = RefCell::new(Vec::new());
        let render = |config: &Config, source: &str, answers: &[u8]| {
            render_from(config, source, |path| {
                reads.borrow_mut().push(path.to_owned());
                match path {
                    ANSWERS => Ok(answers.to_vec()),
                    LOCK_PATH => Ok(LOCK.as_bytes().to_vec()),
                    _ => panic!("read outside registered inputs: {path}"),
                }
            })
        };
        let malformed = render(&config, SOURCE, b"repository: [").unwrap_err();
        assert!(
            malformed.starts_with(&format!("{ANSWERS}: ")),
            "{malformed}"
        );
        assert_eq!(reads.take(), [ANSWERS]);
        let unusable = b"repository: org/consumer\ndev_branch: 'not a branch'\n";
        assert_eq!(
            render(&config, SOURCE, unusable).unwrap_err(),
            "template answers require a bound repository and valid default branch"
        );
        assert_eq!(reads.take(), [ANSWERS]);

        let good = b"repository: org/consumer\ndev_branch: Trunk\n";
        let projected = render(&config, SOURCE, good).unwrap();
        assert_eq!(reads.take(), [ANSWERS, LOCK_PATH]);
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&projected[WORKFLOW]).unwrap();
        assert_eq!(
            yaml["on"]["push"]["branches"],
            serde_yaml_ng::to_value(["HEADS", "Trunk"]).unwrap()
        );
        assert_eq!(
            yaml["on"]["pull_request"]["branches"],
            serde_yaml_ng::to_value(["review", "Trunk"]).unwrap()
        );

        for (repo, branch) in [
            ("''", "Trunk"),
            ("org/consumer", "''"),
            ("org/consumer", "'x~y'"),
            ("org/consumer", "'x^y'"),
            ("org/consumer", "'x:y'"),
            ("org/consumer", "'x?y'"),
            ("org/consumer", "'x*y'"),
            ("org/consumer", "'x[y'"),
            ("org/consumer", "'x\\y'"),
            ("org/consumer", "\"x\\u0085y\""),
            ("org/consumer", "'x..y'"),
            ("org/consumer", "'x@{y'"),
        ] {
            let answers = format!("repository: {repo}\ndev_branch: {branch}\n");
            assert_eq!(
                render(&config, SOURCE, answers.as_bytes()).unwrap_err(),
                "template answers require a bound repository and valid default branch",
                "{repo} {branch}"
            );
            assert_eq!(reads.take(), [ANSWERS], "{repo} {branch}");
        }
        let same = b"repository: Org/Template\ndev_branch: \"x\\u0085y\"\n";
        let unprojected = render(&config, SOURCE, same).unwrap();
        assert_eq!(reads.take(), [ANSWERS, LOCK_PATH]);
        assert!(unprojected[WORKFLOW].contains("github.event.repository.default_branch"));
        let refused_lock = render_from(&config, SOURCE, |path| {
            reads.borrow_mut().push(path.to_owned());
            match path {
                ANSWERS => Ok(same.to_vec()),
                LOCK_PATH => Err("registered lock unavailable".to_owned()),
                _ => panic!("read outside registered inputs: {path}"),
            }
        });
        assert_eq!(refused_lock.unwrap_err(), "registered lock unavailable");
        assert_eq!(reads.take(), [ANSWERS, LOCK_PATH]);

        config
            .template_branch_binding
            .as_mut()
            .unwrap()
            .template_repository = "org/Ä".into();
        let different = "repository: Org/ä\ndev_branch: '!x.y@q{+]'\n";
        let output = render(&config, SOURCE, different.as_bytes()).unwrap();
        assert_eq!(reads.take(), [ANSWERS, LOCK_PATH]);
        let yaml: serde_yaml_ng::Value = serde_yaml_ng::from_str(&output[WORKFLOW]).unwrap();
        assert_eq!(
            yaml["on"]["push"]["branches"],
            serde_yaml_ng::to_value(["HEADS", r"\!x.y@q{\+\]", "Trunk"]).unwrap()
        );
        assert_eq!(
            yaml["on"]["pull_request"]["branches"],
            serde_yaml_ng::to_value(["review", r"\!x.y@q{\+\]"]).unwrap()
        );

        config
            .template_branch_binding
            .as_mut()
            .unwrap()
            .template_repository = "org/".into();
        assert_eq!(
            render(&config, SOURCE, good).unwrap_err(),
            "template branch binding requires the template owner/repository"
        );
        assert!(reads.take().is_empty());
        assert_eq!(
            render(&config, ".chrono-harness/ci-other/units.json", good).unwrap_err(),
            "unit source must belong to host CI configuration"
        );
        assert!(reads.take().is_empty());
    }

    #[test]
    fn units_reject_jobs_before_literal_collection_outputs() {
        let mut config = host(true);
        config.gather.manifest_path = config.gather.report_path.clone();
        config.gather.download_directory = ".chrono-harness/state/collection/downloads".into();
        config.units.get_mut("ci").unwrap().name = config.collection.name.clone();
        let reject = |c: &Config| {
            render_from(c, SOURCE, |_| panic!("read despite invalid policy")).unwrap_err()
        };
        assert_eq!(reject(&config), "unit job name/context collision");
        config.units.get_mut("ci").unwrap().name = "CI".into();
        assert_eq!(
            reject(&config),
            "collection output collision or outside uploaded artifact directory"
        );
        config.gather.manifest_path = ".chrono-harness/state/collection/manifest.json".into();
        assert_eq!(reject(&config), "download_directory must end /");
        config.gather.download_directory = ".chrono-harness/state/collection/".into();
        assert_eq!(
            reject(&config),
            "download directory overlaps context/collection outputs"
        );
    }

    #[test]
    fn workflow_validation_keeps_the_original_first_error() {
        let mut config = host(false);
        config.collection.facts_config = Some(config.collection.context_path.clone());
        config
            .collection
            .pull_request_branches
            .push("integration/**".into());
        assert_eq!(
            chrono_ci::render(&config.collection, SOURCE).unwrap_err(),
            "facts_config must name a separate host policy input"
        );
        config.collection.facts_config = Some(".chrono-harness/config.json".into());
        assert_eq!(
            chrono_ci::render(&config.collection, SOURCE).unwrap_err(),
            "integration/** PR targets require an integration/** push filter"
        );

        let mut config = host(true);
        config.collection.workflow_call_only = true;
        config.gather.manifest_path = ".chrono-harness/state/../bad".into();
        let fail = |c: &Config| {
            render_from(c, SOURCE, |_| panic!("read despite invalid policy")).unwrap_err()
        };
        assert_eq!(
            fail(&config),
            "unit workflow_call_only and reusable_caller must be configured together"
        );
        config.collection.workflow_call_only = false;
        assert_eq!(
            fail(&config),
            "invalid relative path: \".chrono-harness/state/../bad\""
        );
        config.gather.manifest_path = ".chrono-harness/state-other/bad".into();
        assert_eq!(
            fail(&config),
            "unit reports and collection manifests must reside in .chrono-harness/state/"
        );
        config.gather.manifest_path = ".chrono-harness/state/collection/manifest.json".into();
        assert!(
            render_from(&config, SOURCE, |path| {
                assert_eq!(path, LOCK_PATH);
                Ok(LOCK.as_bytes().to_vec())
            })
            .is_ok()
        );
    }

    #[test]
    fn missing_ambiguous_or_substituted_workflow_dependencies_fail() {
        let config = host(true);
        let malformed = [
            LOCK.replace("v0.0.3", "v0.0.4"),
            LOCK.replace(WORKFLOW, ".github/workflows/other.yml"),
            LOCK.replace("        - 'actions/checkout@v4.4.0'\n", ""),
            LOCK.replace(
                "        - 'actions/checkout@v4.4.0'",
                "        - 'actions/checkout@v4.4.0'\n        - 'actions/checkout@v5'",
            ),
            LOCK.replace("actions/checkout@", "my-org/checkout@"),
            LOCK.replace(
                "    'actions/checkout@v4.4.0':",
                "    'actions/checkout@v5.0.0':",
            ),
            LOCK.replace("ref: 'v4.4.0'", "ref: 'v4.3.0'"),
            LOCK.replace(
                "ref: 'v4.4.0'",
                "ref: 'v4.4.0'\n        hostname: 'outside.ghe.com'",
            ),
            LOCK.replace("sha1-11d5960a326750d5838078e36cf38b85af677262", "sha1-abc"),
            LOCK.replace("44036562", "1"),
            LOCK.replace("197814629", "192625955"),
            LOCK.replace(
                "repo_id: 197814629",
                "repo_id: 197814629\n        repo_id: 197814629",
            ),
            LOCK.replace("v4.4.0", "v4 # comment"),
        ];
        for invalid in malformed {
            assert_ne!(invalid, LOCK);
            assert!(
                render_from(&config, SOURCE, |_| Ok(invalid.as_bytes().to_vec())).is_err(),
                "{invalid}"
            );
        }
    }
}
