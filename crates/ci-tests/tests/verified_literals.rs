#[cfg(not(verus_keep_ghost))]
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../ci/src/main.rs"]
mod help_cli;

#[cfg(not(verus_keep_ghost))]
#[test]
fn detail_binds_each_field_and_propagates_the_original_read_error() {
    use chrono_ci::gating::completed_native_job;
    use serde_json::{Value, json};
    let mut job = json!({"id":93,"run_id":41,"run_attempt":2,"head_sha":"candidate","name":"job","status":"completed","conclusion":"success"});
    assert_eq!(
        completed_native_job(&job, |_| panic!("unneeded detail")).unwrap(),
        job
    );
    let success = job.clone();
    job["status"] = json!("queued");
    job["conclusion"] = Value::Null;
    for (field, value) in [
        ("id", json!(94)),
        ("run_id", json!(42)),
        ("run_attempt", json!(1)),
        ("head_sha", json!("other")),
        ("name", json!("other")),
        ("status", json!("queued")),
        ("conclusion", json!("failure")),
    ] {
        let mut other = success.clone();
        other[field] = value;
        let mut calls = Vec::new();
        let result = completed_native_job(&job, |id| {
            calls.push(id);
            Ok(other.clone())
        });
        assert_eq!(calls, [93]);
        assert_eq!(
            result.unwrap_err(),
            "latest native execution did not uniquely succeed",
            "{field}"
        );
    }
    assert_eq!(
        completed_native_job(&job, |_| Err("detail transport".into())).unwrap_err(),
        "detail transport"
    );
    job.as_object_mut().unwrap().remove("name");
    let mut null = success;
    null["name"] = Value::Null;
    assert!(completed_native_job(&job, |_| Ok(null.clone())).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn help_selects_one_language_only_for_explicit_requests() {
    use help_cli::help;
    let en = help(&["--help".into()]).unwrap();
    assert_eq!(Some(en), help(&["--help".into(), "en".into()]));
    let zh = help(&["--help".into(), "zh-CN".into()]).unwrap();
    assert!(en.contains("README.md") && !en.contains("README.zh-CN.md"));
    assert!(zh.contains("README.zh-CN.md") && !zh.contains("README.md"));
    assert!(help(&[]).is_none());
    assert!(help(&["--help".into(), "fr".into()]).is_none());
    assert!(help(&["run-budget".into(), "--help".into()]).is_none());
    assert!(help(&["--help".into(), "zh-CN".into(), "extra".into()]).is_none());
    #[cfg(unix)]
    {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};
        assert!(help(&["--help".into(), OsString::from_vec(vec![255])]).is_none());
    }
    let dir = tempfile::tempdir().unwrap();
    let output = std::process::Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
        .current_dir(dir.path())
        .env_clear()
        .args(["--help", "zh-CN"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, include_bytes!("../../ci/src/help.zh-CN.txt"));
}

#[cfg(verus_keep_ghost)]
mod native_inputs;

#[cfg(verus_keep_ghost)]
mod installed_runner;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/mock_diagnostics.rs"]
mod mock_diagnostics;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/mock_timeout.rs"]
mod mock_timeout;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/mock_worktree_git.rs"]
mod mock_worktree_git;

#[cfg(verus_keep_ghost)]
mod native_cache_action;

#[cfg(verus_keep_ghost)]
#[path = "actions_lock.rs"]
mod lock_expectations;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/cache.rs"]
mod cache_expectations;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/gating.rs"]
mod gating_expectations;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/initial_short.rs"]
mod initial_expectations;

#[cfg(verus_keep_ghost)]
#[path = "../../ci/src/verified_literals.rs"]
mod policy;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/release.rs"]
mod release_expectations;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/retained_receipts.rs"]
mod retained_receipts;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/short.rs"]
mod short_copy;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/startup.rs"]
mod startup_expectations;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {

fn comparison_keeps_invalid_distinct(ancestor:&str, fork:&str)
    requires policy::object_id(fork.spec_bytes()), ancestor@ != fork@,
{
    use policy::full_profile::{ancestry_result,shared_history};
    let negative = ancestry_result(ancestor,Some(ancestor),Some(fork),Some("behind"));
    assert(negative == Ok::<_,String>(false));
    let outside = shared_history(negative);
    assert(outside matches Err(e) && e@ == "worktree origin is outside the native Git history"@);
    let bad = ancestry_result(ancestor,Some(ancestor),None,Some("diverged"));
    let rejected = shared_history(bad);
    assert(rejected matches Err(e) && e@ == "invalid native Git history comparison"@);
    let wrong = ancestry_result(ancestor,Some(fork),Some(ancestor),Some("ahead"));
    assert(wrong matches Err(e) && e@ == "invalid native Git history comparison"@);
}

fn comparison_preserves_transport(repo:&str, from:&str, to:&str)
    requires from@ != to@,
{
    use policy::full_profile::compare_history;
    let out = compare_history(repo,from,to,
        |args:&[String]| -> (r:Result<Vec<u8>,String>)
            requires args.len() == 4, args@[0]@ == "api"@,
                args@[1]@ == "repos/"@ + repo@ + "/compare/"@ + from@ + "..."@ + to@ + "?per_page=1"@,
                args@[2]@ == "--jq"@, args@[3]@ == "{base:.base_commit.sha,merge_base:.merge_base_commit.sha,status}"@,
            ensures r matches Err(e) && e@ == "offline"@,
            { Err("offline".to_string()) },
        |_:&[u8]| -> Result<u8,String> { Ok(1) }, |_:&u8| { (None,None,None) });
    assert(out matches Err(e) && e@ == "offline"@);
    let same = compare_history(repo,from,from,
        |_:&[String]| -> Result<Vec<u8>,String> requires false, { Err("unexpected".to_string()) },
        |_:&[u8]| -> Result<u8,String> { Ok(1) }, |_:&u8| { (None,None,None) });
    assert(same == Ok::<_,String>(true));
}

fn rewritten_head_stops_on_fork_error() {
    use policy::full_profile::pull_history;
    let check = |s:u8,repo:&str,from:&str,to:&str| -> (r:(u8,Result<bool,String>))
        ensures if s == 0 && repo@ == "r"@ && from@ == "first"@ && to@ == "head"@ {
            r == (1u8,Ok::<_,String>(false))
        } else if s == 1 && repo@ == "r"@ && from@ == "fork"@ && to@ == "head"@ {
            r.1 matches Err(e) && e@ == "fork failure"@
        } else { r.1 == Ok::<_,String>(true) },
        {
            if s == 0 && repo == "r" && from == "first" && to == "head" { (1,Ok(false)) }
            else if s == 1 && repo == "r" && from == "fork" && to == "head" { (2,Err("fork failure".to_string())) }
            else { (3,Ok(true)) }
        };
    let out = pull_history(check,0,"r","fork","first","base","head");
    assert(out matches Err(e) && e@ == "fork failure"@);
}

fn attempt_precedes_missing_number() {
    use policy::full_profile::{observe_pull,OriginObservation,WorktreeOrigin};
    let out = observe_pull(0u8,"repo",13,2,Some("base"),"head",None,None,
        |s:u8,r:&str,run:u64,attempt:u64| -> (reply:Result<(u8,u8),String>)
            requires s == 0, r@ == "repo"@, run == 13, attempt == 2,
            ensures reply == Ok::<_,String>((1u8,7u8)),
            { Ok((1,7)) },
        |v:&u8| -> (at:Option<&str>) ensures at == None, { None },
        |_:u8,_:&str,_:&u8| -> Result<(u8,WorktreeOrigin),String> { Err("publication".to_string()) },
        |s:u8,_:&str,_:&str,_:&str| -> (u8,Result<bool,String>) { (s,Ok(true)) },
        |_:u8,o:OriginObservation,_:&str,_:&str,_:bool| -> Result<OriginObservation,String> { Ok(o) });
    assert(out matches Err(e) && e@ == "native attempt start time missing"@);
}

fn merged_pull_rejects_a_malformed_duplicate(head:&str, after:&str)
    requires policy::object_id(head.spec_bytes()),
{
    use policy::full_profile::{choose_pull,PullQuery,LandedFields};
    let q = PullQuery { repo:"r",target:"main",after,head:Some(head) };
    let first = LandedFields {repo:Some("r"),target:Some("main"),commit:Some(after),
        merged:true,head:Some(head),number:Some(74)};
    let a = 7u8;
    let b = 9u8;
    let row = choose_pull(&q,first,&a,None);
    assert(row == Ok::<_,&str>(Some(&a)));
    let bad = LandedFields {repo:Some("r"),target:Some("main"),commit:Some(after),
        merged:true,head:Some(head),number:Some(0)};
    let result = choose_pull(&q,bad,&b,row.unwrap());
    assert(result matches Err(e) && e@ == "invalid landed pull request identity"@);
}

fn delivery_binds_second_parent(before:&str, after:&str, parents:&[String])
    requires parents.len() == 2, parents[0]@ == before@,
{
    use policy::full_profile::{promotion_route,Delivery};
    let check = |s:u8,head:&str| -> (o:Result<(u8,Option<String>),String>)
        ensures if s == 0 { o == Ok::<_,String>((1u8,None)) }
            else { o matches Ok((_,Some(h))) && h@ == head@ },
        { if s == 0 { Ok((1,None)) } else { Ok((s,Some(head.to_string()))) } };
    let lookup = |s:u8,commit:&str,source:&str| -> (r:Result<(u8,Delivery),String>)
        ensures r matches Ok((next,d)) && next == s && d.same_repo && d.development && d.number == Some(74u64),
        { Ok((s,Delivery {same_repo:true,development:true,number:Some(74)})) };
    let result = promotion_route(0,"push",before,after,parents,None,None,check,lookup);
    assert(result matches Ok(Some(p)) && p.kind@ == "delivery_merge"@ && p.pull == Some(74u64)
        && p.run@ == parents[1]@);
}


fn equal_tail_keeps_the_first_large_batch(rows: &[policy::allocation::Batch])
    requires rows.len() == 2,
        rows[0].size == 10, rows[1].size == 10,
        rows[0].load == 5, rows[0].tail_weight == 0, rows[1].tail_weight == 15,
{
    use policy::allocation::{append_weight,choose_tail};
    let chosen = choose_tail(rows, 8);
    assert(chosen == (Some(0usize),Some(0usize)));
    let first = append_weight(&rows[0], 0, chosen, 9, 1, 2);
    assert(first == Some((13u64,0u32,true)));
    let overflow = append_weight(&rows[0], 0, chosen, 9, u64::MAX-11, 2);
    assert(overflow.is_none());
}

fn allowance_routing_and_totals(name: String, extra: String)
    requires name@ == "batch-dependencies"@,
{
    use policy::allocation::{command,distribute};
    let mut args = Vec::new();
    let empty = command(&args);
    assert(empty is Invalid);
    args.push(name);
    let single = command(&args);
    assert(single is Dependencies);
    args.push(extra);
    let invalid = command(&args);
    assert(invalid is Invalid);
    let empty_shares = distribute(&[], 7);
    assert(empty_shares matches Ok(v) && v.len() == 0);
}

fn prior_ids_exclude_a_peer(rows: &[policy::allocation::ScheduledBatch])
    requires rows.len() == 3,
        rows[0].phase == [0u32,1u32], rows[1].phase == [1u32,0u32],
        rows[2].phase == rows[1].phase,
        rows[2].inputs.len() == 1 && rows[2].inputs[0]@ == rows[1].id@,
{
    use policy::allocation::{dependencies,prior_ids,uses};
    let (prior, later, needed) = dependencies(rows, 1);
    proof {
        reveal_with_fuel(prior_ids, 4);
        assert(uses(rows[2],rows[1].id@));
        assert(needed);
        assert(!later);
        assert(prior@ == seq![&rows[0].id]);
    }
}

fn reject_invalid_observations() {
    use policy::check_inputs::{detector_receipt,provider};
    let future = detector_receipt(true,true,true,true,true,Some(3),2);
    let reused = detector_receipt(true,true,true,true,true,Some(1),2);
    let local_unit = provider(false,false,true,true,false);
    let hidden = policy::input_siblings::visible_match(true,false,true);
    let outside = policy::input_siblings::recursive_path(false,false,true,false);
    let looped = policy::input_siblings::recursive_path(true,false,true,true);
    let mismatch = policy::scoped::consistent_process(1,true,false,true,true,true);
    let excess = policy::allocation::accumulate_weight(u64::MAX-1,1,1);
    let zero = policy::budget::available_balance(0x8000_0000_0000_0000u64,0);
    assert(!future && reused && local_unit is Units);
    assert(!hidden && outside.is_err() && looped == Ok::<(bool,bool),&str>((true,false)));
    assert(!mismatch && excess.is_none() && zero == Some(false));
}

fn unavailable_originals_cannot_be_substituted() {
    use policy::native_inputs::{inherit,stage_blob,successful_baseline,composition_receipt,receipt};
    let token = inherit("GH_TOKEN",false,false);
    let conflict = stage_blob(Some(false));
    let other = successful_baseline(false,Some("pass"));
    let warned = successful_baseline(true,Some("warn"));
    let mismatch = composition_receipt(true,false,true,true,true);
    let both = receipt(Err(7u8),Err(8u8));
    assert(!token && conflict.is_err() && !other && warned && !mismatch);
    assert(both is Both && both->Both_0 == 7 && both->Both_1 == 8);
}

fn release_dependency_and_member_conflicts() {
    use policy::release_projection::{dependency,graph_progress,landing};
    let cycle = graph_progress(1,1,2);
    let complete = graph_progress(1,2,2);
    let unknown = dependency(false,false,true);
    let collision = landing(true,360,true);
    assert(cycle.is_err() && complete == Ok::<bool,&str>(true));
    assert(!unknown && !collision);
}

fn push_width_and_declaration(zero:&str)
    requires forall|i:int| 0 <= i < zero.spec_bytes().len() ==> zero.spec_bytes()[i] == 48,
{
    use policy::single_projection::{push_creation,push_base};
    let marker = push_creation(zero);
    let route = policy::check_inputs::standalone_request("push",true,Some(zero),false,None,&[]);
    assert(route == (zero.spec_bytes().len() == 40 || zero.spec_bytes().len() == 64));
    let rejected = push_base(zero,false,None,&[],|_:&str| -> Result<(),String> { Ok(()) });
    if zero.as_bytes().len() == 40 || zero.as_bytes().len() == 64 {
        assert(marker == Some(true));
        assert(rejected matches Err(e) && e@ == "zero before without branch-creation event"@);
    } else {
        assert(marker is None);
        assert(rejected matches Err(e) && e@ == "invalid full OID: "@ + zero@);
    }
}

fn push_targets(name:&str, fixed:&str)
    requires name@.len() > 0, fixed@ != ":default"@,
{
    use policy::single_projection::creation_reference;
    proof { reveal_strlit(""); }
    let event = creation_reference(":default",Some(name));
    let empty = creation_reference(":default",Some(""));
    let missing = creation_reference(":default",None);
    let literal = creation_reference(fixed,None);
    assert(event matches Ok(r) && r@ == "refs/heads/"@ + name@);
    assert(empty is Err && missing is Err);
    assert(literal matches Ok(r) && r@ == fixed@);
}

fn push_prefix_wins<'a>(rules:&'a [policy::single_projection::PushBaseline],r:&'a str,
    before:&str,declared:bool,error:String)
    requires rules.len() > 0,
        policy::cache_action::path_part(r.spec_bytes(),0,"refs/heads/".spec_bytes()),
        policy::cache_action::path_part(r.spec_bytes(),0,vstd::utf8::encode_utf8(rules@[0].ref_prefix@)),
        policy::object_id(before.spec_bytes()) || (declared && policy::single_projection::creation_id(before.spec_bytes())),
{
    use policy::single_projection::{push_base,PushBase};
    let selected = push_base(before,declared,Some(r),rules,
        |_:&str| -> (out:Result<(),String>) ensures out is Ok, { Ok(()) });
    assert(selected matches Ok(PushBase::Configured(base)) && base@ == rules@[0].base_ref@);
    let stopped = push_base(before,declared,Some(r),rules,
        |_:&str| -> (out:Result<(),String>) ensures out == Err::<(),String>(error), { Err(error) });
    assert(stopped matches Err(e) && e == error);
}

fn manual_and_standalone_ranges() {
    use policy::single_projection::{initial_branch,manual_base,policy_owned,inventory_match};
    let wrong = manual_base(true,false);
    let absent = manual_base(false,true);
    let root = initial_branch(true,false, || Err::<bool,u8>(1));
    let state = policy_owned(true,true,true,false,true);
    let conflict = inventory_match(true,false);
    let invalid = policy::cli_completion::needs_log(false,true,false);
    assert(wrong.is_err() && absent == Ok::<bool,&str>(false));
    assert(root == Ok::<bool,u8>(true) && !state && conflict.is_err() && invalid);
}

fn comparison_and_failed_producer() {
    use policy::branch_creation::{comparison,Comparison,push_tip,complete_range};
    let wrong_count = comparison(true,false,2);
    let empty = comparison(false,true,1);
    let remote = comparison(false,false,1);
    let first = comparison(true,true,1);
    let missing = push_tip(false,false,true,true,true);
    let partial = complete_range(1,2,"","");
    let failed = policy::incremental_receipts::supplied_receipt("ok",false);
    proof { reveal_strlit("ok"); reveal_strlit(""); }
    assert(wrong_count is Err && empty is Err && remote.unwrap() is Remote && first.unwrap() is Parent);
    assert(!missing && !partial && failed is Err);
}

fn first_header_precedes_validation_and_the_message(first: &str, head: &str)
    requires first@ != head@,
{
    use policy::branch_creation::{parent_header,creation_start,Comparison,header_stop,parent_field};
    proof { reveal_strlit("parent "); reveal_strlit("parent x\nparent y"); }
    let bytes = "parent x\nparent y".as_bytes();
    let value = parent_header(bytes);
    proof {
        let i = choose|i:int| parent_field(bytes@,i,value);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("parent ") && vstd::string::is_ascii("parent x\nparent y"));
        assert("parent x\nparent y"@.subrange(0,7) =~= "parent "@);
        assert(bytes@.subrange(0,7) =~= "parent ".spec_bytes());
        assert(header_stop(bytes@,0));
        assert(i == 0);
        assert(value is Some);
        let raw = value.unwrap();
        if raw.len() > 1 { assert(raw@[1] == 10); }
        assert(raw.len() == 1 && raw@[0] == 120);
    }
    let single = creation_start(&Comparison::Parent,head,first,
        |_:&str| -> Result<(),String> requires false, { Ok(()) },
        |id:&str| -> (s:Result<String,String>) requires id == head,
            ensures s matches Ok(r) && r@ == head@, { Ok(id.to_owned()) });
    let range = creation_start(&Comparison::Remote,head,first,
        |id:&str| -> (s:Result<(),String>) requires id == first,
            ensures s is Ok, { Ok(()) },
        |id:&str| -> (s:Result<String,String>) requires id == first,
            ensures s matches Ok(r) && r@ == first@, { Ok(id.to_owned()) });
    assert(single.unwrap()@ != range.unwrap()@);
}

fn creation_links_only_identify_an_authenticated_inventory(count: usize, branch: bool, short: bool,
    span: bool, id: &str, abbreviated: &str, advertised: Option<u64>)
{
    use policy::branch_creation::{abbreviation, bound_inventory, created_range, Comparison};
    let existing = created_range(true, true, false, false, 0);
    let introduced = created_range(true, false, true, false, 1);
    let range = created_range(true, false, false, true, 2);
    let no_tip = bound_inventory(true, false, true, true, true, count, advertised);
    let unbound = created_range(no_tip, branch, short, span, count);
    let conflict = bound_inventory(true, true, true, true, true, 0, Some(1));
    let alias = abbreviation(abbreviated, id);
    assert(existing.unwrap() is Head && introduced.unwrap() is Parent && range.unwrap() is Remote);
    assert(unbound is Err && !conflict);
    assert(alias ==> abbreviated.spec_bytes().len() == 12 && id.spec_bytes().len() == 40
        && abbreviated.spec_bytes() == id.spec_bytes().subrange(0, 12));
}

fn path_group_names_and_local_duplicates()
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&str>(),
{
    use policy::path_units::{groups, register_line, RuleError, section, unit_byte};
    proof {
        reveal_strlit("a-1"); reveal_strlit("[a-1]"); reveal_strlit("a--b"); reveal_strlit("x");
        reveal_strlit("*");
        assert("[a-1]"@.subrange(1,4) =~= "a-1"@);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a-1") && vstd::string::is_ascii("[a-1]")
            && vstd::string::is_ascii("a--b") && vstd::string::is_ascii("x"));
        assert("a-1".spec_bytes() =~= seq![97u8,45,49]);
        assert("[a-1]".spec_bytes() =~= seq![91u8,97,45,49,93]);
        assert("a--b".spec_bytes() =~= seq![97u8,45,45,98]);
        assert("x".spec_bytes() =~= seq![120u8]);
        assert forall|i:int| 0 <= i < 3 implies #[trigger] unit_byte("a-1".spec_bytes(),i) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        assert(!unit_byte("a--b".spec_bytes(),2));
    }
    let bad = section("a--b");
    assert(!bad);
    let mut g = groups();
    let header = register_line(&mut g,"[a-1]",Some("a-1"));
    assert(header is Ok && !g.in_shared && g.data.units.len() == 1);
    let first = register_line(&mut g,"x",None);
    assert(first is Ok);
    let duplicate = register_line(&mut g,"x",None);
    assert(duplicate matches Err(RuleError::Duplicate(s)) && s@ == "x"@);
}

fn path_shared_errors_are_deferred_until_after_line_errors()
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&str>(),
{
    use policy::path_units::{groups, register_line, finish_groups, RuleError};
    proof {
        reveal_strlit("[*]"); reveal_strlit("!x"); reveal_strlit("*");
        assert("[*]"@.subrange(1,2) =~= "*"@);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("[*]") && vstd::string::is_ascii("!x"));
        assert("[*]".spec_bytes() =~= seq![91u8,42,93]);
        assert("!x".spec_bytes() =~= seq![33u8,120]);
    }
    let mut g = groups();
    let header = register_line(&mut g,"[*]",Some("*"));
    assert(header is Ok && g.in_shared);
    let rule = register_line(&mut g,"!x",None);
    assert(rule is Ok);
    let end = finish_groups(g);
    assert(end matches Err(RuleError::Exclusion));
}

fn path_selection_preserves_the_manifest_error(g: policy::path_units::Registration) {
    use policy::path_units::select_units;
    let out = select_units(Ok(g),Some("missing"),
        || -> (r:Result<Vec<u8>,String>) ensures r matches Ok(v) && v@ =~= seq![120u8],
        { Ok(vec![120u8]) },
        |bytes:&[u8]| -> (r:Result<Vec<&str>,String>)
            ensures bytes@ == seq![120u8] ==> (r matches Err(e) && e@ == "unterminated changed path list"@),
        {
            match policy::path_units::manifest_shape(bytes) {
                Ok(_) => Ok(Vec::new()),
                Err(e) => Err(e.to_string()),
            }
        },
        |_:&std::collections::BTreeSet<String>,_:std::collections::BTreeSet<String>,_:&[&str]|
            -> Result<bool,String> { Ok(false) });
    assert(out matches Err(e) && e@ == "unterminated changed path list"@);
}

fn path_hits_bind_the_declared_order()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    use policy::path_units::{Registration,Selection,choose_units};
    use std::collections::BTreeSet;
    let mut local = BTreeSet::new();
    local.insert("x".to_string());
    let g = Registration {
        shared: BTreeSet::new(),
        units: vec![("z",local),("a",BTreeSet::new())],
    };
    let paths:Vec<&str> = Vec::new();
    let out = choose_units(g,None,&paths,
        |_:&BTreeSet<String>,rules:BTreeSet<String>,_:&[&str]| -> (r:Result<bool,String>)
            ensures r == Ok::<bool,String>(!rules@.is_empty()),
        { Ok(!rules.is_empty()) });
    assert(out matches Ok(Selection::All(hits)) && hits@ == seq![("z",true),("a",false)]);
}

fn path_scope_requires_an_include_before_compilation() {
    use policy::path_units::compile_scope;
    let lines = vec!["!skip".to_string()];
    proof { reveal_strlit("!skip"); }
    let missing = compile_scope(&lines, |_:&[String],_:bool| -> Result<u8,String>
        requires false,
    { Ok(0u8) });
    assert(missing matches Err(e) && e@ == "path scope has no include"@);
}

fn path_scope_binds_both_sets_and_stops_on_include_failure() {
    use policy::path_units::compile_scope;
    let lines = vec!["!skip".to_string(),"keep".to_string()];
    proof { reveal_strlit("!skip"); reveal_strlit("keep"); }
    assert(!policy::path_units::negative(lines@[1]@));
    assert(policy::path_units::includes(lines@));
    let good = |input:&[String],exclude:bool| -> (set:Result<u8,String>)
        requires input@ == lines@,
        ensures set == Ok::<u8,String>(if exclude { 8u8 } else { 7u8 }),
    { Ok(if exclude { 8u8 } else { 7u8 }) };
    let both = compile_scope(&lines,good);
    assert(both == Ok::<(u8,u8),String>((7u8,8u8)));
    let broken = |input:&[String],exclude:bool| -> (set:Result<u8,String>)
        requires input@ == lines@, !exclude,
        ensures set matches Err(e) && e@ == "bad include"@,
    { Err("bad include".to_string()) };
    let first = compile_scope(&lines,broken);
    assert(first matches Err(e) && e@ == "bad include"@);
}

fn path_patterns_filter_before_validation_and_drop_one_marker() {
    use policy::path_units::expression;
    proof {
        reveal_strlit("!!"); reveal_strlit("!!x"); reveal_strlit("!@");
        reveal_strlit(""); reveal_strlit("!"); reveal_strlit("x"); reveal_strlit("@");
    }
    let literal = |c:char| -> (s:String)
        ensures s@ == seq![c],
    { let mut s = String::new(); s.push(c); s };
    let other = expression("!@",false,literal);
    assert(other == Ok::<Option<String>,()>(None));
    assert(policy::path_units::forbidden("!@"@[1]));
    assert(!policy::path_units::supported("!@"@));
    assert(policy::path_units::negative("!@"@));
    let invalid = expression("!@",true,literal);
    assert(invalid.is_err());
    let empty = expression("!!",true,literal);
    assert(empty.is_err());
    assert(policy::path_units::supported("!!x"@));
    assert(policy::path_units::negative("!!x"@));
    let valid = expression("!!x",true,literal);
    assert(valid matches Ok(Some(s)) && s@ == "\\A"@ + seq!['!','x'] + "\\z"@) by {
        reveal_with_fuel(policy::path_units::glob_text,3);
    }
}

fn changed_paths_check_later_components_and_preserve_records() {
    use policy::path_units::{changed_path, validate_records, manifest_read};
    proof {
        reveal_strlit("a"); reveal_strlit("x"); reveal_strlit("a/x/..");
        reveal_strlit("."); reveal_strlit("..");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("x")
            && vstd::string::is_ascii("a/x/..") && vstd::string::is_ascii(".")
            && vstd::string::is_ascii(".."));
        assert("a".spec_bytes() =~= seq![97u8]);
        assert("x".spec_bytes() =~= seq![120u8]);
        assert("a/x/..".spec_bytes() =~= seq![97u8,47,120,47,46,46]);
        assert("..".spec_bytes() =~= seq![46u8,46]);
        assert(".".spec_bytes() =~= seq![46u8]);
        assert(policy::path_units::invalid_separator("a/x/..".spec_bytes(),3));
        assert(!changed_path("a/x/..".spec_bytes()));
        assert(changed_path("a".spec_bytes()) && changed_path("x".spec_bytes()));
    }
    let good = validate_records(vec!["x", "a", "x"]);
    assert(good.is_ok() && good.unwrap()@ == seq!["x", "a", "x"]);
    let bad = validate_records(vec!["a","a/x/.."]);
    assert(!changed_path("a/x/..".spec_bytes()));
    assert(bad.is_err());
    let empty = manifest_read::<u8,u8>(Ok(0));
    let absent = manifest_read::<u8,u8>(Err((true,4)));
    let unreadable = manifest_read::<u8,u8>(Err((false,5)));
    assert(empty == Ok::<Option<u8>,u8>(Some(0u8)));
    assert(absent == Ok::<Option<u8>,u8>(None));
    assert(unreadable == Err::<Option<u8>,u8>(5u8));

    use policy::worktree_manifest::{admit_record, parent_step, Parent, Record};
    let untracked = admit_record("x".as_bytes(),
        || -> (slot:Option<Option<&str>>) ensures slot == Some(None), { Some(None) });
    let invalid = admit_record("a/x/..".as_bytes(),
        || -> (slot:Option<Option<&str>>) ensures slot == Some(None), { Some(None) });
    assert(untracked == Record::Duplicate && invalid == Record::Invalid);
    let cached = parent_step(true,
        || -> (obs:Result<Option<(bool,bool)>,String>) ensures obs == Ok(None), { Ok(None) });
    let link = parent_step(false,
        || -> (obs:Result<Option<(bool,bool)>,String>) ensures obs == Ok(Some((false,true))),
        { Ok(Some((false,true))) });
    assert(cached == Ok::<_,String>(Parent::Cached) && link == Ok::<_,String>(Parent::Link));
}

fn path_manifest_framing_and_judge_dependencies() {
    let empty = policy::path_units::manifest_shape(&[]);
    let cut = policy::path_units::manifest_shape(&[97u8]);
    let whole = policy::path_units::manifest_shape(&[97u8,0]);
    let duplicate = policy::initial_profile::judge_input(true,true,"every-initial",true,false);
    let invalid = policy::initial_profile::judge_input(true,true,"unsupported",true,true);
    assert(empty == Ok::<bool,&str>(false) && cut is Err && whole == Ok::<bool,&str>(true));
    assert(duplicate is Err && invalid is Err);
}

fn aggregate_requires_registered_originals(head:&str,revision:&str) {
    use policy::gating::{event_inputs,retained_input,share_inputs};
    proof { reveal_strlit("pull_request"); reveal_strlit("push"); }
    let pull = event_inputs("pull_request",None,Some(head),revision);
    let push = event_inputs("push",Some(head),None,revision);
    let absent = retained_input::<u64>(true,true,true,false,None,false,false);
    let extra = retained_input(false,true,true,false,Some(1u64),true,true);
    let corrupt = retained_input(false,true,true,true,Some(1u64),true,false);
    let reused = share_inputs(true,true,2,true);
    assert(pull == Some((head,revision)) && push == Some((head,head)));
    assert(absent is Err && extra is Err && corrupt is Err && !reused);
}

fn unit_source_and_budget_limits() {
    use policy::units::{promotion_target,baseline_artifact,retry_policy};
    let fork = promotion_target("pull_request",true,false,false,true,false,None,Some("dev"));
    let invalid = baseline_artifact(true,true,true,1,0,1,true,true);
    let exact = retry_policy(1,60,60,1,&[500u16]);
    let fits = retry_policy(10,60,61,2,&[400u16,599]);
    let repeated = retry_policy(3,1,2,1,&[429u16,429]);
    assert(fork is None && !invalid && !exact && fits && !repeated);
}

#[cfg(verus_keep_ghost)]
fn storage_replacement_opens_the_reserved_target(path: &str, member: &str, bytes: &[u8]) {
    use policy::retained_descriptors::{reserved_result,reserved_write};
    let length = bytes.len();
    let reserve = |p: &str, m: &str, n: usize| -> (r: Result<u8,String>)
        requires p == path && m == member && n == length,
        ensures r == Ok::<u8,String>(17),
        { Ok(17) };
    let open = |p:u8| -> (r: Result<u8,String>)
        ensures p == 17 ==> (r matches Err(e) && e@ == "open refused"@),
        { Err("open refused".to_string()) };
    let write = |_:u8, _: &[u8]| -> (r: Result<(),String>) ensures r.is_ok() { Ok(()) };
    let result = reserved_write(path,member,bytes,reserve,open,write);
    let ghost reserved = choose|r: Result<u8,String>| #[trigger] reserve.ensures((path,member,length),r)
        && reserved_result(r,bytes,open,write,result);
    assert(reserved == Ok::<u8,String>(17));
    let ghost opened = choose|r:Result<u8,String>| #[trigger] open.ensures((17u8,),r)
        && match r {
            Err(e) => result == Err::<(),String>(e),
            Ok(f) => write.ensures((f,bytes),result),
        };
    assert(opened matches Err(e) && e@ == "open refused"@);
    assert(result matches Err(e) && e@ == "open refused"@);
}

fn storage_short_read_and_host_collision() {
    let partial = policy::retained_descriptors::transferred(32,32,7,6);
    let overflow = policy::retained_descriptors::transferred(usize::MAX,32,32,32);
    let end = policy::retained_descriptors::transferred(32,32,7,7);
    let collision = policy::migrate::preflight(Some(false),false);
    let keep = policy::migrate::preflight(Some(true),false);
    let ambiguous = policy::startup::steps(1,Some(2));
    assert(partial is Err && overflow is Err && end is Ok && end.unwrap() is None);
    assert(collision is Collision && keep is Keep && !ambiguous);
}

#[cfg(verus_keep_ghost)]
fn live_storage_hit_uses_the_existing_session() {
    use policy::retained_descriptors::reuse_session;
    let hit = reuse_session(19u8,
        |k:&u8| -> (r:Option<u8>) ensures *k == 19 ==> r == Some(42), { Some(42) },
        |_:&u8| -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(17), { Err(17) },
        |_:u8, _:&u8| {},
    );
    let miss = reuse_session(19u8,
        |_:&u8| -> (r:Option<u8>) ensures r is None, { None },
        |k:&u8| -> (r:Result<u8,u8>) ensures *k == 19 ==> r == Err::<u8,u8>(17), { Err(17) },
        |_:u8, _:&u8| {},
    );
    assert(hit == Ok::<u8,u8>(42));
    assert(miss == Err::<u8,u8>(17));
}

#[cfg(verus_keep_ghost)]
fn carrier_preserves_empty_prefix_and_order() {
    use policy::retained_descriptors::descriptor_carrier;
    let mut names = Vec::new();
    names.push("7".to_owned());
    names.push("14".to_owned());
    let with = descriptor_carrier(Some("".to_owned()),names.as_slice());
    let without = descriptor_carrier(None,names.as_slice());
    proof {
        reveal_with_fuel(policy::retained_descriptors::descriptor_text,4);
        reveal_strlit(""); reveal_strlit(","); reveal_strlit("7"); reveal_strlit("14");
        reveal_strlit(",7,14"); reveal_strlit("7,14");
        assert(with@ =~= ",7,14"@);
        assert(without@ =~= "7,14"@);
    }
}

#[cfg(verus_keep_ghost)]
fn storage_managed_split_preserves_first_error(failed:bool) {
    use policy::retained_descriptors::create_directory;
    let checked = |_:&str| -> (r:Result<u8,String>)
        ensures if failed { r matches Err(e) && e@ == "parent denied"@ } else { r == Ok::<u8,String>(7) },
        { if failed { Err("parent denied".to_owned()) } else { Ok(7) } };
    let split = |_:&str,_:&str| -> (r:Result<&str,String>)
        ensures r matches Err(e) && e@ == "component denied"@,
        { Err("component denied".to_owned()) };
    let managed = |_:&str,_:&str| -> (r:Result<(),String>) ensures r.is_ok(), { Ok(()) };
    let local = |_:u8| -> (r:Result<(),String>) ensures r.is_ok(), { Ok(()) };
    let result = create_directory(Some("root"),"other",checked,split,managed,local);
    if failed { assert(result matches Err(e) && e@ == "parent denied"@); }
    else { assert(result matches Err(e) && e@ == "component denied"@); }
}

#[cfg(verus_keep_ghost)]
fn descriptor_count_and_marker_have_distinct_errors() {
    use policy::retained_descriptors::{descriptor_batch,transfer_marker,transferred};
    let excessive = descriptor_batch(33,32);
    let empty = descriptor_batch(0,32);
    let bad_marker = transfer_marker(1,2,false);
    let next = transferred(0,32,32,32);
    assert(excessive.is_err());
    assert(empty == Ok::<bool,&str>(false));
    assert(!bad_marker);
    assert(next == Ok::<Option<usize>,&str>(Some(32)));
}

fn cache_writers_and_fallbacks() {
    let read_only = policy::cache_projection::writer(false,true,"bootstrap","work");
    let early = policy::cache_projection::writer(true,true,"bootstrap","work");
    let missing = policy::download_projection::fallback(true,false,false,true,true,true);
    let self_ref = policy::download_projection::fallback(true,true,true,true,true,true);
    let changed = policy::download_projection::fallback(true,true,false,true,false,true);
    assert(read_only is None && early == Some("bootstrap") && !missing && !self_ref && !changed);
}

fn single_check_caches_require_verified_recovery_and_protected_writes() {
    use policy::cache_projection::{
        protected_save_guard, single_check_saves, valid_protected_save, verified_restore,
    };
    proof {
        reveal_strlit("exact");
        reveal_strlit("compatible");
        assert("exact"@.len() != "compatible"@.len());
    }
    let exact = verified_restore(Some("exact"), true, true, true, false);
    let compatible = verified_restore(Some("compatible"), true, true, true, true);
    let stale = verified_restore(Some("compatible"), true, true, true, false);
    let unverified = verified_restore(Some("compatible"), false, true, true, true);
    let no_recovery = verified_restore(Some("compatible"), true, false, true, true);
    let unknown = verified_restore(Some("compatible"), true, true, false, true);
    assert(exact && compatible && !stale && !unverified && !no_recovery && !unknown);

    let reader = single_check_saves(0, false);
    let unscoped = single_check_saves(1, false);
    let writer = single_check_saves(1, true);
    let missing_repository = valid_protected_save(0, b"dev");
    let empty_ref = valid_protected_save(123, b"");
    assert(reader && !unscoped && writer && !missing_repository && !empty_ref);

    let guard = protected_save_guard("123", "dev");
    assert(guard@ == "github.event_name == 'push' && github.ref_protected == true && github.repository_id == '"@
        + "123"@ + "' && github.ref == 'refs/heads/"@ + "dev"@ + "' && "@);
}

fn protected_cache_shell_guards_keep_the_quoted_ref_and_effect() {
    use policy::cache_projection::{download_ref_guard, seal_ref_guard};
    let quoted = "'refs/heads/Release/DeV'";
    let seal = seal_ref_guard(quoted);
    let download = download_ref_guard(quoted);
    assert(seal@ == "          if [ \"$GITHUB_REF\" != "@ + quoted@
        + " ]; then exit 0; fi\n"@);
    assert(download@ == "          if [ \"$GITHUB_REF\" = "@ + quoted@
        + " ]; then\n            printf 'allowed=true\\n' >> \"$GITHUB_OUTPUT\"\n          fi\n"@);
}

fn runner_json_accepts_one_utf8_signature_only() {
    use policy::landed_report::{json_payload, scanner_needed};
    let marked = [239u8, 187, 191, 239, 187, 191, 123, 125];
    let body = json_payload(&marked);
    assert(body@ =~= seq![239u8, 187, 191, 123, 125]);
    let incomplete = [239u8, 187];
    let unmarked = json_payload(&incomplete);
    assert(unmarked@ == incomplete@);
    let wide = [255u8, 254, 123, 0];
    let other = json_payload(&wide);
    assert(other@ == wide@);
    let exact = scanner_needed(4, 4, || -> bool requires false, { false });
    let invalid = scanner_needed(5, 4, || -> (valid: bool) ensures !valid { false });
    assert(!exact && !invalid);
}

fn json_errors_retain_the_original_decoding_observation() {
    use policy::landed_report::rejected_json;
    let syntax = rejected_json(Ok::<&str, u8>("["), |text: &str| -> (out: String)
        ensures out@ == text@
    { text.to_owned() }, |_: u8| -> String requires false, { String::new() });
    let encoding = rejected_json(Err::<&str, u8>(255),
        |_: &str| -> String requires false, { String::new() },
        |bad: u8| -> (out: String) requires bad == 255, ensures out@ == "bad byte"@
        { "bad byte".to_owned() });
    assert(syntax@ == "["@ && encoding@ == "bad byte"@);
}

fn wide_config_codec_passes_only_the_body_in_its_detected_order() {
    use policy::landed_report::{JsonEncoding, config_payload};
    let bytes = [0u8, 0, 254, 255, 0, 0, 0, 123];
    let (encoding, prefix, source) = config_payload(&bytes);
    assert(encoding == JsonEncoding::Utf32Be && prefix == 4);
    assert(source@ =~= seq![0u8,0,0,123]);
}

fn config_admission_preserves_registry_error_and_original_recovery_input(source: &[u8]) {
    use policy::landed_report::config_parse;
    let registry = config_parse(Err::<u8,u8>(3), source, 640, false, false,
        |_:u8,_:&[u8],_:bool| -> u8 requires false, { 0 },
        |_:u8,_:&[u8],_:usize,_:bool| -> Result<u8,u8> requires false, { Ok(0) });
    assert(registry == Err(3u8));
    let settings = config_parse(Err::<u8,u8>(3), source, 640, false, true,
        |_:u8,_:&[u8],_:bool| -> u8 requires false, { 0 },
        |error:u8,bytes:&[u8],digits:usize,host:bool| -> (out:Result<u8,u8>)
            requires error == 3, bytes == source, digits == 640, !host,
            ensures out == Err(error),
        { Err(error) });
    assert(settings == Err(3u8));
}

fn diagnostic_code_lookup_preserves_the_first_name_and_unknown_code() {
    use policy::landed_report::diagnostic_code_name;
    let names = [(6, "abort"), (2, "missing"), (6, "later")];
    let first = diagnostic_code_name(6, &names);
    let missing = diagnostic_code_name(2, &names);
    let unknown = diagnostic_code_name(127, &names);
    assert(first == Some("abort"));
    assert(missing == Some("missing"));
    assert(unknown.is_none());
}

fn scoped_slot_failure_precedes_a_bad_profile_kind() {
    use policy::landed_report::scoped_report;
    let result = scoped_report(
        0u8,
        &13u8,
        17,
        |state: u8, slot: &u8, operation: &'static str, limit: u64| -> (out: (u8,Result<u8,u8>))
            ensures out == (state, Err(if *slot == 13 && operation@ == "read-bounded-text"@ && limit == 17 { 1u8 } else { 2u8 })),
        { (state, Err(if *slot == 13 && operation == "read-bounded-text" && limit == 17 { 1 } else { 2 })) },
        || -> (out: Result<bool,u8>) ensures out == Err(3u8) { Err(3) },
        |_: u8, _: &u8, _: u64, _: u8, _: bool| -> (out: Result<(),u8>)
            ensures out == Err(4u8), { Err(4) },
    );
    assert(result == Err(1u8));
}

fn malformed_retained_document_stops_before_publication_and_streams() {
    use policy::landed_report::retained_report;
    let result = retained_report(
        0u8,
        |state: u8, operation: &'static str| -> (out: (u8,Result<u8,u8>))
            ensures out == (state, Err(if operation@ == "read-original"@ { 1u8 } else { 2u8 })),
        { (state, Err(if operation == "read-original" { 1 } else { 2 })) },
        |state: u8, _: &u8| -> (out: (u8,Result<(),u8>))
            ensures out == (state, Err(3u8)), { (state, Err(3)) },
        |_: u8, _: &u8| -> (out: Result<u8,u8>) ensures out == Err(4u8) { Err(4) },
    );
    assert(result == Err(1u8));
}

fn failed_collection_still_publishes_the_observed_paths_and_chains_a_failure() {
    use policy::landed_report::finish_report;
    let result = finish_report(
        0u8,
        "host/out",
        |_: u8| -> (out: (u8,Result<(),u8>)) ensures out == (2u8,Err(1u8)) { (2,Err(1)) },
        |prefix: &str, state: u8| -> (out: Result<(),u8>)
            ensures out == Err(if prefix@ == "host/out"@ { state } else { 5u8 }),
        { Err(if prefix == "host/out" { state } else { 5 }) },
        |cause: u8, publication: u8| -> (out: u8)
            ensures out == if cause == 1 && publication == 2 { 3u8 } else { 4u8 },
        { if cause == 1 && publication == 2 { 3 } else { 4 } },
    );
    assert(result == Err(3u8));
}

fn json_trace_keeps_the_decoder_order_and_stops_at_the_first_missing_frame() {
    use policy::landed_report::{JsonFrame, JsonTrace, render_json_frames};
    let result = render_json_frames(0u8, JsonTrace::Value,
        |state: u8, frame: JsonFrame| -> (out: (u8,bool))
            ensures out == match frame {
                JsonFrame::LoadDocument if state == 0 => (1u8,true),
                JsonFrame::DecodeDocument if state == 1 => (2u8,false),
                _ => (3u8,false),
            },
        {
            match frame {
                JsonFrame::LoadDocument if state == 0 => (1,true),
                JsonFrame::DecodeDocument if state == 1 => (2,false),
                _ => (3,false),
            }
        },
    );
    assert(result == (2u8,false));

    let result = render_json_frames(0u8, JsonTrace::Value,
        |state: u8, frame: JsonFrame| -> (out: (u8,bool))
            ensures out == match frame {
                JsonFrame::LoadDocument if state == 0 => (1u8,true),
                JsonFrame::DecodeDocument if state == 1 => (2u8,true),
                JsonFrame::ExpectValue if state == 2 => (3u8,true),
                _ => (4u8,false),
            },
        {
            match frame {
                JsonFrame::LoadDocument if state == 0 => (1,true),
                JsonFrame::DecodeDocument if state == 1 => (2,true),
                JsonFrame::ExpectValue if state == 2 => (3,true),
                _ => (4,false),
            }
        },
    );
    assert(result == (3u8,true));
}

fn invalid_child_stdout_has_priority_over_invalid_stderr() {
    use policy::landed_report::child_stream_error;
    let first = [255u8];
    let second = [254u8];
    let diagnostic = child_stream_error(&first, &second, |bytes: &[u8]| -> (out: Option<u8>)
        ensures out == if bytes.len() == 1 { Some(bytes@[0]) } else { None },
    { if bytes.len() == 1 { Some(bytes[0]) } else { None } });
    assert(diagnostic == Some(255u8));
}

fn diagnostic_source_selection_stays_inside_the_current_function() {
    use policy::landed_report::source_line;
    proof {
        reveal_strlit("return _default_decoder.decode(s)");
        reveal_strlit("return _default");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("return _default_decoder.decode(s)"));
        assert("return _default_decoder.decode(s)".spec_bytes() =~= seq![114u8,101,116,117,114,110,32,95,100,101,102,97,117,108,116,95,100,101,99,111,100,101,114,46,100,101,99,111,100,101,40,115,41]);
        assert(vstd::string::is_ascii("return _default"));
        assert("return _default".spec_bytes() =~= seq![114u8,101,116,117,114,110,32,95,100,101,102,97,117,108,116]);
    }
    let malformed = source_line(true,Some(None),"loads","def broken","return");
    assert(malformed.is_none());
    let other = source_line(true,Some(Some("unrelated")),"loads","def unrelated(s):","return");
    assert(other == Some((false,false)));
    let first = source_line(true,None,"loads","return _default_decoder.decode(s)","return _default");
    assert(first == Some((true,true)));
}

fn json_trace_selects_the_terminal_decoder_frame_from_the_original_error() {
    use policy::landed_report::{JsonTrace,json_trace};
    proof {
        reveal_strlit("UnicodeDecodeError: ");
        reveal_strlit("ValueError: Exceeds the limit (");
        reveal_strlit("RecursionError: ");
        reveal_strlit("json.decoder.JSONDecodeError: ");
        reveal_strlit("Extra data:");
        reveal_strlit("Expecting value:");
        reveal_strlit("json.decoder.JSONDecodeError: Extra data:");
        reveal_strlit("json.decoder.JSONDecodeError: Expecting value:");
        reveal_strlit("RecursionError: maximum recursion depth");
        reveal_strlit("ValueError: Extra data:");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("UnicodeDecodeError: "));
        assert("UnicodeDecodeError: ".spec_bytes() =~= seq![85u8,110,105,99,111,100,101,68,101,99,111,100,101,69,114,114,111,114,58,32]);
        assert(vstd::string::is_ascii("ValueError: Exceeds the limit ("));
        assert("ValueError: Exceeds the limit (".spec_bytes() =~= seq![86u8,97,108,117,101,69,114,114,111,114,58,32,69,120,99,101,101,100,115,32,116,104,101,32,108,105,109,105,116,32,40]);
        assert(vstd::string::is_ascii("RecursionError: "));
        assert("RecursionError: ".spec_bytes() =~= seq![82u8,101,99,117,114,115,105,111,110,69,114,114,111,114,58,32]);
        assert(vstd::string::is_ascii("json.decoder.JSONDecodeError: "));
        assert("json.decoder.JSONDecodeError: ".spec_bytes() =~= seq![106u8,115,111,110,46,100,101,99,111,100,101,114,46,74,83,79,78,68,101,99,111,100,101,69,114,114,111,114,58,32]);
        assert(vstd::string::is_ascii("Extra data:"));
        assert("Extra data:".spec_bytes() =~= seq![69u8,120,116,114,97,32,100,97,116,97,58]);
        assert(vstd::string::is_ascii("Expecting value:"));
        assert("Expecting value:".spec_bytes() =~= seq![69u8,120,112,101,99,116,105,110,103,32,118,97,108,117,101,58]);
        assert(vstd::string::is_ascii("json.decoder.JSONDecodeError: Extra data:"));
        assert("json.decoder.JSONDecodeError: Extra data:".spec_bytes() =~= seq![106u8,115,111,110,46,100,101,99,111,100,101,114,46,74,83,79,78,68,101,99,111,100,101,69,114,114,111,114,58,32,69,120,116,114,97,32,100,97,116,97,58]);
        assert(vstd::string::is_ascii("json.decoder.JSONDecodeError: Expecting value:"));
        assert("json.decoder.JSONDecodeError: Expecting value:".spec_bytes() =~= seq![106u8,115,111,110,46,100,101,99,111,100,101,114,46,74,83,79,78,68,101,99,111,100,101,69,114,114,111,114,58,32,69,120,112,101,99,116,105,110,103,32,118,97,108,117,101,58]);
        assert(vstd::string::is_ascii("RecursionError: maximum recursion depth"));
        assert("RecursionError: maximum recursion depth".spec_bytes() =~= seq![82u8,101,99,117,114,115,105,111,110,69,114,114,111,114,58,32,109,97,120,105,109,117,109,32,114,101,99,117,114,115,105,111,110,32,100,101,112,116,104]);
        assert(vstd::string::is_ascii("ValueError: Extra data:"));
        assert("ValueError: Extra data:".spec_bytes() =~= seq![86u8,97,108,117,101,69,114,114,111,114,58,32,69,120,116,114,97,32,100,97,116,97,58]);
    }
    let extra = json_trace("json.decoder.JSONDecodeError: Extra data:");
    let missing = json_trace("json.decoder.JSONDecodeError: Expecting value:");
    let recursion = json_trace("RecursionError: maximum recursion depth");
    let unrelated = json_trace("ValueError: Extra data:");
    assert(extra == Some(JsonTrace::Extra) && missing == Some(JsonTrace::Value));
    assert(recursion == Some(JsonTrace::Scanner) && unrelated.is_none());
}

fn invalid_trace_settings_preserve_the_first_numeric_diagnostic() {
    use policy::landed_report::trace_limits;
    let parse = |raw: &str| -> (out: Option<usize>)
        ensures out == if raw@ == "640"@ { Some(640usize) } else { None },
    { if raw == "640" { Some(640) } else { None } };
    let digits_first = trace_limits("bad", Some("broken"), true, parse);
    let recursion_first = trace_limits("640", Some("broken"), true, parse);
    let extra_last = trace_limits("640", Some("640"), true, parse);
    assert(digits_first matches Err(error) && error@ == "invalid Python integer limit"@);
    assert(recursion_first matches Err(error) && error@ == "invalid Python recursion limit"@);
    assert(extra_last matches Err(error) && error@ == "invalid Python diagnostic settings"@);
}

fn relative_path_errors_precede_report_artifact_name_errors() {
    use policy::landed_report::{ReportPrefixError, report_prefix};
    proof {
        reveal_strlit("../*");
        reveal_strlit("relative/*");
        reveal_strlit("relative/report");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("../*"));
        assert("../*".spec_bytes() =~= seq![46u8,46,47,42]);
        assert(vstd::string::is_ascii("relative/*"));
        assert("relative/*".spec_bytes() =~= seq![114u8,101,108,97,116,105,118,101,47,42]);
        assert(vstd::string::is_ascii("relative/report"));
        assert("relative/report".spec_bytes() =~= seq![114u8,101,108,97,116,105,118,101,47,114,101,112,111,114,116]);
        assert(policy::files::unsafe_position("../*".spec_bytes(),0));
        assert forall|i:int| 0 <= i < "relative/*".spec_bytes().len() implies
            !policy::files::unsafe_position("relative/*".spec_bytes(),i) by {
            assert(0 <= i < 10);
        }
        assert forall|i:int| 0 <= i < "relative/report".spec_bytes().len() implies
            !policy::files::unsafe_position("relative/report".spec_bytes(),i) by {
            assert(0 <= i < 15);
        }
    }
    let outside = report_prefix("../*");
    let wildcard = report_prefix("relative/*");
    let path = report_prefix("relative/report");
    assert(outside == Err(ReportPrefixError::Path));
    assert(wildcard == Err(ReportPrefixError::Artifact));
    assert(path == Ok(()));
}

fn a_runner_write_failure_still_joins_the_same_child() {
    use policy::landed_report::runner_exchange;
    let request = [61u8];
    let result = runner_exchange(
        3u8,
        &request,
        |child: u8, request: &[u8]| -> (out: (u8,Result<(),u8>))
            ensures out == (
                if child == 3 && request.len() == 1 && request@[0] == 61 { 5u8 } else { 6u8 },
                Err(7u8),
            ),
        {
            let after = if child == 3 && request.len() == 1 && request[0] == 61 { 5 } else { 6 };
            (after, Err(7))
        },
        |child: u8| -> (out: Result<(),u8>) ensures out == Err(child), { Err(child) },
    );
    assert(result == Err(5u8));
}

fn a_retained_read_charges_the_path_resolved_from_its_own_reference() {
    use policy::landed_report::read_charged;
    let mut paths = Vec::new();
    let mut remaining = 5u64;
    let locate = |reference: &u8| -> (out: Result<u8,u8>)
        ensures out == Ok(if *reference == 11 { 3u8 } else { 7u8 }),
    { Ok(if *reference == 11 { 3 } else { 7 }) };
    let stat = |path: &u8| -> (out: Result<u64,u8>)
        ensures out == Ok(if *path == 3 { 2u64 } else { 4u64 }),
    { Ok(if *path == 3 { 2 } else { 4 }) };
    let budget_error = || -> (out: u8) ensures out == 9u8, { 9 };
    let read = |operation: &str, reference: &u8| -> (out: Result<u8,u8>)
        ensures out == if operation@ == "read-original"@ { Ok(*reference) } else { Err(8u8) },
    { if operation == "read-original" { Ok(*reference) } else { Err(8) } };
    let first = read_charged(&mut paths,&11u8,"read-original",&mut remaining,locate,stat,budget_error,read);
    assert(first == Ok(11u8) && remaining == 3);
    let second = read_charged(&mut paths,&12u8,"verify-original",&mut remaining,locate,stat,budget_error,read);
    assert(second == Err(9u8) && remaining == 3);
    assert(paths@ =~= seq![3u8,7u8]);
}

fn a_present_scoped_limit_can_be_invalid_without_becoming_the_default() {
    use policy::landed_report::scoped_limit;
    let limits = 2u8;
    let result = scoped_limit(
        &1u8,
        |policy: &u8| -> (out: Result<Option<&u8>,u8>)
            ensures match out { Ok(Some(value)) => *policy == 1 && *value == 2, Err(7u8) => *policy != 1, _ => false },
        { if *policy == 1 { Ok(Some(&limits)) } else { Err(7) } },
        |value: &u8| -> (out: Result<Option<Option<u64>>,u8>)
            ensures out == if *value == 2 { Ok(Some(None)) } else { Err(8u8) },
        { if *value == 2 { Ok(Some(None)) } else { Err(8) } },
    );
    assert(result == Ok(None));
}

fn a_snapshot_member_preserves_the_resolution_error_before_rejection() {
    use policy::landed_report::snapshot_member;
    let resolution = || -> (out: Result<(bool,bool),u8>) ensures out == Err(8u8) { Err(8) };
    let rejected = || -> (out: u8) ensures out == 9u8 { 9 };
    let directory = snapshot_member(true,false,false,resolution,rejected);
    let other = snapshot_member(false,false,false,resolution,rejected);
    assert(directory == Ok(true) && other == Err(8u8));
}

fn an_alias_of_the_full_slot_is_rejected_before_verification() {
    use policy::landed_report::verify_full_original;
    let mut paths = vec![1u8];
    let result = verify_full_original(
        &mut paths,
        1u8,
        true,
        "original slot bytes",
        |_: &u8, _: &str, _: &'static str| -> (out: Result<(),u8>) ensures out == Err(6u8), { Err(6) },
        || -> (out: u8) ensures out == 7u8, { 7 },
    );
    assert(result == Err(7u8) && paths@ =~= seq![1u8]);
}

fn full_publication_and_registry_wait_for_original_verification() {
    use policy::landed_report::after_full_original;
    let rejected = after_full_original(1u8,
        |state:u8| -> (out:(u8,Result<(),u8>)) ensures out == (state,Err(7u8)),
        { (state,Err(7)) },
        |_:u8| -> (out:Result<(),u8>) ensures out == Err(8u8), { Err(8) });
    assert(rejected == Err(7u8));
    let inspected = after_full_original(1u8,
        |state:u8| -> (out:(u8,Result<(),u8>)) ensures out == (2u8,Ok(())),
        { (2,Ok(())) },
        |state:u8| -> (out:Result<(),u8>) ensures out == Err(state), { Err(state) });
    assert(inspected == Err(2u8));
}

fn only_the_decoded_runner_reply_advances_the_request_observation() {
    use policy::landed_report::consume_runner_output;
    let write = |error: u8| -> (out:u8) ensures out == error { error };
    let exit = |_: &u8| -> (out:u8) ensures out == 8u8 { 8 };
    let decode = |output: &u8| -> (out: Result<u8,u8>) ensures out == Ok(*output) { Ok(*output) };
    let observe = |state:u8, operation:&str, value:&u8| -> (out:u8)
        ensures out == if operation@ == "read-original"@ { *value } else { state },
    { if operation == "read-original" { *value } else { state } };
    let failed = consume_runner_output(0u8,"read-original",&3u8,Some(9u8),false,false,write,exit,decode,observe);
    let replied = consume_runner_output(0u8,"read-original",&3u8,Some(9u8),true,true,write,exit,decode,observe);
    assert(failed == (0u8,Err(9u8)) && replied == (3u8,Ok(3u8)));
}

fn printability_queries_only_the_non_ascii_scalar() {
    use policy::landed_report::python_printable;
    let unused = |_: char| -> bool requires false, { false };
    let below = python_printable('\u{1f}', unused);
    let space = python_printable(' ', unused);
    let first = python_printable('!', unused);
    let last = python_printable('~', unused);
    let delete = python_printable('\u{7f}', unused);
    assert(!below && space && first && last && !delete);
    let control = python_printable('\u{80}', |c: char| -> (out: bool)
        requires c == '\u{80}', ensures !out, { false });
    let letter = python_printable('λ', |c: char| -> (out: bool)
        requires c == 'λ', ensures out, { true });
    assert(!control && letter);
}

fn nested_members_preserve_the_separator_and_writer_error() {
    use policy::landed_report::member_separator;
    let reject = |text: &'static str| -> (r: Result<(), &'static str>)
        ensures r == Err(text)
    { Err(text) };
    let first = member_separator(true, reject);
    let later = member_separator(false, reject);
    let written = member_separator(false, |_: &'static str| -> (r: Result<(), u8>)
        ensures r == Ok(())
    { Ok(()) });
    assert(first == Ok(()) && later == Err(", ") && written == Ok(()));
}

fn direct_and_reusable_job_names(caller: &str, name: &str) {
    let direct = policy::units::displayed_job(None, name);
    let nested = policy::units::displayed_job(Some(caller), name);
    assert(direct@ == name@);
    assert(nested@ == caller@ + " / "@ + name@);
}

fn retained_report_paths() {
    use policy::landed_report::{valid_member,report_input,project_object};
    let escapes = valid_member(true,false,true);
    let directory = valid_member(true,true,false);
    let linked = || -> (result:bool) ensures result == true { true };
    let indirect = report_input(true,true,linked);
    let scalar = project_object(Some(123),true);
    assert(!escapes && !directory && !indirect && !scalar);
}

fn two_ended_git_records() {
    let renamed = policy::worktree_manifest::path_count(Some(82));
    let copied = policy::worktree_manifest::path_count(Some(67));
    let removed = policy::worktree_manifest::path_count(Some(68));
    let truncated = policy::selected_checkout::scope_bytes(true,&[49,48,49],2);
    let malformed = policy::selected_checkout::scope_bytes(true,&[49,50],1);
    let linked = policy::selected_checkout::disposable(2);
    assert(renamed == 2 && copied == 2 && removed == 1 && !truncated && !malformed && !linked);
}

fn checkout_scope_compiles_only_includes_and_retains_shell_rule_order() {
    use policy::selected_checkout::{Scope, compile_checkout_scope, scope_rule};
    let blank = scope_rule("");
    let comment = scope_rule("# omitted");
    let exclusion = scope_rule("!*skip");
    let include = scope_rule("[ab]*");
    proof {
        reveal_strlit(""); reveal_strlit("# omitted"); reveal_strlit("!*skip"); reveal_strlit("[ab]*");
        assert(!blank && !comment && exclusion && include);
    }

    let rejected = compile_checkout_scope(vec!["!*skip".to_string()],
        |_: &[String]| -> Result<u8, String> requires false, { Ok(0) });
    assert(rejected matches Err(error) && error@ == "path scope has no include"@);

    let native_rules = vec!["[ab]*".to_string(), "!*skip".to_string()];
    proof {
        reveal_strlit("[ab]*");
        assert(!policy::path_units::negative(native_rules@[0]@));
        assert(policy::path_units::includes(native_rules@));
    }
    let native = compile_checkout_scope(native_rules,
        |_: &[String]| -> (out: Result<u8, String>)
            ensures out == Ok(17u8),
            { Ok(17) });
    assert(native matches Ok(Scope::Registered(value)) && value == 17);
    let rules = vec!["[ab]*".to_string(), "!*skip".to_string()];
    assert(!policy::path_units::negative(rules@[0]@)) by { reveal_strlit("[ab]*"); }
    assert(policy::path_units::includes(rules@));
    let ghost expected = rules@;
    let extended = compile_checkout_scope(rules,
        |observed: &[String]| -> (out: Result<u8, String>)
            requires observed@ == expected, ensures out is Err,
            { Err(String::new()) });
    assert(extended matches Ok(Scope::ShellPatterns(kept)) && kept@ == expected);
}

fn checkout_bash_frame_rejects_untrusted_pairs_before_selection() {
    use policy::selected_checkout::{bash_scope_hit, scope_path_hit, valid_scope_frame};
    let malformed = bash_scope_hit(true, &[49, 48, 49, 50], 2);
    let short = bash_scope_hit(true, &[49, 48], 2);
    let failed = bash_scope_hit(false, &[48, 49, 49, 48], 2);
    assert(malformed matches Err(error) && error@ == "could not match the supplied Bash path patterns"@);
    assert(short matches Err(error) && error@ == "could not match the supplied Bash path patterns"@);
    assert(failed matches Err(error) && error@ == "could not match the supplied Bash path patterns"@);

    let included: &[u8] = &[48, 49, 49, 48];
    let hit = bash_scope_hit(true, included, 2);
    assert(hit == Ok(true)) by {
        assert(valid_scope_frame(true, included@, 2));
        assert(scope_path_hit(included@, 1));
        assert(exists|path: int| 0 <= path < 2 && #[trigger] scope_path_hit(included@, path));
    }
    let excluded = bash_scope_hit(true, &[49, 49, 48, 48], 2);
    assert(excluded == Ok(false));
}

fn checkout_fetch_uses_the_original_base_only_after_a_failed_probe() {
    use policy::selected_checkout::fetch_after_failed_probe;
    let cached = fetch_after_failed_probe("original", Ok(String::new()),
        |_: &str| -> Result<(), String> requires false, { Ok(()) });
    assert(cached == Ok(()));
    let fetch = |base: &str| -> (out: Result<(), String>)
        ensures out matches Err(error) && error@ == base@,
        { Err(String::from_str(base)) };
    let failed = fetch_after_failed_probe("original", Err(String::from_str("probe refused")), fetch);
    assert(failed matches Err(error) && error@ == "original"@);
    let recovered = fetch_after_failed_probe("original", Err(String::from_str("probe refused")),
        |_: &str| -> (out: Result<(), String>) ensures out == Ok(()), { Ok(()) });
    assert(recovered == Ok(()));
}

fn source_profile_requires_agreement_of_git_and_the_filesystem() {
    use policy::selected_checkout::{SourceProfileError, source_profile_presence};
    let regular = source_profile_presence::<u8>("100644\0", Ok(true));
    let executable = source_profile_presence::<u8>("100755\0", Ok(true));
    let missing = source_profile_presence("", Err((true, 7u8)));
    let tracked_missing = source_profile_presence("100644\0", Err((true, 7u8)));
    let read_error = source_profile_presence("", Err((false, 9u8)));
    let directory = source_profile_presence::<u8>("100644\0", Ok(false));
    let short = source_profile_presence::<u8>("100644", Ok(true));
    let extra = source_profile_presence::<u8>("100644\x00100755\x00", Ok(true));
    let lone_nul = source_profile_presence("\0", Err((true, 5u8)));
    proof {
        reveal_strlit("100644\0"); reveal_strlit("100755\0"); reveal_strlit("");
        reveal_strlit("100644"); reveal_strlit("100644\x00100755\x00"); reveal_strlit("\0");
        assert(regular == Ok(true) && executable == Ok(true) && missing == Ok(false));
        assert(tracked_missing == Err(SourceProfileError::Read(7)));
        assert(read_error == Err(SourceProfileError::Read(9)));
        assert(lone_nul == Err(SourceProfileError::Read(5)));
        assert(directory == Err(SourceProfileError::NotTrackedRegular));
        assert(short == Err(SourceProfileError::NotTrackedRegular));
        assert(extra == Err(SourceProfileError::NotTrackedRegular));
    }
}

fn isolation_cli_routes_the_original_borrowed_slots() {
    use policy::selected_checkout::route_isolation;
    proof {
        reveal_strlit("isolate-required-job");
        reveal_strlit("isolate-optional-job");
    }
    let selected = |event: &String, candidate: &String, revision: &String| -> (out: Result<u8, String>)
        requires event@ == "event"@, candidate@ == "candidate"@, revision@ == "revision"@,
        ensures out == Ok(1u8),
        { Ok(1) };
    let optional = |event: &String, candidate: &String, revision: &String, patterns: &String|
        -> (out: Result<u8, String>)
        requires event@ == "event"@, candidate@ == "candidate"@, revision@ == "revision"@,
            patterns@ == "patterns"@,
        ensures out == Ok(2u8),
        { Ok(2) };
    let required = |event: &String, candidate: &String, revision: &String,
        expected: Option<&String>, manifest: &String| -> (out: Result<u8, String>)
        requires event@ == "event"@, candidate@ == "candidate"@, revision@ == "revision"@,
            manifest@ == "manifest"@, expected is Some ==> expected.unwrap()@ == "expected"@,
        ensures out == Ok(if expected is Some { 4u8 } else { 3u8 }),
        { Ok(if expected.is_some() { 4 } else { 3 }) };

    let selected_args = vec!["isolate-selected-job".to_string(), "event".to_string(),
        "candidate".to_string(), "revision".to_string()];
    let selected_out = route_isolation(selected_args.as_slice(), selected, optional, required);
    assert(selected_out == Ok(1));
    let optional_args = vec!["isolate-optional-job".to_string(), "event".to_string(),
        "candidate".to_string(), "revision".to_string(), "patterns".to_string()];
    let optional_out = route_isolation(optional_args.as_slice(), selected, optional, required);
    assert(optional_out == Ok(2));
    let required_args = vec!["isolate-required-job".to_string(), "event".to_string(),
        "candidate".to_string(), "revision".to_string(), "manifest".to_string()];
    let required_out = route_isolation(required_args.as_slice(), selected, optional, required);
    assert(required_out == Ok(3));
    let detected_args = vec!["isolate-detected-job".to_string(), "event".to_string(),
        "candidate".to_string(), "revision".to_string(), "expected".to_string(),
        "manifest".to_string()];
    let detected_out = route_isolation(detected_args.as_slice(), selected, optional, required);
    assert(detected_out == Ok(4));
}

fn isolation_cli_rejects_other_signatures_before_calling_the_operations() {
    use policy::selected_checkout::route_isolation;
    let args = vec!["isolate-required-job".to_string(), "event".to_string(),
        "candidate".to_string(), "revision".to_string(), "expected".to_string(),
        "manifest".to_string()];
    proof {
        reveal_strlit("isolate-required-job");
        reveal_strlit("isolate-detected-job");
    }
    let rejected = route_isolation(args.as_slice(),
        |_: &String, _: &String, _: &String| -> Result<u8, String> requires false, { Ok(0) },
        |_: &String, _: &String, _: &String, _: &String| -> Result<u8, String>
            requires false, { Ok(0) },
        |_: &String, _: &String, _: &String, _: Option<&String>, _: &String|
            -> Result<u8, String> requires false, { Ok(0) });
    assert(rejected is Err);
}

fn required_manifest_stops_at_the_first_error_and_writes_the_observed_paths() {
    use policy::selected_checkout::prepare_required_manifest;

    let skip_diff = |_: &str, _: &str| -> Result<Vec<String>, String>
        requires false, { Ok(Vec::new()) };
    let skip_write = |_: u8, _: &[String]| -> Result<(), String>
        requires false, { Ok(()) };
    proof {
        reveal_strlit("wanted");
        reveal_strlit("actual");
        reveal_strlit("");
        reveal_strlit("base");
        reveal_strlit("head");
        reveal_strlit("elsewhere");
    }
    let mismatch = prepare_required_manifest(
        Some("wanted"), Some("actual"), "head", 17u8, skip_diff, skip_write,
    );
    assert(mismatch matches Err(error) && error@ == "candidate base differs from detection"@);
    let no_base = prepare_required_manifest(Some(""), None, "head", 17u8, skip_diff, skip_write);
    assert(no_base == Ok(true));

    let diff_failed = prepare_required_manifest(None, Some("base"), "head", 17u8,
        |base: &str, head: &str| -> (out: Result<Vec<String>, String>)
            requires base@ == "base"@, head@ == "head"@,
            ensures out matches Err(error) && error@ == "diff refused"@,
            { Err(String::from_str("diff refused")) },
        skip_write,
    );
    assert(diff_failed matches Err(error) && error@ == "diff refused"@);

    let diff = |base: &str, head: &str| -> (out: Result<Vec<String>, String>)
        requires base@ == "base"@, head@ == "head"@,
        ensures out matches Ok(paths) && paths@.len() == 1 && paths@[0]@ == "elsewhere"@,
        { Ok(vec!["elsewhere".to_string()]) };
    let write_failed = prepare_required_manifest(Some("base"), Some("base"), "head", 17u8, diff,
        |manifest: u8, paths: &[String]| -> (out: Result<(), String>)
            requires manifest == 17, paths@.len() == 1, paths@[0]@ == "elsewhere"@,
            ensures out matches Err(error) && error@ == "write refused"@,
            { Err(String::from_str("write refused")) },
    );
    assert(write_failed matches Err(error) && error@ == "write refused"@);

    let empty = prepare_required_manifest(None, Some("base"), "head", 17u8,
        |_: &str, _: &str| -> (out: Result<Vec<String>, String>)
            ensures out matches Ok(paths) && paths@.len() == 0,
            { Ok(Vec::new()) },
        |manifest: u8, paths: &[String]| -> (out: Result<(), String>)
            requires manifest == 17, paths@.len() == 0,
            ensures out == Ok(()),
            { Ok(()) },
    );
    assert(empty == Ok(false));
}

fn required_clear_passes_the_original_checkout_to_prepare() {
    use policy::selected_checkout::{Checkout, clear_checkout_manifest, isolate_after_clear};
    let prepare = |mode: Checkout<'static, u8, u8>| -> (out: Result<u8, String>)
        requires mode matches Checkout::Required { expected: Some(expected), manifest }
            && expected@ == "base"@ && manifest == 17,
        ensures out == Ok(7u8),
        { Ok(7) };
    let count = || -> (out: Result<usize, String>) ensures out == Ok(1usize), { Ok(1) };
    let release = || -> (out: Result<(), String>) ensures out == Ok(()), { Ok(()) };

    let removed = clear_checkout_manifest(
        Checkout::Required { expected: Some("base"), manifest: 17u8 },
        |manifest: u8| -> (out: Result<(), (bool, u8)>)
            requires manifest == 17, ensures out == Ok(()),
            { Ok(()) },
    );
    let prepared = isolate_after_clear(Ok(removed.unwrap()), prepare, count, release, release);
    assert(prepared == Ok(7));

    let absent = clear_checkout_manifest(
        Checkout::Required { expected: Some("base"), manifest: 17u8 },
        |manifest: u8| -> (out: Result<(), (bool, u8)>)
            requires manifest == 17, ensures out == Err((true, 29u8)),
            { Err((true, 29)) },
    );
    let prepared = isolate_after_clear(Ok(absent.unwrap()), prepare, count, release, release);
    assert(prepared == Ok(7));
}

fn clear_keeps_the_required_error_and_skips_other_modes() {
    use policy::selected_checkout::{Checkout, Scope, clear_checkout_manifest};
    let required: Checkout<'static, u8, u8> =
        Checkout::Required { expected: None, manifest: 17u8 };
    let denied = clear_checkout_manifest(required,
        |manifest: u8| -> (out: Result<(), (bool, u8)>)
            requires manifest == 17, ensures out == Err((false, 29u8)),
            { Err((false, 29)) },
    );
    assert(denied == Err((17u8, 29u8)));

    let no_remove = |_: u8| -> Result<(), (bool, u8)> requires false, { Ok(()) };
    let selected: Checkout<'static, u8, u8> = Checkout::Selected;
    let selected = clear_checkout_manifest(selected, no_remove);
    assert(selected matches Ok(Checkout::Selected));
    let optional: Checkout<'static, u8, u8> = Checkout::Optional(Scope::Registered(5u8));
    let optional = clear_checkout_manifest(optional, no_remove);
    assert(optional matches Ok(Checkout::Optional(Scope::Registered(5u8))));
}

fn worktree_frames_count_records_and_keep_path_newlines() {
    use policy::selected_checkout::{disposable, worktree_frame_count, worktree_frames_from};
    let empty = worktree_frame_count(&[]);
    let single = worktree_frame_count(&[b'w', b'\n', 0, b'H', 0, 0]);
    let linked = worktree_frame_count(&[b'a', 0, 0, b'b', 0, 0]);
    let lone_nul = worktree_frame_count(&[0, 0, 0]);
    let separators = worktree_frame_count(&[0, 0, 0, 0]);
    assert(empty == 0 && single == 1 && linked == 2 && lone_nul == 1 && separators == 0) by {
        reveal_with_fuel(worktree_frames_from, 8);
    }
    let empty_admitted = disposable(empty);
    let single_admitted = disposable(single);
    let linked_admitted = disposable(linked);
    assert(!empty_admitted && single_admitted && !linked_admitted);
}

fn checkout_release_preserves_names_and_the_first_deletion_error() {
    use policy::selected_checkout::{release_items, released_prefix};

    let none: &[&str] = &[];
    let no_remove = |_: &str| -> Result<(), String> requires false, { Ok(()) };
    let empty = release_items(none, no_remove);
    assert(empty is Ok) by {
        assert(none.len() == 0);
        if empty is Err {
            let error = empty->Err_0;
            let failed = choose|i: usize| i < none.len()
                && #[trigger] released_prefix(none@, no_remove, i as int)
                && no_remove.ensures((none@[i as int],), Err(error));
            assert(failed < none.len());
            assert(false);
        }
    }
    assert(empty->Ok_0 == ());

    let entries: &[&str] = &["zulu", "beta", "alpha"];
    let remove = |name: &str| -> (out: Result<(), String>)
        ensures if name@ == "zulu"@ { out == Ok(()) }
            else { out matches Err(error) && error@ == name@ },
    {
        if str::eq(name, "zulu") { Ok(()) } else { Err(String::from_str(name)) }
    };
    let rejected = release_items(entries, remove);
    assert(rejected matches Err(error) && error@ == "beta"@) by {
        reveal_strlit("zulu");
        reveal_strlit("beta");
        reveal_strlit("alpha");
        assert(entries.len() == 3);
        assert(entries@[0]@ == "zulu"@ && entries@[1]@ == "beta"@ && entries@[2]@ == "alpha"@);
        if rejected is Ok {
            assert(released_prefix(entries@, remove, 3));
            assert(remove.ensures((entries@[1],), Ok(())));
            assert(false);
        }
        let error = rejected->Err_0;
        let failed = choose|i: usize| i < entries.len()
            && #[trigger] released_prefix(entries@, remove, i as int)
            && remove.ensures((entries@[i as int],), Err(error));
        if failed == 0 {
            assert(remove.ensures((entries@[0],), Err(error)));
            assert(false);
        }
        if failed == 2 {
            assert(released_prefix(entries@, remove, 2));
            assert(remove.ensures((entries@[1],), Ok(())));
            assert(false);
        }
        assert(failed == 1);
        assert(remove.ensures((entries@[1],), Err(error)));
    }
}

fn isolation_preserves_the_first_failure_and_then_the_prepared_selection() {
    use policy::selected_checkout::isolate_after_clear;
    let skip_prepare = |_: ()| -> Result<u8, String> requires false, { Ok(0) };
    let skip_count = || -> Result<usize, String> requires false, { Ok(0) };
    let skip_removal = || -> Result<(), String> requires false, { Ok(()) };
    let prepare = |_: ()| -> (out: Result<u8, String>) ensures out == Ok(7u8), { Ok(7) };
    let cleared = isolate_after_clear(
        Err(String::from_str("clear refused")), skip_prepare, skip_count, skip_removal, skip_removal,
    );
    assert(cleared matches Err(error) && error@ == "clear refused"@);

    let preparation = isolate_after_clear(
        Ok(()),
        |_: ()| -> (out: Result<u8, String>) ensures out matches Err(error) && error@ == "write refused"@,
            { Err(String::from_str("write refused")) },
        skip_count, skip_removal, skip_removal,
    );
    assert(preparation matches Err(error) && error@ == "write refused"@);

    let linked = isolate_after_clear(
        Ok(()), prepare,
        || -> (out: Result<usize, String>) ensures out == Ok(2usize), { Ok(2) },
        skip_removal, skip_removal,
    );
    assert(linked matches Err(error)
        && error@ == "remote removal requires a disposable checkout without linked worktrees"@);

    let disposable = || -> (out: Result<usize, String>) ensures out == Ok(1usize), { Ok(1) };
    let removed = || -> (out: Result<(), String>) ensures out is Ok, { Ok(()) };
    let refused = || -> (out: Result<(), String>)
        ensures out matches Err(error) && error@ == "release refused"@,
        { Err(String::from_str("release refused")) };
    let bad_remote = isolate_after_clear(Ok(()), prepare, disposable, refused, skip_removal);
    assert(bad_remote matches Err(error) && error@ == "release refused"@);
    let bad_ref = isolate_after_clear(Ok(()), prepare, disposable, removed, refused);
    assert(bad_ref matches Err(error) && error@ == "release refused"@);
    let ready = isolate_after_clear(Ok(()), prepare, disposable, removed, removed);
    assert(ready == Ok::<u8, String>(7));
}

fn activity_cursor_is_not_a_url(repo:&str, branch:&str) {
    use policy::full_profile::{activity,valid_cursor};
    let args = activity(repo,branch,Some("A%2B~"));
    assert(args.len() == 8 && args@[3]@ == "repos/"@ + repo@ + "/activity"@ + "?after="@ + "A%2B~"@);
    assert(args@[5]@ == "ref=refs/heads/"@ + branch@ && args@[7]@ == "direction=desc"@);
    proof {
        reveal_strlit("%+~="); reveal_strlit("/"); reveal_strlit("");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("%+~=") && vstd::string::is_ascii("/") && vstd::string::is_ascii(""));
        assert("%+~=".spec_bytes() =~= seq![37u8,43,126,61]);
        assert("/".spec_bytes() =~= seq![47u8]);
        assert("".spec_bytes().len() == 0);
    }
    let opaque = valid_cursor("%+~=");
    let slash = valid_cursor("/");
    let empty = valid_cursor("");
    assert("/".spec_bytes()[0] == 47);
    assert(!slash && !empty);
    assert(opaque) by {
        let b = "%+~=".spec_bytes();
        assert forall|i:int| 0 <= i < b.len() implies
            #[trigger] b[i] == 37 || b[i] == 43 || b[i] == 126 || b[i] == 61 by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else { assert(i == 3); }
        }
    }
}

fn target_fields<'a,'b>(row:&'a (u8,&'b str,&'b str)) -> (r:(Option<&'a str>,Option<u64>,Option<&'a str>))
    ensures r == (Some(row.1),Some(2u64),Some(row.2)),
{ (Some(row.1),Some(2u64),Some(row.2)) }

fn target_window_and_original_row<'a>(branch:&str,name:&'a str,at:&'a str,published:&str)
    requires name@ == "refs/heads/"@ + branch@, policy::full_profile::valid_time(Some(at)),
        policy::full_profile::newer(published,at),
{
    use policy::full_profile::*;
    let prior = Target { previous:None, nearest:None };
    let w = Interval {branch,created:published,published};
    let row = (42u8,name,at);
    let pick = target_row(&w,prior,row,&target_fields);
    assert(pick matches Ok((s,false)) && s.nearest == Some(row) && s.previous.unwrap()@ == at@);
    let window = Interval {branch,created:at,published};
    assert(!newer(at,at));
    assert(!newer(at,published));
    let start = Target { previous:None, nearest:None };
    let hit = target_row(&window,start,row,&target_fields);
    assert(hit matches Err(e) && e@ == "target branch update time is ambiguous"@);
}

fn activity_transfer_failure(repo:&str, branch:&str, stamp:&str)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    use policy::full_profile::*;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut used = std::collections::BTreeSet::<String>::new();
    let start = Target { previous:None, nearest:None };
    let w = Interval {branch,created:stamp,published:stamp};
    let out = target_turn(repo,&w,None,start,&mut used,
        |a:&[String]| -> (r:Result<Vec<u8>,String>)
            requires a.len() == 11, a@[3]@ == "repos/"@ + repo@ + "/activity"@,
                a@[5]@ == "ref=refs/heads/"@ + branch@, a@[9]@ == "per_page=100"@, a@[10]@ == "--include"@,
            ensures r matches Err(e) && e@ == "offline"@,
            { Err("offline".to_string()) },
        |_:&[u8]| -> Result<(&str,Vec<u8>),String> { Ok(("",Vec::new())) },
        |_:&u8| { (None,None,None) }, |_:&str| { None });
    assert(out matches Err(e) && e@ == "offline"@);
    assert(used.deep_view() == Set::<Seq<char>>::empty());
}

fn target_empty_tail_keeps_the_selected_tip(repo:&str, branch:&str, at:&str, stamp:&str)
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy::full_profile::valid_time(Some(at)),
        policy::full_profile::newer(stamp,at),
{
    use policy::full_profile::*;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut used = std::collections::BTreeSet::<String>::new();
    used.insert("next".to_string());
    let ghost before = used.deep_view();
    let start = Target { previous:Some(at.to_string()), nearest:Some(7u8) };
    let w = Interval {branch,created:stamp,published:stamp};
    let out = target_turn(repo,&w,Some("next"),start,&mut used,
        |_:&[String]| -> (r:Result<Vec<u8>,String>) ensures r is Ok, { Ok(Vec::new()) },
        |_:&[u8]| -> (r:Result<(&str,Vec<u8>),String>)
            ensures r is Ok && r.unwrap().1.len() == 0,
            { Ok(("",Vec::new())) },
        |_:&u8| { (None,None,None) },
        |_:&str| -> (s:Option<Option<&str>>) ensures s is None, { None });
    assert(out == Ok::<_,String>(TargetPage::Done(Some(7u8))));
    assert(used.deep_view() == before);
}

fn digest_error_keeps_bound_head(o:policy::full_profile::WorktreeOrigin)
    requires o.publication is Some, policy::full_profile::fixed_source(o,true,"base","head"),
        o.publication.unwrap().source_ref@ == "topic"@,
{
    use policy::full_profile::*;
    proof {
        reveal_strlit("refs/heads/"); reveal_strlit("topic"); reveal_strlit("refs/heads/topic");
        assert("refs/heads/topic"@ =~= "refs/heads/"@ + "topic"@);
        reveal_strlit("2000-02-29T23:59:59Z");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("2000-02-29T23:59:59Z"));
        assert("2000-02-29T23:59:59Z".spec_bytes() =~=
            seq![50u8,48,48,48,45,48,50,45,50,57,84,50,51,58,53,57,58,53,57,90]);
        assert(valid_time(Some("2000-02-29T23:59:59Z")));
    }
    let mut origin = o;
    let out = bind_history(&mut origin,true,"base","head","now",true,
        |_:&GithubBranchPublication,_:&str,_:&str,force:bool| -> (r:Result<Vec<u8>,String>)
            requires !force,
            ensures r matches Ok(v) && v.len() == 1,
            { Ok(vec![1u8]) },
        |_:&u8| -> (r:PushFields)
            ensures r.kind == Some("push"), r.id == Some(7u64), r.name == Some("refs/heads/topic"),
                r.time == Some("2000-02-29T23:59:59Z"),
            { PushFields {kind:Some("push"),id:Some(7),name:Some("refs/heads/topic"),time:Some("2000-02-29T23:59:59Z")} },
        |_:&u8| { None },
        |_:&GithubBranchPublication| -> (r:Result<String,String>)
            ensures r matches Err(e) && e@ == "digest unavailable"@,
            { Err("digest unavailable".to_string()) });
    assert(out matches Err(e) && e@ == "digest unavailable"@);
    assert(origin.source_context_sha256 == o.source_context_sha256);
    assert(origin.publication is Some && origin.publication.unwrap().head_publication is Some);
    assert(origin.publication.unwrap().head_publication.unwrap().activity == 7);
}

fn cutoff_includes_equal_but_not_proper_extensions() {
    use policy::full_profile::later;
    proof {
        reveal_strlit("2"); reveal_strlit("20");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("2") && vstd::string::is_ascii("20"));
        assert("2".spec_bytes() =~= seq![50u8]);
        assert("20".spec_bytes() =~= seq![50u8,48]);
    }
    let same = later("20","20");
    let longer = later("20","2");
    let shorter = later("2","20");
    assert(!same && longer && !shorter);
}

fn tail_field(_row:&u8) -> (s:Option<&str>) ensures s == Some("head"), { Some("head") }

fn tail_match_precedes_missing_id(branch:&str) {
    use policy::full_profile::*;
    let rows = vec![1u8,2u8];
    let tail = tail_field;
    let result = fixed_push(&rows,branch,"head",|_:&u8| -> (r:PushFields)
        ensures r.kind == Some("push"), r.id is None,
        { PushFields {kind:Some("push"),id:None,name:None,time:None} },
        tail);
    assert(!different_head(&rows[1],"head",tail));
    assert(result matches Err(e) && e@ == "missing or ambiguous fixed head push"@);
}

fn lone_push_requires_id_first(branch:&str, head:&str) {
    use policy::full_profile::*;
    let rows = vec![1u8];
    let result = fixed_push(&rows,branch,head,|_:&u8| -> (r:PushFields)
        ensures r.kind == Some("force_push"), r.id is None,
        { PushFields {kind:Some("force_push"),id:None,name:None,time:None} },
        |_:&u8| { None });
    assert(result matches Err(e) && e@ == "missing fixed head activity ID"@);
}

fn history_error_preserves_origin(start:policy::full_profile::WorktreeOrigin,head:&str,observed:&str)
    requires start.publication is Some, start.publication.unwrap().head_publication is None,
{
    use policy::full_profile::*;
    let mut origin = start;
    let out = bind_history(&mut origin,false,"base",head,observed,false,
        |_:&GithubBranchPublication,h:&str,t:&str,force:bool| -> (r:Result<Vec<u8>,String>)
            requires h == head, t == observed, force,
            ensures r matches Err(e) && e@ == "unavailable"@,
            { Err("unavailable".to_string()) },
        |_:&u8| { PushFields {kind:None,id:None,name:None,time:None} },
        |_:&u8| { None }, |_:&GithubBranchPublication| { Ok(String::new()) });
    assert(out matches Err(e) && e@ == "unavailable"@);
    assert(origin == start);
}

fn stale_receipt_precedes_rewrite_lookup(o:policy::full_profile::WorktreeOrigin)
    requires o.publication is Some, o.publication.unwrap().head_publication is Some,
{
    use policy::full_profile::*;
    let mut origin = o;
    let out = bind_history(&mut origin,false,"base","head","now",false,
        |_:&GithubBranchPublication,_:&str,_:&str,_:bool| -> (r:Result<Vec<u8>,String>)
            ensures r matches Ok(v) && v.len() == 0, { Ok(Vec::new()) },
        |_:&u8| { PushFields {kind:None,id:None,name:None,time:None} },
        |_:&u8| { None }, |_:&GithubBranchPublication| { Ok(String::new()) });
    assert(out matches Err(e) && e@ == "unexpected fixed head publication"@);
    assert(origin == o);
}

fn second_sixty_is_rejected() {
    use policy::full_profile::timestamp;
    proof {
        reveal_strlit("2026-12-03T08:23:60Z");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("2026-12-03T08:23:60Z"));
        assert("2026-12-03T08:23:60Z".spec_bytes() =~=
            seq![50u8,48,50,54,45,49,50,45,48,51,84,48,56,58,50,51,58,54,48,90]);
    }
    let result = timestamp("2026-12-03T08:23:60Z");
    assert(result is None);
}

fn last_second_of_leap_day() {
    use policy::full_profile::timestamp;
    proof {
        reveal_strlit("2000-02-29T23:59:59Z");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("2000-02-29T23:59:59Z"));
        assert("2000-02-29T23:59:59Z".spec_bytes() =~=
            seq![50u8,48,48,48,45,48,50,45,50,57,84,50,51,58,53,57,58,53,57,90]);
    }
    let result = timestamp("2000-02-29T23:59:59Z");
    assert(result == Some("2000-02-29T23:59:59Z"));
}

fn template_destination_is_required_even_when_disabled() {
    use policy::full_profile::template_event;
    let result = template_event(false,Some(0),None,None,"",None,None,None,"",None,"");
    assert(result matches Err(e) && e@ == "missing destination repository ID"@);
}

fn template_source_identity_precedes_name(repo:&str, branch:&str) {
    use policy::full_profile::template_repository;
    let result = template_repository(42,repo,branch,Some(42),Some(repo),Some(branch),
        false,Some(42),None,None,None);
    assert(result matches Err(e) && e@ == "invalid generating repository ID"@);
    let other = template_repository(42,repo,branch,Some(3),Some(repo),Some(branch),
        true,None,None,None,None);
    assert(other matches Err(e) && e@ == "destination repository differs from branch creation"@);
}

fn template_birth_uses_only_the_single_row(branch:&str, before:&str, candidate:&str, created:&str) {
    use policy::full_profile::{TemplateBirth,template_birth};
    let mut rows = Vec::new();
    rows.push(0u64);
    let read = |id:&u64| -> (b:TemplateBirth)
        ensures b.id == Some(*id),
        { TemplateBirth { branch:None, id:Some(*id), time:None, kind:None, before:None, after:None } };
    let one = template_birth(Some(&rows),branch,before,candidate,created,read);
    assert(one matches Err(e) && e@ == "GitHub branch activity identity mismatch"@);
    let mut two = Vec::new();
    two.push(0u64);
    two.push(10);
    let both = template_birth(Some(&two),branch,before,candidate,created,read);
    assert(both == Ok::<_,&str>(None));
}

fn template_source_preserves_the_full_oid(head:&str)
    requires policy::object_id(head.spec_bytes()),
{
    let tip = policy::full_profile::template_tip(Some(head));
    assert(tip == Some(head));
}

fn zero_activity_first(branch:&str, name:&str) {
    let r = policy::full_profile::checked_activity(branch,Some(name),Some(0),None);
    assert(r matches Err(e) && e@ == "GitHub branch activity identity mismatch"@);
}

fn divergent_head_before_missing_dates(source:&str, target:&str, branch:&str, repo:&str, head:&str)
    requires policy::full_profile::portable(source),policy::full_profile::portable(target),
        branch@ != source@,policy::object_id(head.spec_bytes()),policy::full_profile::repository_name(repo.spec_bytes()),
{
    use policy::full_profile::*;
    let f = PullFields {
        source_ref:Some(source),target_ref:Some(target),repository:Some(repo),
        target_repository:Some(repo),run_repository:Some(repo),head_repository:Some(repo),
        head_branch:Some(branch),head:Some(head),run_head:Some(head),opened:None,observed:None,
    };
    let r = publication_input(repo,f);
    assert(r matches Err(e) && e@ == "published PR repository, branch or head differs from the native run"@);
}

fn ambiguous_creation_before_row_errors() {
    let mut pages = Vec::new();
    pages.push(0u8);
    pages.push(0u8);
    let r = policy::full_profile::one_creation(Some(&pages));
    assert(r matches Err(e) && e@ == "missing or ambiguous GitHub branch creation"@);
}

fn target_and_comparison_errors() {
    use policy::full_profile::*;
    let absent = publication_target::<u8>(None);
    let missing = publication_target(Some((0u8,None)));
    let mismatch = publication_fork("expected",Some("wrong"),None);
    assert(absent matches Err(e) && e@ == "no target branch update before publication"@);
    assert(missing matches Err(e) && e@ == "target branch was absent or invalid at publication"@);
    assert(mismatch matches Err(e) && e@ == "publication comparison base mismatch"@);
}

fn publication_keeps_original_digest_error(p:policy::full_profile::GithubBranchPublication) {
    use policy::full_profile::*;
    let out = publication_origin(p,"fork",|_:&GithubBranchPublication| -> (r:Result<String,String>)
        ensures r matches Err(e) && e@ == "digest unavailable"@,
        { Err("digest unavailable".to_string()) });
    assert(out matches Err(e) && e@ == "digest unavailable"@);
}

fn explicit_context_rejects_push() {
    use policy::full_profile::*;
    let doc = ContextFields {v2:true,kind:Some("push"),base:None,candidate:None,tip:None,branch:None};
    let out = parse_context(doc,None);
    assert(out matches Err(e) && e@ == "full CI requires explicit context v2 and integration/delivery role"@);
}

fn malformed_candidate_before_range(base:&str)
    requires policy::object_id(base.spec_bytes()),
{
    use policy::full_profile::*;
    let doc = ContextFields {v2:true,kind:Some("delivery"),base:Some(base),candidate:None,tip:None,branch:None};
    let out = parse_context(doc,None);
    assert(out matches Err(e) && e@ == "full context candidate OID required"@);
}

fn push_needs_explicit_delta(base:&str, head:&str)
    requires policy::object_id(base.spec_bytes()),policy::object_id(head.spec_bytes()),
{
    use policy::full_profile::*;
    let doc = ContextFields {v2:true,kind:Some("push"),base:Some(base),candidate:Some(head),
        tip:Some(base),branch:None};
    let native = NativeRange {event:"push",detected:Some("push"),source:Some("push-before-after"),
        initial:None,head:Some(head),before:Some(base),after:Some(head),base:Some(base),
        candidate:Some(head),branch:None};
    let out = parse_context(doc,Some(native));
    assert(out matches Err(e) && e@ == "automatic push context disagrees with the native range"@);
}

fn pull_tip_before_source(base:&str, head:&str)
    requires policy::object_id(base.spec_bytes()),policy::object_id(head.spec_bytes()),base@ != head@,
{
    use policy::full_profile::*;
    let doc = ContextFields {v2:true,kind:Some("integration"),base:Some(base),candidate:Some(head),
        tip:Some(head),branch:None};
    let native = NativeRange {event:"pull_request",detected:None,source:None,initial:Some(false),
        head:None,before:None,after:None,base:Some(base),candidate:Some(head),branch:None};
    let out = parse_context(doc,Some(native));
    assert(out matches Err(e) && e@ == "exact full context disagrees with automatic event endpoints"@);
}

fn published_head_before_invalid_endpoint(row:&policy::full_profile::OriginObservation)
    requires row.origin.portable_fields(), row.origin.publication is Some,
        row.origin.source_head@ != row.origin.publication.unwrap().first_remote_commit@,
{
    use policy::full_profile::*;
    let out = row.checked_publication("","",false,false,
        |_:&GithubBranchPublication| -> Result<String,String> { Ok("".to_string()) });
    assert(out matches Err(e) && e@ == "origin fields disagree with the recorded GitHub publication"@);
}

fn original_publication_is_returned(row:&policy::full_profile::OriginObservation,base:&str,head:&str)
    requires row.origin.portable_fields(),row.origin.publication is Some,
        row.origin.agrees(&row.origin.publication.unwrap()),row.observed_at@.len() > 0,
        policy::object_id(base.spec_bytes()), policy::object_id(head.spec_bytes()),
{
    use policy::full_profile::*;
    let hash = |_:&GithubBranchPublication| -> (r:Result<String,String>)
        ensures r matches Ok(s) && s@ == row.origin.source_context_sha256@,
        { Ok(row.origin.source_context_sha256.clone()) };
    let out = row.checked_publication(base,head,false,true,hash);
    assert(out == Ok::<_,String>(&row.origin.publication.unwrap()));
}

fn fixed_platform_policy() {
    use policy::full_profile::{role_policy,all_pins,context_range,date_valid};
    let fallback = role_policy(true,true,1);
    let wrong = role_policy(false,true,1);
    let ambiguous = role_policy(true,true,2);
    let partial = all_pins(7,6,false);
    let stale = context_range(true,false,true,false);
    let leap = date_valid(2000,2,29,true);
    let invalid = date_valid(1900,2,29,true);
    assert(fallback && !wrong && !ambiguous && !partial && !stale && leap && !invalid);
}

fn ambiguous_branch_history_is_rejected() {
    use policy::full_profile::{target_activity,source_activity,history,observation};
    let tied = target_activity(false,false,true,true,true);
    let old = target_activity(false,false,false,true,true);
    let broken = source_activity(true,false,true,false,false,true,true,true,true,false,true);
    let stale = history(false,true,true);
    let missed = observation(true,false,true,false,false);
    assert(tied is Ambiguous && old is Done && broken is Err && stale is Err && missed is Err);
}

fn runner_path_preserves_the_first_failure_and_the_original_file() {
    use policy::units::checked_runner;
    proof { reveal_strlit("tools/bin"); reveal_strlit(""); }
    let invalid = checked_runner("tools/../runner",Err("lexical".to_owned()),Some("tools/bin"),
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(invalid matches Err(e) && e@ == "lexical"@);
    let local = checked_runner("runner",Ok(()),Some(""),
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(local == Ok::<&str,String>("runner"));
    let absent = checked_runner("runner",Ok(()),None,
        |_:&str| -> Result<(),String> requires false, { Ok(()) });
    assert(absent == Ok::<&str,String>("runner"));
    let denied = checked_runner("tools/bin/runner",Ok(()),Some("tools/bin"),
        |p:&str| -> (r:Result<(),String>)
            requires p == "tools/bin",
            ensures r matches Err(e) && e@ == p@,
        { Err(p.to_owned()) });
    assert(denied matches Err(e) && e@ == "tools/bin"@);
    let allowed = checked_runner("tools/bin/runner",Ok(()),Some("tools/bin"),
        |p:&str| -> (r:Result<(),String>)
            requires p == "tools/bin",
            ensures r == Ok::<(),String>(()),
        { Ok(()) });
    assert(allowed == Ok::<&str,String>("tools/bin/runner"));
}

fn paths_and_action_names() {
    let bad = [97u8,47,46,46,47,98];
    let parent = policy::files::lexical_path(&bad);
    assert(policy::files::unsafe_position(bad@,2));
    assert(!parent);
    let name = policy::files::lexical_path(&[97u8,47,46,46,98]);
    let absolute = policy::files::lexical_path(&[47u8,97]);
    let action = policy::identifier(&[97u8,47,98],true);
    let label = [97u8,47,98];
    let unit = policy::identifier(&label,false);
    assert(!policy::identifier_byte(label@[1],false));
    assert(!unit);
    let duplicate = policy::actions_lock::choose_action(true,true,true);
    let overflow = policy::files::stream_total(u64::MAX,1);
    assert(name);
    assert(!absolute);
    assert(action);
    assert(duplicate is None);
    assert(overflow is None);
}

fn native_pull_source_identity() {
    proof {
        reveal_strlit("integration/source");
        reveal_strlit("integration/other");
        reveal_strlit("");
    }
    let same = policy::pull_source_matches(Some("integration/source"), Some("integration/source"));
    let other = policy::pull_source_matches(Some("integration/source"), Some("integration/other"));
    let missing = policy::pull_source_matches(None, None);
    let empty = policy::pull_source_matches(Some(""), Some(""));
    assert(same && !other && !missing && !empty);
}

fn worktree_history_admission() {
    proof {
        reveal_strlit("ahead"); reveal_strlit("identical"); reveal_strlit("diverged");
        reveal_strlit("base"); reveal_strlit("other");
        assert("base"@[0] != "other"@[0]);
        assert("diverged"@[0] != "ahead"@[0] && "diverged"@[0] != "identical"@[0]);
    }
    let ahead = policy::worktree_ancestor("base",Some("base"),Some("base"),Some("ahead"));
    let same = policy::worktree_ancestor("base",Some("base"),Some("base"),Some("identical"));
    let other = policy::worktree_ancestor("base",Some("base"),Some("other"),Some("ahead"));
    let diverged = policy::worktree_ancestor("base",Some("base"),Some("base"),Some("diverged"));
    assert(ahead);
    assert(same);
    assert(!other);
    assert(!diverged);
}

fn budget_boundaries(cap: u64)
    requires cap < 0x7ff0_0000_0000_0000u64,
{
    use policy::budget::admitted_seconds;
    let exhausted = admitted_seconds(0, cap);
    let negative_zero = admitted_seconds(0x8000_0000_0000_0000u64, cap);
    let exact = admitted_seconds(cap, cap);
    let over = admitted_seconds(cap+1, cap);
    let infinity = admitted_seconds(0x7ff0_0000_0000_0000u64, cap);
    let nan = admitted_seconds(0x7ff8_0000_0000_0000u64, cap);
    let negative = admitted_seconds(0xbff0_0000_0000_0000u64, cap);
    assert(exhausted && negative_zero && exact && !over && !infinity && !nan && !negative);
}

fn shared_balance_boundaries(initial: u64, elapsed_balance: u64, child: i32)
    requires initial < 0x7ff0_0000_0000_0000u64,
{
    use policy::budget::{settle_balance, settled_status};
    let balance = settle_balance(initial, elapsed_balance, child);
    assert(balance <= initial);
    assert(child == 124 || child == 137 ==> balance == 0);
    let exhausted = settled_status(0, 0);
    let actual = settled_status(child, balance);
    assert(exhausted == 124);
    assert(child != 0 ==> actual == child);
}

fn budget_process_status_boundaries(signal: i32, normal: i32)
    requires 1 <= signal <= 127, 0 <= normal <= 255,
{
    use policy::budget::budget_exit_code;
    let raw = budget_exit_code(-signal, false);
    let shell = budget_exit_code(-signal, true);
    let exit = budget_exit_code(normal, true);
    let term = budget_exit_code(-15, true);
    let original = budget_exit_code(-15, false);
    assert(raw as int == 256 - signal as int);
    assert(shell as int == 128 + signal as int);
    assert(exit as int == normal as int);
    assert(term == 143 && original == 241);
}

fn charge_boundaries(limit_bits: u64, limit: u32)
    requires limit_bits < 0x7ff0_0000_0000_0000u64, limit > 0,
{
    use policy::budget::admitted_charge;
    let exact = admitted_charge(limit_bits, limit_bits, limit, limit);
    let over = admitted_charge(limit_bits+1, limit_bits, limit, limit);
    let empty = admitted_charge(0, limit_bits, 0, limit);
    let excess_limit = admitted_charge(0, limit_bits, limit, limit-1);
    let negative_zero = admitted_charge(0x8000_0000_0000_0000u64, limit_bits, limit, limit);
    assert(exact && negative_zero && !over && !empty && !excess_limit);
}

fn preparation_arguments(name:String,other:String,manifest:String)
    requires name@ != other@,
{
    use policy::{profile_selection::Selection, units::Scope};
    let request = Selection::Unit{unit:name.clone()};
    let job = Some(Scope::Unit{unit:name.clone()});
    let wrong = Scope::Unit{unit:other};
    let bare = Selection::All;
    let collect = Selection::Collect;
    let agg = Some(Scope::Collect{manifest});
    let unit_args = request.request().argv();
    let declared = Scope::short_argv(&job);
    let combined = collect.request().argv();
    let suffix = Scope::short_argv(&agg);
    let all = bare.request().argv();
    let absent = Scope::short_argv(&None);
    assert(absent@.len()==0);
    assert(all@.len()==0);
    assert(unit_args@.len()==2 && declared@.len()==2);
    assert(unit_args@[0]@ == "--unit"@ && unit_args@[1]@ == name@);
    assert(declared@[0]@ == "--unit"@ && declared@[1]@ == name@);
    assert(combined@.len()==1 && combined@[0]@ == "--collect"@);
    assert(suffix@.len()==1 && suffix@[0]@ == "--collect"@);
    let none = bare.matches(&None);
    let missing = request.matches(&None);
    let named = request.matches(&job);
    let mismatch = request.matches(&Some(wrong));
    let extra = bare.matches(&agg);
    let mixed = request.matches(&agg);
    let match_collect = collect.matches(&agg);
    assert(none && !missing && named && !mismatch && !extra && !mixed && match_collect);
}

fn inventory_profile_for_requests(current:&str, alternate:&str, unit:String) {
    use policy::profile_selection::Selection;
    let bare = Selection::All.profile(true,current,Some(alternate));
    let agg = Selection::Collect.profile(true,current,Some(alternate));
    let selected = Selection::Unit{unit};
    let denied = selected.profile(true,current,Some(alternate));
    let fallback = selected.profile(true,current,None);
    let regular = selected.profile(false,current,Some(alternate));
    assert(bare == Ok::<&str,String>(alternate));
    assert(denied matches Err(e) && e@ == "initial inventory requires the standalone bare check"@);
    assert(agg matches Err(e) && e@ == "initial inventory requires the standalone bare check"@);
    assert(fallback == Ok::<&str,String>(current) && regular == fallback);
}

fn preparation_and_cli_boundaries(current: &str, alternate: &str, code: u8) {
    use policy::{cli_completion::diagnostic_exit,retained_descriptors::transfer_marker,
        initial_profile::inventory_header,profile_selection::selected_profile,session_completion::complete_line};
    let wrong = diagnostic_exit(code,None);
    let agreed = diagnostic_exit(code,Some(code as i32));
    let first = selected_profile(true,true,current,Some(alternate));
    let scoped = selected_profile(true,false,current,Some(alternate));
    let regular = selected_profile(false,false,current,Some(alternate));
    let good = complete_line(&[42u8,10u8]); let cut = complete_line(&[42u8]);
    let last = inventory_header("chrono-initial-check/v2",true,1,67108864);
    let large = inventory_header("chrono-initial-check/v2",true,1,67108865);
    let marker = transfer_marker(1,1,false); let lost = transfer_marker(1,1,true);
    assert(!wrong && agreed && first==Some(alternate) && scoped.is_none() && regular==Some(current));
    assert(good && !cut && last && !large && marker && !lost);
}

#[cfg(verus_keep_ghost)]
fn wire_integer_boundary() {
    let exact = policy::codec::needs_binary64(9007199254740991);
    let boundary = policy::codec::needs_binary64(9007199254740992);
    let rounded = policy::codec::needs_binary64(9007199254740993);
    assert(!exact && boundary && rounded);
}

#[cfg(verus_keep_ghost)]
fn digest_wire_pairs(digest: &[u8; 32], at: usize)
    requires at < 32,
{
    let text = policy::files::digest_ascii(digest);
    assert(text@[2 * at as int] == policy::files::hex_ascii(digest@[at as int] as int / 16));
    assert(text@[2 * at as int + 1] == policy::files::hex_ascii(digest@[at as int] as int % 16));
}


#[cfg(verus_keep_ghost)]
fn required_check_input_admission(n: usize, flag: &str, seen: bool, value: Option<&str>, absolute: bool, same: bool) {
    use policy::check_inputs::*;
    let paired = paired_arguments(n);
    assert(paired == (n > 1 && n % 2 != 0));
    let accepted = admissible_option(flag, seen);
    assert(accepted == (!seen && (flag@ == "--event-env"@ || flag@ == "--payload-env"@
        || flag@ == "--revision-env"@ || flag@ == "--repository-env"@ || flag@ == "--config"@)));
    let config = config_argument(value);
    match value {
        None => { assert(config is Err); }
        Some(path) => { assert(config is Ok && config.unwrap()@ == path@); }
    }
    let routed = standalone_event(flag, seen, same, absolute);
    assert(routed == if flag@ == "workflow_dispatch"@ { true }
        else if flag@ == "push"@ { (seen && same) || (!seen && !same && absolute) } else { false });
    let bound = bounded_request(n);
    assert(bound == (n < 67108865));
    let compare = || -> (result: Result<bool, String>)
        ensures result == Ok::<bool, String>(same),
    { Ok(same) };
    let observed = source_root(absolute, compare);
    assert(observed == Ok::<bool, String>(absolute && same));
}

#[cfg(verus_keep_ghost)]
fn registered_environment_uses_the_given_key(key: &str, invalid_key: &str, observed: String)
    requires
        policy::check_inputs::environment_name(key.spec_bytes()),
        !policy::check_inputs::environment_name(invalid_key.spec_bytes()),
{
    use policy::check_inputs::read_named_environment;
    let missing = read_named_environment("--event-env", None,
        |_: &str| -> (out: Option<String>) requires false, { None });
    let invalid = read_named_environment("--event-env", Some(invalid_key),
        |_: &str| -> (out: Option<String>) requires false, { None });
    let unreadable = read_named_environment("--event-env", Some(key),
        |actual: &str| -> (out: Option<String>)
            requires actual@ == key@,
            ensures out.is_none(),
        { None });
    let value = read_named_environment("--event-env", Some(key),
        |actual: &str| -> (out: Option<String>)
            requires actual@ == key@,
            ensures out == Some(observed),
        { Some(observed) });
    assert(missing matches Err(e) && e@ == "missing registered native input "@ + "--event-env"@);
    assert(invalid matches Err(e) && e@ == "invalid native input environment binding"@);
    assert(unreadable matches Err(e) && e@ == "missing/non-UTF8 native input "@ + key@);
    assert(value == Ok::<_, String>(observed));
}

#[cfg(verus_keep_ghost)]
fn event_git_checks_only_the_bound_config(candidate: &str, invalid_id: &str, problem: String)
    requires policy::object_id(candidate.spec_bytes()), !policy::object_id(invalid_id.spec_bytes()),
{
    use policy::event_inputs::{event_configuration, verify_bound_config};
    let configuration = event_configuration(candidate, Some("registered.json"));
    assert(configuration == Ok::<_, &str>("registered.json"));
    let invalid = event_configuration(invalid_id, None);
    assert(invalid matches Err(e) && e@ == "invalid full candidate OID"@);
    let missing = event_configuration(candidate, None);
    assert(missing matches Err(e) && e@ == "CI requires facts_config"@);
    let unbound = verify_bound_config(candidate, false,
        |_: &str| -> (out: Result<(), String>) requires false, { Ok(()) });
    assert(unbound matches Err(e) && e@ == "CI requires a full v3 facts_config"@);
    let original = verify_bound_config(candidate, true,
        |actual: &str| -> (out: Result<(), String>)
            requires actual@ == candidate@,
            ensures out == Err::<(), String>(problem),
        { Err(problem) });
    assert(original == Err::<(), String>(problem));
}

#[cfg(verus_keep_ghost)]
fn detector_checks_actual_job_and_all_paths_in_order(
    paths: &[String], ordered_rows: &[Option<&str>], reversed_rows: &[Option<&str>],
    local_action: &str, fixed_action: &str,
)
    requires
        paths.len() == 2,
        ordered_rows.len() == 2,
        policy::gating::delta_row(&paths@[0], ordered_rows@[0]),
        policy::gating::delta_row(&paths@[1], ordered_rows@[1]),
        reversed_rows.len() == 2,
        !policy::gating::delta_row(&paths@[0], reversed_rows@[0]),
        local_action.spec_bytes().len() < 2 || local_action.spec_bytes()[0] != b'$',
        fixed_action.spec_bytes().len() >= 2,
        fixed_action.spec_bytes()[0] == b'$', fixed_action.spec_bytes()[1] == b'/',
{
    use policy::gating::{agreed_delta, component_reference, detector_identity};
    let detect = detector_identity("detect");
    let other = detector_identity("aggregate");
    assert(detect.is_ok() && (other matches Err(e) && e@ == "detector job identity mismatch"@));
    let missing = agreed_delta(paths, None);
    assert(missing is Err);
    let ordered = agreed_delta(paths, Some(ordered_rows));
    let reversed = agreed_delta(paths, Some(reversed_rows));
    assert(ordered == Ok::<_, &str>(2) && reversed is Err);
    let local = component_reference(local_action);
    let fixed = component_reference(fixed_action);
    assert(local@ == "./"@ + local_action@ && fixed@ == fixed_action@);
    let aggregate = policy::gating::gated_job_key(None);
    assert(aggregate@ == "aggregate"@);
    let when = policy::gating::unit_condition(aggregate.as_str());
    assert(when@ == "    needs: detect\n    if: ${{ needs.detect.outputs."@
        + "aggregate"@ + " == 'true' }}\n"@);
}

#[cfg(verus_keep_ghost)]
fn component_checkout_requires_a_path_separator(path: &[u8], child_path: &[u8], neighbour_path: &[u8])
    requires path.len() < child_path.len(), path.len() < neighbour_path.len(),
        child_path@.take(path.len() as int) == path@,
        neighbour_path@.take(path.len() as int) == path@,
        child_path@[path.len() as int] == b'/', neighbour_path@[path.len() as int] != b'/',
{
    let same = policy::gating::checkout_contains(path, path);
    let child = policy::gating::checkout_contains(path, child_path);
    let neighbour = policy::gating::checkout_contains(path, neighbour_path);
    assert(same && child && !neighbour);
}

#[cfg(verus_keep_ghost)]
fn workflow_tail_forwards_the_unit_and_aggregate_results(original: String, aggregate_error: String) {
    use policy::gating::finish_workflow;
    let stop = finish_workflow(Err::<u8, _>(original), Some("profile"),
        |_: u8| -> (out: Result<u8, String>) requires false, { Ok(0) },
        |_: u8, _: &str| -> (out: Result<u8, String>) requires false, { Ok(0) });
    assert(stop == Err::<u8, _>(original));
    let stop = finish_workflow(Ok(1u8), Some("profile"),
        |prefix: u8| -> (out: Result<u8, String>)
            requires prefix == 1, ensures out == Err::<u8, _>(aggregate_error),
        { Err(aggregate_error) },
        |_: u8, _: &str| -> (out: Result<u8, String>) requires false, { Ok(0) });
    assert(stop == Err::<u8, _>(aggregate_error));
    let body = finish_workflow(Ok(1u8), Some("profile"),
        |prefix: u8| -> (out: Result<u8, String>)
            requires prefix == 1, ensures out == Ok::<_, String>(2),
        { Ok(2) },
        |prefix: u8, profile: &str| -> (out: Result<u8, String>)
            requires prefix == 2, profile@ == "profile"@,
            ensures out == Ok::<_, String>(3),
        { Ok(3) });
    assert(body == Ok::<_, String>(3));
}

#[cfg(verus_keep_ghost)]
fn detector_output_retention_and_append_preserve_first_error(raw: &str, failure: String) {
    use policy::gating::deliver_detection;
    let result = deliver_detection(true, raw,
        |input: &str| -> (out: Result<(), String>)
            requires input@ == raw@, ensures out == Err::<(), _>(failure),
        { Err(failure.clone()) },
        |_: &str| -> (out: Result<u8, String>) requires false, { Ok(0) },
        |_: u8| -> (out: Result<(), String>) requires false, { Ok(()) });
    assert(result == Err::<(), _>(failure));
    let result = deliver_detection(false, raw,
        |_: &str| -> (out: Result<(), String>) requires false, { Ok(()) },
        |input: &str| -> (out: Result<u8, String>) requires input@ == raw@,
            ensures out == Err::<u8, _>(failure),
        { Err(failure) },
        |_: u8| -> (out: Result<(), String>) requires false, { Ok(()) });
    assert(result == Err::<(), _>(failure));
}

#[cfg(verus_keep_ghost)]
fn event_payload_failure_precedes_revision(event: String, path: String, failure: String) {
    let result = policy::check_inputs::native_event_inputs(
        |flag: &'static str| -> (out: Result<String, String>)
            requires flag@ == "--event-env"@ || flag@ == "--payload-env"@,
            ensures out == if flag@ == "--event-env"@ { Ok(event) } else { Ok(path) },
        { if flag == "--event-env" { Ok(event.clone()) } else { Ok(path.clone()) } },
        |name: String| -> (out: Result<u8, String>)
            requires name == path,
            ensures out == Err::<u8, _>(failure),
        { Err(failure) });
    assert(result == Err::<_, String>(failure));
}

#[cfg(verus_keep_ghost)]
fn preserved_scope_receives_canonical_suffix(scope: Option<policy::units::Scope>)
    requires scope matches Some(policy::units::Scope::Collect { .. }),
{
    let result = policy::units::append_job_arguments(Some(1u8), &scope,
        |raw: u8, argv: Vec<String>|
            requires raw == 1, argv.len() == 1, argv@[0]@ == "--collect"@,
        {});
    assert(result.is_ok());
    let missing = policy::units::append_job_arguments(None::<u8>, &scope,
        |_: u8, _: Vec<String>| requires false, {});
    assert(missing matches Err(e) && e@ == "missing canonical command"@);
}

#[cfg(verus_keep_ghost)]
fn fixed_event_window_uses_the_detector_fields() {
    use policy::single_projection::{detector_range, manual_initial};
    let missing = detector_range(None, None, None, None);
    let candidate = detector_range(Some(false), Some("base"), None, None);
    let source = detector_range(Some(false), Some("base"), Some("candidate"), None);
    let range = detector_range(Some(false), Some("base"), Some("candidate"), Some("source"));
    assert(missing == Err::<_, &str>("detector initial missing"));
    assert(candidate == Err::<_, &str>("event missing string input"));
    assert(source == Err::<_, &str>("detector source missing"));
    assert(range == Ok::<_, &str>((false, Some("base"), "candidate", "source")));
    let false_value = manual_initial(Some(false), None);
    let true_text = manual_initial(None, Some("true"));
    let invalid = manual_initial(None, Some(" TRUE "));
    assert(false_value == Ok::<_, &str>(false));
    assert(true_text == Ok::<_, &str>(true));
    assert(invalid is Err);
}

#[cfg(verus_keep_ghost)]
fn component_and_job_projection_preserve_roles(lexical: String) {
    use policy::gating::{detection_for_job, validate_component};
    let invalid = validate_component("missing", "path", Err(lexical),
        || -> (out: (bool, bool, bool, bool)) requires false,
        { (false, false, false, true) });
    assert(invalid == Err::<(), _>(lexical));
    let unknown = validate_component("missing", "path", Ok(()),
        || -> (out: (bool, bool, bool, bool)) ensures out == (false, false, false, true),
        { (false, false, false, true) });
    assert(unknown matches Err(e) && e@ == "component action names unregistered job "@ + "missing"@);
    let unit = detection_for_job(Some("unit"), Some("gate"));
    let no_gate = detection_for_job(None, None);
    let aggregate = detection_for_job(None, Some("gate"));
    assert(unit@ == "needs.detect.outputs.detection"@ && unit@ == no_gate@);
    assert(aggregate@ == "needs.detect.outputs."@ + "gate"@ + " || needs.detect.outputs.detection"@);
}

#[cfg(verus_keep_ghost)]
fn declared_search_path_precedes_native_path() {
    use policy::files::program_search_path;
    let explicit = program_search_path(Some(1u8),
        || -> (out: Option<u8>) requires false, { None });
    assert(explicit == Ok::<_, &str>(1u8));
    let absent = program_search_path(None,
        || -> (out: Option<u8>) ensures out.is_none(), { None });
    assert(absent == Err::<u8, _>("PATH is missing"));
}

#[cfg(verus_keep_ghost)]
fn failed_configuration_stops_before_original_head(candidate: &str, original: String) {
    use policy::event_inputs::{Checkout, bound_checkout};
    let failed = bound_checkout(candidate, Err(original),
        |_: &str| -> (out: Result<bool, String>) requires false, { Ok(true) });
    assert(failed matches Checkout::Config(error) && error == original);
    let wrong = bound_checkout(candidate, Ok(()),
        |id: &str| -> (out: Result<bool, String>)
            requires id@ == candidate@,
            ensures out == Ok::<_, String>(false),
        { Ok(false) });
    assert(wrong matches Checkout::Head(error) && error@ == "checkout is not exact event candidate"@);
}

#[cfg(verus_keep_ghost)]
fn local_collection_preserves_report_bound_and_manifest_authority(path: &str, error: String) {
    use policy::check_inputs::{bounded_local_report, publish_local_manifest};
    let missing = bounded_local_report(None, 123456,
        |_: &str, _: u64| -> (out: Result<String, String>) requires false, { Err(error.clone()) });
    assert(missing matches Err(e) && e@ == "required unit missing provider registration"@);
    let refused = bounded_local_report(Some(path), 123456,
        |name: &str, limit: u64| -> (out: Result<String, String>)
            requires name@ == path@, limit == 123456,
            ensures out == Err::<String, _>(error),
        { Err(error.clone()) });
    assert(refused == Err::<(&str, String), _>(error));
    let invalid = publish_local_manifest(None, path, &[],
        |_: &str| -> (out: Result<(), String>) requires false, { Ok(()) },
        |_: &str, _: &[u8]| -> (out: Result<(), String>) requires false, { Ok(()) });
    assert(invalid matches Err(e) && e@ == "local endpoint/CI collection manifest bindings disagree"@);
    let rejected = publish_local_manifest(Some(path), path, &[],
        |name: &str| -> (out: Result<(), String>)
            requires name@ == path@, ensures out == Err::<(), _>(error),
        { Err(error) },
        |_: &str, _: &[u8]| -> (out: Result<(), String>) requires false, { Ok(()) });
    assert(rejected == Err::<(), _>(error));
}

#[cfg(verus_keep_ghost)]
fn candidate_inputs_keep_event_roles_distinct() {
    use policy::single_projection::preparation_candidate;
    let pull = preparation_candidate("pull_request", Some("after"), Some("manual"), "revision");
    let push = preparation_candidate("push", Some("after"), Some("manual"), "revision");
    let manual = preparation_candidate("workflow_dispatch", Some("after"), Some("manual"), "revision");
    let absent = preparation_candidate("push", None, Some("manual"), "revision");
    assert(pull@ == "revision"@ && push@ == "after"@ && manual@ == "manual"@ && absent@ == ""@);
    let direct = policy::files::explicit_program_path(&[97, 47, 98]);
    let bare = policy::files::explicit_program_path(&[98]);
    assert(direct && !bare);
}

#[cfg(verus_keep_ghost)]
fn a_two_parent_event_selects_only_the_first_parent(parents: &[String], head: &str)
    requires parents.len() == 2,
        policy::object_id(vstd::utf8::encode_utf8(parents@[0]@)), policy::object_id(head.spec_bytes()),
        parents@[1]@ == head@,
{
    let selected = policy::pull_request_base(parents, head);
    assert(selected matches Some(base) && base@ == parents@[0]@);
}

#[cfg(verus_keep_ghost)]
fn a_different_checkout_cannot_enter_the_selected_job(expected: &str, actual: &str)
    requires expected@ != actual@,
{
    let ok = policy::selected_checkout::github_checkout_matches(expected, actual);
    assert(!ok);
}

#[cfg(verus_keep_ghost)]
fn checkout_plan_preserves_head_errors_before_event_routing(
    candidate: &str, actual: &str,
)
    requires candidate@ != actual@, candidate.spec_bytes().len() == 40,
        policy::object_id(candidate.spec_bytes()),
{
    use policy::selected_checkout::{CheckoutPlan, checkout_plan};
    let unread = |_: &str| -> Result<Vec<String>, String> requires false, { Ok(Vec::new()) };
    let missing_head = checkout_plan(Err(String::from_str("head refused")),
        "pull_request", candidate, "tip", unread);
    assert(missing_head matches Err(error) && error@ == "head refused"@);
    let different_head = checkout_plan(Ok(actual), "pull_request", candidate, "tip", unread);
    assert(different_head matches Err(error)
        && error@ == "checkout differs from the GitHub event commit"@);
    let push = checkout_plan(Ok(candidate), "push", candidate, "before", unread);
    assert(push == Ok(CheckoutPlan::Push));
    let other = checkout_plan(Ok(candidate), "workflow_dispatch", candidate, "", unread);
    assert(other == Ok(CheckoutPlan::Unbased));
}

#[cfg(verus_keep_ghost)]
fn checkout_plan_reads_original_pr_candidate_and_uses_ordered_parents(
    candidate: &str, tip: &str, base: &str,
)
    requires candidate.spec_bytes().len() == 40, policy::object_id(candidate.spec_bytes()),
        policy::object_id(tip.spec_bytes()), policy::object_id(base.spec_bytes()),
        candidate@ != tip@, base@ != tip@,
{
    use policy::selected_checkout::{CheckoutPlan, checkout_plan};
    let refused = checkout_plan(Ok(candidate), "pull_request", candidate, tip,
        |source: &str| -> (out: Result<Vec<String>, String>)
            requires source@ == candidate@,
            ensures out matches Err(error) && error@ == "show refused"@,
            { Err(String::from_str("show refused")) });
    assert(refused matches Err(error) && error@ == "show refused"@);
    let wrong_order = checkout_plan(Ok(candidate), "pull_request", candidate, tip,
        |source: &str| -> (out: Result<Vec<String>, String>)
            requires source@ == candidate@,
            ensures out matches Ok(parents) && parents@.len() == 2
                && parents@[0]@ == tip@ && parents@[1]@ == base@,
            { Ok(vec![tip.to_owned(), base.to_owned()]) });
    assert(wrong_order matches Err(error)
        && error@ == "candidate must have the triggering head as its second parent"@);
    let selected = checkout_plan(Ok(candidate), "pull_request", candidate, tip,
        |source: &str| -> (out: Result<Vec<String>, String>)
            requires source@ == candidate@,
            ensures out matches Ok(parents) && parents@.len() == 2
                && parents@[0]@ == base@ && parents@[1]@ == tip@,
            { Ok(vec![base.to_owned(), tip.to_owned()]) });
    assert(selected matches Ok(CheckoutPlan::PullRequest(chosen)) && chosen@ == base@);
}

#[cfg(verus_keep_ghost)]
fn source_replay_cannot_replace_a_pin_or_a_required_current_profile(historical: bool) {
    let pinned = policy::selected_checkout::source_tool_pinned(true, historical);
    let required = policy::selected_checkout::source_tool_pinned(false, false);
    let replay = policy::selected_checkout::source_tool_pinned(false, true);
    assert(pinned == Some(true));
    assert(required.is_none());
    assert(replay == Some(false));
}

#[cfg(verus_keep_ghost)]
fn invalid_job_arguments_need_no_environment(args: &[String])
    requires args.len() > 0,
{
    let outcome = policy::selected_jobs::check_inputs(args,
        |_: &'static str| -> (value: Option<String>) requires false, { None },
        |_: String, _: String, _: Option<String>| -> (r: Result<(u8,String),String>)
            requires false, { Err(String::new()) });
    assert(outcome matches Err(e) && e@ == "check-selected-jobs reads its policy, needs and selection from the environment"@);
}

#[cfg(verus_keep_ghost)]
fn missing_job_policy_stops_before_needs() {
    let outcome = policy::selected_jobs::check_inputs(&[],
        |key: &'static str| -> (value: Option<String>)
            requires key@ == "CHRONO_JOB_POLICY"@,
            ensures value == None::<String>,
        { None },
        |_: String, _: String, _: Option<String>| -> (r: Result<(u8,String),String>)
            requires false, { Err(String::new()) });
    assert(outcome matches Err(e) && e@ == "CHRONO_JOB_POLICY must be set to JSON"@);
}

#[cfg(verus_keep_ghost)]
fn detector_and_role_failures_precede_unit_acceptance() {
    use policy::selected_jobs::{admitted_dependency,admitted_job,after_detection,observed_result};
    let cancelled = observed_result(Some("cancelled"),false);
    let absent = observed_result(None,true);
    let malformed = observed_result(Some("unknown"),false);
    let detector = admitted_job("detect","detect",false,false);
    let cycle = admitted_dependency("dep",false,"unit","detect",false,false,true);
    let outcome = after_detection(3u8,|| -> (code:u8) requires false, { 0 },
        || -> (code:u8) ensures code == 1, { 1 });
    assert(cancelled == Some(3u8) && absent == Some(0u8) && malformed.is_none());
    assert(!detector && !cycle && outcome == 1);
}

#[cfg(verus_keep_ghost)]
fn unconditional_job_cannot_pass_without_success(result: u8) {
    let accepted = policy::selected_jobs::selected_job_passes(Some(true), result, true);
    assert(accepted == (result == 1));
}

#[cfg(verus_keep_ghost)]
fn skipped_selected_job_rejects_the_aggregate(rows: &[(Option<bool>, u8, bool)], index: usize)
    requires index < rows.len(), rows@[index as int].0 == Some(true), rows@[index as int].1 == 2,
{
    let ok = policy::selected_jobs::selected_jobs_pass(rows);
    assert(!ok);
    let code = policy::selected_jobs::selected_jobs_exit(rows);
    assert(code == 1);
}

#[cfg(verus_keep_ghost)]
fn unreadable_policy_preserves_the_decoder_error()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    use policy::selected_jobs::{Policy,evaluate_documents};
    use std::collections::BTreeMap;
    let out = evaluate_documents("{","",None,
        |raw:&str| -> (r:Result<Policy,String>)
            requires raw@ == "{"@,
            ensures r matches Err(e) && e@ == "bad policy document"@,
        { Err("bad policy document".to_string()) },
        |_:&str| -> (r:Result<BTreeMap<String,bool>,String>) requires false, { Err(String::new()) },
        |_:&Policy,_:&BTreeMap<String,bool>,_:Option<&str>| -> (r:Result<(u8,String),String>)
            requires false, { Err(String::new()) });
    assert(out matches Err(e) && e@ == "bad policy document"@);
}

#[cfg(verus_keep_ghost)]
fn missing_identity_stops_before_the_jobs_decoder(p:policy::selected_jobs::Policy)
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy::selected_jobs::policy_tables(&p),
        p.identity_output@ == ""@,
{
    use policy::selected_jobs::{Policy,evaluate_documents};
    use std::collections::BTreeMap;
    let out = evaluate_documents("policy","{",Some("{}"),
        |_:&str| -> (r:Result<Policy,String>) ensures r == Ok::<_,String>(p), { Ok(p) },
        |_:&str| -> (r:Result<BTreeMap<String,bool>,String>) requires false, { Err(String::new()) },
        |_:&Policy,_:&BTreeMap<String,bool>,_:Option<&str>| -> (r:Result<(u8,String),String>)
            requires false, { Err(String::new()) });
    assert(out matches Err(e) && e@ == "invalid detector or identity output in job policy"@);
}

#[cfg(verus_keep_ghost)]
fn valid_documents_forward_the_exact_selection_and_report(
    p:policy::selected_jobs::Policy, jobs:std::collections::BTreeMap<String,bool>, raw:&str,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy::selected_jobs::policy_tables(&p),
        policy::selected_jobs::valid_detector(&p), p.required@.len() == 0,
        p.prerequisites@.dom().len() == 0,
{
    use policy::selected_jobs::{Policy,evaluate_documents};
    use std::collections::BTreeMap;
    let out = evaluate_documents("policy","jobs",Some(raw),
        |text:&str| -> (r:Result<Policy,String>)
            requires text@ == "policy"@, ensures r == Ok::<_,String>(p), { Ok(p) },
        |text:&str| -> (r:Result<BTreeMap<String,bool>,String>)
            requires text@ == "jobs"@, ensures r == Ok::<_,String>(jobs), { Ok(jobs) },
        |policy:&Policy,seen:&BTreeMap<String,bool>,input:Option<&str>| -> (r:Result<(u8,String),String>)
            requires *policy == p, *seen == jobs, input == Some(raw),
            ensures r matches Ok((code,text)) && code == 1 && text@ == raw@,
        { Ok((1,raw.to_string())) });
    assert(out matches Ok((code,text)) && code == 1 && text@ == raw@);
}

#[cfg(verus_keep_ghost)]
fn unrecognized_required_result_stays_visible(p:&policy::selected_jobs::Policy, name:&String) {
    use policy::selected_jobs::{job_line,job_report,JobError,ObservationError};
    let row = (Some(true),0u8,true);
    let line = job_line(name,row,Some("unknown"));
    assert(seq![row][0] == row);
    assert(!policy::selected_jobs::all_jobs_pass(seq![row]));
    assert(line@ == "CI_REQUIRED_RED"@ + " unit="@ + name@ + " hit="@ + "true"@
        + " result="@ + "unknown"@ + " outputs_match="@ + "true\n"@);
    let error = job_report(p,Err(JobError::Observation(ObservationError::InvalidResult(name))));
    assert(error matches Err(e) && e@ == "NEEDS job "@ + name@ + " has no valid result"@);
}


#[cfg(verus_keep_ghost)]
fn invalid_detector_cannot_be_reported_as_missing<'a,T,Read>(
    p:&policy::selected_jobs::Policy, jobs:&'a std::collections::BTreeMap<String,bool>, read:Read,
)
    where T: Fn(&String) -> Option<&'a str>, Read: Fn(&'a bool) -> (Option<&'a str>,T),
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        policy::selected_jobs::policy_tables(p), vstd::std_specs::btree::btree_map_inv(jobs),
        p.prerequisites@.dom().len() == 0, jobs@.dom().len() == 1,
        !p.required.deep_view().contains(p.detector@), !p.excluded.deep_view().contains(p.detector@),
        forall|k:String| #[trigger] jobs@.contains_key(k) ==> k@ == p.detector@,
        forall|v:&'a bool| read.requires((v,)),
        forall|v:&'a bool,s:Option<&'a str>,fields:T| #[trigger] read.ensures((v,),(s,fields)) ==> s.is_none(),
{
    use std::collections::BTreeMap;
    use policy::selected_jobs::{Job,JobError,ObservationError,delivered,evaluate_decoded,mapped_report,
        observed_jobs,observation_step};
    let parse = |_:&str| -> (r:Result<BTreeMap<String,bool>,String>) requires false, { Err(String::new()) };
    let format = |_:&String,_:(Option<bool>,u8,bool)| { String::new() };
    let red = |_:&String| { String::new() };
    let out = evaluate_decoded(p,jobs,None,read,parse,format,red);
    let ghost (entries,end,trace,observed,result) = choose|entries:Seq<(&'a String,&'a bool)>,end:int,
        trace:Seq<Map<String,Job<T>>>,observed:Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'a>>,
        result:Result<(u8,String),JobError<'a>>|
        #[trigger] observed_jobs(p,jobs@,read,entries,end,trace,observed)
        && delivered(p,None,parse,format,red,observed,result)
        && #[trigger] mapped_report(p,result,out);
    assert(entries.unref()[0] == (*entries[0].0,*entries[0].1));
    assert(jobs@.kv_pairs().contains((*entries[0].0,*entries[0].1)));
    assert(jobs@.contains_key(*entries[0].0));
    assert(entries[0].0@ == p.detector@);
    proof {
        if end > 0 {
            let i = end - 1;
            assert(i == 0);
            assert(observation_step(p,read,entries[i],trace[i],trace[i+1]));
            assert(false);
        }
    }
    assert(observed matches Err(ObservationError::InvalidResult(name)) && name == entries[0].0);
    assert(out matches Err(e) && e@ == "NEEDS job "@ + p.detector@ + " has no valid result"@);
}

#[cfg(verus_keep_ghost)]
fn status_is_read_only_for_the_named_job(jobs:&std::collections::BTreeMap<String,bool>, name:&String)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(jobs),
{
    use policy::selected_jobs::{key_texts,projected_line};
    let row = (Some(true),0u8,true);
    let line = projected_line(jobs,name,row,
        |_:&bool| -> (s:Option<&str>)
            requires key_texts(jobs@).contains(name@),
            ensures s matches Some(text) && text@ == "unknown"@,
        { Some("unknown") });
    assert(seq![row][0] == row);
    assert(!policy::selected_jobs::all_jobs_pass(seq![row]));
    let ghost value = if key_texts(jobs@).contains(name@) { "unknown"@ } else { "missing"@ };
    assert(line@ == "CI_REQUIRED_RED"@ + " unit="@ + name@ + " hit="@ + "true"@
        + " result="@ + value + " outputs_match="@ + "true\n"@);
}

#[cfg(verus_keep_ghost)]
fn skipped_detection_rejects_before_parsing() {
    use std::collections::BTreeMap;
    let plan = policy::selected_jobs::detection_plan(2,Some("{"),
        |_:&str| -> (result:Result<BTreeMap<String,bool>,String>)
            requires false, { Err(String::new()) });
    assert(plan.is_none());
}

#[cfg(verus_keep_ghost)]
fn successful_detection_rejects_an_empty_map() {
    use std::collections::BTreeMap;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let plan = policy::selected_jobs::detection_plan(1,Some("{}"),
        |raw:&str| -> (result:Result<BTreeMap<String,bool>,String>)
            requires raw@ == "{}"@,
            ensures result matches Ok(hits) && vstd::std_specs::btree::btree_map_inv(&hits)
                && hits@.dom().len() == 0,
        { Ok(BTreeMap::new()) });
    assert(plan matches Some(Err(error)) && error@ == "empty unit selection"@);
}

#[cfg(verus_keep_ghost)]
fn selection_decoder_error_is_preserved(raw:&str) {
    use std::collections::BTreeMap;
    let plan = policy::selected_jobs::detection_plan(1,Some(raw),
        |document:&str| -> (result:Result<BTreeMap<String,bool>,String>)
            ensures result matches Err(error) && error@ == document@,
        { Err(document.to_string()) });
    assert(plan matches Some(Err(error)) && error@ == raw@);
}

#[cfg(verus_keep_ghost)]
fn excluded_jobs_cannot_move_evaluation_past_detection<'a,T,Read>(
    p: &policy::selected_jobs::Policy, needs: &'a std::collections::BTreeMap<String,bool>, read: Read,
)
    where T: Fn(&String) -> Option<&'a str>, Read: Fn(&'a bool) -> (Option<&'a str>,T),
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        policy::selected_jobs::policy_tables(p), vstd::std_specs::btree::btree_map_inv(needs),
        forall|k:String| #[trigger] p.prerequisites@.contains_key(k) ==>
            vstd::std_specs::btree::btree_map_inv(&p.prerequisites@[k].outputs),
        needs@.dom().len() == 1,
        forall|k:String| #[trigger] needs@.contains_key(k) ==> p.excluded.deep_view().contains(k@),
{
    use std::collections::BTreeMap;
    use policy::selected_jobs::{Job,JobError,ObservationError,evaluate_jobs,observed_jobs,observation_step,delivered};
    let parse = |_:&str| -> (r:Result<BTreeMap<String,bool>,String>) requires false, { Err(String::new()) };
    let format = |_:&String,_:(Option<bool>,u8,bool)| { String::new() };
    let red = |_:&String| { String::new() };
    let out = evaluate_jobs(p,needs,None,read,parse,format,red);
    let ghost (entries,end,trace,observed) = choose|entries:Seq<(&'a String,&'a bool)>,end:int,
        trace:Seq<Map<String,Job<T>>>,observed:Result<(u8,BTreeMap<String,Job<T>>),ObservationError<'a>>|
        #[trigger] observed_jobs(p,needs@,read,entries,end,trace,observed)
        && delivered(p,None,parse,format,red,observed,out);
    assert(entries.unref()[0] == (*entries[0].0,*entries[0].1));
    assert(needs@.kv_pairs().contains((*entries[0].0,*entries[0].1)));
    assert(needs@.contains_key(*entries[0].0));
    assert(end == 1);
    let ghost i = end - 1;
    assert(observation_step(p,read,entries[i],trace[i],trace[i+1]));
    assert(trace[1] == Map::<String,Job<T>>::empty());
    assert(observed matches Err(ObservationError::MissingDetector));
    assert(out matches Err(JobError::Observation(ObservationError::MissingDetector)));
}

#[cfg(verus_keep_ghost)]
fn missing_mandatory_job_survives_both_later_stages<'a,T: Fn(&'a String) -> Option<&'a str> + 'a>(
    p: &'a policy::selected_jobs::Policy,
    jobs: &'a mut std::collections::BTreeMap<String,policy::selected_jobs::Job<T>>,
    hits: &'a std::collections::BTreeMap<String,bool>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        policy::selected_jobs::policy_tables(p), policy::selected_jobs::readable(old(jobs)@),
        vstd::std_specs::btree::btree_map_inv(old(jobs)), vstd::std_specs::btree::btree_map_inv(hits),
        forall|k:String| #[trigger] p.prerequisites@.contains_key(k) ==>
            vstd::std_specs::btree::btree_map_inv(&p.prerequisites@[k].outputs),
        p.required@.len() == 1,
        forall|k:String| #[trigger] p.required@.contains(k) ==>
            !policy::selected_jobs::key_texts(hits@).contains(k@)
            && !policy::selected_jobs::key_texts(old(jobs)@).contains(k@),
{
    use policy::selected_jobs::{Job,Stage,evaluate_rows,verdict,required_entries,
        required_prefix,key_texts,mandatory_result,all_jobs_pass};
    let render = |name:&'a String,_:(Option<bool>,u8,bool)| -> (line:String) { name.clone() };
    let out = evaluate_rows(p,jobs,hits,render);
    let ghost (remaining,first,prefix,rows) = choose|remaining:Map<String,Job<T>>,first:Stage<T>,prefix:Stage<T>,rows:Seq<(Option<bool>,u8,bool)>|
        #[trigger] verdict(p,hits@,render,old(jobs)@,remaining,first,prefix,rows,out);
    proof {
        let conflict = match out { Err(name) => Some(name), Ok(_) => None };
        let (keys,trace) = choose|keys:Seq<&'a String>,trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
            #[trigger] required_entries(p.required@,keys) && #[trigger] trace[0] == (old(jobs)@,Seq::empty())
            && required_prefix(p.required@,keys,first.1.len() as int,hits@,render,
                old(jobs)@,first.0,first.1,first.2,trace)
            && match conflict {
                None => first.1.len() == keys.len(),
                Some(bad) => first.1.len() < keys.len() && bad == keys[first.1.len() as int]
                    && key_texts(hits@).contains(bad@),
            };
        assert(keys.unref()[0] == *keys[0]);
        assert(p.required@.contains(*keys[0]));
        assert(conflict.is_none());
        assert(mandatory_result(keys[0],trace[0].0,trace[1].0,first.1[0]));
        assert(first.1[0] == (Some(true),0u8,true));
        assert(!all_jobs_pass(first.1));
        assert(out matches Ok((code,_)) && code == 1);
    }
}

#[cfg(verus_keep_ghost)]
fn no_dependency_may_target_the_detector(
    p: &policy::selected_jobs::Policy, key: &String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy::selected_jobs::policy_tables(p),
        p.prerequisites@.contains_key(*key), p.prerequisites@[*key].unit@ == p.detector@,
{
    use policy::selected_jobs::{validate_policy, required_validation, checked_dependencies,
        valid_dependency, key_texts, Prerequisite, Invalid};
    let issue = validate_policy(p);
    if issue.is_none() {
        let ghost (keys,end,bad,id) = choose|keys:Seq<&String>,end:int,bad:Option<&String>,id:&str|
            id@ == p.detector@ && #[trigger] required_validation(p.required@,keys,end,id,
                p.excluded.deep_view(),key_texts(p.prerequisites@),bad)
            && match bad {
                Some(name) => issue == Some(Invalid::Required(name)),
                None => exists|entries:Seq<(&String,&Prerequisite)>,k:int|
                    #[trigger] checked_dependencies(p,entries,k,issue),
            };
        let ghost (entries,k) = choose|entries:Seq<(&String,&Prerequisite)>,k:int|
            #[trigger] checked_dependencies(p,entries,k,issue);
        assert(entries.contains((key,&p.prerequisites@[*key])));
        let ghost i = choose|i:int| 0 <= i < entries.len() && entries[i] == (key,&p.prerequisites@[*key]);
        assert(valid_dependency(p,entries[i].0,&entries[i].1.unit));
        assert(false);
    }
    assert(issue.is_some());
}

#[cfg(verus_keep_ghost)]
fn one_excluded_result_cannot_supply_the_detector<'a,Read: Fn(&'a bool) -> (Option<&'a str>,bool)>(
    p: &policy::selected_jobs::Policy, needs: &'a std::collections::BTreeMap<String,bool>, read: Read,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), policy::selected_jobs::policy_tables(p),
        vstd::std_specs::btree::btree_map_inv(needs), needs@.dom().len() == 1,
        forall|k:String| #[trigger] needs@.contains_key(k) ==> p.excluded.deep_view().contains(k@),
{
    use policy::selected_jobs::{Job, observation_step, observed_jobs, prepare_jobs, ObservationError};
    let out = prepare_jobs(p,needs,read);
    let ghost (entries,end,trace) = choose|entries:Seq<(&'a String,&'a bool)>,end:int,trace:Seq<Map<String,Job<bool>>>|
        #[trigger] observed_jobs(p,needs@,read,entries,end,trace,out);
    assert(entries.unref()[0] == (*entries[0].0,*entries[0].1));
    assert(needs@.kv_pairs().contains((*entries[0].0,*entries[0].1)));
    assert(needs@.contains_key(*entries[0].0));
    assert(end == 1);
    let ghost i = end - 1;
    assert(observation_step(p,read,entries[i],trace[i],trace[i+1]));
    assert(trace[1] == Map::<String,Job<bool>>::empty());
    assert(out matches Err(ObservationError::MissingDetector));
}

#[cfg(verus_keep_ghost)]
fn required_detector_is_always_invalid(
    required: &std::collections::BTreeSet<String>, detector: &String,
    excluded: &std::collections::BTreeSet<String>,
    dependencies: &std::collections::BTreeMap<String,policy::selected_jobs::Prerequisite>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_set_inv(required), required@.contains(*detector),
        vstd::std_specs::btree::btree_set_inv(excluded), vstd::std_specs::btree::btree_map_inv(dependencies),
{
    use policy::selected_jobs::{invalid_required, required_validation, key_texts, allowed_required};
    let id = detector.as_str();
    let bad = invalid_required(required,id,excluded,dependencies);
    let ghost (keys,end) = choose|keys:Seq<&String>,end:int|
        #[trigger] required_validation(required@,keys,end,id,excluded.deep_view(),key_texts(dependencies@),bad);
    if bad.is_none() {
        assert(keys.unref().to_set().contains(*detector));
        let ghost i = choose|i:int| 0 <= i < keys.len() && keys.unref()[i] == *detector;
        assert(allowed_required(keys[i],id,excluded.deep_view(),key_texts(dependencies@)));
        assert(false);
    }
    assert(bad.is_some());
}

#[cfg(verus_keep_ghost)]
fn one_job_cannot_fulfill_two_mandatory_declarations<T>(
    required: &std::collections::BTreeSet<String>, jobs: &mut std::collections::BTreeMap<String,policy::selected_jobs::Job<T>>,
    hits: &std::collections::BTreeMap<String,bool>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(required),
        vstd::std_specs::btree::btree_map_inv(old(jobs)), vstd::std_specs::btree::btree_map_inv(hits),
        required@.len() == 2, old(jobs)@.dom().len() == 1,
        forall|k:String| #[trigger] required@.contains(k) ==> !policy::selected_jobs::key_texts(hits@).contains(k@),
{
    use policy::selected_jobs::{Job,required_rows,required_entries,required_prefix,mandatory_result,key_texts};
    let render = |name:&String,_:(Option<bool>,u8,bool)| -> (line:String) { name.clone() };
    let (rows, text, conflict) = required_rows(required,jobs,hits,&render);
    let ghost (keys,trace) = choose|keys:Seq<&String>,trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
        #[trigger] required_entries(required@,keys) && #[trigger] trace[0] == (old(jobs)@,Seq::empty())
        && required_prefix(required@,keys,rows@.len() as int,hits@,render,
            old(jobs)@,jobs@,rows@,text@,trace)
        && match conflict {
            None => rows@.len() == keys.len(),
            Some(bad) => rows@.len() < keys.len() && bad == keys[rows@.len() as int]
                && key_texts(hits@).contains(bad@),
        };
    if let Some(bad) = conflict {
        assert(keys.unref()[rows@.len() as int] == *bad);
        assert(required@.contains(*bad));
        assert(false);
    }
    assert(rows.len() == 2);
    assert(mandatory_result(keys[0],trace[0].0,trace[1].0,rows@[0]));
    assert(mandatory_result(keys[1],trace[1].0,trace[2].0,rows@[1]));
    proof {
        if key_texts(trace[0].0).contains(keys[0]@) {
            let ghost k = choose|k:String| trace[0].0.contains_key(k) && k@ == keys[0]@
                && trace[1].0 == trace[0].0.remove(k) && rows@[0].1 == trace[0].0[k].result;
            assert(trace[1].0.dom().len() == 0);
            assert(!key_texts(trace[1].0).contains(keys[1]@));
            assert(rows@[1].1 == 0);
        }
    }
    let code = policy::selected_jobs::selected_jobs_exit(rows.as_slice());
    assert(code == 1);
}

#[cfg(verus_keep_ghost)]
fn missing_prerequisite_uses_the_constrained_selection<'a,T: Fn(&'a String) -> Option<&'a str>>(
    name: &String, rule: &'a policy::selected_jobs::Prerequisite,
    jobs: &mut std::collections::BTreeMap<String,policy::selected_jobs::Job<T>>,
    hits: &std::collections::BTreeMap<String,bool>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(old(jobs)), vstd::std_specs::btree::btree_map_inv(hits),
        vstd::std_specs::btree::btree_map_inv(&rule.outputs), policy::selected_jobs::readable(old(jobs)@),
        forall|k:String| #[trigger] old(jobs)@.contains_key(k) ==> k@ != name@,
        hits@.contains_key(rule.unit), name@ != rule.unit@,
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let row = policy::selected_jobs::take_prerequisite(name, rule, jobs, hits);
    assert(policy::selected_jobs::key_texts(hits@).contains(rule.unit@));
    assert(row.0 is Some && row.1 == 0 && !row.2);
    assert(jobs@ == old(jobs)@);
    let accepted = policy::selected_jobs::selected_job_passes(row.0,row.1,row.2);
    assert(!accepted);
}

#[cfg(verus_keep_ghost)]
fn every_prerequisite_adds_a_row<'a,T: Fn(&'a String) -> Option<&'a str>>(
    rules: &'a std::collections::BTreeMap<String,policy::selected_jobs::Prerequisite>,
    jobs: &mut std::collections::BTreeMap<String,policy::selected_jobs::Job<T>>,
    hits: &std::collections::BTreeMap<String,bool>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(old(jobs)), vstd::std_specs::btree::btree_map_inv(hits),
        policy::selected_jobs::readable(old(jobs)@), vstd::std_specs::btree::btree_map_inv(rules),
        forall|k:String| #[trigger] rules@.contains_key(k) ==> vstd::std_specs::btree::btree_map_inv(&rules@[k].outputs),
{
    use policy::selected_jobs::{Job,Prerequisite,declared_entries,prerequisite_prefix,record_prerequisites};
    let render = |name: &'a String, _: (Option<bool>, u8, bool)| -> (line: String) { name.clone() };
    let mut rows = Vec::new();
    rows.push((Some(true),3u8,true));
    let ghost start = rows@;
    let mut text = String::new();
    record_prerequisites(rules,jobs,hits,&mut rows,&mut text,&render);
    let ghost (entries,trace) = choose|entries:Seq<(&'a String,&'a Prerequisite)>, trace:Seq<(Map<String,Job<T>>,Seq<char>)>|
        #[trigger] declared_entries(rules@,entries) && #[trigger] trace[0] == (old(jobs)@,Seq::empty())
        && prerequisite_prefix(rules@,entries,entries.len() as int,hits@,render,
            (old(jobs)@,start,Seq::empty()),(jobs@,rows@,text@),trace);
    assert(rows@.len() == 1 + rules@.dom().len());
    assert(rows@.take(1)[0] == (Some(true),3u8,true));
    assert(rows@[0].1 == 3);
    let code = policy::selected_jobs::selected_jobs_exit(rows.as_slice());
    assert(code == 1);
}

#[cfg(verus_keep_ghost)]
fn every_selection_without_a_job_is_red<'a>(
    jobs: &'a std::collections::BTreeMap<String, policy::selected_jobs::Job<bool>>,
    hits: &'a std::collections::BTreeMap<String, bool>, key: &String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        vstd::std_specs::btree::btree_map_inv(jobs), vstd::std_specs::btree::btree_map_inv(hits),
        hits@.contains_key(*key), forall|k:String| #[trigger] jobs@.contains_key(k) ==> k@ != key@,
{
    use policy::selected_jobs::{finish_jobs, key_texts, report_prefix, row_for, union_order};
    broadcast use vstd::set::Set::lemma_map_contains;
    let read = |_: &'a bool| -> (id: Option<&'a str>) { None };
    let render = |name: &'a String, _: (Option<bool>,u8,bool)| -> (line: String) { name.clone() };
    let mut rows = Vec::new();
    let (code, text) = finish_jobs(jobs,hits,&mut rows,String::new(),read,render);
    let ghost (order, history) = choose|order:Seq<&'a String>, history:Seq<Seq<char>>|
        #[trigger] union_order(jobs@, hits@, order) && #[trigger] history[0] == Seq::empty()
        && report_prefix(jobs@,hits@,order,order.len() as int,read,render,
            Seq::empty(),rows@,Seq::empty(),text@,history);
    assert(key_texts(hits@).contains(key@));
    assert(order.to_set().map(|k:&String| k.deep_view()).contains(key@));
    let ghost name = choose|n:&String| order.to_set().contains(n) && n@ == key@;
    let ghost i = choose|i:int| 0 <= i < order.len() && order[i] == name;
    assert(row_for(jobs@, hits@, read, order[i], rows@[i]));
    assert(rows@[i].0 is Some && rows@[i].1 == 0);
    assert(code == 1);
}

#[cfg(verus_keep_ghost)]
fn earlier_failed_job_survives_the_union<'a>(
    jobs: &'a std::collections::BTreeMap<String, policy::selected_jobs::Job<bool>>,
    hits: &'a std::collections::BTreeMap<String, bool>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
        vstd::std_specs::btree::btree_map_inv(jobs), vstd::std_specs::btree::btree_map_inv(hits),
{
    let mut rows = Vec::new();
    rows.push((Some(true), 3u8, true));
    let (code, _) = policy::selected_jobs::finish_jobs(jobs,hits,&mut rows,String::new(),
        |_: &'a bool| -> (id: Option<&'a str>) { None },
        |name: &'a String, _: (Option<bool>,u8,bool)| -> (line: String) { name.clone() });
    assert(rows@.len() >= 1);
    assert(rows@.take(1)[0] == (Some(true),3u8,true));
    assert(rows@[0] == (Some(true),3u8,true));
    assert(code == 1);
}

#[cfg(verus_keep_ghost)]
fn declared_output_requires_the_whole_string<'a>(
    declared: &'a std::collections::BTreeMap<String, String>, key: &String, actual: &'a str,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(declared),
        declared@.contains_key(*key), actual@ != declared@[*key]@,
{
    use policy::selected_jobs::{field_result,output_scan,prerequisite_matches};
    let read = |requested: &'a String| -> (value: Option<&'a str>)
        ensures *requested == *key ==> value == Some(actual),
    { Some(actual) };
    let ok = prerequisite_matches(true, declared, read);
    if ok {
        let ghost (rows, _end) = choose|rows:Seq<(&'a String,&'a String)>, end:int|
            #[trigger] output_scan(declared@,read,rows,end,ok);
        assert(rows.contains((key,&declared@[*key])));
        let ghost i = choose|i:int| 0 <= i < rows.len() && rows[i] == (key,&declared@[*key]);
        assert(field_result(read, rows[i], true));
        assert(false);
    }
    assert(!ok);
}

#[cfg(verus_keep_ghost)]
fn empty_declaration_still_requires_a_job(
    present:bool, declared:&std::collections::BTreeMap<String, String>,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(declared), declared@.dom().len() == 0,
{
    let ok = policy::selected_jobs::prerequisite_matches(present, declared,
        |_:&String| -> (value:Option<&str>) { None });
    assert(ok == present);
}

#[cfg(verus_keep_ghost)]
fn restored_content_only_matches_with_the_same_git_mode(mode: u32, old_mode: u32, id: &str)
    requires mode != old_mode,
{
    let changed = policy::worktree_manifest::entry_changed(Some((old_mode, id)), Some((mode, id)));
    assert(changed);
}

#[cfg(verus_keep_ghost)]
fn worktree_mode_uses_disk_permissions_and_link_identity() {
    let group = policy::worktree_manifest::file_mode(false, 0o654);
    let other = policy::worktree_manifest::file_mode(false, 0o645);
    let plain = policy::worktree_manifest::file_mode(false, 0o664);
    let link = policy::worktree_manifest::file_mode(true, 0o664);
    assert(0o654u32 & 0o111u32 != 0 && 0o645u32 & 0o111u32 != 0 && 0o664u32 & 0o111u32 == 0) by (bit_vector);
    assert(group == 0o100755 && other == 0o100755 && plain == 0o100644 && link == 0o120000);
}

#[cfg(verus_keep_ghost)]
fn tree_sorting_and_encoding_use_different_directory_names(
    basename: &str, file: &str, dir_id: Vec<u8>, file_id: Vec<u8>, bytes: &mut Vec<u8>,
) {
    use policy::worktree_manifest::{append_tree_entry, sort_key, tree_name};
    let directory = tree_name(basename,0o40000);
    let leaf = tree_name(file,policy::worktree_manifest::file_mode(false,0o664));
    assert(0o664u32 & 0o111u32 == 0) by (bit_vector);
    let a = sort_key(&directory);
    let b = sort_key(&leaf);
    let ghost raw = basename.spec_bytes();
    assert(a@ == raw.push(47u8) && b@ == file.spec_bytes());
    let ghost prefix = bytes@;
    append_tree_entry(bytes,directory,dir_id);
    assert(raw.push(47u8).drop_last() =~= raw);
    assert(bytes@ == (prefix + "40000 ".spec_bytes() + raw).push(0u8) + dir_id@);
    let ghost first = bytes@;
    append_tree_entry(bytes,leaf,file_id);
    assert(bytes@ == (first + "100644 ".spec_bytes() + file.spec_bytes()).push(0u8) + file_id@);
}

#[cfg(verus_keep_ghost)]
fn truncated_push_lists_cannot_define_a_comparison(count: usize, size: Option<u64>, distinct: Option<u64>)
    requires count >= 2048 || (size is Some && size.unwrap() as int != count),
{
    let accepted = policy::branch_creation::complete_push_count(count, size, distinct);
    assert(!accepted);
}

#[cfg(verus_keep_ghost)]
fn optional_push_count_preserves_absence_value_and_field_error(n: u64) {
    use policy::branch_creation::{PushCountField, optional_push_count};
    let missing = optional_push_count("size", PushCountField::Missing);
    let number = optional_push_count("size", PushCountField::Unsigned(n));
    let null = optional_push_count("distinct_size", PushCountField::Null);
    let invalid = optional_push_count("size", PushCountField::NonUnsigned);
    assert(missing == Ok::<_, String>(None) && number == Ok::<_, String>(Some(n)));
    assert(null matches Err(e) && e@ == "invalid "@ + "distinct_size"@ + " in push payload"@);
    assert(invalid matches Err(e) && e@ == "invalid "@ + "size"@ + " in push payload"@);
}

#[cfg(verus_keep_ghost)]
fn push_inventory_accepts_one_below_the_cap_and_checks_optional_counts() {
    use policy::branch_creation::complete_push_count;
    let below = complete_push_count(2047, Some(2047), Some(2046));
    let capped = complete_push_count(2048, Some(2048), Some(2048));
    let too_many_distinct = complete_push_count(2047, None, Some(2048));
    let wrong_size = complete_push_count(2047, Some(2046), None);
    assert(below && !capped && !too_many_distinct && !wrong_size);
}

#[cfg(verus_keep_ghost)]
fn comparison_pages_and_totals_follow_the_required_protocol() {
    use policy::branch_creation::{comparison_pages, comparison_total};
    let empty = comparison_pages(0);
    let full = comparison_pages(100);
    let overflow_page = comparison_pages(101);
    let capped = comparison_pages(2047);
    assert(empty == 1 && full == 1 && overflow_page == 2 && capped == 21);

    let exact = comparison_total(Some(0), 0);
    let missing = comparison_total(None, 0);
    let mismatch = comparison_total(Some(1), 0);
    assert(exact is Ok && missing is Err && mismatch is Err);
}

#[cfg(verus_keep_ghost)]
fn comparison_base_requires_a_full_id_and_retains_the_first_base(prior: &str, next: &str)
    requires prior@ != next@,
{
    use policy::branch_creation::{comparison_base, github_oid};
    let absent = comparison_base(None, Some(prior));
    let valid = github_oid(next);
    let first = comparison_base(Some(next), None);
    let same = comparison_base(Some(next), Some(next));
    let different = comparison_base(Some(next), Some(prior));
    assert(absent == Err::<&str, &str>("comparison has no merge base"));
    assert(valid ==> first == Ok::<&str, &str>(next) && same == Ok::<&str, &str>(next));
    assert(valid ==> different == Err::<&str, &str>("comparison pages disagree on the merge base"));
    assert(!valid ==> different == Err::<&str, &str>("comparison has no merge base"));
}

#[cfg(verus_keep_ghost)]
fn comparison_page_does_not_read_base_or_rows_after_bad_total(page: &u8, count: usize) {
    use policy::branch_creation::accept_comparison_page;
    let out = accept_comparison_page(page, count, None, 0u8,
        |input: &u8| -> (total: Option<u64>)
            requires input == page, ensures total is None, { None },
        |_: &u8| -> Option<&str> requires false, { None },
        |_: &u8, _: u8| -> Result<u8, String> requires false, { Ok(0) });
    assert(out matches Err(error) && error@ == "comparison count differs from push payload"@);
}

#[cfg(verus_keep_ghost)]
fn comparison_page_does_not_read_rows_when_its_base_changes<'a>(
    page: &'a u8, base: &'a str, prior: &str,
)
    requires
        base.spec_bytes().len() == 40,
        policy::object_id(base.spec_bytes()),
        base@ != prior@,
{
    use policy::branch_creation::accept_comparison_page;
    let out = accept_comparison_page(page, 101, Some(prior), 0u8,
        |input: &u8| -> (total: Option<u64>)
            requires input == page, ensures total == Some(101), { Some(101) },
        |input: &'a u8| -> (selected: Option<&'a str>)
            requires input == page, ensures selected == Some(base), { Some(base) },
        |_: &u8, _: u8| -> Result<u8, String> requires false, { Ok(0) });
    assert(out matches Err(error) && error@ == "comparison pages disagree on the merge base"@);
}

#[cfg(verus_keep_ghost)]
fn comparison_page_preserves_the_bound_rows_and_their_result<'a>(
    page: &'a u8, base: &'a str, seen: u8, rows: Result<u8, String>,
)
    requires
        base.spec_bytes().len() == 40,
        policy::object_id(base.spec_bytes()),
{
    use policy::branch_creation::accept_comparison_page;
    let out = accept_comparison_page(page, 101, Some(base), seen,
        |input: &u8| -> (total: Option<u64>)
            requires input == page, ensures total == Some(101), { Some(101) },
        |input: &'a u8| -> (selected: Option<&'a str>)
            requires input == page, ensures selected == Some(base), { Some(base) },
        |input: &u8, previous: u8| -> (result: Result<u8, String>)
            requires input == page, previous == seen, ensures result == rows, { rows });
    assert(out == match rows { Ok(next) => Ok((next, base)), Err(error) => Err(error) });
}

#[cfg(verus_keep_ghost)]
fn a_nonzero_push_cannot_substitute_another_detected_base(before: &str, expected: &str)
    requires before@ != "0000000000000000000000000000000000000000"@, before@ != expected@,
{
    let accepted = policy::selected_checkout::agrees_with_detected_push(before, expected);
    assert(!accepted);
}

#[cfg(verus_keep_ghost)]
fn detected_push_rejects_bad_before_and_mismatch_without_fetch(before: &str, expected: &str)
    requires
        policy::selected_checkout::valid_push_before(before),
        before@ != "0000000000000000000000000000000000000000"@,
        before@ != expected@,
{
    use policy::selected_checkout::detected_push_base;
    let forbidden = |_: &str| -> Result<(), String> requires false, { Ok(()) };
    let wrong_base = detected_push_base(before, expected, forbidden);
    assert(wrong_base matches Err(error) && error@ == "push base differs from detection"@);

    let malformed = "bad";
    proof {
        reveal_strlit("bad");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("bad"));
        assert("bad".spec_bytes().len() == 3);
    }
    let invalid = detected_push_base(malformed, expected, forbidden);
    assert(invalid matches Err(error) && error@ == "invalid push before commit"@);
}

#[cfg(verus_keep_ghost)]
fn detected_push_fetches_and_returns_the_exact_expected_base(before: &str, expected: &str)
    requires
        policy::selected_checkout::valid_push_before(before),
        policy::selected_checkout::detected_push_agrees(before, expected),
{
    use policy::selected_checkout::detected_push_base;
    let ghost original = expected@;
    let denied = detected_push_base(before, expected, |base: &str| -> (out: Result<(), String>)
        requires base@ == original,
        ensures out matches Err(error) && error@ == "fetch refused"@,
        { Err("fetch refused".to_string()) });
    assert(denied matches Err(error) && error@ == "fetch refused"@);
    let accepted = detected_push_base(before, expected, |base: &str| -> (out: Result<(), String>)
        requires base@ == original,
        ensures out == Ok(()),
        { Ok(()) });
    assert(accepted == Ok(expected));
}

#[cfg(verus_keep_ghost)]
fn required_push_rejects_an_invalid_before_without_resolving_or_fetching(before: &str, candidate: &str)
    requires !policy::selected_checkout::valid_push_before(before),
{
    use policy::selected_checkout::required_push_base;
    let result = required_push_base(
        before, candidate,
        |_: &str| -> Result<String, String> requires false, { Ok(String::new()) },
        |_: &str| -> Result<(), String> requires false, { Ok(()) },
    );
    assert(result matches Err(error) && error@ == "invalid push before commit"@);
}

#[cfg(verus_keep_ghost)]
fn required_push_uses_nonzero_before_without_resolving(before: &str, candidate: &str)
    requires
        policy::selected_checkout::valid_push_before(before),
        before@ != "0000000000000000000000000000000000000000"@,
{
    use policy::selected_checkout::required_push_base;
    let ghost original = before@;
    let result = required_push_base(
        before, candidate,
        |_: &str| -> Result<String, String> requires false, { Ok(String::new()) },
        |id: &str| -> (out: Result<(), String>)
            requires id@ == original, ensures out == Ok(()), { Ok(()) },
    );
    assert(result matches Ok(base) && base@ == original);
}

#[cfg(verus_keep_ghost)]
fn required_new_branch_fetches_only_the_resolved_base_and_preserves_first_errors(
    before: &str, candidate: &str, parent: &str,
)
    requires
        policy::selected_checkout::valid_push_before(before),
        before@ == "0000000000000000000000000000000000000000"@,
        parent@ != candidate@,
{
    use policy::selected_checkout::required_push_base;
    let ghost original_candidate = candidate@;
    let ghost original_parent = parent@;
    let resolve_error = required_push_base(
        before, candidate,
        |id: &str| -> (out: Result<String, String>)
            requires id@ == original_candidate,
            ensures out matches Err(error) && error@ == "resolve refused"@,
            { Err(String::from_str("resolve refused")) },
        |_: &str| -> Result<(), String> requires false, { Ok(()) },
    );
    assert(resolve_error matches Err(error) && error@ == "resolve refused"@);

    let failed = required_push_base(
        before, candidate,
        |id: &str| -> (out: Result<String, String>)
            requires id@ == original_candidate,
            ensures out matches Ok(base) && base@ == original_parent,
            { Ok(String::from_str(parent)) },
        |id: &str| -> (out: Result<(), String>)
            requires id@ == original_parent,
            ensures out matches Err(error) && error@ == "fetch refused"@,
            { Err(String::from_str("fetch refused")) },
    );
    assert(failed matches Err(error) && error@ == "fetch refused"@);
    let recovered = required_push_base(
        before, candidate,
        |id: &str| -> (out: Result<String, String>)
            requires id@ == original_candidate,
            ensures out matches Ok(base) && base@ == original_parent,
            { Ok(String::from_str(parent)) },
        |id: &str| -> (out: Result<(), String>)
            requires id@ == original_parent, ensures out == Ok(()), { Ok(()) },
    );
    assert(recovered matches Ok(base) && base@ == original_parent);
}

#[cfg(verus_keep_ghost)]
fn optional_probe_can_skip_only_a_compared_miss(matched: bool) {
    let scoped = policy::selected_checkout::optional_hit(Some(matched));
    let unavailable = policy::selected_checkout::optional_hit(None);
    assert(scoped == matched && unavailable);
}

#[cfg(verus_keep_ghost)]
fn nonrequired_push_only_fetches_a_comparable_optional_before(
    before: &str, created: &str, malformed: &str,
)
    requires policy::selected_checkout::valid_push_before(before),
        before@ != "0000000000000000000000000000000000000000"@,
        policy::selected_checkout::valid_push_before(created),
        created@ == "0000000000000000000000000000000000000000"@,
        !policy::selected_checkout::valid_push_before(malformed),
{
    use policy::selected_checkout::nonrequired_push_base;
    let no_fetch = |_: &str| -> Result<(), String> requires false, { Ok(()) };
    let selected = nonrequired_push_base(before, false, no_fetch);
    assert(selected == Ok(None));
    let new_branch = nonrequired_push_base(created, true, no_fetch);
    assert(new_branch == Ok(None));
    let invalid = nonrequired_push_base(malformed, true, no_fetch);
    assert(invalid matches Err(error) && error@ == "invalid push before commit"@);
    let ghost original = before@;
    let unavailable = nonrequired_push_base(before, true,
        |id: &str| -> (out: Result<(), String>)
            requires id@ == original,
            ensures out matches Err(error) && error@ == "fetch refused"@,
            { Err(String::from_str("fetch refused")) });
    assert(unavailable == Ok(None));
    let fetched = nonrequired_push_base(before, true,
        |id: &str| -> (out: Result<(), String>)
            requires id@ == original, ensures out == Ok(()),
            { Ok(()) });
    assert(fetched == Ok(Some(before)));
}

#[cfg(verus_keep_ghost)]
fn nonrequired_comparison_reads_only_the_admitted_range_and_preserves_first_errors(
    base: &str, candidate: &str,
)
    requires base@ != candidate@,
{
    use policy::selected_checkout::compare_nonrequired_checkout;
    let no_read = |_: &str, _: &str| -> Result<String, String>
        requires false, { Ok(String::new()) };
    let no_scope = |_: u8, _: String| -> Result<bool, String>
        requires false, { Ok(false) };
    let skipped = compare_nonrequired_checkout(None, candidate, Some(17u8), no_read, no_scope);
    assert(skipped == Ok(true));

    let refused = compare_nonrequired_checkout(Some(base), candidate, Some(17u8),
        |from: &str, to: &str| -> (out: Result<String, String>)
            requires from@ == base@, to@ == candidate@,
            ensures out matches Err(error) && error@ == "diff refused"@,
            { Err(String::from_str("diff refused")) },
        no_scope);
    assert(refused matches Err(error) && error@ == "diff refused"@);

    let empty = |from: &str, to: &str| -> (out: Result<String, String>)
        requires from@ == base@, to@ == candidate@,
        ensures out matches Ok(paths) && paths@ == ""@,
        { Ok(String::from_str("")) };
    let paths = |from: &str, to: &str| -> (out: Result<String, String>)
        requires from@ == base@, to@ == candidate@,
        ensures out matches Ok(paths) && paths@ == "a\0"@,
        { Ok(String::from_str("a\0")) };
    let selected_empty = compare_nonrequired_checkout(Some(base), candidate, None, empty, no_scope);
    assert(selected_empty == Ok(false));
    let selected_hit = compare_nonrequired_checkout(Some(base), candidate, None, paths, no_scope);
    assert(selected_hit == Ok(true));

    let optional_miss = compare_nonrequired_checkout(Some(base), candidate, Some(17u8), paths,
        |scope: u8, bytes: String| -> (out: Result<bool, String>)
            requires scope == 17, bytes@ == "a\0"@, ensures out == Ok(false),
            { Ok(false) });
    assert(optional_miss == Ok(false));
    let scope_error = compare_nonrequired_checkout(Some(base), candidate, Some(17u8), paths,
        |scope: u8, bytes: String| -> (out: Result<bool, String>)
            requires scope == 17, bytes@ == "a\0"@,
            ensures out matches Err(error) && error@ == "scope refused"@,
            { Err(String::from_str("scope refused")) });
    assert(scope_error matches Err(error) && error@ == "scope refused"@);
}

#[cfg(verus_keep_ghost)]
fn wrong_ancestry_cannot_supply_a_delta_baseline(parents: &[String], head: &str)
    requires parents.len() != 2 || parents@[1]@ != head@,
{
    let selected = policy::pull_request_base(parents, head);
    assert(selected is None);
}

#[cfg(verus_keep_ghost)]
fn cache_actions_require_the_same_registered_jobs_and_distinct_outputs() {
    use policy::cache_action as action;
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        reveal_strlit(".chrono-harness/ci/");
        assert("a"@[0] != "b"@[0]);
    }
    let ordinary = action::invalid_configuration(&["a", "b"], &["a", "b"], false);
    let different = action::invalid_configuration(&["a"], &["b"], false);
    let empty = action::invalid_configuration(&[], &[], false);
    let downloads = action::invalid_configuration(&["a"], &["a"], true);
    let shared = action::output_path(".github/actions/build/action.yml".as_bytes(), false);
    let missing_prefix = action::registration("chrono-github-cache-actions/v1", &[]);
    assert(ordinary.is_none());
    assert(matches!(different, Some(action::RegistrationError::MissingJob)));
    assert(matches!(empty, Some(action::RegistrationError::MissingJob)));
    assert(matches!(downloads, Some(action::RegistrationError::Downloads)));
    assert(!shared && !missing_prefix);
}

#[cfg(verus_keep_ghost)]
fn receipt_failure_batch_exists_for_either_checkout() {
    let empty = retained_receipts::needs_failure_batch(false, false);
    let main_only = retained_receipts::needs_failure_batch(true, false);
    let linked_only = retained_receipts::needs_failure_batch(false, true);
    let both = retained_receipts::needs_failure_batch(true, true);
    assert(!empty && main_only && linked_only && both);
}

#[cfg(verus_keep_ghost)]
fn failed_fixture_copies_regular_files_and_descends_only_into_directories() {
    let file = short_copy::short_copy_member(false, true);
    assert(matches!(file, short_copy::CopyMember::File));
    let directory = short_copy::short_copy_member(true, false);
    assert(matches!(directory, short_copy::CopyMember::Directory));
    let other = short_copy::short_copy_member(false, false);
    assert(matches!(other, short_copy::CopyMember::Skip));
}

#[cfg(verus_keep_ghost)]
fn initial_inventory_rejects_unregistered_files_and_collection_avoids_extra_acquisition() {
    let registered = initial_expectations::initial_inventory_exit(false);
    let unregistered = initial_expectations::initial_inventory_exit(true);
    let empty = gating_expectations::parent_lookup_count(false);
    let selected = gating_expectations::parent_lookup_count(true);
    assert(registered == 0 && unregistered == 1);
    assert(empty == 1 && selected == 2);
}

#[cfg(verus_keep_ghost)]
fn artifact_completion_reads_a_conclusion_only_for_a_completed_row() {
    let missing = policy::completed_successfully(None,
        || -> Option<&'static str> requires false, { None });
    assert(!missing);
    let good = policy::completed_successfully(Some("completed"),
        || -> (value: Option<&'static str>) ensures value == Some("success"), { Some("success") });
    assert(good);
    let incomplete = policy::completed_successfully(Some("completed"),
        || -> (value: Option<&'static str>) ensures value is None, { None });
    assert(!incomplete);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_job_terminal_outcomes_never_select_another_detail() {
    proof {
        reveal_strlit("completed"); reveal_strlit("success"); reveal_strlit("failure");
        assert("success"@[0] != "failure"@[0]);
    }
    let passed = policy::native_job_state(Some("completed"),Some("success"),Some(false),None);
    let failed = policy::native_job_state(Some("completed"),Some("failure"),Some(false),Some(1));
    assert(matches!(passed, policy::NativeJobState::Succeeded));
    assert(matches!(failed, policy::NativeJobState::Rejected));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_job_detail_requires_an_explicit_null_and_positive_exact_id() {
    proof {
        reveal_strlit("in_progress"); reveal_strlit("completed"); reveal_strlit("queued");
        reveal_strlit("waiting"); reveal_strlit("pending"); reveal_strlit("requested");
        assert("in_progress"@.len() != "completed"@.len());
    }
    let detail = policy::native_job_state(Some("in_progress"),None,Some(true),Some(91));
    let missing = policy::native_job_state(Some("in_progress"),None,None,Some(91));
    let valued = policy::native_job_state(Some("in_progress"),None,Some(false),Some(91));
    let zero = policy::native_job_state(Some("in_progress"),None,Some(true),Some(0));
    let absent = policy::native_job_state(Some("in_progress"),None,Some(true),None);
    match detail { policy::NativeJobState::ReadDetail { id } => assert(id == 91), _ => assert(false) }
    assert(matches!(missing,policy::NativeJobState::Rejected));
    assert(matches!(valued,policy::NativeJobState::Rejected));
    assert(matches!(zero,policy::NativeJobState::Rejected));
    assert(matches!(absent,policy::NativeJobState::Rejected));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_job_fields_keep_absent_distinct_from_present_and_compare_all_bytes() {
    let one = [1u8,2];
    let different = [1u8,3];
    proof { assert(one@ =~= seq![1u8,2]); assert(different@ =~= seq![1u8,3]); }
    let same = policy::observed_field_equal(Some(&one),Some(&one));
    let changed = policy::observed_field_equal(Some(&one),Some(&different));
    let absent = policy::observed_field_equal(None,Some(&one));
    let both_absent = policy::observed_field_equal(None,None);
    assert(same && !changed && !absent && both_absent);
    let short = policy::native_job_binding(&[(None,None)]);
    assert(!short);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_publisher_lookup_keeps_the_first_full_match() {
    proof {
        reveal_strlit("build"); reveal_strlit("publish"); reveal_strlit("publishing");
        assert("build"@.len() != "publish"@.len());
        assert("publishing"@.len() != "publish"@.len());
    }
    let jobs = ["build","publish","publish"];
    proof { assert(jobs@ =~= seq!["build","publish","publish"]); }
    let selected = policy::publisher_index(&jobs,"publish");
    let prefix = policy::publisher_index(&jobs,"publishing");
    assert(selected == Some(1usize) && prefix == None::<usize>);
    let dependencies = policy::publisher_dependencies(1,false);
    let missing = policy::publisher_dependencies(0,false);
    let always = policy::publisher_dependencies(1,true);
    assert(dependencies && !missing && !always);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delivery_requires_v2_and_the_successful_workflow_trigger() {
    proof {
        reveal_strlit("chrono-github-release/v2"); reveal_strlit("chrono-github-release/v1");
        assert("chrono-github-release/v2"@[23] != "chrono-github-release/v1"@[23]);
    }
    let valid = policy::delivery_mode("chrono-github-release/v2",0);
    let push = policy::delivery_mode("chrono-github-release/v2",1);
    let legacy = policy::delivery_mode("chrono-github-release/v1",0);
    assert(valid && !push && !legacy);
}

#[cfg(verus_keep_ghost)]
fn delivery_checkout_uses_the_landing_source_and_build_keeps_its_source() {
    let delivery = policy::delivery_source(true);
    let build = policy::delivery_source(false);
    assert(delivery@ == "${{ github.event.workflow_run.head_sha || inputs.source || github.sha }}"@);
    assert(build@ == "${{ inputs.source || github.sha }}"@);
}

// The native workflow test checks the emitted guard at runtime.
#[cfg(verus_keep_ghost)]
fn push_only_cache_saving_has_an_exact_native_event_guard() {
    let push = policy::cache_save_event_guard(true);
    let every_event = policy::cache_save_event_guard(false);
    assert(push@ == "github.event_name == 'push' && "@);
    assert(every_event@ == ""@);
}

#[cfg(verus_keep_ghost)]
fn download_layout_requires_one_lock_and_preserves_whole_file_domains() {
    use policy::download_projection::{download_domain, DownloadDomain};
    let ordinary = download_domain(false, 2);
    let pinned = download_domain(true, 1);
    let missing = download_domain(true, 0);
    let ambiguous = download_domain(true, 2);
    assert(ordinary is Files);
    assert(pinned is InstallLayout);
    assert(missing is Invalid && ambiguous is Invalid);
}

#[cfg(verus_keep_ghost)]
fn selected_downloads_require_unique_anchors_and_only_the_declared_writer_saves(job: &str, other: &str)
    requires job@ != other@,
{
    use policy::download_projection::{download_projection, saves_download};
    let unselected = download_projection(0, 0, 2);
    let duplicate_checkout = download_projection(1, 2, 1);
    let missing_steps = download_projection(1, 1, 0);
    let insert = download_projection(2, 1, 1);
    let writer = saves_download(Some(job), job);
    let reader = saves_download(Some(other), job);
    let no_writer = saves_download(None, job);
    assert(unselected is Unchanged && duplicate_checkout is Reject && missing_steps is Reject);
    assert(insert is Insert && writer && !reader && !no_writer);
}

#[cfg(verus_keep_ghost)]
fn required_receipt_rejections(plan: &[Vec<u8>], receipts: &[(Vec<u8>, i32)], i: usize)
    requires i < plan.len(), i < receipts.len(),
        plan@[i as int]@ != receipts@[i as int].0@ || receipts@[i as int].1 != 0,
{
    let ok = policy::incremental_receipts::required_passes(plan, receipts);
    assert(!ok);
}

#[cfg(verus_keep_ghost)]
fn second_unit_shares_only_without_a_saved_baseline(
    required:&[String], name:&str, base:&str, saved:bool,
)
    requires required.len() > 1, required@[1]@ == name@,
{
    let got = policy::gating::selected_shared_unit(Some(name), Some(base), required,
        |key:&str, b:Option<&str>| -> (ok:bool)
            requires key == name, b == Some(base),
            ensures ok == saved,
        { saved });
    assert(got == if saved { None } else { Some(name) });
}

#[cfg(verus_keep_ghost)]
fn unselected_unit_cannot_share(
    required:&[String], name:&str, base:&str,
)
    requires forall|i:int| 0 <= i < required.len() ==> #[trigger] required@[i]@ != name@,
{
    let got = policy::gating::selected_shared_unit(Some(name), Some(base), required,
        |_:&str, _:Option<&str>| -> (ok:bool) ensures !ok, { false });
    assert(got.is_none());
}

#[cfg(verus_keep_ghost)]
fn short_key_precedes_a_missing_original(
    blobs:&std::collections::BTreeMap<String,u64>, key:&String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(blobs),
        blobs@.contains_key(*key), vstd::utf8::encode_utf8(key@).len() == 63,
{
    let out = policy::gating::bound_detector_input(true, false, None, None, blobs);
    assert(!policy::gating::digest_text(key@));
    assert(out matches Err(e) && e@ == "invalid detector shared input binding"@);
}

#[cfg(verus_keep_ghost)]
fn capture_requires_the_exact_manifest(
    blobs:&std::collections::BTreeMap<String,u64>, dir:&str, o:&policy::profile_selection::Original,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(blobs),
        blobs@.dom().len() == 0,
{
    let path = policy::native_inputs::detector_manifest_path(dir);
    let got = policy::gating::bound_detector_input(false, true, Some(dir), Some(o), blobs);
    proof {
        if o.path@ != path@ {
            assert(got matches Err(e) &&
                e@ == "E_NATIVE_INPUTS: missing or invalid detector original binding"@);
        } else if policy::gating::digest_text(o.sha256@) {
            assert(got == Ok::<Option<&policy::profile_selection::Original>, &str>(Some(o)));
        }
    }
}

#[cfg(verus_keep_ghost)]
fn original_error_precedes_a_missing_job(
    units:&std::collections::BTreeMap<String,bool>, raw:&str, original:&str,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
{
    use policy::gating::checked_aggregate;
    let result = checked_aggregate(Some("success"), Some(raw),
        |s:&str| -> (r:Result<bool,String>) requires s == raw, ensures r == Ok::<bool,String>(true), { Ok(true) },
        || -> (r:Result<(),String>) ensures r matches Err(e) && e@ == original@, { Err(original.to_owned()) },
        units, &[], |_:&str| -> (Option<&str>,Option<&str>) requires false, { (None,None) });
    assert(result matches Err(e) && e@ == original@);
}

#[cfg(verus_keep_ghost)]
fn a_required_job_cannot_be_skipped(
    units:&std::collections::BTreeMap<String,bool>, required:&[String], name:&String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        units@.contains_key(*name), required.len() > 0, required@[0]@ == name@,
{
    use policy::gating::{checked_units,observed_unit,selected_unit,validate_units};
    let read = |_:&str| -> (row:(Option<&str>,Option<&str>))
        ensures row.1 matches Some(s) && s@ == "skipped"@,
    { (Some("true"),Some("skipped")) };
    let out = validate_units(units, required, read);
    proof {
        reveal_strlit("skipped");
        reveal_strlit("success");
        assert("skipped"@ != "success"@) by { assert("skipped"@[1] != "success"@[1]); }
        let (rows, end) = choose|rows:Seq<(&String,&bool)>,end:int|
            #[trigger] checked_units(units@,rows,end,required@,read,out);
        if out.is_ok() {
            assert(rows.contains((name,&units@[*name])));
            let i = rows.index_of((name,&units@[*name]));
            assert(0 <= i < end && rows[i].0 == name);
            assert(selected_unit(required@, name));
            assert(observed_unit(read, rows[i].0, required@, Ok(())));
            assert(false);
        }
    }
    assert(out.is_err());
}

#[cfg(verus_keep_ghost)]
fn first_missing_selection_names_the_first_unit(
    units:&std::collections::BTreeMap<String,bool>, required:&[String],
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        units@.dom().len() > 0,
{
    use policy::gating::{checked_units,observed_unit,validate_units};
    let read = |_:&str| -> (row:(Option<&str>,Option<&str>))
        ensures row.0.is_none() && row.1.is_none(),
    { (None,None) };
    let out = validate_units(units, required, read);
    proof {
        let (rows, end) = choose|rows:Seq<(&String,&bool)>,end:int|
            #[trigger] checked_units(units@,rows,end,required@,read,out);
        if end > 0 {
            assert(observed_unit(read, rows[0].0, required@, Ok(())));
            assert(false);
        }
        assert(end == 0 && out.is_err());
        assert(out matches Err(e) && e@ == "detector output missing/contradictory for "@ + rows[0].0@);
    }
}

#[cfg(verus_keep_ghost)]
fn native_status_keeps_selection_errors_before_job_results() {
    let skipped = policy::scoped::scoped_comparison(false, true, false, false, false, None);
    let passed = policy::scoped::scoped_comparison(true, false, true, false, true, Some(0));
    let correctly_failed = policy::scoped::scoped_comparison(true, false, false, true, false, Some(2));
    let wrong_unit = policy::scoped::scoped_comparison(true, false, true, false, false, Some(0));
    assert(skipped && passed && correctly_failed && !wrong_unit);
    use policy::gating::{detector_succeeded, unit_status};
    proof {
        reveal_strlit("true");
        reveal_strlit("false");
        reveal_strlit("skipped");
        reveal_strlit("success");
        reveal_strlit("failure");
        assert("true"@ != "false"@) by {
            assert("true"@[0] != "false"@[0]);
        }
        assert("success"@ != "skipped"@) by {
            assert("success"@[1] != "skipped"@[1]);
        }
        assert("success"@ != "failure"@) by {
            assert("success"@[0] != "failure"@[0]);
        }
        assert("skipped"@ != "failure"@) by {
            assert("skipped"@[0] != "failure"@[0]);
        }
    }
    let detector = detector_succeeded(Some("success"));
    let absent_detector = detector_succeeded(None);
    let contradiction = unit_status(true, Some("false"), None);
    let missing = unit_status(true, Some("true"), None);
    let required_skip = unit_status(true, Some("true"), Some("skipped"));
    let optional_skip = unit_status(false, Some("false"), Some("skipped"));
    let optional_failure = unit_status(false, Some("false"), Some("failure"));
    let required_success = unit_status(true, Some("true"), Some("success"));
    assert(detector && !absent_detector);
    assert(contradiction is ContradictorySelection);
    assert(missing is MissingResult);
    assert(required_skip is RejectedResult);
    assert(required_skip->RejectedResult_0@ == "skipped"@);
    assert(optional_skip is Accepted);
    assert(optional_failure is RejectedResult);
    assert(required_success is Accepted);
}

#[cfg(verus_keep_ghost)]
fn release_publisher_precedes_build_and_diagnostic_jobs_keep_their_gate() {
    use policy::release_projection::promotion_job;
    let off = promotion_job(false, true, true, false, true);
    let publisher = promotion_job(true, true, true, false, true);
    let build = promotion_job(true, false, true, false, true);
    let dependent = promotion_job(true, false, false, false, true);
    let diagnostics = promotion_job(true, false, false, true, true);
    assert(off is Ordinary && publisher is Publisher && build is Build);
    assert(dependent is RequirePublisherSuccess && diagnostics is Ordinary);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn download_contracts_reject_each_missing_obligation() {
    let good = policy::valid_download_entry(1, 1, 1, 1, true, true, true, true);
    assert(good);
    let absent_paths = policy::valid_download_entry(0, 1, 1, 1, true, true, true, true);
    let absent_domain = policy::valid_download_entry(1, 0, 1, 1, true, true, true, true);
    let absent_sources = policy::valid_download_entry(1, 1, 0, 1, true, true, true, true);
    let absent_consumer = policy::valid_download_entry(1, 1, 1, 0, true, true, true, true);
    let duplicate = policy::valid_download_entry(1, 1, 1, 1, false, true, true, true);
    let bad_writer = policy::valid_download_entry(1, 1, 1, 1, true, false, true, true);
    let incompatible = policy::valid_download_entry(1, 1, 1, 1, true, true, false, true);
    let no_purpose = policy::valid_download_entry(1, 1, 1, 1, true, true, true, false);
    assert(!absent_paths && !absent_domain && !absent_sources && !absent_consumer
        && !duplicate && !bad_writer && !incompatible && !no_purpose);
    let missing = policy::single_download_binding(0);
    let one = policy::single_download_binding(1);
    let ambiguous = policy::single_download_binding(2);
    assert(!missing && one && !ambiguous);
    let empty = policy::valid_download_path(&[]);
    let path = policy::valid_download_path(&[97u8, 47, 98, 46, 108, 111, 99, 107]);
    let wildcard = policy::valid_download_path(&[97u8, 47, 42]);
    let quote = policy::valid_download_path(&[97u8, 39]);
    assert(!empty && path && !wildcard && !quote);
    let artifact = policy::valid_download_artifact(Some("p"), "p", Some("o"), "o", Some(false), Some("download-cache"));
    let tracked_result = policy::valid_download_artifact(Some("p"), "p", Some("o"), "o", Some(true), Some("download-cache"));
    let missing_kind = policy::valid_download_artifact(Some("p"), "p", Some("o"), "o", Some(false), None);
    let missing_owner = policy::valid_download_artifact(Some("p"), "p", None, "o", Some(false), Some("download-cache"));
    let wrong_owner = policy::valid_download_artifact(Some("p"), "p", Some("p"), "o", Some(false), Some("download-cache"));
    let evidence = policy::valid_download_artifact(Some("p"), "p", Some("o"), "o", Some(false), Some("execution-evidence"));
    proof {
        reveal_strlit("p"); reveal_strlit("o");
        reveal_strlit("download-cache"); reveal_strlit("execution-evidence");
        assert("p"@[0] != "o"@[0]);
        assert("download-cache"@.len() != "execution-evidence"@.len());
    }
    assert(artifact && !tracked_result && !missing_kind && !missing_owner && !wrong_owner && !evidence);
}

fn expect_cache_registry(schema: Option<&str>, primary_checkout: bool, expected: bool)
    requires expected == policy::cache_registry(schema, primary_checkout),
{
    let actual = policy::valid_cache_registry(schema, primary_checkout);
    assert(actual == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cache_registry_requires_current_schema_and_primary_checkout() {
    proof {
        reveal_strlit("chrono-cache/v2"); reveal_strlit("chrono-cache/v1");
        reveal_strlit("chrono-cache/v20"); reveal_strlit("chrono-cache/v2\n");
        reveal_strlit("");
        assert("chrono-cache/v2"@[14] != "chrono-cache/v1"@[14]);
        assert("chrono-cache/v2"@.len() != "chrono-cache/v20"@.len());
        assert("chrono-cache/v2"@.len() != "chrono-cache/v2\n"@.len());
        assert("chrono-cache/v2"@.len() != ""@.len());
    }
    expect_cache_registry(Some("chrono-cache/v2"), true, true);
    expect_cache_registry(Some("chrono-cache/v2"), false, false);
    expect_cache_registry(Some("chrono-cache/v1"), true, false);
    expect_cache_registry(Some("chrono-cache/v20"), true, false);
    expect_cache_registry(Some("chrono-cache/v2\n"), true, false);
    expect_cache_registry(Some(""), true, false);
    expect_cache_registry(None, true, false);
    expect_cache_registry(None, false, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cache_names_keep_the_ascii_alphabet_and_128_byte_limit() {
    let alphabet = policy::valid_cache_name(&[48u8, 57, 65, 90, 97, 122, 45, 95, 46, 58]);
    let longest = policy::valid_cache_name(&[97u8; 128]);
    let too_long = policy::valid_cache_name(&[97u8; 129]);
    let empty = policy::valid_cache_name(&[]);
    let slash = policy::valid_cache_name(&[97u8, 47, 98]);
    let space = policy::valid_cache_name(&[97u8, 32]);
    let unicode = policy::valid_cache_name(&[228u8, 184, 173]);
    let nul = policy::valid_cache_name(&[97u8, 0]);
    assert(alphabet && longest && !too_long && !empty && !slash && !space && !unicode && !nul);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cache_text_membership_preserves_full_fields_and_nonadjacent_duplicates() {
    proof {
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("ccc");
        assert("a"@.len() != "bb"@.len());
        assert("a"@.len() != "ccc"@.len());
        assert("bb"@.len() != "ccc"@.len());
    }
    let values = ["a", "bb", "ccc"];
    let duplicate = ["a", "bb", "a"];
    proof {
        assert(values@ =~= seq!["a", "bb", "ccc"]);
        assert(duplicate@ =~= seq!["a", "bb", "a"]);
    }
    let found = policy::cache_has_text(&values, "bb");
    let absent = policy::cache_has_text(&["bb", "ccc"], "a");
    let unique = policy::cache_has_unique_text(&values);
    let repeated = policy::cache_has_unique_text(&duplicate);
    let empty_unique = policy::cache_has_unique_text(&[]);
    let reordered = policy::cache_is_subset(&["ccc", "a"], &values);
    let outside = policy::cache_is_subset(&["a"], &["bb", "ccc"]);
    let no_saves = policy::cache_is_subset(&[], &values);
    assert(found && !absent && unique && !repeated && empty_unique && reordered && !outside && no_saves);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cache_preparation_keeps_empty_arguments_but_requires_a_literal_program() {
    proof {
        reveal_strlit("a"); reveal_strlit(""); reveal_strlit("${{");
        reveal_strlit("a\n"); reveal_strlit("a\r"); reveal_strlit("a\0");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("")
            && vstd::string::is_ascii("${{") && vstd::string::is_ascii("a\n")
            && vstd::string::is_ascii("a\r") && vstd::string::is_ascii("a\0"));
        assert("a".spec_bytes() =~= seq![97u8]);
        assert("".spec_bytes() =~= Seq::<u8>::empty());
        assert("${{".spec_bytes() =~= seq![36u8, 123, 123]);
        assert("a\n".spec_bytes() =~= seq![97u8, 10]);
        assert("a\r".spec_bytes() =~= seq![97u8, 13]);
        assert("a\0".spec_bytes() =~= seq![97u8, 0]);
    }
    let valid = policy::valid_cache_preparation(&["a", ""]);
    let no_program = policy::valid_cache_preparation(&[]);
    let empty_program = policy::valid_cache_preparation(&["", "a"]);
    let template = policy::valid_cache_preparation(&["a", "${{"]);
    let newline = policy::valid_cache_preparation(&["a", "a\n"]);
    let carriage = policy::valid_cache_preparation(&["a", "a\r"]);
    let nul = policy::valid_cache_preparation(&["a", "a\0"]);
    assert(valid && !no_program && !empty_program && !template && !newline && !carriage && !nul);
}

fn expect_native_cache_consumer(
    known_job: bool, name: &str, need: &str, output_use: &str, preparation: &[&str],
    caches: &[&str], saves: &[&str], after_bootstrap: &[&str], expected: bool,
)
    requires expected == policy::cache_consumer(known_job, name, need, output_use,
        preparation@, caches@, saves@, after_bootstrap@),
{
    let actual = policy::valid_cache_consumer(known_job, name, need, output_use,
        preparation, caches, saves, after_bootstrap);
    assert(actual == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_cache_consumers_require_each_obligation_and_keep_read_only_jobs() {
    proof {
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("");
        assert("a"@.len() != "bb"@.len());
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("bb")
            && vstd::string::is_ascii(""));
        assert("a".spec_bytes() =~= seq![97u8]);
        assert("bb".spec_bytes() =~= seq![98u8, 98]);
        assert("".spec_bytes() =~= Seq::<u8>::empty());
    }
    expect_native_cache_consumer(true, "a", "a", "a", &["a", ""], &["a", "bb"], &["bb", "a"], &["a"], true);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a"], &[], &[], true);
    expect_native_cache_consumer(false, "a", "a", "a", &["a"], &["a"], &[], &[], false);
    expect_native_cache_consumer(true, "", "a", "a", &["a"], &["a"], &[], &[], false);
    expect_native_cache_consumer(true, "a", "", "a", &["a"], &["a"], &[], &[], false);
    expect_native_cache_consumer(true, "a", "a", "", &["a"], &["a"], &[], &[], false);
    expect_native_cache_consumer(true, "a", "a", "a", &[], &["a"], &[], &[], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &[], &[], &[], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a", "a"], &[], &[], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a"], &["a", "a"], &[], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a"], &["bb"], &[], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a"], &["a"], &["a", "a"], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a", "bb"], &["a"], &["bb"], false);
    expect_native_cache_consumer(true, "a", "a", "a", &["a"], &["a"], &[], &["a"], false);
}

fn expect(bytes: &[u8], expected: bool)
    requires expected == policy::literal(bytes@),
{
    let actual = policy::valid_literal(bytes);
    assert(actual == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_and_ordinary_utf8_text_are_accepted() {
    expect(&[], true);
    expect(&[97u8, 32, 9, 127], true);
    expect(&[228u8, 184, 173, 230, 150, 135], true);
    expect(&[36u8, 72, 79, 77, 69, 32, 96, 97, 96], true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn forbidden_bytes_fail_at_both_ends_and_inside_text() {
    expect(&[0u8], false);
    expect(&[10u8], false);
    expect(&[13u8], false);
    expect(&[0u8, 97], false);
    expect(&[97u8, 10, 98], false);
    expect(&[97u8, 13], false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn complete_template_openers_fail_at_every_boundary() {
    expect(&[36u8, 123, 123], false);
    expect(&[36u8, 123, 123, 97], false);
    expect(&[97u8, 36, 123, 123], false);
    expect(&[97u8, 36, 123, 123, 98], false);
    expect(&[36u8, 36, 123, 123], false);
    expect(&[36u8, 123, 36, 123, 123], false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn partial_openers_and_nonadjacent_bytes_are_accepted() {
    expect(&[36u8], true);
    expect(&[36u8, 123], true);
    expect(&[123u8, 123], true);
    expect(&[36u8, 123, 97, 123], true);
    expect(&[36u8, 123, 36, 123], true);
    expect(&[36u8, 123, 32, 123], true);
}

}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn installed_runner_checks_every_parent_but_not_the_file_link() {
    use chrono_ci::units::installed_runner_sha256;
    use std::{fs, os::unix::fs::symlink};

    let root = tempfile::tempdir().unwrap();
    let host = root.path();
    fs::create_dir_all(host.join("tools/bin")).unwrap();
    assert_eq!(
        installed_runner_sha256(host, "tools/bin").unwrap_err(),
        format!(
            "not a regular input file: {}",
            host.join("tools/bin").display()
        )
    );
    fs::write(host.join("package"), b"abc").unwrap();
    symlink("../../package", host.join("tools/bin/runner")).unwrap();
    symlink("tools", host.join("alias")).unwrap();
    symlink("bin", host.join("tools/current")).unwrap();

    assert_eq!(
        installed_runner_sha256(host, "tools/bin/runner").unwrap(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    for (name, link) in [
        ("alias/bin/runner", "alias"),
        ("tools/current/runner", "tools/current"),
    ] {
        assert_eq!(
            installed_runner_sha256(host, name).unwrap_err(),
            format!("symlink path is not allowed: {}", host.join(link).display())
        );
    }
    assert_eq!(
        installed_runner_sha256(host, "alias/../package").unwrap_err(),
        "invalid relative path: \"alias/../package\""
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installed_runner_hashes_across_the_read_buffer_boundary() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("runner"), vec![b'a'; 65_537]).unwrap();
    assert_eq!(
        chrono_ci::units::installed_runner_sha256(root.path(), "runner").unwrap(),
        "008ffc88d3c96a9f307524eb361e47c5222a887fc45fa0c1fb8d429c5c23b430"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn nested_event_digest_matches_the_runner_binary64_wire() {
    let event = serde_json::json!({
        "key": "9007199254740993",
        "array": [9_007_199_254_740_991u64, 9_007_199_254_740_992u64,
            9_007_199_254_740_993u64, -9_007_199_254_740_993i64, u64::MAX]
    });
    // Independent digest of the runner's canonical bytes, including the rounded u64 maximum.
    assert_eq!(
        chrono_ci::value_digest(&event).unwrap(),
        "189685511b045bfa1f343d2c6c7dc720eaf7369102c0dc44da88753ccfac85f7"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn aggregate_check_can_be_named_for_its_event() {
    use chrono_ci::units::{Config, render_from};

    let registered = include_str!("../../../.chrono-harness/ci/units.json");
    let lock = include_bytes!("../../../.github/workflows/actions.lock");
    let mut config: Config = serde_json::from_str(registered).unwrap();
    let path = ".chrono-harness/ci/units.json";
    let render = |config: &Config| render_from(config, path, |_| Ok(lock.to_vec())).unwrap();
    let workflow = config.collection.workflow_path.clone();
    let original = render(&config);
    config.job_gating.aggregate_name_by_event = true;
    let named = render(&config);
    let before = format!(
        "  aggregate:\n    name: {}",
        serde_json::to_string(&config.collection.name).unwrap()
    );
    let after = format!(
        "  aggregate:\n    name: {}",
        serde_json::to_string(&format!(
            "{} / ${{{{ github.event_name }}}}",
            config.collection.name
        ))
        .unwrap()
    );
    assert!(original[&workflow].contains(&before));
    assert_eq!(
        named[&workflow],
        original[&workflow].replace(&before, &after)
    );
    for event in ["pull_request", "push"] {
        let mut collision = config.clone();
        collision.units.values_mut().next().unwrap().name =
            format!("{} / {event}", config.collection.name);
        assert!(chrono_ci::units::validate(&collision).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn component_actions_run_after_checkout_for_registered_jobs() {
    use chrono_ci::gating::job_id;
    use chrono_ci::units::{Config, render_from, validate};

    let mut config: Config =
        serde_json::from_str(include_str!("../../../.chrono-harness/ci/units.json")).unwrap();
    config.job_gating.component_actions.clear();
    let path = ".chrono-harness/ci/fixed-components";
    let unit = job_id(config.units.keys().next().unwrap());
    for job in ["detect", unit.as_str()] {
        config
            .job_gating
            .component_actions
            .insert(job.into(), path.into());
    }
    let rendered = render_from(&config, ".chrono-harness/ci/units.json", |_| {
        Ok(include_bytes!("../../../.github/workflows/actions.lock").to_vec())
    })
    .unwrap();
    let workflow = &rendered[&config.collection.workflow_path];
    let action = "          persist-credentials: true\n      - name: Install registered Chrono components\n        uses: ./.chrono-harness/ci/fixed-components\n";
    assert_eq!(workflow.matches(action).count(), 2);
    for job in ["detect", unit.as_str()] {
        let marker = format!("\n  {job}:\n");
        let (_, contents) = workflow.split_once(&marker).unwrap();
        let job_body = contents.lines().take_while(|line| line.starts_with("    "));
        let body = job_body.collect::<Vec<_>>().join("\n");
        let after_checkout = body
            .find(action)
            .expect("component installation follows checkout");
        let bootstrap = body.find("name: Bootstrap registered").unwrap();
        assert!(after_checkout < bootstrap);
    }
    let (_, aggregate) = workflow.split_once("\n  aggregate:\n").unwrap();
    assert!(!aggregate.contains("Install registered Chrono components"));

    config
        .job_gating
        .component_actions
        .insert("detect".into(), format!("$/{path}"));
    let rendered = render_from(&config, ".chrono-harness/ci/units.json", |_| {
        Ok(include_bytes!("../../../.github/workflows/actions.lock").to_vec())
    })
    .unwrap();
    let workflow = &rendered[&config.collection.workflow_path];
    let (_, detector) = workflow.split_once("\n  detect:\n").unwrap();
    let (detector, _) = detector.split_once(&format!("\n  {unit}:\n")).unwrap();
    assert!(detector.contains(&format!("uses: $/{path}")));
    assert!(workflow.contains(&format!("uses: ./{path}")));

    config
        .job_gating
        .component_actions
        .insert("detec".into(), path.into());
    assert!(
        validate(&config)
            .unwrap_err()
            .contains("unregistered job detec")
    );
    config.job_gating.component_actions.remove("detec");
    config
        .job_gating
        .component_actions
        .insert("detect".into(), "$/.github/actions/absent".into());
    assert!(
        validate(&config)
            .unwrap_err()
            .contains("checkout does not include component action")
    );
    config.job_gating.detector.sparse_checkout = vec![".github/action".into()];
    assert_eq!(
        validate(&config).unwrap_err(),
        "detector checkout does not include component action .github/actions/absent"
    );
    for invalid in ["../foreign", "$/../foreign", "$/", "$//foreign"] {
        config
            .job_gating
            .component_actions
            .insert("detect".into(), invalid.into());
        assert!(
            validate(&config)
                .unwrap_err()
                .contains("invalid relative path")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn gather_validates_the_program_and_bounds_before_the_environment() {
    use chrono_ci::units::{Config, validate};

    let mut config: Config =
        serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
    validate(&config).unwrap();
    for (program, seconds, limit) in [
        ("gh\0x", 60, 8388608),
        ("\0gh", 60, 8388608),
        ("gh\0", 60, 8388608),
        ("", 60, 8388608),
        ("gh", 0, 8388608),
        ("gh", 60, 0),
        ("gh", 60, 67108865),
    ] {
        config.gather.program = program.into();
        config.gather.timeout_seconds = seconds;
        config.gather.output_limit_bytes = limit;
        assert_eq!(
            validate(&config),
            Err("invalid command/bounds".into()),
            "{program:?} {seconds} {limit}"
        );
    }
    config.gather.program = "工具".into();
    config.gather.timeout_seconds = 1;
    for limit in [1, 67108864] {
        config.gather.output_limit_bytes = limit;
        validate(&config).unwrap();
    }
    config.gather.environment.insert("a=b".into(), "v".into());
    assert_eq!(
        validate(&config).unwrap_err(),
        "invalid transport environment or credential omission declaration"
    );
    config.gather.program.clear();
    assert_eq!(validate(&config), Err("invalid command/bounds".into()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn download_retry_distinguishes_absence_null_and_invalid_policy() {
    use chrono_ci::units::{Config, validate};
    use serde_json::{Value, json};
    let source: Value =
        serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
    let absent: Config = serde_json::from_value(source.clone()).unwrap();
    assert!(absent.gather.download_retry.is_none());
    let mut explicit = source;
    for value in [
        Value::Null,
        json!({"max_attempts":2,"delay_seconds":"1","http_statuses":[503]}),
        json!({"max_attempts":2,"delay_seconds":1}),
        json!({"max_attempts":2,"delay_seconds":1,"http_statuses":[503],"extra":true}),
    ] {
        explicit["gather"]["download_retry"] = value;
        assert!(serde_json::from_value::<Config>(explicit.clone()).is_err());
    }
    explicit["gather"]["download_retry"] =
        json!({"max_attempts":2,"delay_seconds":1,"http_statuses":[503]});
    let enabled: Config = serde_json::from_value(explicit.clone()).unwrap();
    assert!(enabled.gather.download_retry.is_some());
    validate(&enabled).unwrap();
    for value in [
        json!({"max_attempts":0,"delay_seconds":1,"http_statuses":[503]}),
        json!({"max_attempts":2,"delay_seconds":60,"http_statuses":[503]}),
        json!({"max_attempts":2,"delay_seconds":1,"http_statuses":[503,503]}),
        json!({"max_attempts":2,"delay_seconds":1,"http_statuses":[200]}),
    ] {
        explicit["gather"]["download_retry"] = value;
        assert!(validate(&serde_json::from_value::<Config>(explicit.clone()).unwrap()).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn aggregate_reads_detector_output_and_unit_results_in_order() {
    use chrono_ci::gating::{Detection, validate_statuses};
    use chrono_ci::units::Config;
    use serde_json::json;

    let config: Config =
        serde_json::from_str(include_str!("fixtures/github-units-v1.json")).unwrap();
    let mut detection: Detection = serde_json::from_value(json!({
        "schema": "chrono-ci-detection/v1", "repository": "owner/repo", "run_id": 1,
        "run_attempt": 1, "event": "push", "event_sha256": "", "workflow_source_revision": "",
        "workflow_sha256": "", "provider_sha256": "", "check_config_sha256": "", "initial": false,
        "base": "base", "candidate": "candidate", "event_head": "head", "source": "ci",
        "changed_paths_count": 1, "required_units": ["ci"], "selection_sha256": "",
    }))
    .unwrap();
    let mut needs = json!({ "detect": { "result": "failure", "outputs": {} } });
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "change detection did not succeed"
    );
    needs["detect"]["result"] = json!("success");
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "detector outputs missing"
    );
    needs["detect"]["outputs"]["detection"] = json!("{}");
    assert!(validate_statuses(&config, &detection, &needs).is_err());
    needs["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&detection).unwrap());
    needs["detect"]["outputs"]["unit_ci"] = json!(true);
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "detector output missing/contradictory for ci"
    );
    needs["detect"]["outputs"]["unit_ci"] = json!("true");
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "unit ci job result missing"
    );
    needs["unit_ci"] = json!({ "result": "skipped" });
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "unit ci: required=true, native_result=skipped"
    );
    needs["unit_ci"]["result"] = json!("cancelled");
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "unit ci: required=true, native_result=cancelled"
    );
    needs["unit_ci"]["result"] = json!("success");
    assert!(validate_statuses(&config, &detection, &needs).is_ok());

    // The collector checks *all* jobs, even though only required jobs supply reports.
    let mut two = config.clone();
    let mut last = two.units["ci"].clone();
    last.name = "Diagnostics".into();
    last.artifact_directory = ".chrono-harness/state/z/".into();
    last.context_path = ".chrono-harness/state/z/event.json".into();
    two.units.insert("z.x".into(), last);
    chrono_ci::units::validate(&two).unwrap();
    let mut both = detection.clone();
    both.required_units.push("z.x".into());
    let mut jobs = needs.clone();
    jobs["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&both).unwrap());
    jobs["detect"]["outputs"]["unit_z_2ex"] = json!("true");
    jobs["unit_z_2ex"] = json!({ "result": "skipped" });
    assert_eq!(
        validate_statuses(&two, &both, &jobs).unwrap_err(),
        "unit z.x: required=true, native_result=skipped"
    );
    jobs["unit_z_2ex"]["result"] = json!("success");
    assert!(validate_statuses(&two, &both, &jobs).is_ok());
    jobs["unit_z_2ex"] = json!(null);
    assert_eq!(
        validate_statuses(&two, &both, &jobs).unwrap_err(),
        "unit z.x job result missing"
    );
    jobs["detect"]["outputs"]["unit_z_2ex"] = json!("false");
    jobs["unit_ci"]["result"] = json!("failure");
    assert_eq!(
        validate_statuses(&two, &both, &jobs).unwrap_err(),
        "unit ci: required=true, native_result=failure"
    );
    jobs["unit_ci"]["result"] = json!("success");
    assert_eq!(
        validate_statuses(&two, &both, &jobs).unwrap_err(),
        "detector output missing/contradictory for z.x"
    );
    jobs["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&detection).unwrap());
    for result in ["skipped", "success"] {
        jobs["unit_z_2ex"] = json!({"result":result});
        assert!(validate_statuses(&two, &detection, &jobs).is_ok());
    }
    jobs["unit_z_2ex"]["result"] = json!("cancelled");
    assert_eq!(
        validate_statuses(&two, &detection, &jobs).unwrap_err(),
        "unit z.x: required=false, native_result=cancelled"
    );

    // The sharing unit is deliberately last. Check every digest before job status.
    let mut profile = serde_json::to_value(&two).unwrap();
    profile["schema"] = json!("chrono-github-units/v2");
    profile["collection"]["include_hidden_files"] = json!(true);
    profile["job_gating"]["detector"]["evidence_directory"] =
        json!(".chrono-harness/state/detect/");
    profile["job_gating"]["detector"]["shared_input_unit"] = json!("z.x");
    let saved = "a".repeat(40);
    profile["full_contexts"] = json!({
        "collection":".chrono-harness/state/collection/full.json",
        "units":{"ci":".chrono-harness/state/ci/full.json","z.x":".chrono-harness/state/z/full.json"},
        "worktree_origin":{"retained_inputs":".chrono-harness/state/inputs/pair.json",
        "baseline_unit_originals":{"z.x":{"commit":saved,"branch":"dev","run":4,"attempt":1,
            "artifact_id":9,"archive_sha256":"b".repeat(64),
            "download_action":format!("actions/download-artifact@{saved}")}}}
    });
    let sharing: Config = serde_json::from_value(profile).unwrap();
    chrono_ci::units::validate(&sharing).unwrap();
    let check = |d: &Detection| {
        let mut observed = jobs.clone();
        observed["detect"]["outputs"]["detection"] = json!(serde_json::to_string(d).unwrap());
        observed["detect"]["outputs"]["unit_z_2ex"] = json!("true");
        observed["unit_z_2ex"]["result"] = json!("success");
        validate_statuses(&sharing, d, &observed)
    };
    let binding = "E_NATIVE_INPUTS: missing or invalid detector original binding";
    let blobs = "invalid detector shared input binding";
    both.base = Some(saved);
    assert_eq!(check(&both), Ok(()));
    both.base = None;
    assert_eq!(check(&both), Ok(()));
    both.base = Some("c".repeat(40));
    let mut one = both.clone();
    one.required_units.remove(0);
    let mut only = jobs.clone();
    only["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&one).unwrap());
    only["detect"]["outputs"]["unit_ci"] = json!("false");
    only["detect"]["outputs"]["unit_z_2ex"] = json!("true");
    only["unit_ci"]["result"] = json!("skipped");
    only["unit_z_2ex"]["result"] = json!("success");
    assert_eq!(validate_statuses(&sharing, &one, &only), Ok(()));
    assert_eq!(check(&both).unwrap_err(), binding);
    let mut descriptor = json!({
        "path":".chrono-harness/state/detect/native-inputs/manifest.json",
        "sha256":"d".repeat(64)
    });
    both.input_original = serde_json::from_value(descriptor.clone()).unwrap();
    assert_eq!(check(&both), Ok(()));
    both.shared_blobs.insert("a".repeat(64), 0);
    both.shared_blobs.insert("f".repeat(64), 8);
    assert_eq!(check(&both), Ok(()));
    both.shared_blobs.insert("g".repeat(64), 8);
    assert_eq!(check(&both).unwrap_err(), blobs);
    both.input_original = None;
    assert_eq!(check(&both).unwrap_err(), blobs);
    both.shared_blobs.remove(&"g".repeat(64));
    assert_eq!(check(&both).unwrap_err(), binding);
    for digest in ["A".repeat(64), "c".repeat(63), "d".repeat(65)] {
        descriptor["sha256"] = json!(digest);
        both.input_original = serde_json::from_value(descriptor.clone()).unwrap();
        assert_eq!(check(&both).unwrap_err(), binding);
    }
    descriptor["sha256"] = json!("e".repeat(64));
    descriptor["path"] = json!(".chrono-harness/state/other/native-inputs/manifest.json");
    both.input_original = serde_json::from_value(descriptor).unwrap();
    assert_eq!(check(&both).unwrap_err(), binding);
    both.input_original = None;
    both.base = Some("a".repeat(40));
    assert_eq!(check(&both).unwrap_err(), blobs);

    detection.required_units.clear();
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "aggregate detector outputs disagree with fixed detection"
    );
    needs["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&detection).unwrap());
    needs["detect"]["outputs"]["unit_ci"] = json!("false");
    needs["unit_ci"]["result"] = json!("skipped");
    assert!(validate_statuses(&config, &detection, &needs).is_ok());
    needs["unit_ci"]["result"] = json!("failure");
    assert_eq!(
        validate_statuses(&config, &detection, &needs).unwrap_err(),
        "unit ci: required=false, native_result=failure"
    );

    let mut full = serde_json::to_value(&config).unwrap();
    full["full_contexts"] = json!({
        "collection":".chrono-harness/state/collection/full.json",
        "units":{"ci":".chrono-harness/state/ci/full.json"},
        "worktree_origin":{"retained_inputs":".chrono-harness/state/inputs/pair.json"}
    });
    full["job_gating"]["detector"]["evidence_directory"] = json!(".chrono-harness/state/detect/");
    let full: Config = serde_json::from_value(full).unwrap();
    needs["unit_ci"]["result"] = json!("skipped");
    assert!(
        validate_statuses(&full, &detection, &needs)
            .unwrap_err()
            .contains("detector original binding")
    );
    detection.input_original = serde_json::from_value(json!({
        "path":".chrono-harness/state/detect/native-inputs/manifest.json",
        "sha256":"b".repeat(64)
    }))
    .unwrap();
    assert!(validate_statuses(&full, &detection, &needs).is_err());
    needs["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&detection).unwrap());
    assert!(validate_statuses(&full, &detection, &needs).is_ok());
    assert!(validate_statuses(&config, &detection, &needs).is_err());
    detection
        .input_original
        .as_mut()
        .unwrap()
        .path
        .push_str(".other");
    needs["detect"]["outputs"]["detection"] = json!(serde_json::to_string(&detection).unwrap());
    assert!(validate_statuses(&full, &detection, &needs).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn runtime_replies_require_the_last_line_feed() {
    use chrono_ci::verified_literals::complete_line;
    assert!(complete_line(b"{\"ready\":true}\n"));
    assert!(!complete_line(b"{\"ready\":true}"));
    assert!(!complete_line(b""));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_job_receipts_reject_missing_duplicate_failed_and_replayed_observations() {
    use serde_json::{Value, json};
    use std::process::Command;

    let bin = std::env::var("CHRONO_TEST_CI").expect("the test runner supplies the current CLI");
    let binding = json!({"base":"a".repeat(40),"candidate":"b".repeat(40),"plan":"c".repeat(64),"run":"123-1"});
    let selected = json!({"first":true,"second":true,"third":false});
    let emit = |name: &str| {
        let p = Command::new(&bin)
            .args(["record-unit", name, "0"])
            .env("CHRONO_UNIT_BINDING", binding.to_string())
            .output()
            .unwrap();
        assert!(p.status.success());
        serde_json::from_slice::<Value>(&p.stdout).unwrap()
    };
    let first = emit("first");
    let second = emit("second");
    let observe =
        |receipt: &Value| json!({"result":"success","outputs":{"receipt":receipt.to_string()}});
    let run = |jobs: Value| {
        Command::new(&bin)
            .arg("check-unit-receipts")
            .env("CHRONO_UNIT_BINDING", binding.to_string())
            .env("CHRONO_UNIT_SELECTION", selected.to_string())
            .env("CHRONO_CI_NEEDS", jobs.to_string())
            .output()
            .unwrap()
            .status
            .success()
    };
    assert!(run(json!({"a":observe(&second),"b":observe(&first)})));
    assert!(!run(json!({"a":observe(&first)})));
    assert!(!run(json!({"a":observe(&first),"b":observe(&first)})));
    assert!(!run(
        json!({"a":observe(&second),"b":observe(&first),"c":observe(&second)})
    ));
    for (field, bad) in [
        ("base", "f".repeat(40)),
        ("candidate", "f".repeat(40)),
        ("plan", "a".repeat(64)),
        ("run", "123-2".into()),
    ] {
        let mut foreign = first.clone();
        foreign["binding"][field] = json!(bad);
        assert!(!run(
            json!({"first":observe(&foreign),"second":observe(&second)})
        ));
    }
    let mut failed = first.clone();
    failed["exit_code"] = json!(2);
    assert!(!run(
        json!({"first":observe(&failed),"second":observe(&second)})
    ));
    let mut job = observe(&first);
    job["result"] = json!("failure");
    assert!(!run(json!({"first":job,"second":observe(&second)})));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn completed_job_reports_only_whole_seconds_within_its_allocation() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let balance = dir.path().join("balance");
    let allocation = dir.path().join("assigned");
    let charge = |seconds: &str, limit: &str, cap: &str| {
        fs::write(&balance, seconds).unwrap();
        fs::write(&allocation, limit).unwrap();
        chrono_ci::dispatch(&[
            "budget-seconds".into(),
            "charge".into(),
            balance.to_str().unwrap().into(),
            cap.into(),
            allocation.to_str().unwrap().into(),
        ])
    };
    for (seconds, limit, cap, expected) in [
        (" 5.9\n", "6", "7200", 5),
        ("6.5", "6", "7200", 6),
        ("7200.125", "7200", "7200", 7200),
        ("-0.0", "1", "1", 0),
        ("4294967295.75", "4294967295", "4294967295", u32::MAX),
    ] {
        let result: serde_json::Value =
            serde_json::from_str(&charge(seconds, limit, cap).unwrap()).unwrap();
        assert_eq!(
            result,
            serde_json::json!({"remaining": expected, "limit": limit.parse::<u32>().unwrap()})
        );
    }
    for (seconds, limit, cap) in [
        ("7", "6", "7200"),
        ("-0.01", "6", "7200"),
        ("NaN", "6", "7200"),
        ("inf", "6", "7200"),
        ("0", "0", "7200"),
        ("0", "7201", "7200"),
        ("1", "six", "7200"),
        ("4294967296", "4294967295", "4294967295"),
    ] {
        assert!(
            charge(seconds, limit, cap).is_err(),
            "{seconds} / {limit} / {cap}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn jobs_exchange_only_an_available_bounded_allowance() {
    use chrono_ci::dispatch;
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("seconds").to_string_lossy().into_owned();
    let invoke = |operation: &str, cap: &str, values: &[&str]| {
        let mut args = vec!["budget-seconds", operation, &path, cap];
        args.extend_from_slice(values);
        dispatch(&args.into_iter().map(String::from).collect::<Vec<_>>())
    };
    assert!(invoke("read", "7200", &[]).is_err());
    for bad in [
        "",
        "NaN",
        "inf",
        "-inf",
        "-0.01",
        "7200.00001",
        "1\nextra=2",
    ] {
        assert!(invoke("restore", "7200", &[bad]).is_err(), "{bad}");
        assert!(!std::path::Path::new(&path).exists());
        fs::write(&path, bad).unwrap();
        assert!(invoke("read", "7200", &[]).is_err());
        fs::remove_file(&path).unwrap();
    }
    for value in ["7200.0", "0.0", "-0.0", "250.12500000000003", "5e-324"] {
        assert_eq!(invoke("restore", "7200", &[value]).unwrap(), "");
        assert_eq!(fs::read_to_string(&path).unwrap(), value);
        assert_eq!(invoke("read", "7200", &[]).unwrap(), format!("{value}\n"));
        assert!(invoke("restore", "7200", &["1"]).is_err());
        assert_eq!(fs::read_to_string(&path).unwrap(), value);
        let owner = fs::File::open(&path).unwrap();
        owner.try_lock().unwrap();
        assert!(invoke("read", "7200", &[]).is_err());
        drop(owner);
        fs::remove_file(&path).unwrap();
    }
    assert!(invoke("restore", "119", &["120"]).is_err());
    assert!(invoke("restore", "-1", &["0"]).is_err());

    let ready = std::sync::Barrier::new(2);
    let contenders = ["7099.3125", "7123.15625"];
    let chosen = std::thread::scope(|scope| {
        let handles = contenders.map(|value| {
            let barrier = &ready;
            let call = &invoke;
            scope.spawn(move || {
                barrier.wait();
                (value, call("restore", "7200", &[value]).is_ok())
            })
        });
        handles.map(|thread| thread.join().unwrap())
    });
    let winners: Vec<_> = chosen.iter().filter(|(_, success)| *success).collect();
    assert_eq!(winners.len(), 1);
    assert_eq!(fs::read_to_string(&path).unwrap(), winners[0].0);
}

#[cfg(not(verus_keep_ghost))]
mod version_output {
    fn version_command(root: &std::path::Path) -> std::process::Command {
        let mut command = std::process::Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
        command.current_dir(root).env_clear().arg("--version");
        command
    }

    #[test]
    fn native_version_writes_complete_stdout() {
        let root = tempfile::tempdir().unwrap();
        let output = version_command(root.path()).output().unwrap();
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(
            output.stdout,
            chrono_ci::dispatch(&["--version".into()])
                .unwrap()
                .as_bytes()
        );
        assert!(output.stderr.is_empty());
    }

    fn version_with_closed_stdout(command: &mut std::process::Command) -> std::process::Output {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        command.stdout(writer).output().unwrap()
    }

    #[test]
    fn native_version_reports_closed_stdout() {
        let root = tempfile::tempdir().unwrap();
        let output = version_with_closed_stdout(&mut version_command(root.path()));
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(1), "{stderr}");
        assert!(
            stderr.starts_with("E_CI: write stdout: Broken pipe (os error "),
            "{stderr}"
        );
        assert_eq!(stderr.lines().count(), 1, "{stderr}");
    }

    #[cfg(unix)]
    #[test]
    fn native_version_logs_and_waits_after_stdout_failure() {
        use serde_json::{Value, json};
        use std::{fs, os::unix::fs::symlink};

        for diagnostics_exit in [1, 23] {
            let root = tempfile::tempdir().unwrap();
            let harness = root.path().join(".chrono-harness");
            fs::create_dir_all(harness.join("bin")).unwrap();
            fs::write(harness.join("logging.json"), b"{}").unwrap();
            symlink(
                env!("CARGO_BIN_EXE_mock-diagnostics"),
                harness.join("bin/chrono-diagnostics"),
            )
            .unwrap();
            let output = version_with_closed_stdout(
                version_command(root.path())
                    .env("MOCK_DIAGNOSTICS_EXIT", diagnostics_exit.to_string()),
            );
            let stderr = std::str::from_utf8(&output.stderr).unwrap();
            let mut messages = stderr.lines();
            let diagnostic = messages.next().unwrap();
            assert!(
                diagnostic.starts_with("E_CI: write stdout: Broken pipe (os error "),
                "{stderr}"
            );
            if diagnostics_exit == 1 {
                assert_eq!(output.status.code(), Some(1), "{stderr}");
            } else {
                // A mismatched child exit can only be reported after the child finishes.
                assert_eq!(output.status.code(), Some(2), "{stderr}");
                assert_eq!(
                    messages.next(),
                    Some(
                        "E_RUNTIME_LOG: chrono-diagnostics cli-events-v1 exited exit status: 23 after 1"
                    )
                );
            }
            assert_eq!(messages.next(), None, "{stderr}");
            let events = fs::read_to_string(root.path().join("diagnostics-events.jsonl")).unwrap();
            let events: Vec<Value> = events
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(
                events,
                [json!({"diagnostic": diagnostic}), json!({"exit_code": 1})]
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn run_stdin_command(root: &std::path::Path, command: &[&str], body: &str) -> std::process::Output {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let mut child = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
        .current_dir(root)
        .args(command)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(body.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn allocate_batches_uses_ordered_costs_and_fails_before_writing() {
    use serde_json::{Value, json};

    let root = tempfile::tempdir().unwrap();
    let run = |waves: Value, seconds: u32| {
        let body = json!({"minimum_batch_size": 8, "displaced_stage": 2, "seconds":seconds, "waves":waves});
        run_stdin_command(root.path(), &["allocate-batches"], &body.to_string())
    };
    let batch = |id, size, load, tail_weight| json!({"id":id,"size":size,"load":load,"stage":1,"tail_weight":tail_weight});
    let expected =
        |seconds, stage, deferred| json!({"seconds":seconds,"stage":stage,"deferred":deferred});
    let big = batch("big", 10u32, 5u32, 0u64);
    let first = batch("z", 1, 2, 16);
    let second = batch("a", 1, 2, 16);
    let plan = json!([[], [big, first, second]]);
    let result = run(plan.clone(), 100);
    assert_eq!(result.status.code(), Some(0), "{:?}", result.stderr);
    assert_eq!(
        serde_json::from_slice::<Value>(&result.stdout).unwrap(),
        json!({"big":expected(57,2,false),"z":expected(21,0,true),"a":expected(22,1,false)})
    );
    let tie = run(json!([[big, batch("other", 1, 2, 15)]]), 25);
    assert_eq!(
        serde_json::from_slice::<Value>(&tie.stdout).unwrap(),
        json!({"big":expected(16,0,true),"other":expected(9,1,false)})
    );
    // Equal sizes preserve the first incumbent. Equal tail weights cannot displace it.
    let same = run(json!([[big, batch("peer", 10, 5, 15)]]), 45);
    assert_eq!(same.status.code(), Some(0));
    assert_eq!(
        serde_json::from_slice::<Value>(&same.stdout).unwrap(),
        json!({"big":expected(20,0,true),"peer":expected(25,1,false)})
    );
    // Large weights force the cumulative product above u64::MAX.
    let large_a = batch("a", u32::MAX, u32::MAX, 0);
    let large_b = batch("b", u32::MAX, u32::MAX, 0);
    let maximum = run(json!([[large_a], [large_b]]), u32::MAX);
    assert_eq!(maximum.status.code(), Some(0));
    assert_eq!(
        serde_json::from_slice::<Value>(&maximum.stdout).unwrap(),
        json!({"a":expected(u32::MAX / 2,1,false), "b":expected(u32::MAX / 2 + 1,1,false)})
    );
    // The first batch that rounds to zero can follow an already funded batch.
    let large = batch("large", 100, 0, 0);
    let small = batch("small", 1, 0, 0);
    let late_zero = run(
        json!([[large, small, batch("c", 1, 0, 0), batch("d", 1, 0, 0)]]),
        3,
    );
    assert_eq!(late_zero.status.code(), Some(1));
    assert!(late_zero.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&late_zero.stderr).contains("insufficient allowance for batch c")
    );
    let empty = run(json!([[]]), 1);
    assert_eq!(
        serde_json::from_slice::<Value>(&empty.stdout).unwrap(),
        json!({})
    );
    for (waves, allowance, message) in [
        (plan.clone(), 1, "insufficient allowance"),
        (plan, 0, "positive compute allowance"),
        (json!([[big], [big]]), 100, "duplicate batch ID"),
        (json!([[batch("empty", 0, 0, 0)]]), 100, "empty batch"),
    ] {
        let result = run(waves, allowance);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains(message));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn weighted_seconds_preserves_order_and_reports_the_first_unfunded_weight() {
    use serde_json::{Value, json};

    let root = tempfile::tempdir().unwrap();
    let run = |body: &str| run_stdin_command(root.path(), &["allocate-weighted-seconds"], body);
    for (seconds, weights, expected) in [
        (7, json!([1, 2, 3]), json!([1, 2, 4])),
        (7, json!([3, 2, 1]), json!([3, 2, 2])),
        (8, json!([1, 1, 1]), json!([2, 3, 3])),
        (0, json!([]), json!([])),
        (19, json!([]), json!([])),
        (
            u32::MAX,
            json!([u32::MAX, u32::MAX]),
            json!([2147483647u32, 2147483648u32]),
        ),
    ] {
        let result = run(&json!({"seconds":seconds,"weights":weights}).to_string());
        assert_eq!(result.status.code(), Some(0), "{:?}", result.stderr);
        assert_eq!(
            serde_json::from_slice::<Value>(&result.stdout).unwrap(),
            expected
        );
    }
    for (body, message) in [
        (r#"{"seconds":2,"weights":[2,1,1]}"#, "index 1"),
        (r#"{"seconds":0,"weights":[1]}"#, "index 0"),
        (
            r#"{"seconds":7,"weights":[1,0]}"#,
            "weights must be positive",
        ),
        (r#"{"seconds":1,"weights":[1],"stage":0}"#, "unknown field"),
        (r#"{"seconds":2,"weights":[1.5]}"#, "invalid type"),
        ("[]?", ""),
    ] {
        let result = run(body);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(
            !result.stderr.is_empty() && String::from_utf8_lossy(&result.stderr).contains(message)
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn check_result_partition_compares_complete_disjoint_sets_including_empty_groups() {
    let root = tempfile::tempdir().unwrap();
    for (input, expected_status) in [
        (r#"{"members":[],"groups":{}}"#, 0),
        (r#"{"members":[],"groups":{"idle":[]}}"#, 0),
        (
            r#"{"members":["a","b"],"groups":{"first":["b"],"idle":[],"last":["a"]}}"#,
            0,
        ),
        (r#"{"members":["a","a"],"groups":{"first":["a","a"]}}"#, 0),
        (r#"{"members":["a"],"groups":{"first":[]}}"#, 1),
        (r#"{"members":[],"groups":{"first":["extra"]}}"#, 1),
        (
            r#"{"members":["a"],"groups":{"first":["a"],"second":["a"]}}"#,
            1,
        ),
        (
            r#"{"members":["a"],"groups":{"first":["a"],"first":[]}}"#,
            1,
        ),
    ] {
        let result = run_stdin_command(root.path(), &["check-result-partition"], input);
        assert_eq!(result.status.code(), Some(expected_status), "{input}");
        assert!(result.stdout.is_empty());
        assert_eq!(result.stderr.is_empty(), expected_status == 0);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn read_changed_paths_preserves_manifest_records() {
    use serde_json::{Value, json};
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("changes");
    let run = || run_stdin_command(root.path(), &["read-changed-paths", "changes"], "");
    let read = || {
        let output = run();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    assert_eq!(read(), Value::Null);
    std::fs::write(&path, b"").unwrap();
    assert_eq!(read(), json!([]));
    std::fs::write(&path, "文/件\0a\nb\0文/件\0").unwrap();
    assert_eq!(read(), json!(["文/件", "a\nb", "文/件"]));
    std::fs::write(&path, b".hidden/a/..b\0x\\y\0...\0").unwrap();
    assert_eq!(read(), json!([".hidden/a/..b", "x\\y", "..."]));
    for bytes in [
        b"x".as_slice(),
        b"x\0\0",
        b"\0",
        b"./x\0",
        b"x/../y\0",
        b"/x\0",
        b"x/\0",
        b"x//y\0",
        b"good\0a/b/..\0",
        b"good\0a/b/./c\0",
        b"good\0a/b//c\0",
        &[0xff, 0],
    ] {
        std::fs::write(&path, bytes).unwrap();
        let result = run();
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
    }
    std::fs::remove_file(&path).unwrap();
    std::fs::create_dir(&path).unwrap();
    let result = run();
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stdout.is_empty());
}

#[cfg(not(verus_keep_ghost))]
fn run_path_rules(
    root: &std::path::Path,
    unit: Option<&str>,
    lines: &[&str],
    changed: &str,
) -> std::process::Output {
    std::fs::write(root.join("changes"), changed).unwrap();
    let args = match unit {
        Some(name) => vec!["select-path-unit", name, "changes"],
        None => vec!["select-path-units", "changes"],
    };
    run_stdin_command(root, &args, &serde_json::json!(lines).to_string())
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn path_units_validate_registration_then_manifest_then_selection() {
    let root = tempfile::tempdir().unwrap();
    let reject = |unit, rules: &[&str], changed, expected: &str| {
        let result = run_path_rules(root.path(), unit, rules, changed);
        assert_eq!(result.status.code(), Some(1), "{rules:?}");
        assert!(result.stdout.is_empty(), "{rules:?}");
        assert_eq!(
            String::from_utf8(result.stderr).unwrap(),
            format!("E_CI: {expected}\n"),
            "{rules:?}"
        );
    };
    reject(None, &["[z]", "x", " x "], "x\0", "duplicate pattern \"x\"");
    reject(
        Some("missing"),
        &["[z]", "a@"],
        "bad",
        "unterminated changed path list",
    );
    reject(
        Some("missing"),
        &["[z]", "a@"],
        "x\0",
        "unknown path unit \"missing\"",
    );
    reject(
        None,
        &["[ok]", "*", "[z]", "z@", "[a]", "a@"],
        "x\0",
        "unsupported CI pattern \"z@\"",
    );
    reject(
        None,
        &["[*]", "!x", "!x"],
        "bad",
        "duplicate pattern \"!x\"",
    );
    for unit in [None, Some("ok")] {
        reject(
            unit,
            &["[ok]", "*", "[z]", "x\r x "],
            "bad",
            "duplicate pattern \"x\"",
        );
        reject(
            unit,
            &["[*]", "!x", "[ok]", "[ok]"],
            "bad",
            "duplicate section ok",
        );
        reject(
            unit,
            &["[*]", "!x"],
            "bad",
            "shared exclusions are unsupported",
        );
        reject(unit, &["[*]", "x"], "bad", "no registered path unit");
        reject(
            unit,
            &["# skip", " x ", "[ok]"],
            "bad",
            "pattern before section",
        );
        reject(unit, &["[ok", "x"], "bad", "invalid section");
        for bad in [
            "[]", "[-x]", "[x-]", "[x--y]", "[x-B]", "[x.y]", "[x_y]", "[é]", "[**]",
        ] {
            reject(
                unit,
                &[bad, "*"],
                "bad",
                &format!("invalid section {bad:?}"),
            );
        }
    }
    let rules = [
        "\u{1f}# header\u{2028}[z-1]",
        "x",
        "!shared",
        "[*]",
        "shared",
        "[a]",
        "x",
        "shared",
        "[0]",
        "zero",
    ];
    for (unit, changed, expected) in [
        (None, "shared\0", r#"{"z-1":false,"a":true,"0":true}"#),
        (None, "x\0", r#"{"z-1":true,"a":true,"0":false}"#),
        (Some("0"), "zero\0", "true"),
        (Some("z-1"), "shared\0", "false"),
    ] {
        let result = run_path_rules(root.path(), unit, &rules, changed);
        assert_eq!(result.status.code(), Some(0));
        assert!(result.stderr.is_empty());
        assert_eq!(result.stdout, expected.as_bytes());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn path_patterns_keep_the_first_diagnostic_and_literal_characters() {
    let root = tempfile::tempdir().unwrap();
    let run = |unit: Option<&str>, lines: &[&str], changed: &str| {
        run_path_rules(root.path(), unit, lines, changed)
    };
    let broken = ["[z]", "!x@", "b@", "a@", "[a]", "!", "[ok]", "*"];
    for (unit, lines, error) in [
        (
            Some("z"),
            broken.as_slice(),
            "unsupported CI pattern \"a@\"",
        ),
        (None, &broken, "unsupported CI pattern \"a@\""),
        (Some("a"), &broken, "path scope has no include"),
        (None, &["[z]", "*", "!x@"], "unsupported CI pattern \"!x@\""),
        (None, &["[z]", "*", "!!"], "unsupported CI pattern \"!!\""),
        (None, &["[z]", "*", "!"], "unsupported CI pattern \"!\""),
    ] {
        let output = run(unit, lines, "");
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        assert_eq!(
            String::from_utf8(output.stderr).unwrap(),
            format!("E_CI: {error}\n")
        );
    }
    let escape = ["[z]", "a+b.rs", "文?/x*", "!文?/xy"];
    for (unit, lines, path, expected) in [
        ("ok", broken.as_slice(), "x", "true"),
        ("z", &["[z]", "*", "!!x"], "!x", "false"),
        ("z", &["[z]", "*", "!!x"], "x", "true"),
        ("z", &escape, "a+b.rs", "true"),
        ("z", &escape, "aaab.rs", "false"),
        ("z", &escape, "a+bXrs", "false"),
        ("z", &escape, "a+b.rsx", "false"),
        ("z", &escape, "da+b.rs", "false"),
        ("z", &escape, "文🦀/xy", "false"),
        ("z", &escape, "文🦀/x\na/b", "true"),
    ] {
        let output = run(Some(unit), lines, &format!("{path}\0"));
        assert_eq!(output.status.code(), Some(0), "{path}");
        assert!(output.stderr.is_empty());
        assert_eq!(output.stdout, expected.as_bytes(), "{path}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn named_path_unit_uses_shared_includes_and_its_own_exclusions() {
    use serde_json::json;
    let root = tempfile::tempdir().unwrap();
    let paths = root.path().join("changes");
    let run = |unit: &str, rules: &[&str], changed: &[u8]| {
        std::fs::write(&paths, changed).unwrap();
        run_stdin_command(
            root.path(),
            &["select-path-unit", unit, "changes"],
            &json!(rules).to_string(),
        )
    };
    let rules = [
        "[*]",
        "common",
        "[build]",
        "src/*.rs",
        "!src/generated/*",
        "docs/?.md",
        "[report]",
        "docs/*",
    ];
    for (unit, changed, expected) in [
        ("build", "src/nested/a.rs\0", "true"),
        ("build", "src/generated/a.rs\0docs/数字.md\0", "false"),
        ("report", "src/nested/a.rs\0", "false"),
        ("report", "common\0", "true"),
        ("build", "docs/数.md\0", "true"),
        ("build", "src/a\nb.rs\0", "true"),
        ("build", "", "false"),
    ] {
        let output = run(unit, &rules, changed.as_bytes());
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, expected.as_bytes());
    }
    for separator in [
        "\r", "\r\n", "\u{b}", "\u{c}", "\u{1c}", "\u{1d}", "\u{1e}", "\u{85}", "\u{2028}",
        "\u{2029}",
    ] {
        let text = format!("[build]{separator}D5/*.lean\u{1f}");
        assert_eq!(run("build", &[&text], b"D5/a.lean\0").stdout, b"true");
    }
    for changed in [
        b"bad".as_slice(),
        b"/absolute\0",
        b"src/a.rs\0a/b/..\0",
        b"x/../y\0",
        b"x//y\0",
        &[0xff, 0],
    ] {
        assert!(!run("build", &rules, changed).status.success());
    }
    for invalid in [
        vec!["[*]", "!shared", "[build]", "*"],
        vec!["[build]", "*", "[build]", "*"],
        vec!["[build]", "!x"],
        vec!["[build]", "[invalid"],
        vec!["[build]", "a{b}"],
    ] {
        assert!(!run("build", &invalid, b"x\0").status.success());
    }
    assert!(!run("unknown", &rules, b"x\0").status.success());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scheduled_batch_inputs_preserve_declared_order_and_peer_boundaries() {
    use serde_json::{Value, json};

    let root = tempfile::tempdir().unwrap();
    let schedule = json!([
        {"id":"later","phase":[1,0],"inputs":["middle"]},
        {"id":"z","phase":[0,0],"inputs":[]},
        {"id":"middle","phase":[0,3],"inputs":["z","a"]},
        {"id":"a","phase":[0,0],"inputs":[]},
        {"id":"peer","phase":[0,3],"inputs":["a"]}
    ]);
    let run = |selected: &str, batches: &Value| {
        let request = json!({"selected":selected, "batches":batches});
        run_stdin_command(root.path(), &["batch-dependencies"], &request.to_string())
    };
    for (id, expected) in [
        (
            "middle",
            json!({"inputs":["z","a"],"prior":["z","a"],"has_later":true,"is_prerequisite":true}),
        ),
        (
            "later",
            json!({"inputs":["middle"],"prior":["z","middle","a","peer"],"has_later":false,"is_prerequisite":false}),
        ),
        (
            "z",
            json!({"inputs":[],"prior":[],"has_later":true,"is_prerequisite":true}),
        ),
    ] {
        let result = run(id, &schedule);
        assert!(result.status.success(), "{:?}", result.stderr);
        assert_eq!(
            serde_json::from_slice::<Value>(&result.stdout).unwrap(),
            expected
        );
    }
    let duplicate = json!([schedule[0], schedule[0]]);
    let late_duplicate = json!([
        schedule[1],
        schedule[3],
        schedule[0],
        schedule[3],
        schedule[1]
    ]);
    for (selected, request, message) in [
        ("missing", &schedule, "unknown selected batch"),
        ("later", &duplicate, "duplicate batch ID later"),
        ("missing", &late_duplicate, "duplicate batch ID a"),
        ("z", &late_duplicate, "duplicate batch ID a"),
    ] {
        let result = run(selected, request);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains(message));
    }
    let peer = run(
        "a",
        &json!([
            {"id":"a","phase":[0,0],"inputs":[]},
            {"id":"b","phase":[0,0],"inputs":["a"]}
        ]),
    );
    assert_eq!(peer.status.code(), Some(0));
    assert_eq!(
        serde_json::from_slice::<Value>(&peer.stdout).unwrap(),
        json!({"inputs":[],"prior":[],"has_later":false,"is_prerequisite":true})
    );
    for name in [
        "allocate-batches",
        "allocate-weighted-seconds",
        "batch-dependencies",
    ] {
        let extra = run_stdin_command(root.path(), &[name, "extra"], "");
        assert_eq!(extra.status.code(), Some(1));
        assert!(extra.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&extra.stderr)
                .contains(&format!("{name} reads its request on stdin"))
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn shared_allowance_reserves_before_start_and_keeps_child_status() {
    use std::{fs, os::unix::fs::symlink, process::Command};

    let temp = tempfile::tempdir().unwrap();
    let budget = temp.path().join("remaining");
    let timer = if cfg!(target_os = "macos") {
        "gtimeout"
    } else {
        "timeout"
    };
    symlink(env!("CARGO_BIN_EXE_mock-timeout"), temp.path().join(timer)).unwrap();
    let run = |child_status: u8| {
        let output = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(temp.path())
            .env("PATH", temp.path())
            .env_remove("CHRONO_CI_TEST_NESTED_OWNER")
            .args([
                "run-budget",
                "remaining",
                "30",
                "CHRONO_CI_TEST_NESTED_OWNER",
                "--",
                "subject",
                &child_status.to_string(),
            ])
            .output()
            .unwrap();
        assert!(output.stdout.is_empty());
        output.status.code().unwrap()
    };
    assert_eq!(run(0), 2);
    fs::write(&budget, "10.25").unwrap();
    let lock = fs::File::open(&budget).unwrap();
    lock.try_lock().unwrap();
    assert_eq!(run(0), 2);
    assert_eq!(fs::read_to_string(&budget).unwrap(), "10.25");
    lock.unlock().unwrap();
    drop(lock);
    assert_eq!(run(9), 9);
    let left: f64 = fs::read_to_string(&budget).unwrap().parse().unwrap();
    assert!(left > 0.0 && left < 10.25);
    assert_eq!(run(137), 137);
    assert_eq!(fs::read_to_string(&budget).unwrap(), "0");
    assert_eq!(run(17), 124);
    fs::write(&budget, "0.02").unwrap();
    assert_eq!(run(124), 124);
    assert_eq!(fs::read_to_string(&budget).unwrap(), "0");
    for invalid in ["31", "-1", "NaN", "inf"] {
        fs::write(&budget, invalid).unwrap();
        assert_eq!(run(0), 2);
        assert_eq!(fs::read_to_string(&budget).unwrap(), invalid);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn source_tool_route_uses_the_selected_checkout_and_declared_replay() {
    use std::{fs, process::Command};
    let root = tempfile::tempdir().unwrap();
    let profile = root.path().join("pin.toml");
    let head = "1".repeat(40);
    let older = "2".repeat(40);
    let bin = git_fixture();
    let call = |mode: &str, value: &str, entry: &str, status: i32, expected: &str| {
        let result = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .args(["source-tool-route", "pin.toml", mode, value])
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "route")
            .env("OBSERVED_HEAD", &head)
            .env("ENTRY", entry)
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(status),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, expected.as_bytes());
        if entry == "error" {
            assert_eq!(
                result.stderr,
                b"E_CI: git --literal-pathspecs: cannot read fixture mode\n"
            );
        }
        if matches!(entry, "no-terminator" | "two-records") {
            assert_eq!(
                result.stderr,
                b"E_CI: expected a tracked regular source profile: pin.toml\n"
            );
        }
        if entry.is_empty() {
            assert!(
                result
                    .stderr
                    .starts_with(b"E_CI: read source profile pin.toml: ")
            );
        }
    };

    call("--controller", &head, "absent", 2, "");
    call("--controller", &older, "absent", 0, "route=historical\n");
    call("--exact", "true", "absent", 0, "route=historical\n");
    call("--exact", "false", "absent", 2, "");
    call("--exact", "true", "100644", 2, "");
    call("--exact", "true", "", 2, "");
    call("--exact", "true", "error", 2, "");
    call("--exact", "yes", "absent", 2, "");
    call("--controller", "invalid", "absent", 2, "");

    fs::write(&profile, "").unwrap();
    call("--controller", &head, "100644", 0, "route=pinned\n");
    call("--controller", &older, "100755", 0, "route=pinned\n");
    call("--controller", &older, "no-terminator", 2, "");
    call("--controller", &older, "two-records", 2, "");
    call("--exact", "true", "absent", 2, "");
    call("--exact", "false", "040000", 2, "");
    fs::remove_file(&profile).unwrap();
    fs::create_dir(&profile).unwrap();
    call("--controller", &older, "100644", 2, "");
    fs::remove_dir(&profile).unwrap();
    std::os::unix::fs::symlink("missing", &profile).unwrap();
    call("--exact", "true", "absent", 2, "");
}

#[cfg(not(verus_keep_ghost))]
fn git_fixture() -> tempfile::TempDir {
    let bin = tempfile::tempdir().unwrap();
    for name in ["git", "bash"] {
        std::os::unix::fs::symlink(
            env!("CARGO_BIN_EXE_mock-worktree-git"),
            bin.path().join(name),
        )
        .unwrap();
    }
    bin
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn isolate_cli_distinguishes_name_and_arity_before_checkout() {
    use std::{fs, process::Command};

    let bin = git_fixture();
    let root = tempfile::tempdir().unwrap();
    let meta = root.path().join(".git");
    let manifest = root.path().join("changed");
    let base = "a".repeat(40);
    let head = "c".repeat(40);
    let old_manifest = b"old\0manifest\0";
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("remote"), b"origin").unwrap();
    fs::write(meta.join("orphan"), &base).unwrap();
    fs::write(meta.join("record-optional-checkout"), b"").unwrap();
    fs::write(&manifest, old_manifest).unwrap();

    let run = |name: &str, tail: &[&str]| {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .args([name, "push", head.as_str()])
            .args(tail)
            .output()
            .unwrap()
    };
    let invalid: &[(&str, &[&str])] = &[
        ("isolate-selected-job", &[]),
        ("isolate-selected-job", &[&base, "changed"]),
        ("isolate-optional-job", &[&base]),
        ("isolate-optional-job", &[&base, "[ab]*", "changed"]),
        ("isolate-required-job", &[&base]),
        ("isolate-required-job", &[&base, &base, "changed"]),
        ("isolate-detected-job", &[&base, "changed"]),
        ("isolate-detected-job", &[&base, &base, "changed", "extra"]),
    ];
    let usage = concat!(
        "E_CI: expected isolate-required-job EVENT CANDIDATE EVENT_REVISION CHANGED_PATHS, ",
        "isolate-detected-job EVENT CANDIDATE EVENT_REVISION EXPECTED_BASE CHANGED_PATHS, ",
        "isolate-selected-job EVENT CANDIDATE EVENT_REVISION or ",
        "isolate-optional-job EVENT CANDIDATE EVENT_REVISION PATTERNS\n",
    );
    for &(name, tail) in invalid {
        let output = run(name, tail);
        assert_eq!(output.status.code(), Some(2), "{name} {tail:?}: {output:?}");
        assert!(output.stdout.is_empty(), "{name} {tail:?}");
        assert_eq!(output.stderr, usage.as_bytes(), "{name} {tail:?}");
        assert_eq!(fs::read(&manifest).unwrap(), old_manifest);
        assert_eq!(fs::read(meta.join("HEAD")).unwrap(), head.as_bytes());
        assert_eq!(fs::read(meta.join("remote")).unwrap(), b"origin");
        assert_eq!(fs::read(meta.join("orphan")).unwrap(), base.as_bytes());
        assert!(!meta.join("checkout-calls").exists());
        assert!(!meta.join("optional-bash-called").exists());
    }

    let optional = run("isolate-optional-job", &[&base, "changed"]);
    assert_eq!(optional.status.code(), Some(0), "{optional:?}");
    assert_eq!(
        optional.stdout,
        format!("hit=false\nbase={base}\n").as_bytes()
    );
    assert_eq!(fs::read(&manifest).unwrap(), old_manifest);
    assert!(meta.join("checkout-calls").is_file());
    fs::write(meta.join("remote"), b"origin").unwrap();
    fs::write(meta.join("orphan"), &base).unwrap();
    let required = run("isolate-required-job", &[&base, "changed"]);
    assert_eq!(required.status.code(), Some(0), "{required:?}");
    assert_eq!(
        required.stdout,
        format!("hit=true\nbase={base}\n").as_bytes()
    );
    assert_eq!(fs::read(&manifest).unwrap(), b"a\nb\0");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_fetch_keeps_the_required_error_and_optional_fallback() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let base = "a".repeat(40);
    let head = "c".repeat(40);
    let manifest = root.path().join("changed");
    let calls = meta.join("checkout-calls");
    let remote = meta.join("remote");
    let orphan = meta.join("orphan");
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();
    let run = |required: bool| {
        let mut command = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
        command
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout");
        if required {
            command
                .args(["isolate-required-job", "push", &head, &base])
                .arg(&manifest);
        } else {
            command.args(["isolate-optional-job", "push", &head, &base, "x*"]);
        }
        command.output().unwrap()
    };
    fs::write(&remote, "origin").unwrap();
    fs::write(&orphan, &base).unwrap();
    let cached = run(true);
    assert_eq!(cached.status.code(), Some(0), "{cached:?}");
    assert!(!fs::read_to_string(&calls).unwrap().contains("fetch "));

    fs::write(&remote, "origin").unwrap();
    fs::write(&orphan, &base).unwrap();
    fs::write(meta.join("base-probe-fault"), "").unwrap();
    fs::write(meta.join("base-fetch-fault"), "").unwrap();
    fs::write(&manifest, "stale").unwrap();
    fs::remove_file(&calls).unwrap();
    let failed = run(true);
    let fetched = format!(
        "rev-parse --verify HEAD\ncat-file -e {base}^{{commit}}\nfetch --quiet --no-tags --depth=1 origin {base}\n"
    );
    assert_eq!(failed.status.code(), Some(2), "{failed:?}");
    assert!(failed.stdout.is_empty());
    assert_eq!(failed.stderr, b"E_CI: git fetch: fixture fetch refused\n");
    assert!(!manifest.exists());
    assert_eq!(fs::read_to_string(&calls).unwrap(), fetched);
    assert!(remote.exists() && orphan.exists());

    fs::remove_file(&calls).unwrap();
    let optional = run(false);
    assert_eq!(optional.status.code(), Some(0), "{optional:?}");
    assert!(optional.stderr.is_empty());
    assert_eq!(optional.stdout, b"hit=true\nbase=\n");
    let optional_calls = fs::read_to_string(&calls).unwrap();
    assert!(optional_calls.starts_with(&fetched));
    assert!(!optional_calls.contains("diff "));
    assert!(!remote.exists() && !orphan.exists());
    assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_release_uses_the_original_worktree_frames_and_keeps_git_errors() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let head = "c".repeat(40);
    let base = "a".repeat(40);
    let calls = meta.join("checkout-calls");
    let remote = meta.join("remote");
    let orphan = meta.join("orphan");
    let frame = meta.join("worktree-list-frame");
    let fault = meta.join("worktree-list-fault");
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();
    let single = format!("worktree /checkout\nwith newline\0HEAD {head}\0detached\0\0");
    let prefix = concat!(
        "rev-parse --verify HEAD\n",
        "worktree list --porcelain -z\n"
    );
    for (stdout, list_failed, diagnostic) in [
        (single.as_str(), false, None),
        (
            "",
            false,
            Some("E_CI: remote removal requires a disposable checkout without linked worktrees\n"),
        ),
        (
            single.as_str(),
            true,
            Some("E_CI: git worktree: fixture worktree list refused\n"),
        ),
    ] {
        fs::write(&remote, b"origin").unwrap();
        fs::write(&orphan, &base).unwrap();
        fs::write(&frame, stdout).unwrap();
        if list_failed {
            fs::write(&fault, "").unwrap();
        }
        let output = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .args(["isolate-selected-job", "workflow_dispatch", &head, ""])
            .output()
            .unwrap();
        let observed = fs::read_to_string(&calls).unwrap();
        fs::remove_file(&calls).unwrap();
        assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
        if let Some(error) = diagnostic {
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            assert_eq!(output.stderr, error.as_bytes());
            assert_eq!(observed, prefix);
            assert_eq!(fs::read(&remote).unwrap(), b"origin");
            assert_eq!(fs::read(&orphan).unwrap(), base.as_bytes());
        } else {
            assert_eq!(output.status.code(), Some(0), "{output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(output.stdout, b"hit=true\nbase=\n");
            assert_eq!(
                observed,
                format!(
                    "{prefix}remote\nremote remove -- origin\nfor-each-ref --format=%(refname) refs/remotes\nupdate-ref --no-deref -d refs/remotes/orphan/old\n"
                )
            );
            assert!(!remote.exists() && !orphan.exists());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_release_visits_remotes_and_refs_in_list_order() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let release = meta.join("release-fixture");
    let calls = meta.join("checkout-calls");
    let head = "c".repeat(40);
    let refs = ["remaining", "orphan", "refused"];
    let remotes = ["zeta", "beta", "alpha"];
    fs::create_dir_all(&release).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();
    fs::write(
        release.join("for-each-ref-listing"),
        "refs/remotes/orphan/remaining\r\nrefs/remotes/orphan/old\nrefs/remotes/orphan/refused",
    )
    .unwrap();

    let run = |remote_listing: &str, refusal: Option<(&str, &str)>| {
        fs::write(release.join("remote-listing"), remote_listing).unwrap();
        for name in remotes {
            fs::write(release.join(format!("remote-{name}")), name).unwrap();
        }
        for name in refs {
            fs::write(meta.join(name), name).unwrap();
        }
        if let Some((flag, name)) = refusal {
            fs::write(release.join(flag), name).unwrap();
        }
        let output = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .args(["isolate-selected-job", "workflow_dispatch", &head, ""])
            .output()
            .unwrap();
        if let Some((flag, _)) = refusal {
            fs::remove_file(release.join(flag)).unwrap();
        }
        let observed = fs::read_to_string(&calls).unwrap();
        fs::remove_file(&calls).unwrap();
        assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
        (output, observed)
    };
    let check_state = |remote_remaining: &[&str], refs_remaining: bool| {
        for name in remotes {
            let path = release.join(format!("remote-{name}"));
            if remote_remaining.contains(&name) {
                assert_eq!(fs::read_to_string(path).unwrap(), name);
            } else {
                assert!(!path.exists(), "{name}");
            }
        }
        for name in refs {
            let path = meta.join(name);
            if refs_remaining {
                assert_eq!(fs::read_to_string(path).unwrap(), name);
            } else {
                assert!(!path.exists(), "{name}");
            }
        }
    };
    let check_error =
        |output: std::process::Output, calls: String, prefix: &str, diagnostic: &str| {
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            assert!(output.stdout.is_empty(), "{output:?}");
            assert_eq!(output.stderr, diagnostic.as_bytes());
            assert_eq!(calls, prefix);
        };

    let listing = "zeta\r\nbeta\nalpha";
    let head_and_listing = "rev-parse --verify HEAD\nworktree list --porcelain -z\nremote\n";
    let remote_deletions = concat!(
        "remote remove -- zeta\n",
        "remote remove -- beta\n",
        "remote remove -- alpha\n",
        "for-each-ref --format=%(refname) refs/remotes\n",
    );
    let (output, calls) = run(listing, None);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(output.stdout, b"hit=true\nbase=\n");
    assert!(output.stderr.is_empty());
    assert_eq!(
        calls,
        format!(
            "{head_and_listing}{remote_deletions}{}",
            concat!(
                "update-ref --no-deref -d refs/remotes/orphan/remaining\n",
                "update-ref --no-deref -d refs/remotes/orphan/old\n",
                "update-ref --no-deref -d refs/remotes/orphan/refused\n",
            )
        )
    );
    check_state(&[], false);

    let (output, calls) = run(listing, Some(("remote-error", "beta")));
    check_error(
        output,
        calls,
        &format!("{head_and_listing}remote remove -- zeta\nremote remove -- beta\n"),
        "E_CI: git remote: fixture remote \"beta\" refused\n",
    );
    check_state(&["beta", "alpha"], true);

    let (output, calls) = run("zeta\r\n\nalpha", Some(("remote-error", "")));
    check_error(
        output,
        calls,
        &format!("{head_and_listing}remote remove -- zeta\nremote remove -- \n"),
        "E_CI: git remote: fixture remote \"\" refused\n",
    );
    check_state(&["beta", "alpha"], true);

    let (output, calls) = run(listing, Some(("list-error", "remote")));
    check_error(
        output,
        calls,
        head_and_listing,
        "E_CI: git remote: fixture remote listing refused\n",
    );
    check_state(&remotes, true);

    let (output, calls) = run(listing, Some(("list-error", "for-each-ref")));
    check_error(
        output,
        calls,
        &format!("{head_and_listing}{remote_deletions}"),
        "E_CI: git for-each-ref: fixture for-each-ref listing refused\n",
    );
    check_state(&[], true);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn required_checkout_reports_the_observed_prefix_of_failed_isolation() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let base = "a".repeat(40);
    let head = "c".repeat(40);
    let manifest = root.path().join("changed");
    let calls = meta.join("checkout-calls");
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("remote"), "origin").unwrap();
    fs::write(meta.join("orphan"), &base).unwrap();
    fs::write(meta.join("record-checkout"), "").unwrap();

    let run = || {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .args(["isolate-required-job", "push", &head, &base])
            .arg(&manifest)
            .output()
            .unwrap()
    };
    let check_failure = |output: &std::process::Output| {
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
    };
    let check_refs_untouched = || {
        assert_eq!(fs::read_to_string(meta.join("remote")).unwrap(), "origin");
        assert_eq!(fs::read_to_string(meta.join("orphan")).unwrap(), base);
    };
    let prefix = format!(
        concat!(
            "rev-parse --verify HEAD\n",
            "cat-file -e {}^{{commit}}\n",
            "diff --no-ext-diff --no-textconv --name-status -z --find-renames {} {} --\n",
            "worktree list --porcelain -z\n",
        ),
        base, base, head
    );

    fs::create_dir(&manifest).unwrap();
    let blocked_clear = run();
    check_failure(&blocked_clear);
    assert!(
        blocked_clear
            .stderr
            .starts_with(format!("E_CI: clear {}: ", manifest.display()).as_bytes()),
        "{blocked_clear:?}"
    );
    assert!(manifest.is_dir());
    assert!(!calls.exists());
    check_refs_untouched();

    fs::remove_dir(&manifest).unwrap();
    fs::write(&manifest, b"stale").unwrap();
    fs::write(meta.join("linked"), "").unwrap();
    let linked = run();
    check_failure(&linked);
    assert_eq!(
        linked.stderr,
        b"E_CI: remote removal requires a disposable checkout without linked worktrees\n"
    );
    assert_eq!(fs::read(&manifest).unwrap(), b"a\nb\0");
    assert_eq!(fs::read_to_string(&calls).unwrap(), prefix);
    check_refs_untouched();

    fs::remove_file(meta.join("linked")).unwrap();
    fs::remove_file(&calls).unwrap();
    fs::write(&manifest, b"stale again").unwrap();
    for marker in ["refused", "remaining", "ref-removal-fault"] {
        fs::write(meta.join(marker), &base).unwrap();
    }
    let partial = run();
    check_failure(&partial);
    assert_eq!(
        partial.stderr,
        b"E_CI: git update-ref: fixture refused remote-tracking ref deletion\n"
    );
    assert_eq!(fs::read(&manifest).unwrap(), b"a\nb\0");
    assert!(!meta.join("remote").exists());
    assert!(!meta.join("orphan").exists());
    for marker in ["refused", "remaining"] {
        assert_eq!(fs::read_to_string(meta.join(marker)).unwrap(), base);
    }
    assert_eq!(
        fs::read_to_string(&calls).unwrap(),
        format!(
            "{prefix}{}",
            concat!(
                "remote\nremote remove -- origin\nfor-each-ref --format=%(refname) refs/remotes\n",
                "update-ref --no-deref -d refs/remotes/orphan/old\n",
                "update-ref --no-deref -d refs/remotes/orphan/refused\n",
            )
        )
    );

    fs::remove_file(meta.join("ref-removal-fault")).unwrap();
    let restored = run();
    assert_eq!(restored.status.code(), Some(0), "{restored:?}");
    assert!(restored.stderr.is_empty(), "{restored:?}");
    assert_eq!(
        restored.stdout,
        format!("hit=true\nbase={base}\n").as_bytes()
    );
    assert_eq!(fs::read(&manifest).unwrap(), b"a\nb\0");
    assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
    for marker in ["remote", "orphan", "refused", "remaining"] {
        assert!(!meta.join(marker).exists(), "{marker}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn required_checkout_stops_before_diff_write_or_release_on_the_first_error() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let manifest = root.path().join("changed");
    let calls = meta.join("checkout-calls");
    let base = "a".repeat(40);
    let tip = "b".repeat(40);
    let head = "c".repeat(40);
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("remote"), "origin").unwrap();
    fs::write(meta.join("orphan"), &base).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();

    let run = |event: &str, revision: &str, expected: &str| {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .args(["isolate-detected-job", event, &head, revision, expected])
            .arg(&manifest)
            .output()
            .unwrap()
    };
    let check_failure = |output: &std::process::Output, prefix: &str, diagnostic: &str| {
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(output.stderr, diagnostic.as_bytes());
        assert_eq!(fs::read_to_string(&calls).unwrap(), prefix);
        assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
        assert_eq!(fs::read_to_string(meta.join("remote")).unwrap(), "origin");
        assert_eq!(fs::read_to_string(meta.join("orphan")).unwrap(), base);
        fs::remove_file(&calls).unwrap();
    };
    let read_parents = format!("rev-parse --verify HEAD\nshow -s --format=%P {head}\n");
    let diff = format!(
        "{read_parents}diff --no-ext-diff --no-textconv --name-status -z --find-renames {base} {head} --\n"
    );

    fs::write(&manifest, b"stale").unwrap();
    let mismatch = run("pull_request", &tip, &tip);
    check_failure(
        &mismatch,
        &read_parents,
        "E_CI: candidate base differs from detection\n",
    );
    assert!(!manifest.exists());

    fs::write(&manifest, b"stale").unwrap();
    fs::write(meta.join("diff-fault"), b"").unwrap();
    let diff_failed = run("pull_request", &tip, &base);
    check_failure(
        &diff_failed,
        &diff,
        "E_CI: git diff: fixture diff refused\n",
    );
    assert!(!manifest.exists());
    fs::remove_file(meta.join("diff-fault")).unwrap();

    fs::write(&manifest, b"stale").unwrap();
    fs::write(meta.join("manifest-write-blocked"), b"").unwrap();
    let write_failed = run("pull_request", &tip, &base);
    assert!(manifest.is_dir());
    let write_error = fs::File::create(&manifest).unwrap_err();
    assert_eq!(write_error.kind(), std::io::ErrorKind::IsADirectory);
    check_failure(
        &write_failed,
        &diff,
        &format!("E_CI: write {}: {write_error}\n", manifest.display()),
    );
    assert!(fs::read_dir(&manifest).unwrap().next().is_none());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn required_pr_checkout_orders_head_and_parent_reads_before_admitting_the_base() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let manifest = root.path().join("changed");
    let calls = meta.join("checkout-calls");
    let head_path = meta.join("HEAD");
    let remote = meta.join("remote");
    let orphan = meta.join("orphan");
    let base = "a".repeat(40);
    let tip = "b".repeat(40);
    let candidate = "c".repeat(40);
    let other_checkout = "d".repeat(40);
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();
    fs::write(&head_path, &candidate).unwrap();
    fs::write(&remote, "origin").unwrap();
    fs::write(&orphan, &base).unwrap();

    let run = |expected: Option<&str>| {
        fs::write(&manifest, b"stale").unwrap();
        let mut cmd = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
        cmd.current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout");
        if let Some(expected) = expected {
            cmd.args([
                "isolate-detected-job",
                "pull_request",
                &candidate,
                &tip,
                expected,
            ]);
        } else {
            cmd.args(["isolate-required-job", "pull_request", &candidate, &tip]);
        }
        cmd.arg(&manifest).output().unwrap()
    };
    let check_failure = |output: std::process::Output, prefix: &str, diagnostic: &str| {
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(output.stderr, diagnostic.as_bytes());
        assert_eq!(fs::read_to_string(&calls).unwrap(), prefix);
        fs::remove_file(&calls).unwrap();
        assert!(!manifest.exists());
        assert_eq!(fs::read(&remote).unwrap(), b"origin");
        assert_eq!(fs::read(&orphan).unwrap(), base.as_bytes());
    };
    let head_only = "rev-parse --verify HEAD\n";
    let read_parents = format!("{head_only}show -s --format=%P {candidate}\n");

    let head_fault = meta.join("checkout-head-fault");
    let parents_fault = meta.join("checkout-parents-fault");
    fs::write(&head_fault, "").unwrap();
    fs::write(&parents_fault, "").unwrap();
    check_failure(
        run(None),
        head_only,
        "E_CI: git rev-parse: fixture HEAD refused\n",
    );
    fs::remove_file(&head_fault).unwrap();
    fs::write(&head_path, &other_checkout).unwrap();
    check_failure(
        run(Some(&base)),
        head_only,
        "E_CI: checkout differs from the GitHub event commit\n",
    );
    assert_eq!(fs::read_to_string(&head_path).unwrap(), other_checkout);
    fs::write(&head_path, &candidate).unwrap();
    check_failure(
        run(None),
        &read_parents,
        "E_CI: git show: fixture parents refused\n",
    );
    fs::remove_file(&parents_fault).unwrap();

    let reversed = meta.join("checkout-parents-reversed");
    fs::write(&reversed, "").unwrap();
    check_failure(
        run(Some(&base)),
        &read_parents,
        "E_CI: candidate must have the triggering head as its second parent\n",
    );
    fs::remove_file(&reversed).unwrap();
    fs::write(meta.join("checkout-head-trailing"), "").unwrap();
    fs::write(meta.join("checkout-parents-whitespace"), "").unwrap();

    let accepted_calls = format!(
        concat!(
            "{}diff --no-ext-diff --no-textconv --name-status -z --find-renames {} {} --\n",
            "worktree list --porcelain -z\nremote\nremote remove -- origin\n",
            "for-each-ref --format=%(refname) refs/remotes\n",
            "update-ref --no-deref -d refs/remotes/orphan/old\n",
        ),
        read_parents, base, candidate
    );
    for expected in [None, Some(base.as_str())] {
        fs::write(&remote, "origin").unwrap();
        fs::write(&orphan, &base).unwrap();
        let output = run(expected);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(output.stdout, format!("hit=true\nbase={base}\n").as_bytes());
        assert_eq!(fs::read(&manifest).unwrap(), b"a\nb\0");
        assert_eq!(fs::read_to_string(&calls).unwrap(), accepted_calls);
        fs::remove_file(&calls).unwrap();
        assert_eq!(fs::read_to_string(&head_path).unwrap(), candidate);
        assert!(!remote.exists() && !orphan.exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn nonrequired_checkout_preserves_range_selection_and_first_errors() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let head_path = meta.join("HEAD");
    let remote = meta.join("remote");
    let orphan = meta.join("orphan");
    let calls = meta.join("checkout-calls");
    let bash_called = meta.join("optional-bash-called");
    let base = "a".repeat(40);
    let tip = "b".repeat(40);
    let candidate = "c".repeat(40);
    fs::create_dir(&meta).unwrap();
    fs::write(&head_path, &candidate).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();

    let run = |event: &str, revision: &str, scope: Option<&str>| {
        fs::write(&remote, "origin").unwrap();
        fs::write(&orphan, &base).unwrap();
        let name = if scope.is_some() {
            "isolate-optional-job"
        } else {
            "isolate-selected-job"
        };
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .args([name, event, &candidate, revision])
            .args(scope)
            .output()
            .unwrap()
    };
    let release = concat!(
        "worktree list --porcelain -z\nremote\nremote remove -- origin\n",
        "for-each-ref --format=%(refname) refs/remotes\n",
        "update-ref --no-deref -d refs/remotes/orphan/old\n",
    );
    let check_calls = |expected: &str| {
        assert_eq!(fs::read_to_string(&calls).unwrap(), expected);
        fs::remove_file(&calls).unwrap();
        assert_eq!(fs::read_to_string(&head_path).unwrap(), candidate);
    };
    let check_success = |output: std::process::Output, prefix: &str, hit: bool, selected: &str| {
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(
            output.stdout,
            format!("hit={hit}\nbase={selected}\n").as_bytes()
        );
        check_calls(&format!("{prefix}{release}"));
        assert!(!remote.exists() && !orphan.exists());
    };
    let check_error = |output: std::process::Output, prefix: &str, diagnostic: &str| {
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(output.stderr, diagnostic.as_bytes());
        check_calls(prefix);
        assert_eq!(fs::read(&remote).unwrap(), b"origin");
        assert_eq!(fs::read(&orphan).unwrap(), base.as_bytes());
    };

    let head_only = "rev-parse --verify HEAD\n";
    let name_diff = format!(
        "diff --no-ext-diff --no-textconv --no-renames --name-only -z {base} {candidate} --\n"
    );
    let pr_diff = format!("{head_only}show -s --format=%P {candidate}\n{name_diff}");
    let shell_scope = "[ab]*\n!*skip";
    let zero = "0".repeat(40);
    for (event, revision, scope) in [
        ("push", zero.as_str(), Some(shell_scope)),
        ("push", base.as_str(), None),
        ("workflow_dispatch", "", Some(shell_scope)),
    ] {
        check_success(run(event, revision, scope), head_only, true, "");
        assert!(!bash_called.exists());
    }
    check_error(
        run("push", &"g".repeat(40), Some(shell_scope)),
        head_only,
        "E_CI: invalid push before commit\n",
    );
    assert!(!bash_called.exists());

    let probe_fault = meta.join("base-probe-fault");
    fs::write(&probe_fault, "").unwrap();
    let fetched_diff = format!(
        "{head_only}cat-file -e {base}^{{commit}}\nfetch --quiet --no-tags --depth=1 origin {base}\n{name_diff}"
    );
    check_success(run("push", &base, Some("x*")), &fetched_diff, false, &base);
    fs::remove_file(&probe_fault).unwrap();
    assert!(!bash_called.exists());

    check_success(
        run("pull_request", &tip, Some(shell_scope)),
        &pr_diff,
        true,
        &base,
    );
    assert!(bash_called.is_file());
    fs::remove_file(&bash_called).unwrap();
    let empty = meta.join("name-only-diff-empty");
    fs::write(&empty, "").unwrap();
    check_success(run("pull_request", &tip, None), &pr_diff, false, &base);
    fs::remove_file(&empty).unwrap();

    let diff_fault = meta.join("name-only-diff-fault");
    fs::write(&diff_fault, "").unwrap();
    for scope in [None, Some(shell_scope)] {
        check_error(
            run("pull_request", &tip, scope),
            &pr_diff,
            "E_CI: git diff: fixture name-only diff refused\n",
        );
        assert!(!bash_called.exists());
    }
    fs::remove_file(&diff_fault).unwrap();
    fs::write(meta.join("name-only-diff-unterminated"), "").unwrap();
    check_error(
        run("pull_request", &tip, Some("a*")),
        &pr_diff,
        "E_CI: unterminated changed path list\n",
    );
    assert!(!bash_called.exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn optional_checkout_checks_includes_before_git_and_keeps_shell_rules_in_order() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let base = "a".repeat(40);
    let head = "c".repeat(40);
    let remote = meta.join("remote");
    let orphan = meta.join("orphan");
    let calls = meta.join("checkout-calls");
    let bash_called = meta.join("optional-bash-called");
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();
    let reset_refs = || {
        fs::write(&remote, "origin").unwrap();
        fs::write(&orphan, &base).unwrap();
    };
    let run = |rules: &str| {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .env("BASH_ENV", "must-be-removed")
            .args(["isolate-optional-job", "push", &head, &base, rules])
            .output()
            .unwrap()
    };
    let check_hit = |output: std::process::Output| {
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(output.stdout, format!("hit=true\nbase={base}\n").as_bytes());
        assert!(!remote.exists());
        assert!(!orphan.exists());
        assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
    };
    reset_refs();
    let rejected = run("  # comment\r\n\n  !* \n");
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(rejected.stdout.is_empty(), "{rejected:?}");
    assert_eq!(rejected.stderr, b"E_CI: path scope has no include\n");
    assert!(!calls.exists());
    assert!(!bash_called.exists());
    assert_eq!(fs::read_to_string(&remote).unwrap(), "origin");
    assert_eq!(fs::read_to_string(&orphan).unwrap(), base);

    check_hit(run("  # comment\r\n\n  a* \n"));
    assert!(!bash_called.exists());
    reset_refs();
    check_hit(run("  # comment\r\n\n  [ab]* \n !*skip \n"));
    assert!(bash_called.is_file());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn optional_checkout_rejects_bad_bash_frames_before_releasing_refs() {
    use std::{fs, process::Command};

    let root = tempfile::tempdir().unwrap();
    let bin = git_fixture();
    let meta = root.path().join(".git");
    let base = "a".repeat(40);
    let head = "c".repeat(40);
    let remote = meta.join("remote");
    let orphan = meta.join("orphan");
    let calls = meta.join("checkout-calls");
    let bash_called = meta.join("optional-bash-called");
    let failed = meta.join("bash-failed");
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("record-optional-checkout"), "").unwrap();

    for (frame, bash_failed, expected) in [
        ("1012", false, None),
        ("10", false, None),
        ("0110", true, None),
        ("0110", false, Some(true)),
        ("1100", false, Some(false)),
    ] {
        fs::write(&remote, "origin").unwrap();
        fs::write(&orphan, &base).unwrap();
        fs::write(meta.join("bash-frame"), frame).unwrap();
        if bash_failed {
            fs::write(&failed, "").unwrap();
        }
        let result = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "checkout")
            .env("BASH_ENV", "must-be-removed")
            .args([
                "isolate-optional-job",
                "push",
                &head,
                &base,
                "[ab]*\n!*skip",
            ])
            .output()
            .unwrap();
        assert!(bash_called.is_file());
        let git_calls = fs::read_to_string(&calls).unwrap();
        if let Some(hit) = expected {
            assert_eq!(result.status.code(), Some(0), "{frame}: {result:?}");
            assert!(result.stderr.is_empty(), "{frame}: {result:?}");
            assert_eq!(
                result.stdout,
                format!("hit={hit}\nbase={base}\n").as_bytes()
            );
            assert!(!remote.exists());
            assert!(!orphan.exists());
        } else {
            assert_eq!(result.status.code(), Some(2), "{frame}: {result:?}");
            assert!(result.stdout.is_empty(), "{frame}: {result:?}");
            assert_eq!(
                result.stderr,
                b"E_CI: could not match the supplied Bash path patterns\n"
            );
            assert_eq!(
                git_calls,
                format!(
                    "rev-parse --verify HEAD\ncat-file -e {base}^{{commit}}\ndiff --no-ext-diff --no-textconv --no-renames --name-only -z {base} {head} --\n"
                )
            );
            assert_eq!(fs::read_to_string(&remote).unwrap(), "origin");
            assert_eq!(fs::read_to_string(&orphan).unwrap(), base);
        }
        assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
        fs::remove_file(&calls).unwrap();
        fs::remove_file(&bash_called).unwrap();
        if bash_failed {
            fs::remove_file(&failed).unwrap();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_job_preserves_the_event_checkout_and_only_then_drops_its_remotes() {
    use std::{fs, process::Command};
    let bin = git_fixture();
    let root = tempfile::tempdir().unwrap();
    let base = "a".repeat(40);
    let tip = "b".repeat(40);
    let head = "c".repeat(40);
    let meta = root.path().join(".git");
    fs::create_dir(&meta).unwrap();
    fs::write(meta.join("HEAD"), &head).unwrap();
    fs::write(meta.join("remote"), "origin").unwrap();
    fs::write(meta.join("orphan"), &base).unwrap();
    let untouched = || {
        assert_eq!(fs::read_to_string(meta.join("remote")).unwrap(), "origin");
        assert_eq!(fs::read_to_string(meta.join("orphan")).unwrap(), base);
    };
    let checkout = || {
        let mut cmd = Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap());
        cmd.current_dir(root.path())
            .env_clear()
            .env("PATH", bin.path())
            .env("BASH_ENV", "must-be-removed")
            .env("CI_GIT_CASE", "checkout");
        cmd
    };
    let isolate = |event: &str, candidate: &str, revision: &str| {
        checkout()
            .args(["isolate-selected-job", event, candidate, revision])
            .output()
            .unwrap()
    };
    for (event, candidate, revision) in [
        ("pull_request", &head, &base),
        ("push", &base, &tip),
        ("push", &head, &"g".repeat(40)),
    ] {
        let result = isolate(event, candidate, revision);
        assert_eq!(result.status.code(), Some(2));
        assert!(result.stdout.is_empty());
        untouched();
    }
    let probe = |before: &str, rules: &str| {
        checkout()
            .args(["isolate-optional-job", "push", &head, before, rules])
            .output()
            .unwrap()
    };
    let bad = probe(&base, "!*");
    assert_eq!(bad.status.code(), Some(2));
    assert!(bad.stdout.is_empty());
    untouched();
    let manifest_dir = tempfile::tempdir().unwrap();
    let manifest = manifest_dir.path().join("changed");
    let detected = |event: &str, revision: &str, expected: &str| {
        checkout()
            .args(["isolate-detected-job", event, &head, revision, expected])
            .arg(&manifest)
            .output()
            .unwrap()
    };
    for (event, revision, expected) in [("pull_request", &tip, &tip), ("push", &base, &tip)] {
        fs::write(&manifest, "stale").unwrap();
        let rejected = detected(event, revision, expected);
        assert_eq!(rejected.status.code(), Some(2));
        assert!(rejected.stdout.is_empty());
        assert!(!manifest.exists());
        untouched();
    }

    let record = meta.join("record-optional-checkout");
    let probe_fault = meta.join("base-probe-fault");
    let fetch_fault = meta.join("base-fetch-fault");
    for flag in [&record, &probe_fault, &fetch_fault] {
        fs::write(flag, b"").unwrap();
    }
    fs::write(&manifest, "stale").unwrap();
    let rejected = detected("push", &tip, &base);
    assert_eq!(rejected.status.code(), Some(2));
    assert!(rejected.stdout.is_empty());
    assert_eq!(rejected.stderr, b"E_CI: push base differs from detection\n");
    let calls = meta.join("checkout-calls");
    assert_eq!(fs::read(&calls).unwrap(), b"rev-parse --verify HEAD\n");
    assert!(!manifest.exists());
    assert_eq!(fs::read(meta.join("HEAD")).unwrap(), head.as_bytes());
    untouched();
    for path in [&calls, &record, &probe_fault, &fetch_fault] {
        fs::remove_file(path).unwrap();
    }

    let selected_sentinel = root.path().join("changed");
    fs::write(&selected_sentinel, b"selected sentinel\0").unwrap();
    fs::write(meta.join("linked"), "").unwrap();
    let linked = isolate("pull_request", &head, &tip);
    assert_eq!(linked.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&linked.stderr).contains("without linked worktrees"));
    untouched();
    fs::remove_file(meta.join("linked")).unwrap();
    let result = isolate("pull_request", &head, &tip);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, format!("hit=true\nbase={base}\n").as_bytes());
    assert_eq!(
        fs::read(&selected_sentinel).unwrap(),
        b"selected sentinel\0"
    );
    assert!(!meta.join("remote").exists());
    assert!(!meta.join("orphan").exists());
    assert_eq!(fs::read_to_string(meta.join("HEAD")).unwrap(), head);
    for (event, revision) in [
        ("pull_request", tip.as_str()),
        ("push", &"0".repeat(40)),
        ("push", base.as_str()),
    ] {
        let result = detected(event, revision, &base);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, format!("hit=true\nbase={base}\n").as_bytes());
        assert_eq!(fs::read(&manifest).unwrap(), b"a\nb\0");
    }
    fs::write(meta.join("rename-then-add"), "").unwrap();
    let renamed = detected("push", &base, &base);
    assert!(renamed.status.success(), "{renamed:?}");
    assert_eq!(
        renamed.stdout,
        format!("hit=true\nbase={base}\n").as_bytes()
    );
    assert_eq!(fs::read(&manifest).unwrap(), b"renamed\0a\0b\0");
    fs::remove_file(meta.join("rename-then-add")).unwrap();
    use serde_json::{Value, json};

    let payload = manifest_dir.path().join("payload.json");
    let zero = "0".repeat(40);
    let reference = "refs/heads/topic/test";
    let required = |event: &Value, revision: &str| {
        fs::write(&payload, event.to_string()).unwrap();
        fs::write(&manifest, "stale").unwrap();
        fs::write(meta.join("remote"), "origin").unwrap();
        fs::write(meta.join("orphan"), &base).unwrap();
        checkout()
            .args(["isolate-required-job", "push", &head, revision])
            .arg(&manifest)
            .env("GITHUB_EVENT_PATH", &payload)
            .env("GITHUB_REF", reference)
            .env("GITHUB_SERVER_URL", "https://github.com")
            .env("GITHUB_REPOSITORY", "example/test")
            .output()
            .unwrap()
    };
    let accepted = |result: std::process::Output, event: &Value, expected: &str, paths: &[u8]| {
        assert!(
            result.status.success(),
            "{event}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(
            result.stdout,
            format!("hit={}\nbase={expected}\n", !paths.is_empty()).as_bytes()
        );
        assert_eq!(fs::read(&manifest).unwrap(), paths);
        assert!(!meta.join("remote").exists() && !meta.join("orphan").exists());
    };
    let accept = |event: &Value, revision: &str, expected: &str, paths: &[u8]| {
        accepted(required(event, revision), event, expected, paths);
    };
    let reject = |event: &Value| {
        let result = required(event, &zero);
        let error = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(2), "{event}: {error}");
        assert!(result.stdout.is_empty());
        // A missing gh executable must not stand in for rejecting a malformed comparison.
        assert!(
            error.starts_with("E_CI: ")
                && !error.contains("os error")
                && !error.contains("cannot read the introduced commit"),
            "{event}: {error}"
        );
        assert!(!manifest.exists());
        untouched();
        result.stderr
    };
    let url = "https://github.com/example/test";
    let mut full = json!({"created":true,"deleted":false,"ref":reference,"before":zero,
        "after":head,"compare":format!("{url}/commit/{head}"),"commits":[{"id":head}]});
    accept(&full, &zero, &base, b"a\nb\0");
    let head_object = meta.join("head-object");
    fs::write(
        &head_object,
        format!("tree {head}\nparent {base}\n\nsingle\n"),
    )
    .unwrap();
    for marker in [
        "record-optional-checkout",
        "base-probe-fault",
        "base-fetch-fault",
    ] {
        fs::write(meta.join(marker), b"").unwrap();
    }
    assert_eq!(reject(&full), b"E_CI: git fetch: fixture fetch refused\n");
    assert_eq!(
        fs::read_to_string(&calls).unwrap(),
        format!(
            "rev-parse --verify HEAD\ncat-file commit {head}\ncat-file -e {base}^{{commit}}\nfetch --quiet --no-tags --depth=1 origin {base}\n"
        )
    );
    assert_eq!(fs::read(meta.join("read-commit")).unwrap(), head.as_bytes());
    assert_eq!(fs::read(meta.join("HEAD")).unwrap(), head.as_bytes());
    for marker in [
        "record-optional-checkout",
        "base-probe-fault",
        "base-fetch-fault",
        "checkout-calls",
    ] {
        fs::remove_file(meta.join(marker)).unwrap();
    }
    accept(&full, &zero, &base, b"a\nb\0");
    fs::remove_file(&head_object).unwrap();

    full["commits"] = json!([]);
    accept(&full, &zero, &head, b"");
    full["size"] = json!(1);
    reject(&full);

    // Branch creation payloads omit both counts. An existing tip can still be distinct.
    let existing = json!({"created":true,"deleted":false,"forced":false,"ref":reference,
        "before":zero,"after":head,"compare":format!("{url}/compare/topic/test"),
        "commits":[],"head_commit":{"id":head,"distinct":true}});
    accept(&existing, &zero, &head, b"");
    let mut missing_tip = existing.clone();
    missing_tip.as_object_mut().unwrap().remove("head_commit");
    reject(&missing_tip);
    let forged = format!("{}d", &head[..39]);
    for (key, value) in [
        ("compare", json!(format!("{url}/compare/test"))),
        ("compare", json!(format!("{url}/compare/topic/test-extra"))),
        ("ref", json!("refs/heads/other")),
        ("after", json!(forged)),
        (
            "compare",
            json!("https://github.com/other/test/compare/topic/test"),
        ),
        ("head_commit", json!({"id":forged,"distinct":true})),
        ("commits", json!([{"id":head,"distinct":true}])),
        ("size", json!(1)),
        ("distinct_size", json!(1)),
        ("size", json!(null)),
        ("forced", json!(true)),
        ("head_commit", json!({"id":head,"distinct":false})),
    ] {
        let mut bad = existing.clone();
        bad[key] = value;
        reject(&bad);
    }

    let short = &head[..12];
    let mut single = existing.clone();
    single["compare"] = json!(format!("{url}/commit/{short}"));
    single["commits"] = json!([single["head_commit"]]);
    accept(&single, &zero, &base, b"a\nb\0");
    for (key, value) in [
        ("compare", json!(format!("{url}/commit/{}d", &head[..11]))),
        ("compare", json!(format!("{url}/commit/{}", &head[..11]))),
        ("compare", json!(format!("{url}/commit/{}", &head[..13]))),
        ("commits", json!([{"id":forged,"distinct":true}])),
        ("head_commit", json!({"id":forged,"distinct":true})),
        ("size", json!(0)),
    ] {
        let mut bad = single.clone();
        bad[key] = value;
        reject(&bad);
    }

    let mut range = single.clone();
    single["commits"][0]["distinct"] = json!(false);
    reject(&single);
    single["commits"][0]["distinct"] = json!(true);
    single["distinct_size"] = json!(0);
    reject(&single);
    range["commits"] = json!([{"id":tip,"distinct":true}, single["head_commit"]]);
    reject(&range);
    let first = &tip[..12];
    for target in [
        format!("{}d^...{short}", &tip[..11]),
        format!("{first}^...{}d", &head[..11]),
        format!("{first}...{short}"),
    ] {
        range["compare"] = json!(format!("{url}/compare/{target}"));
        reject(&range);
    }
    assert!(!meta.join("fetched").exists());
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_mock-worktree-git"),
        bin.path().join("gh"),
    )
    .unwrap();
    range["compare"] = json!(format!("{url}/compare/{first}^...{short}"));
    for response in [
        json!({"base":null,"commits":null}),
        json!({"base":null,"total":null,"commits":null}),
        json!({"base":null,"total":"2","commits":null}),
        json!({"base":null,"total":2.0,"commits":null}),
        json!({"base":null,"total":1,"commits":null}),
    ] {
        fs::write(meta.join("comparison"), response.to_string()).unwrap();
        assert_eq!(
            reject(&range),
            b"E_CI: comparison count differs from push payload\n"
        );
        fs::remove_file(meta.join("comparison")).unwrap();
        fs::remove_file(meta.join("compared")).unwrap();
    }
    for response in [
        // Git accepts a self-diff. A wrong merge base must fail before it can hide every change.
        json!({"base":head,"total":2,"commits":[tip,head]}),
        json!({"base":tip,"total":2,"commits":[tip,head]}),
        json!({"base":base,"total":1,"commits":[head]}),
        json!({"base":base,"total":2,"commits":[head]}),
        json!({"base":base,"total":2,"commits":[tip,tip]}),
        json!({"base":base,"total":2,"commits":[base,head]}),
    ] {
        fs::write(meta.join("comparison"), response.to_string()).unwrap();
        reject(&range);
        fs::remove_file(meta.join("comparison")).unwrap();
        fs::remove_file(meta.join("compared")).unwrap();
    }
    accept(&range, &zero, &base, b"a\nb\0");
    let compared = || {
        assert_eq!(
            fs::read_to_string(meta.join("compared")).unwrap(),
            format!("repos/example/test/compare/{base}...{head}")
        );
        fs::remove_file(meta.join("fetched")).unwrap();
        fs::remove_file(meta.join("compared")).unwrap();
    };
    compared();
    let read_commit = meta.join("read-commit");
    fs::remove_file(&read_commit).unwrap();
    for (distinct, size, error) in [
        (
            Some(json!(null)),
            Some(json!(null)),
            "invalid distinct_size in push payload",
        ),
        (None, Some(json!(null)), "invalid size in push payload"),
        (
            Some(json!(-1)),
            None,
            "invalid distinct_size in push payload",
        ),
        (None, Some(json!(2.0)), "invalid size in push payload"),
        (
            Some(json!("2")),
            None,
            "invalid distinct_size in push payload",
        ),
        (
            None,
            Some(json!(u64::MAX)),
            "incomplete push commit inventory",
        ),
    ] {
        let mut bad = range.clone();
        let fields = bad.as_object_mut().unwrap();
        for (key, value) in [("distinct_size", distinct), ("size", size)] {
            if let Some(value) = value {
                fields.insert(key.into(), value);
            }
        }
        assert_eq!(reject(&bad), format!("E_CI: {error}\n").as_bytes());
        assert!(!read_commit.exists());
        assert!(!meta.join("fetched").exists());
        assert!(!meta.join("compared").exists());
    }
    for (count, error) in [
        (2047, "duplicate push commit"),
        (2048, "incomplete push commit inventory"),
    ] {
        let mut capped = range.clone();
        capped["commits"] = json!(vec![json!({ "id": head }); count]);
        assert_eq!(reject(&capped), format!("E_CI: {error}\n").as_bytes());
        assert!(!read_commit.exists());
        assert!(!meta.join("fetched").exists());
        assert!(!meta.join("compared").exists());
    }
    range["distinct_size"] = json!(2);
    range["size"] = json!(2);
    accept(&range, &zero, &base, b"a\nb\0");
    compared();

    let ids: Vec<_> = std::iter::once(tip.clone())
        .chain((1..100).map(|index| format!("{index:040x}")))
        .chain(std::iter::once(head.clone()))
        .collect();
    let mut paged = range.clone();
    paged["size"] = json!(ids.len());
    paged["distinct_size"] = json!(ids.len());
    paged["commits"] = json!(
        ids.iter()
            .map(|id| json!({"id":id,"distinct":true}))
            .collect::<Vec<_>>()
    );
    let first_page = meta.join("comparison-page-1");
    let page_order = meta.join("comparison-order");
    fs::write(
        &first_page,
        json!({"base":null,"total":null,"commits":null}).to_string(),
    )
    .unwrap();
    assert_eq!(
        reject(&paged),
        b"E_CI: comparison count differs from push payload\n"
    );
    assert_eq!(fs::read(&page_order).unwrap(), b"1\n");
    fs::remove_file(&page_order).unwrap();
    compared();

    fs::write(
        &first_page,
        json!({"base":base,"total":ids.len(),"commits": &ids[..100]}).to_string(),
    )
    .unwrap();
    for (second, error) in [
        (
            json!({"base":tip,"total":ids.len(),"commits": &ids[100..]}),
            Some(b"E_CI: comparison pages disagree on the merge base\n".as_slice()),
        ),
        (
            json!({"base":head,"total":ids.len(),"commits": &ids[100..]}),
            Some(b"E_CI: comparison pages disagree on the merge base\n".as_slice()),
        ),
        (
            json!({"base":null,"total":ids.len(),"commits": &ids[100..]}),
            Some(b"E_CI: comparison has no merge base\n".as_slice()),
        ),
        (
            json!({"base":base,"total":ids.len(),"commits":[tip]}),
            Some(b"E_CI: comparison commits differ from push payload\n".as_slice()),
        ),
        (
            json!({"base":base,"total":ids.len(),"commits":[]}),
            Some(b"E_CI: incomplete new branch comparison\n".as_slice()),
        ),
        (
            json!({"base":base,"total":ids.len(),"commits": &ids[100..]}),
            None,
        ),
    ] {
        fs::write(meta.join("comparison-page-2"), second.to_string()).unwrap();
        if let Some(error) = error {
            assert_eq!(reject(&paged), error);
        } else {
            accept(&paged, &zero, &base, b"a\nb\0");
        }
        assert_eq!(fs::read(&page_order).unwrap(), b"1\n2\n");
        fs::remove_file(&page_order).unwrap();
        compared();
    }
    fs::remove_file(first_page).unwrap();
    fs::remove_file(meta.join("comparison-page-2")).unwrap();

    let pages = meta.join("comparison-pages");
    fs::create_dir(&pages).unwrap();
    let schedule = pages.join("requests");
    let write_page = |number: usize, page: Value| {
        fs::write(pages.join(number.to_string()), page.to_string()).unwrap();
    };
    let calls = |expected: &str| {
        assert_eq!(fs::read(&page_order).unwrap(), expected.as_bytes());
        fs::remove_file(&page_order).unwrap();
    };
    // The immutable full-OID range can reach Remote with an empty inventory.
    // Its single response must name the head as the merge base.
    let mut empty_remote = existing.clone();
    empty_remote["compare"] = json!(format!("{url}/compare/{base}...{head}"));
    empty_remote.as_object_mut().unwrap().remove("head_commit");
    empty_remote["size"] = json!(0);
    empty_remote["distinct_size"] = json!(0);
    fs::remove_file(&read_commit).unwrap();
    fs::write(&schedule, "1\n").unwrap();
    write_page(1, json!({"base":head,"total":0,"commits":[]}));
    accept(&empty_remote, &zero, &head, b"");
    calls("1\n");
    assert_eq!(
        fs::read_to_string(meta.join("compared")).unwrap(),
        format!("repos/example/test/compare/{base}...{head}")
    );
    assert!(!read_commit.exists());
    assert!(!meta.join("fetched").exists());
    fs::remove_file(meta.join("compared")).unwrap();

    let boundary_ids = |count: usize| -> Vec<String> {
        std::iter::once(tip.clone())
            .chain((1..(count - 1)).map(|index| format!("{index:040x}")))
            .chain(std::iter::once(head.clone()))
            .collect()
    };
    let boundary_event = |ids: &[String]| {
        let mut event = range.clone();
        event["size"] = json!(ids.len());
        event["distinct_size"] = json!(ids.len());
        event["commits"] = json!(
            ids.iter()
                .map(|id| json!({"id":id,"distinct":true}))
                .collect::<Vec<_>>()
        );
        event
    };
    let full_page = boundary_ids(100);
    write_page(1, json!({"base":base,"total":100,"commits":full_page}));
    accept(&boundary_event(&full_page), &zero, &base, b"a\nb\0");
    calls("1\n");
    compared();

    let below_cap = boundary_ids(2047);
    for (i, rows) in below_cap.chunks(100).enumerate() {
        write_page(i + 1, json!({"base":base,"total":2047,"commits":rows}));
    }
    let event_below_cap = boundary_event(&below_cap);
    fs::write(&schedule, "1\n2\n").unwrap();
    for (bad_page, expected) in [
        (
            json!({"base":head,"total":null,"commits":null}),
            b"E_CI: comparison count differs from push payload\n".as_slice(),
        ),
        (
            json!({"base":head,"total":2046,"commits":null}),
            b"E_CI: comparison count differs from push payload\n".as_slice(),
        ),
        (
            json!({"base":head,"total":2047,"commits":null}),
            b"E_CI: comparison pages disagree on the merge base\n".as_slice(),
        ),
    ] {
        write_page(2, bad_page);
        assert_eq!(reject(&event_below_cap), expected);
        calls("1\n2\n");
        compared();
    }
    write_page(
        2,
        json!({"base":base,"total":2047,"commits": &below_cap[100..200]}),
    );
    let every_page: String = (1..=21).map(|page| format!("{page}\n")).collect();
    fs::write(&schedule, &every_page).unwrap();
    accept(&event_below_cap, &zero, &base, b"a\nb\0");
    calls(&every_page);
    compared();

    fs::remove_file(&read_commit).unwrap();
    fs::write(&schedule, "").unwrap();
    let mut at_cap = below_cap;
    at_cap.insert(at_cap.len() - 1, format!("{:040x}", 2046));
    assert_eq!(
        reject(&boundary_event(&at_cap)),
        b"E_CI: incomplete push commit inventory\n"
    );
    assert!(!read_commit.exists());
    assert!(!meta.join("fetched").exists());
    assert!(!meta.join("compared").exists());
    assert!(!page_order.exists());
    for number in 1..=21 {
        fs::remove_file(pages.join(number.to_string())).unwrap();
    }
    fs::remove_file(schedule).unwrap();
    fs::remove_dir(pages).unwrap();

    // In A -> B -> H the first introduced commit B, not H, supplies the parent.
    let object = meta.join("head-object");
    fs::write(&object, format!("tree {head}\nparent {tip}\n\nlast")).unwrap();
    let span = required(&range, &zero);
    assert_eq!(fs::read_to_string(&read_commit).unwrap(), tip);
    accepted(span, &range, &base, b"a\nb\0");
    compared();

    single.as_object_mut().unwrap().remove("distinct_size");
    for header in [
        format!("parent bad\nparent {base}\n\nsubject"),
        format!("\nparent {base}\n"),
    ] {
        fs::write(&object, format!("tree {head}\n{header}")).unwrap();
        fs::remove_file(&read_commit).unwrap();
        assert_eq!(
            reject(&single),
            b"E_CI: introduced commit has no comparison parent\n"
        );
        assert_eq!(fs::read_to_string(&read_commit).unwrap(), head);
        assert!(!meta.join("compared").exists());
    }
    fs::remove_file(object).unwrap();

    // A non-creation push already supplies its full base, even when compare uses short IDs.
    range["created"] = json!(false);
    range["before"] = json!(base);
    range["compare"] = json!(format!("{url}/compare/{}...{short}", &base[..12]));
    range["commits"][0]["distinct"] = json!(false);
    range["commits"][1]["distinct"] = json!(false);
    range["head_commit"]["distinct"] = json!(false);
    accept(&range, &base, &base, b"a\nb\0");
    assert!(!meta.join("compared").exists());
    for (before, rules, hit, expected_base) in [
        (base.as_str(), "# notes\n a* ", true, base.as_str()),
        (base.as_str(), "*\n!a*", false, base.as_str()),
        (base.as_str(), "x*", false, base.as_str()),
        (base.as_str(), "[ab]*", true, base.as_str()),
        (base.as_str(), "*\n![ab]*", false, base.as_str()),
        (head.as_str(), "*", false, head.as_str()),
        ("0000000000000000000000000000000000000000", "x*", true, ""),
        ("1111111111111111111111111111111111111111", "x*", true, ""),
    ] {
        let result = probe(before, rules);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(
            result.stdout,
            format!("hit={hit}\nbase={expected_base}\n").as_bytes()
        );
    }
    assert_eq!(
        fs::read_to_string(meta.join("fetched")).unwrap(),
        "1".repeat(40)
    );
    for (event, revision) in [
        ("push", "0".repeat(40)),
        ("push", base),
        ("workflow_dispatch", String::new()),
    ] {
        let result = isolate(event, &head, &revision);
        assert!(result.status.success());
        assert_eq!(result.stdout, b"hit=true\nbase=\n");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_manifest_uses_actual_worktree_bytes_and_keeps_the_index() {
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
        process::Command,
    };
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir(&repo).unwrap();
    let bin = git_fixture();
    let base = "a".repeat(40);
    fs::create_dir_all(repo.join(".git/info")).unwrap();
    fs::write(repo.join(".git/index"), b"original index").unwrap();
    for file in ["kept", "gone", "mode", "ignored", "renamed"] {
        fs::write(repo.join(file), file).unwrap();
    }
    symlink("kept", repo.join("link")).unwrap();
    fs::rename(repo.join("renamed"), repo.join("name\nnew")).unwrap();
    fs::write(repo.join(".git/info/exclude"), "ignored\n").unwrap();
    fs::remove_file(repo.join("gone")).unwrap();
    fs::set_permissions(repo.join("mode"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::remove_file(repo.join("link")).unwrap();
    symlink("else", repo.join("link")).unwrap();
    fs::write(repo.join("fresh\tentry"), "new").unwrap();
    let before = fs::read(repo.join(".git/index")).unwrap();
    let out = tmp.path().join("manifest");
    let run = |rev: &str| {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .env_clear()
            .env("PATH", bin.path())
            .env("CI_GIT_CASE", "manifest")
            .args(["worktree-paths", rev])
            .arg(&out)
            .current_dir(&repo)
            .output()
            .unwrap()
    };
    let result = run(&base);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(
        fs::read(&out).unwrap(),
        b"gone\0ignored\0link\0mode\0renamed\0name\nnew\0fresh\tentry\0"
    );
    assert_eq!(fs::read(repo.join(".git/index")).unwrap(), before);
    // The old name is now untracked. Compare its bytes even though its mode is unchanged.
    fs::write(repo.join("renamed"), "renamed").unwrap();
    let restored = run(&base);
    assert!(restored.status.success(), "{restored:?}");
    assert_eq!(
        fs::read(&out).unwrap(),
        b"gone\0ignored\0link\0mode\0name\nnew\0fresh\tentry\0"
    );
    fs::write(repo.join("renamed"), "changed").unwrap();
    let modified = run(&base);
    assert!(modified.status.success(), "{modified:?}");
    assert_eq!(
        fs::read(&out).unwrap(),
        b"gone\0ignored\0link\0mode\0renamed\0name\nnew\0fresh\tentry\0"
    );
    assert_eq!(fs::read(repo.join(".git/index")).unwrap(), before);
    fs::remove_file(repo.join("renamed")).unwrap();
    fs::write(&out, "previous").unwrap();
    let bad = run("missing-revision");
    assert_eq!(bad.status.code(), Some(2));
    assert!(bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("unknown fixture revision"));
    assert_eq!(fs::read(&out).unwrap(), b"previous");
    fs::write(repo.join(".git/incomplete"), "").unwrap();
    let incomplete = run(&base);
    assert_eq!(incomplete.status.code(), Some(2));
    assert!(incomplete.stdout.is_empty());
    assert_eq!(
        incomplete.stderr,
        b"E_CI: incomplete Git name-status record\n"
    );
    assert_eq!(fs::read(&out).unwrap(), b"previous");
    assert_eq!(fs::read(repo.join(".git/index")).unwrap(), before);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unconditional_job_requires_success_on_selected_and_unselected_plans() {
    use serde_json::json;
    let policy = json!({"detector":"detect","identity_output":"unit","required":["comparison"]});
    for hit in [false, true] {
        let selection = json!({"build":hit}).to_string();
        let mut jobs = json!({"detect":{"result":"success"}, "build":{
            "result": if hit { "success" } else { "skipped" }, "outputs":{"unit":"build"}}});
        let run = |jobs: &serde_json::Value| {
            chrono_ci::selected_jobs::evaluate(
                &policy.to_string(),
                &jobs.to_string(),
                Some(&selection),
            )
            .unwrap()
            .0
        };
        assert_eq!(run(&jobs), 1);
        for (status, code) in [
            (json!("success"), 0),
            (json!("failure"), 1),
            (json!("cancelled"), 1),
            (json!("skipped"), 1),
            (json!("unknown"), 1),
            (json!(null), 1),
        ] {
            jobs["comparison"] = json!({"result":status});
            assert_eq!(run(&jobs), code);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unconditional_job_rejects_conflicting_selection_and_exclusion() {
    use serde_json::json;
    let needs = json!({"detect":{"result":"success"},"comparison":{"result":"success"}});
    let mut policy =
        json!({"detector":"detect","identity_output":"unit","required":["comparison"]});
    let check = |policy: &serde_json::Value, selection: &str| {
        chrono_ci::selected_jobs::evaluate(&policy.to_string(), &needs.to_string(), Some(selection))
    };
    assert!(check(&policy, r#"{"comparison":false}"#).is_err());
    policy["excluded"] = json!(["comparison"]);
    assert!(check(&policy, r#"{"build":false}"#).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_job_results_require_matching_outputs_and_exhaustive_selection() {
    use serde_json::json;

    let policy = json!({"detector":"route","identity_output":"task","excluded":["separate"],
        "prerequisites":{"prepare":{"unit":"build","outputs":{"ready":"yes","next":"true"}}}});
    let needs = json!({"route":{"result":"success"},"separate":{"result":"failure"},
        "prepare":{"result":"success","outputs":{"ready":"yes","next":"true"}},
        "build":{"result":"success","outputs":{"task":"build"}}});
    let check = |jobs: &str, selected: &str, code| {
        let result = chrono_ci::selected_jobs::evaluate(&policy.to_string(), jobs, Some(selected));
        assert_eq!(
            result.as_ref().map_or(2, |(code, _)| *code),
            code,
            "{result:?}"
        );
    };
    let selected = r#"{"build":true}"#;
    check(&needs.to_string(), selected, 0);
    for (field, value) in [
        ("/build/outputs/task", json!("wrong")),
        ("/build/outputs/task", json!("build-old")),
        ("/prepare/outputs/ready", json!("yes-extra")),
        ("/prepare/outputs/next", json!("true ")),
        ("/prepare/outputs/ready", json!(true)),
        ("/prepare/outputs/next", json!(false)),
        ("/build/result", json!("skipped")),
        ("/prepare/result", json!("skipped")),
    ] {
        let mut wrong = needs.clone();
        *wrong.pointer_mut(field).unwrap() = value;
        check(&wrong.to_string(), selected, 1);
    }
    let mut extra = needs.clone();
    extra["other"] = json!({"result":"success","outputs":{"task":"other"}});
    check(&extra.to_string(), selected, 1);
    check(&needs.to_string(), r#"{"build":false}"#, 1);
    let mut missed = needs.clone();
    missed["build"] = json!({"result":"skipped"});
    missed["prepare"] = json!({"result":"skipped"});
    check(&missed.to_string(), r#"{"build":false}"#, 0);
    missed.as_object_mut().unwrap().remove("build");
    check(&missed.to_string(), r#"{"build":false}"#, 1);
    check(&needs.to_string(), r#"{"extra":true}"#, 1);
    check(&needs.to_string(), r#"{"build":"true"}"#, 2);
    check(&needs.to_string(), r#"{"build":true,"build":false}"#, 2);
    let mut red = needs.clone();
    red["route"]["result"] = json!("failure");
    check(&red.to_string(), "invalid after failed detection", 1);
    red["build"]["result"] = json!("invalid");
    check(&red.to_string(), selected, 2);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_job_command_reads_only_the_declared_inputs_in_order() {
    use chrono_ci::selected_jobs::{check_inputs, evaluate};
    use std::cell::RefCell;

    let policy = r#"{"detector":"route","identity_output":"task"}"#;
    let needs =
        r#"{"route":{"result":"success"},"build":{"result":"success","outputs":{"task":"build"}}}"#;
    let selection = r#"{"build":true}"#;
    let names = [
        "CHRONO_JOB_POLICY",
        "CHRONO_CI_NEEDS",
        "CHRONO_UNIT_SELECTION",
    ];
    let run = |args: &[String], values: [Option<&str>; 3], count: usize| {
        let calls = RefCell::new(Vec::new());
        let result = check_inputs(
            args,
            |name| {
                calls.borrow_mut().push(name);
                let index = names
                    .iter()
                    .position(|&s| s == name)
                    .expect("unknown input");
                values[index].map(String::from)
            },
            |p, n, s| {
                assert_eq!(count, 3, "evaluated before both required inputs");
                assert_eq!([Some(p.as_str()), Some(n.as_str()), s.as_deref()], values);
                evaluate(&p, &n, s.as_deref())
            },
        );
        assert_eq!(*calls.borrow(), names[..count]);
        result
    };
    let valid = [Some(policy), Some(needs), Some(selection)];
    assert_eq!(
        run(&[], valid, 3),
        Ok((
            0,
            "CI_REQUIRED unit=build hit=true result=success outputs_match=true\n".into()
        ))
    );
    assert_eq!(
        run(&["extra".into()], valid, 0).unwrap_err(),
        "check-selected-jobs reads its policy, needs and selection from the environment"
    );
    assert_eq!(
        run(&[], [None; 3], 1).unwrap_err(),
        "CHRONO_JOB_POLICY must be set to JSON"
    );
    assert_eq!(
        run(&[], [Some("malformed"), None, Some(selection)], 2).unwrap_err(),
        "CHRONO_CI_NEEDS must be set to JSON"
    );
    assert_eq!(
        run(&[], [Some(policy), Some(needs), None], 3).unwrap_err(),
        "CHRONO_UNIT_SELECTION must be set to JSON"
    );
    assert_eq!(
        run(
            &[],
            [
                Some(policy),
                Some(r#"{"route":{"result":"failure"}}"#),
                None
            ],
            3
        ),
        Ok((1, "CI_REQUIRED_RED route result=\"failure\"\n".into()))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn prerequisite_reader_stops_at_the_first_failed_field() {
    use chrono_ci::selected_jobs::prerequisite_matches;
    use std::cell::Cell;
    use std::collections::BTreeMap;

    let fields = BTreeMap::from([
        ("z".to_string(), "last".to_string()),
        ("a".to_string(), "yes".to_string()),
        ("b".to_string(), "true".to_string()),
    ]);
    let calls = Cell::new(0);
    let read = |key: &String| {
        let index = calls.get();
        calls.set(index + 1);
        match (index, key.as_str()) {
            (0, "a") => Some("yes"),
            (1, "b") => Some("true "),
            _ => panic!("unexpected key or read past the first mismatch"),
        }
    };
    assert!(!prerequisite_matches(false, &fields, read));
    let empty = BTreeMap::new();
    assert!(prerequisite_matches(true, &empty, read));
    assert_eq!(calls.get(), 0);
    assert!(!prerequisite_matches(true, &fields, read));
    assert_eq!(calls.get(), 2);
    assert!(!prerequisite_matches(true, &fields, |key| {
        assert_eq!(key, "a");
        None
    }));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn prerequisite_rows_distinguish_empty_declarations_missing_values_and_absent_jobs() {
    use serde_json::{Value, json};

    let run = |declared: Value, prepare: Option<Value>, hit: bool| {
        let policy = json!({"detector":"route","identity_output":"task",
            "prerequisites":{"prepare":{"unit":"build","outputs":declared}}});
        let mut needs = json!({"route":{"result":"success"},
            "build":{"result":if hit { "success" } else { "skipped" },"outputs":{"task":"build"}}});
        if let Some(job) = prepare {
            needs["prepare"] = job;
        }
        chrono_ci::selected_jobs::evaluate(
            &policy.to_string(),
            &needs.to_string(),
            Some(&json!({"build": hit}).to_string()),
        )
        .unwrap()
    };
    let declared = json!({"z":"last","a":"first","m":"middle"});
    let mut prepare = json!({"result":"success","outputs":{"a":"first","m":"middle","z":"last"}});
    assert_eq!(run(declared.clone(), Some(prepare.clone()), true).0, 0);
    prepare["outputs"]["z"] = json!("first");
    let (code, rows) = run(declared, Some(prepare), true);
    assert_eq!(code, 1, "{rows}");
    assert_eq!(
        rows,
        "CI_REQUIRED_RED unit=prepare hit=true result=success outputs_match=false\n\
         CI_REQUIRED unit=build hit=true result=success outputs_match=true\n"
    );

    let success = json!({"result":"success"});
    let (code, rows) = run(json!({}), Some(success.clone()), true);
    assert_eq!(code, 0);
    assert!(
        rows.starts_with("CI_REQUIRED unit=prepare hit=true result=success outputs_match=true\n")
    );
    let (code, rows) = run(json!({}), None, true);
    assert_eq!(code, 1);
    assert!(
        rows.starts_with(
            "CI_REQUIRED_RED unit=prepare hit=true result=missing outputs_match=false\n"
        )
    );
    let (code, rows) = run(json!({"ready":""}), Some(success), true);
    assert_eq!(code, 1);
    assert!(rows.ends_with("CI_REQUIRED unit=build hit=true result=success outputs_match=true\n"));
    let empty = json!({"result":"success","outputs":{"ready":"","extra":"ok"}});
    assert_eq!(run(json!({"ready":""}), Some(empty), true).0, 0);
    let skipped = json!({"result":"skipped"});
    let (code, rows) = run(json!({"ready":"yes"}), Some(skipped), false);
    assert_eq!(code, 0);
    assert!(
        rows.starts_with("CI_REQUIRED unit=prepare hit=false result=skipped outputs_match=false\n")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn select_all_path_units_preserves_registration_order_and_checks_every_scope() {
    let root = tempfile::tempdir().unwrap();
    let run = |rules: &[&str], changed: &[u8]| {
        std::fs::write(root.path().join("changes"), changed).unwrap();
        run_stdin_command(
            root.path(),
            &["select-path-units", "changes"],
            &serde_json::json!(rules).to_string(),
        )
    };
    let rules = [
        "[z]",
        "!common",
        "src/?",
        "[*]",
        "common",
        "[a]",
        "reports/*",
    ];
    for (paths, expected) in [
        ("common\0", r#"{"z":false,"a":true}"#),
        ("src/数\0common\0", r#"{"z":true,"a":true}"#),
        ("", r#"{"z":false,"a":false}"#),
    ] {
        let result = run(&rules, paths.as_bytes());
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, expected.as_bytes());
    }
    for invalid in [
        vec!["[*]", "common"],
        vec!["[first]", "*", "[other]", "!only-exclusion"],
        vec!["[first]", "*", "[other]", "invalid[pattern]"],
        vec!["[first]", "*", "[first]", "again"],
    ] {
        let output = run(&invalid, b"");
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
    assert!(!run(&rules, b"src/path").status.success());
    // A match on the first path must not hide a later invalid record.
    let bad = run(&rules, b"src/a\0a/b/..\0");
    assert_eq!(bad.status.code(), Some(1));
    assert!(bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("invalid relative changed path"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sibling_files_follow_registered_patterns_and_deduplicate_projects() {
    use std::fs;
    let root = tempfile::tempdir().unwrap();
    for dir in ["libraries/A", "libraries/B", "libraries/.private"] {
        fs::create_dir_all(root.path().join(dir)).unwrap();
        for name in ["lock.json", "app.csproj", ".test.csproj", "skip"] {
            fs::write(root.path().join(dir).join(name), "content").unwrap();
        }
    }
    let selected = run_stdin_command(
        root.path(),
        &["sibling-files", ".csproj"],
        r#"["libraries/**/lock.json","libraries/[AB]/lock.*","missing","libraries/A/lock.json"]"#,
    );
    assert!(
        selected.status.success(),
        "{}",
        String::from_utf8_lossy(&selected.stderr)
    );
    let projects: Vec<String> = serde_json::from_slice(&selected.stdout).unwrap();
    assert_eq!(
        projects,
        [
            "libraries/A/.test.csproj",
            "libraries/A/app.csproj",
            "libraries/B/.test.csproj",
            "libraries/B/app.csproj"
        ]
    );
    let private = run_stdin_command(
        root.path(),
        &["sibling-files", ".csproj"],
        r#"["libraries/.*/lock.json"]"#,
    );
    assert!(private.status.success());
    assert_eq!(
        serde_json::from_slice::<Vec<String>>(&private.stdout).unwrap(),
        [
            "libraries/.private/.test.csproj",
            "libraries/.private/app.csproj"
        ]
    );
    let rejected = run_stdin_command(
        root.path(),
        &["sibling-files", ".csproj"],
        r#"["../outside/lock.json"]"#,
    );
    assert_eq!(rejected.status.code(), Some(2));
    assert!(rejected.stdout.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn automatic_full_context_uses_the_event_source_branch_and_range() {
    use chrono_ci::full::automatic_context;
    use serde_json::json;

    let base = "2".repeat(40);
    let candidate = "4".repeat(40);
    let endpoints = json!({"base":base, "candidate":candidate, "initial":false});
    let pull = json!({"pull_request":{"head":{"ref":"integration/135-source"}}});
    let mut context = json!({
        "schema_version":2, "run_kind":"integration", "base":base,
        "candidate":candidate, "dev_tip":base, "branch_ref":"integration/135-source"
    });
    let check = |event: &str,
                 payload: &serde_json::Value,
                 endpoints: &serde_json::Value,
                 context: &serde_json::Value| {
        automatic_context(
            &serde_json::to_vec(context).unwrap(),
            event,
            payload,
            endpoints,
        )
    };
    assert_eq!(
        check("pull_request", &pull, &endpoints, &context).unwrap(),
        context
    );
    // A malformed endpoint must fail even if every projection repeats it.
    let exact = "exact full context disagrees with automatic event endpoints";
    let branch = "exact full context disagrees with pull request source branch";
    let role = "full CI requires explicit context v2 and integration/delivery role";
    for bad in [json!("0".repeat(40)), json!("A".repeat(64)), json!(null)] {
        let mut wrong = context.clone();
        let mut detection = endpoints.clone();
        wrong["candidate"] = bad.clone();
        detection["candidate"] = bad.clone();
        assert_eq!(
            check("pull_request", &pull, &detection, &wrong).unwrap_err(),
            "full context candidate OID required"
        );
        wrong["base"] = bad;
        assert_eq!(
            check("pull_request", &json!({}), &detection, &wrong).unwrap_err(),
            "full context base OID required"
        );
        wrong["schema_version"] = json!(1);
        assert_eq!(
            check("pull_request", &pull, &detection, &wrong).unwrap_err(),
            role
        );
    }
    let mut wrong = context.clone();
    wrong["dev_tip"] = json!(candidate);
    for source in [&pull, &json!({})] {
        assert_eq!(
            check("pull_request", source, &endpoints, &wrong).unwrap_err(),
            exact
        );
    }
    let mut absent = endpoints.clone();
    absent.as_object_mut().unwrap().remove("initial");
    assert_eq!(
        check("pull_request", &pull, &absent, &context).unwrap(),
        context
    );
    let mut wide = context.clone();
    wide["candidate"] = json!("f".repeat(64));
    wide["extra"] = json!({"unchanged":true});
    absent["candidate"] = wide["candidate"].clone();
    assert_eq!(check("pull_request", &pull, &absent, &wide).unwrap(), wide);
    assert_eq!(
        check("pull_request", &json!({}), &endpoints, &context).unwrap_err(),
        branch
    );
    context["branch_ref"] = json!("integration/elsewhere");
    assert!(check("pull_request", &pull, &endpoints, &context).is_err());
    assert!(check("pull_request", &json!({}), &endpoints, &context).is_err());

    let push = json!({"ref":"refs/heads/dev","before":base,"after":candidate});
    let endpoints = json!({"event":"push","source":"push-before-after",
        "base":base,"candidate":candidate,"event_head":candidate,"initial":false});
    let context = json!({"schema_version":2,"run_kind":"push","base":base,
        "candidate":candidate,"dev_tip":base,"operation":"validate.delta",
        "retained_inputs":".chrono-harness/state/ci/pair.json"});
    assert_eq!(check("push", &push, &endpoints, &context).unwrap(), context);
    let mut invalid = context.clone();
    invalid["dev_tip"] = json!(null);
    let mut missing = endpoints.clone();
    missing.as_object_mut().unwrap().remove("initial");
    for initial in [json!(null), json!("false"), json!(true)] {
        let mut detection = missing.clone();
        detection["initial"] = initial;
        assert_eq!(
            check("push", &push, &detection, &invalid).unwrap_err(),
            "automatic push context disagrees with the native range"
        );
    }
    assert_eq!(
        check("push", &push, &missing, &context).unwrap_err(),
        "automatic push context disagrees with the native range"
    );
    assert_eq!(
        check("pull_request", &pull, &endpoints, &context).unwrap_err(),
        role
    );
    assert_eq!(
        chrono_ci::full::WorktreeOrigin::from_context(&serde_json::to_vec(&context).unwrap())
            .unwrap_err(),
        role
    );
    assert!(check("pull_request", &pull, &endpoints, &context).is_err());
    for key in ["before", "after"] {
        let mut other = push.clone();
        other[key] = json!("9".repeat(40));
        assert!(check("push", &other, &endpoints, &context).is_err());
    }
    for key in ["source", "event", "event_head"] {
        let mut wrong = endpoints.clone();
        wrong[key] = json!("other");
        assert!(check("push", &push, &wrong, &context).is_err());
    }
    for key in ["base", "dev_tip", "candidate"] {
        let mut mismatched = context.clone();
        mismatched[key] = json!("9".repeat(40));
        assert!(check("push", &push, &endpoints, &mismatched).is_err());
    }
    let mut initial = endpoints.clone();
    initial["initial"] = json!(true);
    assert!(check("push", &push, &initial, &context).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_worktree_header_cannot_supply_automatic_ci_publication() {
    use chrono_ci::full::{OriginObservation, WorktreeOrigin};
    use chrono_ci::units::NativeOriginInputs;
    use serde_json::json;

    let fork = "2".repeat(40);
    let source = "4".repeat(40);
    let base = "6".repeat(40);
    let merge = "7".repeat(40);
    let context = json!({
        "schema_version":2, "run_kind":"integration", "base":fork, "dev_tip":fork,
        "candidate":source, "fork_point":fork, "branch_ref":"integration/135",
        "branch_started_at":"2026-12-02T10:11:12Z", "observed_at":"2026-12-02T11:00:00Z",
        "retained_inputs":"/private/local-machine/pair.json", "secret":"local-only"
    });
    let raw = serde_json::to_vec(&context).unwrap();
    let origin = WorktreeOrigin::from_context(&raw).unwrap();
    let line = origin.pull_request_line().unwrap();
    assert!(!line.contains("local-only") && !line.contains("local-machine"));
    let body = format!("{line}\r\n\r\nReview this change.\r\n");
    assert_eq!(WorktreeOrigin::from_pull_request(&body).unwrap(), origin);
    assert!(WorktreeOrigin::from_pull_request(&format!("{line}\n{line}")).is_err());
    assert!(WorktreeOrigin::from_pull_request(&format!("```text\n{line}\n``` ")).is_err());
    assert!(WorktreeOrigin::from_pull_request("no origin").is_err());
    assert!(WorktreeOrigin::from_pull_request(line.trim_end_matches(" -->")).is_err());

    let obs = OriginObservation {
        origin,
        observed_at: "2026-12-02T12:13:14Z".into(),
    };
    let inputs = NativeOriginInputs {
        source: None,
        baseline_unit_originals: Default::default(),
        retained_inputs: ".chrono-harness/state/ci/pair.json".into(),
        integration_evidence: None,
        initial_publication: None,
        promotions: Default::default(),
    };
    assert!(obs.context(&base, &merge, &inputs).is_err());
    // Use Rust's classification as an independent oracle for the UTF-8 scan.
    let mut printable = String::new();
    for ch in (char::MIN..=char::MAX).filter(|ch| !ch.is_control()) {
        printable.push(ch);
    }
    let mut probe = obs.clone();
    probe.origin.branch_ref = printable;
    assert_eq!(
        probe.context(&base, &merge, &inputs).unwrap_err(),
        "automatic PR context requires a GitHub publication"
    );
    for ch in (char::MIN..=char::MAX).filter(|ch| ch.is_control()) {
        let mut bad = obs.clone();
        bad.origin.branch_started_at.push(ch);
        assert_eq!(
            bad.context(&base, &merge, &inputs).unwrap_err(),
            "invalid portable worktree origin"
        );
    }
    let mut delivery = obs;
    delivery.origin.run_kind = "delivery".into();
    assert!(delivery.context(&base, &merge, &inputs).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_tree_matches_git_without_staging_or_writing_candidate_objects() {
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
        process::Command,
    };
    let bin = git_fixture();
    // Fixed Git tree vectors. The order is .gitignore, a.file, a/, a0, regular.
    // Only the final entry's execute bit differs between the two populated trees.
    for (format, empty_id, executable, plain) in [
        (
            "sha1",
            "4b825dc642cb6eb9a060e54bf8d69288fbee4904",
            "c28485648188687968501b8f7c42132d2122ab72",
            "9b9b10973f6c135471042b64ea7fbc37327ab02a",
        ),
        (
            "sha256",
            "6ef19b41225c5369f1c104d45d8d85efa9b057b53b14b4b9b939dd74decc5321",
            "dd7611e3ccbc4c3485029b03053b2d1dcd5a863c6e89bcfe48f7a93ff09cf5c8",
            "c98296bd0a80dc3581c0c9e3dc08774842d86f016693055d98fc464ffde158b4",
        ),
    ] {
        let root = tempfile::tempdir().unwrap();
        let repo = root.path();
        let meta = repo.join(".git");
        fs::create_dir_all(meta.join("objects")).unwrap();
        fs::create_dir(meta.join("refs")).unwrap();
        fs::write(meta.join("index"), b"original index").unwrap();
        fs::write(meta.join("listing"), b"").unwrap();
        let query = |fmt: &str| {
            Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
                .current_dir(repo)
                .env_clear()
                .env("PATH", bin.path())
                .env("CI_GIT_CASE", "tree")
                .args(["worktree-tree", fmt])
                .output()
                .unwrap()
        };
        let empty = query(format);
        assert!(
            empty.status.success(),
            "{}",
            String::from_utf8_lossy(&empty.stderr)
        );
        assert_eq!(
            String::from_utf8(empty.stdout).unwrap().trim_end(),
            empty_id
        );
        fs::write(repo.join(".gitignore"), "ignored\n").unwrap();
        fs::write(repo.join("gone"), "old").unwrap();
        fs::write(repo.join("regular"), "base").unwrap();
        fs::write(
            meta.join("listing"),
            b"a0\0regular\0gone\0a/nested/new\0a.file\0.gitignore\0",
        )
        .unwrap();
        fs::remove_file(repo.join("gone")).unwrap();
        fs::write(repo.join("regular"), "dirty").unwrap();
        fs::set_permissions(repo.join("regular"), fs::Permissions::from_mode(0o755)).unwrap();
        fs::write(repo.join("ignored"), "ignored").unwrap();
        fs::create_dir_all(repo.join("a/nested")).unwrap();
        fs::write(repo.join("a/nested/new"), b"\0abc\n").unwrap();
        fs::write(repo.join("a.file"), "sorts before directory a/").unwrap();
        symlink("a/nested/new", repo.join("a0")).unwrap();
        let index = fs::read(repo.join(".git/index")).unwrap();
        let actual = query(format);
        assert!(
            actual.status.success(),
            "{}",
            String::from_utf8_lossy(&actual.stderr)
        );
        assert_eq!(fs::read(repo.join(".git/index")).unwrap(), index);
        assert_eq!(fs::read_dir(meta.join("objects")).unwrap().count(), 0);
        assert_eq!(fs::read_dir(meta.join("refs")).unwrap().count(), 0);
        assert_eq!(
            std::str::from_utf8(&actual.stdout).unwrap().trim_end(),
            executable
        );
        // A group-only execute bit has the same local-gate mode as a user execute bit.
        fs::set_permissions(repo.join("regular"), fs::Permissions::from_mode(0o654)).unwrap();
        let group_exec = query(format);
        assert!(group_exec.status.success());
        fs::set_permissions(repo.join("regular"), fs::Permissions::from_mode(0o744)).unwrap();
        let user_exec = query(format);
        assert!(user_exec.status.success());
        assert_eq!(group_exec.stdout, user_exec.stdout);
        assert_eq!(group_exec.stdout, actual.stdout);
        fs::set_permissions(repo.join("regular"), fs::Permissions::from_mode(0o644)).unwrap();
        let nonexec = query(format);
        assert!(nonexec.status.success());
        assert_ne!(group_exec.stdout, nonexec.stdout);
        assert_eq!(String::from_utf8(nonexec.stdout).unwrap().trim_end(), plain);
        assert_eq!(query("unknown").status.code(), Some(2));
        symlink("loop", repo.join("loop")).unwrap();
        fs::write(meta.join("listing"), b"loop/child\0").unwrap();
        let failed = query(format);
        assert_eq!(failed.status.code(), Some(2));
        assert!(failed.stdout.is_empty());
        assert!(failed.stderr.starts_with(b"E_CI: inspect ./loop/child: "));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn worktree_inventory_preserves_index_and_disk_facts() {
    use serde_json::{Value, json};
    use std::{
        fs::{self, Permissions},
        os::unix::{
            ffi::OsStrExt,
            fs::{PermissionsExt, symlink},
        },
        process::Command,
    };

    let fixture = tempfile::tempdir().unwrap();
    let root = fixture.path().canonicalize().unwrap().join("repo\n");
    fs::create_dir_all(root.join(".git")).unwrap();
    fs::create_dir(root.join("sub")).unwrap();
    symlink(
        env!("CARGO_BIN_EXE_mock-worktree-git"),
        fixture.path().join("git"),
    )
    .unwrap();
    let run = |extra: &[&str]| {
        Command::new(std::env::var_os("CHRONO_TEST_CI").unwrap())
            .current_dir(root.join("sub"))
            .env("PATH", fixture.path())
            .env("MOCK_WORKTREE_ROOT", &root)
            .arg("worktree-inventory")
            .args(extra)
            .output()
            .unwrap()
    };
    let assert_error = |output: std::process::Output, message: &str| {
        assert_eq!(output.status.code(), Some(2), "{:?}", output.stderr);
        assert!(output.stdout.is_empty());
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains(message), "{diagnostic}");
    };
    let observation = root.join(".git/observation");
    assert_error(run(&["extra"]), "expected worktree-inventory");
    assert_error(run(&[]), "cannot read fixture index");
    fs::write(&observation, "").unwrap();
    let empty = run(&[]);
    assert!(empty.status.success(), "{:?}", empty.stderr);
    assert_eq!(empty.stdout, b"[]");

    let untracked = "100644 fake 0\tuntracked\nname";
    let tracked = "sub/plain\tname\n";
    let target = "./dangling//路径\t\n";
    let replacement = "replacement";
    let oid = "a".repeat(40);
    let staged = |mode: &str, stage: u8, path: &str| format!("H {mode} {oid} {stage}\t{path}\0");
    for (path, permissions) in [
        (tracked, 0o644),
        (untracked, 0o645),
        ("group-exec", 0o654),
        ("link-to-file", 0o644),
        ("ignored", 0o644),
        ("\u{e000}", 0o644),
        ("\u{10000}", 0o644),
    ] {
        fs::write(root.join(path), "contents").unwrap();
        fs::set_permissions(root.join(path), Permissions::from_mode(permissions)).unwrap();
    }
    symlink(target, root.join(replacement)).unwrap();
    let listing = format!(
        "?\x20\u{e000}\0?\x20{untracked}\0?\x20\u{10000}\0{}{}{}{}{}",
        staged("100644", 0, "gone"),
        staged("100644", 0, "group-exec"),
        staged("120000", 0, "link-to-file"),
        staged("100644", 0, replacement),
        staged("100755", 0, tracked),
    );
    fs::write(&observation, &listing).unwrap();
    let actual = run(&[]);
    assert!(actual.status.success(), "{:?}", actual.stderr);
    let row = |path: &str,
               index: Option<&str>,
               kind: &str,
               effective: Option<&str>,
               link: Option<&str>| {
        json!({"path":path, "index_mode":index, "kind":kind, "effective_mode":effective, "link_target":link})
    };
    assert_eq!(
        serde_json::from_slice::<Value>(&actual.stdout).unwrap(),
        json!([
            row(untracked, None, "regular", Some("100755"), None),
            row("gone", Some("100644"), "absent", None, None),
            row(
                "group-exec",
                Some("100644"),
                "regular",
                Some("100755"),
                None
            ),
            row(
                "link-to-file",
                Some("120000"),
                "regular",
                Some("100644"),
                None
            ),
            row(
                replacement,
                Some("100644"),
                "symlink",
                Some("120000"),
                Some(target)
            ),
            row(tracked, Some("100755"), "regular", Some("100644"), None),
            row("\u{10000}", None, "regular", Some("100644"), None),
            row("\u{e000}", None, "regular", Some("100644"), None),
        ])
    );
    assert_eq!(fs::read(&observation).unwrap(), listing.as_bytes());

    // The cached child is still indexed after a plain file replaces its directory.
    let child = format!("{untracked}/child");
    fs::write(
        &observation,
        format!("S 100644 {oid} 0\tmissing/child\0H 100755 {oid} 0\t{child}\0"),
    )
    .unwrap();
    let absent = run(&[]);
    assert!(absent.status.success(), "{:?}", absent.stderr);
    assert_eq!(
        serde_json::from_slice::<Value>(&absent.stdout).unwrap(),
        json!([
            row(&child, Some("100755"), "absent", None, None),
            row("missing/child", Some("100644"), "absent", None, None),
        ])
    );

    symlink("sub", root.join("alias")).unwrap();
    symlink(std::ffi::OsStr::from_bytes(b"\xff"), root.join("bad-link")).unwrap();
    symlink("..", root.join("sub/z")).unwrap();
    for (invalid, error) in [
        (staged("100644", 2, tracked), "stage \"2\""),
        (staged("160000", 0, tracked), "mode \"160000\""),
        (
            format!("{listing}{}", staged("100644", 0, tracked)),
            "duplicate",
        ),
        (
            staged("100755", 0, tracked),
            r#"duplicate Git worktree entry "sub/plain\tname\n""#,
        ),
        (
            "? x\0? x\0? a/..\0".into(),
            r#"duplicate Git worktree entry "x""#,
        ),
        (
            staged("100644", 0, "sub/z/file"),
            r#"repository entry "sub/z/file" has a symlink ancestor "sub/z""#,
        ),
        ("? partially read".into(), "unterminated"),
        ("? a/b/..\0".into(), "invalid Git worktree path"),
        (staged("100644", 0, "a/b/."), "invalid Git worktree path"),
        (staged("100644", 0, "alias/file"), "symlink ancestor"),
        (staged("100644", 0, "sub"), "unsupported worktree entry"),
        ("? bad-link\0".into(), "non-UTF-8 symlink target"),
    ] {
        fs::write(&observation, format!("{listing}{invalid}")).unwrap();
        assert_error(run(&[]), error);
    }
    fs::write(&observation, b"? \xff\0").unwrap();
    assert_error(run(&[]), "invalid utf-8");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn promotion_requires_the_unique_merged_pr_for_the_pushed_commit() {
    use chrono_ci::full::landed_pull;
    use serde_json::{Value, json};
    let landed = "a".repeat(40);
    let head = "b".repeat(40);
    let pr = json!({"number":299,"merged_at":"2026-12-03T13:17:29Z","merge_commit_sha":landed,
                    "base":{"repo":{"full_name":"o/books"},"ref":"main"},"head":{"sha":head}});
    let mut predecessor = pr.clone();
    predecessor["number"] = json!(298);
    predecessor["merged_at"] = Value::Null;
    let pages = json!([[predecessor], [pr]]);
    assert_eq!(
        landed_pull(&pages, "o/books", "main", &landed, None).unwrap(),
        &pr
    );
    assert_eq!(
        landed_pull(&pages, "o/books", "main", &landed, Some(&head)).unwrap(),
        &pr
    );
    assert!(landed_pull(&pages, "o/books", "main", &landed, Some(&landed)).is_err());
    for (pointer, value) in [
        ("/merged_at", json!(null)),
        ("/merge_commit_sha", json!(head)),
        ("/base/ref", json!("dev")),
        ("/base/repo/full_name", json!("o/fork")),
        ("/head/sha", json!(null)),
        ("/number", json!(0)),
    ] {
        let mut other = pr.clone();
        *other.pointer_mut(pointer).unwrap() = value;
        assert!(landed_pull(&json!([[other]]), "o/books", "main", &landed, None).is_err());
    }
    for rejected in [json!([]), json!([[pr], [pr]]), json!([{}])] {
        assert!(landed_pull(&rejected, "o/books", "main", &landed, None).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_transport_checks_native_identity_and_cursor_boundaries() {
    use chrono_ci::full::{WorktreeOrigin, github_pull_publication};
    use serde_json::{Value, json};
    let oid = |s: &str| s.repeat(40);
    let birth = json!({"id":11,"activity_type":"branch_creation","ref":"refs/heads/feat/chapter",
        "before":oid("0"),"after":oid("1"),"timestamp":"2026-12-03T08:23:23Z"});
    let target = |id, at: &str| {
        json!({"id":id,"activity_type":"push","ref":"refs/heads/main",
        "before":oid("3"),"after":oid("2"),"timestamp":at})
    };
    let prior = target(10, "2026-12-03T08:01:09Z");
    let later = target(12, "2026-12-03T08:26:41Z");
    let older = target(9, "2026-12-03T07:01:09Z");
    let pr = json!({"head":{"repo":{"full_name":"author/fork"},"ref":"feat/chapter","sha":oid("4")},
        "base":{"repo":{"full_name":"owner/book"},"ref":"main"},"created_at":"2026-12-03T08:24:00Z","body":null});
    let run = json!({"repository":{"full_name":"owner/book"},"head_repository":{"full_name":"author/fork"},
        "head_branch":"feat/chapter","head_sha":oid("4"),"run_started_at":"2026-12-03T08:25:00Z"});
    let raw = |x: Value| serde_json::to_vec(&x).unwrap();
    let page = |next: bool, rows: Value| {
        let link = if next {
            "Link: <https://api.github.com/repositories/45/activity?ref=refs%2Fheads%2Fmain&after=opaque%2Bcursor>; rel=\"next\"\r\n"
        } else {
            ""
        };
        format!("HTTP/2.0 200 OK\r\n{link}\r\n{rows}").into_bytes()
    };
    let compare = format!(
        "repos/owner/book/compare/{}...{}?per_page=1",
        oid("2"),
        oid("1")
    );
    let commands: [&[&str]; 4] = [
        &[
            "api",
            "--method",
            "GET",
            "repos/author/fork/activity",
            "-f",
            "ref=refs/heads/feat/chapter",
            "-f",
            "direction=desc",
            "-f",
            "activity_type=branch_creation",
            "-f",
            "per_page=2",
        ],
        &[
            "api",
            "--method",
            "GET",
            "repos/owner/book/activity",
            "-f",
            "ref=refs/heads/main",
            "-f",
            "direction=desc",
            "-f",
            "per_page=100",
            "--include",
        ],
        &[
            "api",
            "--method",
            "GET",
            "repos/owner/book/activity?after=opaque%2Bcursor",
            "-f",
            "ref=refs/heads/main",
            "-f",
            "direction=desc",
            "-f",
            "per_page=100",
            "--include",
        ],
        &[
            "api",
            &compare,
            "--jq",
            "{base:.base_commit.sha,fork:.merge_base_commit.sha}",
        ],
    ];
    let resolve = |pr: &Value, run: &Value, responses: Vec<Vec<u8>>| {
        let mut steps = commands.iter().zip(responses);
        let result = github_pull_publication("owner/book", pr, run, |args| {
            let (expected, response) = steps.next().expect("unexpected transport invocation");
            assert_eq!(args, *expected);
            Ok(response)
        });
        assert!(steps.next().is_none(), "unconsumed mocked command");
        result
    };
    let births = || raw(json!([birth]));
    let first = || page(true, json!([later, prior]));
    let second = || page(true, json!([older]));
    let origin = resolve(
        &pr,
        &run,
        vec![
            births(),
            first(),
            second(),
            raw(json!({"base":oid("2"),"fork":oid("3")})),
        ],
    )
    .unwrap();
    // The nearest row may be the last on page one. Validate the first row
    // across the seam before accepting the tip or following another Link.
    let ambiguous = "target branch update time is ambiguous";
    let unordered = "target activity is not in descending time order";
    let bad_cursor = "missing or invalid GitHub activity cursor";
    for (row, error) in [
        (target(8, "2026-12-03T08:01:09Z"), ambiguous),
        (target(8, "2026-12-03T08:23:23Z"), unordered),
        (target(8, "bad"), "invalid branch activity timestamp"),
        (target(0, "bad"), "GitHub branch activity identity mismatch"),
    ] {
        assert_eq!(
            resolve(
                &pr,
                &run,
                vec![births(), first(), page(true, json!([row, older]))]
            )
            .unwrap_err(),
            error
        );
    }
    for (rows, expected) in [
        (json!([later]), "no target branch update before publication"),
        (json!([target(9, "2026-12-03T08:23:23Z")]), ambiguous),
    ] {
        assert_eq!(
            resolve(&pr, &run, vec![births(), page(false, rows)]).unwrap_err(),
            expected
        );
    }
    assert_eq!(
        resolve(&pr, &run, vec![births(), first(), page(true, json!([]))]).unwrap_err(),
        "repeated GitHub activity cursor"
    );
    let linked = |query: &str, rows: Value| {
        format!("HTTP/2 200\nlInK: <x>; rel=\"prev\", <https://elsewhere.invalid/a?{query}>; rel=\"next\"\n\n{rows}").into_bytes()
    };
    for query in [
        "before=a",
        "after=",
        "after=a/b",
        "after=é",
        "after=&after=ok",
    ] {
        assert_eq!(
            resolve(&pr, &run, vec![births(), linked(query, json!([prior]))]).unwrap_err(),
            bad_cursor
        );
    }
    let settled = resolve(
        &pr,
        &run,
        vec![
            births(),
            linked(
                "ref=other&after=opaque%2Bcursor&after=unused",
                json!([later]),
            ),
            linked("after=/", json!([prior, older, null])),
            raw(json!({"base":oid("2"),"fork":oid("3")})),
        ],
    )
    .unwrap();
    assert_eq!(settled, origin);
    assert_eq!(
        resolve(&pr, &run, vec![births(), b"[]".to_vec()]).unwrap_err(),
        "missing headers on GitHub activity page"
    );
    // Only the opaque cursor survives. Preserve the request error at the
    // fourth call even though an earlier page already supplied a possible tip.
    let mut calls = 0;
    let failed = github_pull_publication("owner/book", &pr, &run, |args| {
        let index = calls;
        calls += 1;
        if index < 3 {
            assert_eq!(args, commands[index]);
            return Ok(match index {
                0 => births(),
                1 => first(),
                _ => linked("after=Az09%+-._~=", json!([])),
            });
        }
        let mut last = commands[2].to_vec();
        last[3] = "repos/owner/book/activity?after=Az09%+-._~=";
        assert_eq!(args, last);
        Err("activity transport interrupted".into())
    });
    assert_eq!(failed.unwrap_err(), "activity transport interrupted");
    assert_eq!(calls, 4);

    let publication = origin.publication.as_ref().unwrap();
    assert_eq!(
        (
            publication.publication_activity,
            publication.target_activity
        ),
        (11, 10)
    );
    assert_eq!(publication.target_commit, oid("2"));
    assert_eq!(
        (origin.source_head.as_str(), origin.fork_point.as_str()),
        (oid("1").as_str(), oid("3").as_str())
    );
    // A rejected PR must stop before the first request. Check the first
    // diagnostic even when a later field would also reject the publication.
    let identity = "published PR repository, branch or head differs from the native run";
    let mut other = run.clone();
    other["head_branch"] = json!("other");
    assert_eq!(resolve(&pr, &other, vec![]).unwrap_err(), identity);
    for invalid in [
        "2026-12-03T08:23:60Z",
        "2026-12-03T07:60:00Z",
        "2026-12-02T24:00:00Z",
        "1900-02-29T00:00:00Z",
        "2026-04-31T23:59:59Z",
        "2026-12-03 08:23:23Z",
        "2026-12-03T08:23:23z",
        "2026-12-03T08:23:23.0Z",
        "2026-12-03T08:23:éZ",
    ] {
        let mut bad = pr.clone();
        bad["created_at"] = json!(invalid);
        assert_eq!(
            resolve(&bad, &run, vec![]).unwrap_err(),
            "invalid PR creation time"
        );
        assert_eq!(resolve(&bad, &other, vec![]).unwrap_err(), identity);
    }
    let mut empty = pr.clone();
    empty["base"]["ref"] = json!("dev\u{85}");
    empty["head"]["repo"] = Value::Null;
    assert_eq!(
        resolve(&empty, &run, vec![]).unwrap_err(),
        "missing published branch"
    );
    empty["base"]["ref"] = json!("main");
    assert_eq!(
        resolve(&empty, &run, vec![]).unwrap_err(),
        "missing publication repository"
    );
    for name in ["a", "/b", "a/", "a/..", "./b", "a/b/c", "a/b é"] {
        let mut bad = pr.clone();
        let mut matching = run.clone();
        bad["head"]["repo"]["full_name"] = json!(name);
        matching["head_repository"]["full_name"] = json!(name);
        assert_eq!(resolve(&bad, &matching, vec![]).unwrap_err(), identity);
    }
    let mut invalid_run = run.clone();
    invalid_run["run_started_at"] = json!("2026-12-03T24:00:00Z");
    assert_eq!(
        resolve(&pr, &invalid_run, vec![]).unwrap_err(),
        "invalid native observation time"
    );
    invalid_run["run_started_at"] = json!("2026-12-03T08:23:59Z");
    assert_eq!(
        resolve(&pr, &invalid_run, vec![]).unwrap_err(),
        "PR creation follows the native observation"
    );

    let mut damaged = birth.clone();
    damaged["timestamp"] = json!("2026-02-29T12:00:00Z");
    damaged["id"] = json!(0);
    assert_eq!(
        resolve(&pr, &run, vec![raw(json!([damaged]))]).unwrap_err(),
        "GitHub branch activity identity mismatch"
    );
    damaged["id"] = json!(1);
    assert_eq!(
        resolve(&pr, &run, vec![raw(json!([damaged]))]).unwrap_err(),
        "invalid branch activity timestamp"
    );
    assert_eq!(
        resolve(&pr, &run, vec![raw(json!({}))]).unwrap_err(),
        "missing source branch activity"
    );
    assert_eq!(
        resolve(&pr, &run, vec![raw(json!([damaged, birth]))]).unwrap_err(),
        "missing or ambiguous GitHub branch creation"
    );
    damaged["timestamp"] = json!("2026-12-03T08:24:01Z");
    assert_eq!(
        resolve(&pr, &run, vec![raw(json!([damaged]))]).unwrap_err(),
        "invalid GitHub branch creation or publication after PR creation"
    );
    for (base, expected) in [
        ("7", "publication comparison base mismatch"),
        ("2", "missing common ancestor at branch publication"),
    ] {
        assert_eq!(
            resolve(
                &pr,
                &run,
                vec![
                    births(),
                    first(),
                    second(),
                    raw(json!({"base":oid(base),"fork":oid("0")}))
                ]
            )
            .unwrap_err(),
            expected
        );
    }

    // The two equality boundaries and the leap century are all valid.
    let stamp = "2000-02-29T23:59:59Z";
    let mut opened = pr.clone();
    let mut started = run.clone();
    let mut boundary = birth.clone();
    opened["created_at"] = json!(stamp);
    started["run_started_at"] = json!(stamp);
    boundary["timestamp"] = json!(stamp);
    let equal = resolve(
        &opened,
        &started,
        vec![
            raw(json!([boundary])),
            page(true, json!([target(10, "2000-02-29T23:59:58Z")])),
            page(false, json!([])),
            raw(json!({"base":oid("2"),"fork":oid("3")})),
        ],
    );
    let mut expected = origin.clone();
    expected.branch_started_at = stamp.into();
    let equal_publication = expected.publication.as_mut().unwrap();
    equal_publication.published_at = stamp.into();
    expected.source_context_sha256 =
        chrono_ci::value_digest(&serde_json::to_value(equal_publication).unwrap()).unwrap();
    assert_eq!(equal.unwrap(), expected);
    // Bind the actual mocked publication to the context which both jobs read.
    let observed = chrono_ci::full::OriginObservation {
        origin: origin.clone(),
        observed_at: "2026-12-03T08:25:00Z".into(),
    };
    let inputs = chrono_ci::units::NativeOriginInputs {
        source: None,
        baseline_unit_originals: Default::default(),
        retained_inputs: ".chrono-harness/state/inputs/retained.json".into(),
        integration_evidence: None,
        initial_publication: None,
        promotions: Default::default(),
    };
    let ctx = observed.context(&oid("5"), &oid("6"), &inputs).unwrap();
    assert_eq!(
        ctx,
        json!({
            "schema_version":2, "base":oid("5"), "dev_tip":oid("5"), "candidate":oid("6"),
            "branch_ref":"feat/chapter", "fork_point":oid("3"),
            "branch_started_at":"2026-12-03T08:23:23Z","observed_at":"2026-12-03T08:25:00Z",
            "run_kind":"integration","operation":"validate.delta",
            "retained_inputs":".chrono-harness/state/inputs/retained.json",
            "integration_evidence":null, "github_branch_publication":publication
        })
    );
    assert_eq!(
        chrono_ci::full::automatic_context(
            &serde_json::to_vec(&ctx).unwrap(),
            "pull_request",
            &json!({"pull_request":pr}),
            &json!({"base":oid("5"),"candidate":oid("6"),"initial":false}),
        )
        .unwrap(),
        ctx
    );
    let fixed = "automatic worktree context requires fixed endpoints and observation";
    for (base, candidate) in [("0", "6"), ("5", "0")] {
        assert_eq!(
            observed
                .context(&oid(base), &oid(candidate), &inputs)
                .unwrap_err(),
            fixed
        );
    }
    let mut bad = observed.clone();
    bad.observed_at.clear();
    assert_eq!(
        bad.context(&oid("5"), &oid("6"), &inputs).unwrap_err(),
        fixed
    );
    let disagreement = "origin fields disagree with the recorded GitHub publication";
    for field in ["head", "branch", "time", "role", "digest"] {
        let mut bad = observed.clone();
        match field {
            "head" => bad.origin.source_head = oid("7"),
            "branch" => bad.origin.branch_ref.push('x'),
            "time" => bad.origin.branch_started_at.push('x'),
            "role" => bad.origin.run_kind = "delivery".into(),
            _ => bad.origin.source_context_sha256 = "0".repeat(64),
        }
        for candidate in ["0", "6"] {
            assert_eq!(
                bad.context(&oid("5"), &oid(candidate), &inputs)
                    .unwrap_err(),
                disagreement
            );
        }
    }
    for control in ['\0', '\u{7f}', '\u{85}', '\u{9f}'] {
        let mut bad = observed.clone();
        bad.origin.branch_ref.push(control);
        assert_eq!(
            bad.context(&oid("5"), &oid("6"), &inputs).unwrap_err(),
            "invalid portable worktree origin"
        );
    }
    let mut pinned = observed.clone();
    pinned.origin.publication.as_mut().unwrap().head_publication =
        Some(chrono_ci::full::HeadPublication {
            head: oid("4"),
            activity: 21,
            published_at: "2026-12-03T08:24:10Z".into(),
        });
    let fixed_pub = serde_json::to_value(&pinned.origin.publication).unwrap();
    pinned.origin.source_context_sha256 = chrono_ci::value_digest(&fixed_pub).unwrap();
    assert_eq!(
        pinned.context(&oid("5"), &oid("6"), &inputs).unwrap_err(),
        "head publication requires the fixed head source"
    );
    let mut selected = inputs.clone();
    selected.source = Some(chrono_ci::units::BranchSource::GithubFixedHeadPublication);
    assert_eq!(
        pinned.context(&oid("5"), &oid("6"), &selected).unwrap()["github_branch_publication"],
        fixed_pub
    );
    assert!(origin.pull_request_line().is_err());
    let header = format!(
        "<!-- chrono-ci-worktree-origin/v1 {} -->",
        serde_json::to_string(&origin).unwrap()
    );
    assert!(WorktreeOrigin::from_pull_request(&header).is_err());
    let mut decorated = pr.clone();
    decorated["body"] = json!(header);
    let observed = resolve(
        &decorated,
        &run,
        vec![
            births(),
            first(),
            second(),
            raw(json!({"base":oid("2"),"fork":oid("3")})),
        ],
    )
    .unwrap();
    assert_eq!(observed, origin);
    let mut bad_pr = pr.clone();
    for (path, value) in [
        ("/head/sha", json!(oid("5"))),
        ("/base/repo/full_name", json!("else/book")),
        ("/head/repo/full_name", json!("else/fork")),
        ("/created_at", json!("2026-12-03T08:26:00Z")),
        ("/created_at", json!("invalid")),
        ("/created_at", json!("2026-00-99T08:26:00Z")),
    ] {
        *bad_pr.pointer_mut(path).unwrap() = value;
        assert!(resolve(&bad_pr, &run, vec![]).is_err());
        bad_pr = pr.clone();
    }
    let mut bad_run = run.clone();
    bad_run["run_started_at"] = json!("malformed");
    assert!(resolve(&pr, &bad_run, vec![]).is_err());
    let mut late = birth.clone();
    late["timestamp"] = json!("2026-12-03T08:24:01Z");
    let mut wrong_ref = birth.clone();
    wrong_ref["ref"] = json!("refs/heads/other");
    for source in [
        json!([]),
        json!([birth, birth]),
        json!([late]),
        json!([wrong_ref]),
    ] {
        assert!(resolve(&pr, &run, vec![raw(source)]).is_err());
    }
    let mut collision = prior.clone();
    collision["id"] = json!(8);
    assert!(
        resolve(
            &pr,
            &run,
            vec![births(), first(), page(false, json!([collision]))]
        )
        .is_err()
    );
    assert!(
        resolve(
            &pr,
            &run,
            vec![
                births(),
                page(false, json!([target(11, "2026-12-03T08:23:23Z")]))
            ]
        )
        .is_err()
    );
    assert!(resolve(&pr, &run, vec![births(), page(false, json!([later]))]).is_err());
    let mut deleted = prior.clone();
    deleted["after"] = json!(oid("0"));
    assert!(resolve(&pr, &run, vec![births(), page(false, json!([deleted]))]).is_err());
    assert!(
        resolve(
            &pr,
            &run,
            vec![
                births(),
                first(),
                second(),
                raw(json!({"base":oid("7"),"fork":oid("3")}))
            ]
        )
        .is_err()
    );
    assert!(
        resolve(
            &pr,
            &run,
            vec![births(), page(true, json!([later])), page(true, json!([]))]
        )
        .is_err()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn traceback_marker_prefix_tracks_byte_offsets_and_python_style() {
    use chrono_ci::landed_report::traceback_marker_prefix;

    for (expression, prefix_without_calls, prefix_with_calls) in [
        ("", "", ""),
        ("f", "", ""),
        ("f(x) ", "", ""),
        ("f(x)", "", "f"),
        ("λ(x)(nested(y))", "", "λ(x)"),
        ("f((x))", "", "f"),
        ("f(x))", "", ""),
        ("(x)", "", ""),
        ("a[λ][中]", "a[λ]", "a[λ]"),
        ("map[a[i]]", "map[a", "map[a"),
        ("λ()", "", "λ"),
        ("f(x)]", "", ""),
    ] {
        for (calls, expected) in [(false, prefix_without_calls), (true, prefix_with_calls)] {
            let end = traceback_marker_prefix(expression.as_bytes(), calls);
            assert_eq!(
                &expression[..end],
                expected,
                "{expression:?}, calls={calls}"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn json_number_end_matches_the_original_diagnostic_pattern() {
    use chrono_ci::landed_report::scan_json_number;
    let previous =
        regex::Regex::new(r"^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?").unwrap();
    let alphabet = b"019eE.+- ";
    let mut samples = vec![String::new()];
    for _ in 0..4 {
        let mut longer = Vec::new();
        for prefix in &samples {
            for &byte in alphabet {
                let mut input = prefix.clone();
                input.push(char::from(byte));
                longer.push(input);
            }
        }
        for input in &longer {
            let expected = previous.find(input).map(|m| m.end());
            assert_eq!(scan_json_number(input.as_bytes(), 0), expected, "{input:?}");
            let nested = format!("λ[{input}]");
            let start = "λ[".len();
            assert_eq!(
                scan_json_number(nested.as_bytes(), start),
                expected.map(|n| n + start),
                "{nested:?}"
            );
        }
        samples = longer;
    }
    for input in ["", "-10.123E-245", "1.0e+3x", "099", "-0.0E+", "３.５"] {
        assert_eq!(
            scan_json_number(input.as_bytes(), 0),
            previous.find(input).map(|m| m.end()),
            "{input:?}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn report_path_spelling_matches_the_deployed_unix_path_contract() {
    use chrono_ci::landed_report::canonical_state_path;
    use std::path::{Component, Path, PathBuf};
    for prefix in [
        ".chrono-harness/state",
        ".chrono-harness/states",
        "./.chrono-harness/state",
        "/.chrono-harness/state",
        "",
    ] {
        for tail in [
            "", "/", "//file", "/.", "/..", "/a/.", "/a/..", "/a//b", "/.a", "/..a", "/中/文",
            "/a/b", "/a/b/", "/a/./b", "/a/../b", "/file*", "/a\0", "/a\\b",
        ] {
            let input = format!("{prefix}{tail}");
            let p = Path::new(&input);
            let expected = p.starts_with(".chrono-harness/state")
                && p.components().collect::<PathBuf>().as_os_str() == p.as_os_str()
                && !p.components().any(|part| part == Component::ParentDir);
            assert_eq!(
                canonical_state_path(input.as_bytes()),
                expected,
                "{input:?}"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn landed_artifacts_bind_inline_and_retained_reports_and_preserve_partial_paths() {
    use chrono_ci::landed_report::collect;
    use serde_json::{Value, json};
    use std::{fs, os::unix::fs::symlink, path::PathBuf};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let state = ".chrono-harness/state";
    let slot = format!("{state}/local/check.json");
    let report_path = format!("{state}/retained.json");
    let stdout = format!("{state}/stdout");
    let stderr = format!("{state}/stderr");
    let launch = format!("{state}/launch");
    fs::create_dir_all(root.join(state)).unwrap();
    fs::write(
        root.join(".chrono-harness/config.json"),
        r#"{"canonical_check":{"profile":"profile.json"}}"#,
    )
    .unwrap();
    let response = json!({"status":"passed","request_id":"request"});
    let inline = json!({"schema":"chrono-check-report/v1","request":{"base":"base","candidate":"head","request_id":"request"},
        "response":response,"judge":{"exit_code":0,"failure":null,"owned_work_joined":true},
        "publication":{"exit_code":0}});
    let reference = |path: &str| json!({"path":path,"sha256":"digest"});
    let retained = json!({"schema":"chrono-check-report/v2","request":inline["request"],
        "retained_report":report_path,"publication":{"slot":slot,"exit_code":0,"originals":[stdout,stderr]},
        "judge":{"exit_code":0,"failure":null,"owned_work_joined":true,"stdout_complete":true,"stderr_complete":true,
            "stdout_original":reference(&stdout),"stdout_sha256":"digest","stderr_original":reference(&stderr),
            "stderr_sha256":"digest","launch_original":reference(&launch)}});
    for p in [&stdout, &stderr, &launch, &report_path] {
        fs::write(root.join(p), b"x").unwrap();
    }
    let with_reply = |originals,
                      budget,
                      head,
                      report: &Value,
                      reply: Option<(usize, Option<Value>)>| {
        fs::write(
            root.join("profile.json"),
            json!({"policy":{"collection_limits":{"report_bytes":budget}}}).to_string(),
        )
        .unwrap();
        let mut paths = vec![];
        let mut operations = vec![];
        let result = collect(
            root,
            "base",
            head,
            &mut paths,
            |query| {
                operations.push(query.clone());
                if let Some((index, result)) = &reply {
                    if operations.len() == *index {
                        return result.clone().ok_or_else(|| "original runner error".into());
                    }
                }
                Ok(match query["operation"].as_str().unwrap() {
                    "scoped-check-profile" => {
                        assert_eq!(query["path"], "profile.json");
                        json!({"report_path":slot,"retained_reference":originals})
                    }
                    "read-bounded-text" => {
                        assert_eq!(query["limit"], budget);
                        assert_eq!(query["path"], slot);
                        let check = if originals {
                            json!({"schema":"chrono-check-reference/v1","original":reference(&report_path)})
                        } else {
                            report.clone()
                        };
                        json!(check.to_string())
                    }
                    "read-original" if query["original"] == reference(&report_path) => {
                        json!(report.to_string())
                    }
                    "read-original" if query["original"] == reference(&stdout) => {
                        json!(response.to_string())
                    }
                    "verify-original"
                        if [&stderr, &launch]
                            .iter()
                            .any(|p| query["original"] == reference(p)) =>
                    {
                        Value::Null
                    }
                    _ => panic!("unexpected read: {query}"),
                })
            },
            |_| panic!("direct configuration"),
        );
        (result, paths, operations)
    };
    let execute =
        |originals, budget, head, report: &Value| with_reply(originals, budget, head, report, None);
    let directory = PathBuf::from(format!("{state}/local"));
    let (ok, paths, operations) = execute(false, 4, "head", &inline);
    assert!(ok.is_ok(), "{ok:?}");
    assert_eq!(paths, [directory.clone()]);
    assert_eq!(operations.len(), 2);
    let verdict_fields = [
        ("request", "base", json!("other")),
        ("request", "candidate", json!("other")),
        ("request", "request_id", json!("other")),
        ("judge", "exit_code", json!(1)),
        ("publication", "exit_code", json!(1)),
        ("judge", "failure", json!("timeout")),
        ("judge", "owned_work_joined", json!(false)),
        ("response", "status", json!("failed")),
    ];
    for (i, (section, key, mismatch)) in verdict_fields.iter().enumerate() {
        let mut incomplete = inline.clone();
        for (later_section, later_key, _) in &verdict_fields[i..] {
            incomplete[later_section]
                .as_object_mut()
                .unwrap()
                .remove(*later_key);
        }
        let (first_missing, _, _) = execute(false, 4, "head", &incomplete);
        assert_eq!(
            first_missing.unwrap_err(),
            "missing report field",
            "{section}.{key}"
        );
        incomplete[section][key] = mismatch.clone();
        let (first_false, published, operations) = execute(false, 4, "head", &incomplete);
        assert_eq!(
            first_false.unwrap_err(),
            "check result does not confirm the selected landed range",
            "{section}.{key}"
        );
        assert_eq!(published, [directory.clone()]);
        assert_eq!(operations.len(), 2);
    }
    let (wrong, paths, _) = execute(false, 4, "different", &inline);
    assert_eq!(
        wrong.unwrap_err(),
        "check result does not confirm the selected landed range"
    );
    assert_eq!(paths, [directory.clone()]);
    let (ok, paths, operations) = execute(true, 4, "head", &retained);
    assert!(ok.is_ok(), "{ok:?}");
    assert_eq!(operations.len(), 6);
    let mut expected = vec![directory];
    expected.extend(
        [
            &report_path,
            &report_path,
            &stdout,
            &stderr,
            &stdout,
            &stderr,
            &launch,
        ]
        .map(PathBuf::from),
    );
    assert_eq!(paths, expected);
    // A bad profile kind cannot hide a failure to read or decode its slot.
    let mut paths = Vec::new();
    let mut requests = Vec::new();
    let result = collect(
        root,
        "base",
        "head",
        &mut paths,
        |request| {
            requests.push(request.clone());
            match request["operation"].as_str() {
                Some("scoped-check-profile") => Ok(json!({"report_path":slot})),
                Some("read-bounded-text") => Err("slot read failed".into()),
                _ => panic!("unexpected request {request}"),
            }
        },
        |_| panic!("unexpected selected configuration"),
    );
    assert_eq!(result, Err("slot read failed".into()));
    assert_eq!(paths, expected[..1]);
    assert_eq!(requests, operations[..2]);
    // Return malformed retained text or reject one runner operation without
    // issuing any of the requests that follow it.
    for (index, known, reply, error) in [
        (
            3,
            3,
            Some(json!("{")),
            "EOF while parsing an object at line 1 column 1",
        ),
        (
            4,
            6,
            Some(json!("{")),
            "EOF while parsing an object at line 1 column 1",
        ),
        (5, 7, None, "original runner error"),
    ] {
        let (result, paths, requests) =
            with_reply(true, 4, "head", &retained, Some((index, reply)));
        assert_eq!(result, Err(error.into()));
        assert_eq!(paths, expected[..known]);
        assert_eq!(requests, operations[..index]);
    }
    // Each of the four originals costs one byte. Stat and budget failure keep
    // the newly observed path, but must not request that original.
    for (budget, known) in [(0, 3), (1, 6), (2, 7), (3, 8)] {
        let (result, paths, requests) = execute(true, budget, "head", &retained);
        assert_eq!(
            result.unwrap_err(),
            "landed report exceeds the registered byte limit"
        );
        assert_eq!(paths, expected[..known]);
        let mut expected_requests = operations[..2 + budget as usize].to_vec();
        expected_requests[1]["limit"] = json!(budget);
        assert_eq!(requests, expected_requests);
    }
    for (missing, known, queries) in [(&report_path, 3, 2), (&launch, 8, 5)] {
        fs::remove_file(root.join(missing)).unwrap();
        let (result, paths, requests) = execute(true, 4, "head", &retained);
        assert!(result.unwrap_err().contains("No such file"), "{missing}");
        assert_eq!(paths, expected[..known]);
        assert_eq!(requests, operations[..queries]);
        fs::write(root.join(missing), b"x").unwrap();
    }
    // Different sizes distinguish using the previous reference's path to stat.
    fs::write(root.join(&stdout), b"123").unwrap();
    fs::write(root.join(&stderr), b"12").unwrap();
    let (result, paths, requests) = execute(true, 5, "head", &retained);
    assert_eq!(
        result.unwrap_err(),
        "landed report exceeds the registered byte limit"
    );
    assert_eq!(paths, expected[..7]);
    let mut expected_requests = operations[..4].to_vec();
    expected_requests[1]["limit"] = json!(5);
    assert_eq!(requests, expected_requests);
    fs::write(root.join(&stdout), b"x").unwrap();
    fs::write(root.join(&stderr), b"x").unwrap();
    let mut partial = retained.clone();
    let covered = format!("{state}/local/covered");
    fs::create_dir_all(root.join(state).join("local")).unwrap();
    fs::write(root.join(&covered), b"covered").unwrap();
    partial["publication"]["originals"] = json!([
        stdout,
        covered,
        stdout,
        format!("{state}/absent"),
        stderr,
        null
    ]);
    let (result, paths, requests) = execute(true, 4, "head", &partial);
    assert_eq!(
        result.unwrap_err(),
        format!("missing publication original: {state}/absent")
    );
    assert_eq!(paths, [&expected[..4], &expected[3..4]].concat());
    assert_eq!(requests, operations[..3]);
    let mut no_launch = retained.clone();
    no_launch["judge"]["launch_original"] = Value::Null;
    let (result, paths, requests) = execute(true, 4, "head", &no_launch);
    assert!(result.is_ok());
    assert_eq!(paths, expected[..7]);
    assert_eq!(requests, operations[..5]);
    let mut hidden = retained.clone();
    hidden["publication"]["originals"] = json!([format!("{state}/absent"), stdout]);
    let (result, paths, requests) = execute(true, 4, "head", &hidden);
    assert_eq!(
        result.unwrap_err(),
        format!("missing publication original: {state}/absent")
    );
    assert_eq!(paths, expected[..3]);
    assert_eq!(requests, operations[..3]);
    for (key, value) in [
        ("schema", json!("chrono-check-report/v1")),
        ("retained_report", json!("other")),
        ("response", Value::Null),
        ("publication", json!({"slot":"other"})),
    ] {
        // Later missing fields would raise a lookup error if read too soon.
        let mut report = retained.clone();
        report.as_object_mut().unwrap().remove("publication");
        if key == "schema" {
            report.as_object_mut().unwrap().remove("retained_report");
        }
        report[key] = value;
        let (result, paths, queries) = execute(true, 4, "head", &report);
        assert_eq!(result.unwrap_err(), "unexpected retained check publication");
        assert_eq!(paths, expected[..3]);
        assert_eq!(queries.len(), 3);
    }
    for key in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
        let mut report = retained.clone();
        report["judge"][key] = Value::Null;
        let (result, paths, queries) = execute(true, 4, "head", &report);
        assert_eq!(
            result.unwrap_err(),
            "retained process contains a second stream representation"
        );
        assert_eq!(paths, expected[..5]);
        assert_eq!(queries.len(), 3);
    }
    for (name, count) in [("stdout", 3), ("stderr", 4)] {
        for complete in [false, true] {
            let mut report = retained.clone();
            let judge = &mut report["judge"];
            judge[format!("{name}_complete")] = json!(complete);
            if complete {
                judge[format!("{name}_sha256")] = json!("different");
            } else {
                judge
                    .as_object_mut()
                    .unwrap()
                    .remove(&format!("{name}_sha256"));
            }
            let (result, paths, queries) = execute(true, 4, "head", &report);
            assert_eq!(
                result.unwrap_err(),
                format!("incomplete or mismatched judge {name}")
            );
            assert_eq!(paths, expected[..count + 2]);
            assert_eq!(queries.len(), count);
        }
    }
    symlink(root.join(&stdout), root.join(state).join("linked")).unwrap();
    for name in [
        format!("{state}/linked"),
        format!("{state}/../stdout"),
        format!("{state}/x*"),
        format!("{state}//stdout"),
    ] {
        let mut invalid = retained.clone();
        invalid["publication"]["originals"] = json!([name]);
        assert_eq!(
            execute(true, 4, "head", &invalid).0.unwrap_err(),
            format!("invalid landed check artifact path: {name}")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn invalid_profile_is_sent_to_the_runner_before_its_slot_and_deferred_path_error() {
    use chrono_ci::landed_report::collect;
    use serde_json::{Value, json};
    use std::{fs, path::PathBuf};

    let tmp = tempfile::tempdir().unwrap();
    fs::create_dir(tmp.path().join(".chrono-harness")).unwrap();
    let slot = ".chrono-harness/state/local/check.json";
    for profile in [
        Value::Null,
        json!(false),
        json!(0),
        json!(0.5),
        json!([]),
        json!({}),
    ] {
        fs::write(
            tmp.path().join(".chrono-harness/config.json"),
            json!({"canonical_check": {"profile": profile}}).to_string(),
        )
        .unwrap();
        for accepted in [false, true] {
            let mut paths = Vec::new();
            let mut calls = Vec::new();
            let result = collect(
                tmp.path(),
                "base",
                "head",
                &mut paths,
                |request| {
                    calls.push(request);
                    if accepted {
                        Ok(json!({"report_path": slot}))
                    } else {
                        Err("runner rejected path".into())
                    }
                },
                |_| panic!("selected an external config"),
            );
            assert_eq!(
                calls,
                vec![json!({"operation": "scoped-check-profile", "path": profile})]
            );
            if accepted {
                assert_eq!(result.unwrap_err(), "expected a JSON string");
                assert_eq!(paths, vec![PathBuf::from(".chrono-harness/state/local")]);
            } else {
                assert_eq!(result.unwrap_err(), "runner rejected path");
                assert!(paths.is_empty());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_settings_preserve_invalid_get_receivers_after_the_slot_is_known() {
    use chrono_ci::landed_report::collect;
    use serde_json::json;
    use std::{fs, path::PathBuf};

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join(".chrono-harness");
    fs::create_dir(&dir).unwrap();
    fs::write(
        dir.join("config.json"),
        r#"{"canonical_check":{"profile":"settings.json"}}"#,
    )
    .unwrap();
    for receiver in ["NaN", "[Infinity]", r#""\ud800""#, &"9".repeat(401)] {
        for policy in [
            receiver.to_owned(),
            format!(r#"{{"collection_limits":{receiver}}}"#),
        ] {
            fs::write(
                tmp.path().join("settings.json"),
                format!(r#"{{"policy":{policy}}}"#),
            )
            .unwrap();
            let mut paths = Vec::new();
            let mut calls = Vec::new();
            let result = collect(
                tmp.path(),
                "base",
                "head",
                &mut paths,
                |request| {
                    calls.push(request);
                    Ok(json!({"report_path": ".chrono-harness/state/local/check.json"}))
                },
                |_| panic!("selected an external config"),
            );
            assert_eq!(result.unwrap_err(), "invalid report byte limit", "{policy}");
            assert_eq!(paths, vec![PathBuf::from(".chrono-harness/state/local")]);
            assert_eq!(
                calls,
                vec![json!({"operation": "scoped-check-profile", "path": "settings.json"})]
            );
        }
    }
    for (policy, expected) in [
        (json!({}), Some(67108864u64)),
        (json!({"collection_limits":{}}), Some(67108864)),
        (json!({"collection_limits":{"report_bytes":0}}), Some(0)),
        (json!({"collection_limits":{"report_bytes":null}}), None),
    ] {
        fs::write(
            tmp.path().join("settings.json"),
            json!({"policy":policy}).to_string(),
        )
        .unwrap();
        let mut paths = Vec::new();
        let mut calls = Vec::new();
        let result = collect(
            tmp.path(),
            "base",
            "head",
            &mut paths,
            |request| {
                calls.push(request.clone());
                if request["operation"] == "scoped-check-profile" {
                    Ok(json!({"report_path":".chrono-harness/state/local/check.json"}))
                } else {
                    Err("slot read marker".into())
                }
            },
            |_| panic!("selected an external config"),
        );
        assert_eq!(paths, [PathBuf::from(".chrono-harness/state/local")]);
        assert_eq!(
            calls[0],
            json!({"operation":"scoped-check-profile","path":"settings.json"})
        );
        match expected {
            Some(limit) => {
                assert_eq!(result.unwrap_err(), "slot read marker");
                assert_eq!(calls.len(), 2);
                assert_eq!(
                    calls[1],
                    json!({"operation":"read-bounded-text","path":".chrono-harness/state/local/check.json","limit":limit})
                );
            }
            None => {
                assert_eq!(result.unwrap_err(), "invalid report byte limit");
                assert_eq!(calls.len(), 1);
            }
        }
    }
}

#[test]
fn landed_local_full_report_uses_selected_configuration_and_checks_original_verdict() {
    use chrono_ci::landed_report::collect;
    use serde_json::{Value, json};
    use std::{fs, os::unix::fs::symlink, path::PathBuf};

    let tmp = tempfile::tempdir().unwrap();
    use sha2::{Digest, Sha256};
    let root = tmp.path().canonicalize().unwrap();
    let host = ".chrono-harness/config.json";
    let state = ".chrono-harness/state";
    let slot = format!("{state}/report.json");
    let original = format!("{state}/run-fixture.json");
    let snapshot = format!("{state}/base-snapshot");
    fs::create_dir_all(root.join(&snapshot)).unwrap();
    fs::write(root.join(host), r#"{"schema":"chrono-git-configs/v2"}"#).unwrap();
    let binding = json!({"id":"cost","selector":"every-delta"});
    fs::write(
        root.join("judges.json"),
        json!({"schema_version":2,"judges":[binding]}).to_string(),
    )
    .unwrap();
    let selected = json!({"schema_version":5,"canonical_check":{"profile":host},"registries":{"judges":"judges.json"}});
    let report = json!({"schema_version":1,"scope":"configured-judges","base":"base","candidate":"candidate",
        "base_snapshot":root.join(&snapshot),"report_path":original,"status":"warn",
        "request":{"base":{"commit":"base","root":root.join(&snapshot)},"candidate":{"commit":"candidate"},
            "observations":{"report_path":original}},
        "preparation":{"request":{"source":"local"}},
        "publication":{"schema":"chrono-report-publication/v1","slot":slot,"snapshot_failure":null,
            "exit_code":0,"originals":[snapshot,snapshot]},
        "judges":[{"id":"cost","binding":binding,"state":"executed","request_id":"r","exit_code":0,
            "response":{"request_id":"r","judge_id":"cost","status":"warn"},
            "process":{"exit_code":0,"owned_work_joined":true,"failure":null}}]});
    let run = |report: &Value, matching: bool| {
        let raw = report.to_string();
        let mut paths = vec![];
        let result = collect(
            &root,
            "base",
            "candidate",
            &mut paths,
            |input| match input["operation"].as_str().unwrap() {
                "read-bounded-text" => {
                    assert_eq!(input["path"], slot);
                    assert_eq!(input["limit"], 64 << 20);
                    Ok(json!(raw))
                }
                "verify-original" => {
                    assert_eq!(input["original"]["path"], original);
                    assert_eq!(
                        input["original"]["sha256"],
                        Sha256::digest(raw.as_bytes())
                            .iter()
                            .map(|b| format!("{b:02x}"))
                            .collect::<String>()
                    );
                    if matching {
                        Ok(Value::Null)
                    } else {
                        Err("original mismatch".into())
                    }
                }
                _ => panic!("unexpected runner request {input}"),
            },
            |file| {
                assert_eq!(file, host);
                Ok(selected.clone())
            },
        );
        (result, paths)
    };
    let receipt_paths = [PathBuf::from(&slot), PathBuf::from(&original)];
    let (result, paths) = run(&report, true);
    assert!(result.is_ok(), "{result:?}");
    assert_eq!(
        paths,
        [
            receipt_paths.clone().as_slice(),
            &[PathBuf::from(&snapshot)]
        ]
        .concat()
    );
    let mut aliased = report.clone();
    aliased["report_path"] = json!(slot);
    aliased["request"]["observations"]["report_path"] = json!(slot);
    let (result, paths) = run(&aliased, true);
    assert_eq!(
        result.unwrap_err(),
        "expected a distinct retained full report"
    );
    assert_eq!(paths, receipt_paths[..1]);
    // The same legacy object is admissible as a host config but must preserve
    // the shared parser's original error when read as the judges registry.
    let legacy = r#"{"schema":"chrono-git-configs/v2","unused":NaN}"#;
    fs::write(root.join(host), legacy).unwrap();
    assert!(run(&report, true).0.is_ok());
    fs::write(root.join("judges.json"), legacy).unwrap();
    let (result, paths) = run(&report, true);
    assert_eq!(
        result.unwrap_err(),
        serde_json::from_str::<Value>(legacy)
            .unwrap_err()
            .to_string()
    );
    assert_eq!(
        paths,
        [receipt_paths.as_slice(), &[PathBuf::from(&snapshot)]].concat()
    );
    fs::write(root.join(host), r#"{"schema":"chrono-git-configs/v2"}"#).unwrap();
    fs::write(root.join("judges.json"), b"{").unwrap();
    let (result, paths) = run(&report, false);
    assert_eq!(result.unwrap_err(), "original mismatch");
    assert_eq!(paths, receipt_paths);
    fs::write(
        root.join("judges.json"),
        json!({"schema_version":2,"judges":[binding]}).to_string(),
    )
    .unwrap();
    let mut duplicate = report.clone();
    duplicate["judges"] = json!([report["judges"][0], report["judges"][0]]);
    assert_eq!(
        run(&duplicate, true).0.unwrap_err(),
        "full check does not confirm landed judge cost"
    );
    fs::write(
        root.join("judges.json"),
        json!({"schema_version":2,"judges":[binding, {"id":"other"}]}).to_string(),
    )
    .unwrap();
    assert_eq!(
        run(&report, true).0.unwrap_err(),
        "full check does not confirm the configured verdict"
    );
    fs::write(
        root.join("judges.json"),
        json!({"schema_version":2,"judges":[binding]}).to_string(),
    )
    .unwrap();
    let mut partial = report.clone();
    let extra = format!("{state}/extra");
    fs::write(root.join(&extra), b"extra").unwrap();
    partial["publication"]["originals"] =
        json!([snapshot, extra, snapshot, format!("{state}/absent"), null]);
    let (result, paths) = run(&partial, true);
    assert_eq!(
        result.unwrap_err(),
        format!("missing publication original: {state}/absent")
    );
    assert_eq!(
        paths,
        [
            PathBuf::from(&slot),
            PathBuf::from(&original),
            PathBuf::from(&snapshot),
            PathBuf::from(&extra)
        ]
    );
    for (pointer, replacement) in [
        ("/request/base/commit", json!("another")),
        ("/candidate", json!("another")),
        ("/publication/exit_code", json!(2)),
        ("/publication/snapshot_failure", json!("lost")),
        ("/judges/0/process/owned_work_joined", json!(false)),
        ("/judges/0/response/request_id", json!("other")),
        ("/judges/0/response/status", json!("fail")),
        ("/judges", json!([])),
        ("/status", json!("pass")),
    ] {
        let mut broken = report.clone();
        *broken.pointer_mut(pointer).unwrap() = replacement;
        assert!(run(&broken, true).0.is_err(), "{pointer}");
    }
    fs::write(root.join(&snapshot).join("inside"), b"original").unwrap();
    symlink("inside", root.join(&snapshot).join("alias")).unwrap();
    assert!(run(&report, true).0.is_ok());
    let nested = root.join(&snapshot).join("nested");
    fs::create_dir(&nested).unwrap();
    let outside = nested.join("outside");
    symlink(root.join(host), &outside).unwrap();
    let (result, paths) = run(&report, true);
    assert_eq!(
        result.unwrap_err(),
        format!(
            "unsupported published snapshot member: {}",
            outside.display()
        )
    );
    assert_eq!(paths, receipt_paths);
}

#[test]
fn python_child_error_quotes_nonprinting_unicode_in_command_arguments() {
    use chrono_ci::landed_report::child_diagnostic;

    for (runner, capability, expected_arguments) in [
        ("\u{1f} !~\u{7f}", "\u{80}é", r"['\x1f !~\x7f', '\x80é']"),
        (
            "λ\u{200b}\u{e000}\u{378}",
            "\u{a0}\u{f0000}",
            r"['λ\u200b\ue000\u0378', '\xa0\U000f0000']",
        ),
        (
            "unter'minated",
            "'both\"",
            r#"["unter'minated", '\'both"']"#,
        ),
        (
            "\0\u{b}\n\r\t\\",
            "\u{2028}\u{f0000}",
            r"['\x00\x0b\n\r\t\\', '\u2028\U000f0000']",
        ),
        ("", "", "['', '']"),
    ] {
        assert_eq!(
            child_diagnostic(runner, capability, 2, b"", b""),
            format!(
                "subprocess.CalledProcessError: Command '{expected_arguments}' returned non-zero exit status 2."
            )
        );
    }
    assert_eq!(
        child_diagnostic("runner", "capability", 2, b"a\xff", b"\xfe"),
        "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 1: invalid start byte"
    );
    assert_eq!(
        child_diagnostic("runner", "capability", 2, b"a", b"\xfe"),
        "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xfe in position 0: invalid start byte"
    );
}

#[test]
fn python_landing_command_reports_original_argument_file_and_document_errors() {
    use chrono_ci::landed_report::python_command;

    let child_error =
        chrono_ci::landed_report::child_diagnostic("runner", "retained-artifacts-v1", -6, b"", b"");
    assert_eq!(
        child_error,
        "subprocess.CalledProcessError: Command '[\'runner\', \'retained-artifacts-v1\']' died with <Signals.SIGABRT: 6>."
    );
    let unknown = chrono_ci::landed_report::child_diagnostic(
        "runner",
        "retained-artifacts-v1",
        i32::MIN,
        b"",
        b"",
    );
    assert_eq!(
        unknown,
        "subprocess.CalledProcessError: Command '[\'runner\', \'retained-artifacts-v1\']' died with unknown signal 2147483648."
    );
    assert_eq!(
        chrono_ci::landed_report::child_diagnostic(
            "runner",
            "retained-artifacts-v1",
            -i32::MAX,
            b"",
            b"",
        ),
        "subprocess.CalledProcessError: Command '[\'runner\', \'retained-artifacts-v1\']' died with unknown signal 2147483647."
    );

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let args = vec!["base".to_string(), "candidate".to_string()];
    for (count, message) in [
        (
            0,
            "landed_report() missing 2 required positional arguments: 'base' and 'candidate'",
        ),
        (
            1,
            "landed_report() missing 1 required positional argument: 'candidate'",
        ),
        (
            3,
            "landed_report() got multiple values for argument 'paths'",
        ),
    ] {
        assert_eq!(
            python_command(root, &vec![String::new(); count]),
            Err(format!("TypeError: {message}"))
        );
    }
    let host = ".chrono-harness/config.json";
    assert_eq!(
        python_command(root, &args),
        Err(format!(
            "FileNotFoundError: [Errno 2] No such file or directory: '{host}'"
        ))
    );
    std::fs::create_dir(root.join(".chrono-harness")).unwrap();
    std::fs::write(root.join(host), b"{").unwrap();
    assert_eq!(
        python_command(root, &args),
        Err("json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)".into())
    );
    for (bytes, expected) in [
        (
            &[0xff, 0xfe, 0x7b, 0, 0xff][..],
            "'utf-16-le' codec can't decode byte 0xff in position 4: truncated data",
        ),
        (
            &[0, 0, 0xfe, 0xff, 0, 0, 0, 0x7b, 0xaa, 0xbb][..],
            "'utf-32-be' codec can't decode bytes in position 8-9: truncated data",
        ),
        (
            &[0x7b, 0, 0, 0, 0xff, 0, 0, 1, 0xff][..],
            "'utf-32-le' codec can't decode bytes in position 4-7: code point not in range(0x110000)",
        ),
    ] {
        std::fs::write(root.join(host), bytes).unwrap();
        assert_eq!(
            python_command(root, &args),
            Err(format!("UnicodeDecodeError: {expected}"))
        );
    }
    let doc = r#"{"中🌱": 1}"#;
    for little in [true, false] {
        let utf16: Vec<_> = doc
            .encode_utf16()
            .flat_map(|unit| {
                if little {
                    unit.to_le_bytes()
                } else {
                    unit.to_be_bytes()
                }
            })
            .collect();
        let utf32: Vec<_> = doc
            .chars()
            .flat_map(|c| {
                if little {
                    (c as u32).to_le_bytes()
                } else {
                    (c as u32).to_be_bytes()
                }
            })
            .collect();
        let utf16_bom = if little {
            u16::to_le_bytes(0xfeff)
        } else {
            u16::to_be_bytes(0xfeff)
        };
        let utf32_bom = if little {
            u32::to_le_bytes(0xfeff)
        } else {
            u32::to_be_bytes(0xfeff)
        };
        for (bom, body) in [
            (utf16_bom.as_slice(), utf16.as_slice()),
            (utf32_bom.as_slice(), utf32.as_slice()),
        ] {
            for prefix in [&[][..], bom] {
                std::fs::write(root.join(host), [prefix, body].concat()).unwrap();
                assert_eq!(
                    python_command(root, &args),
                    Err("KeyError: 'canonical_check'".into())
                );
            }
        }
    }
    for (document, diagnostic) in [
        (
            format!("{}0{}", "[".repeat(130), "]".repeat(130)),
            "TypeError: list indices must be integers or slices, not str",
        ),
        (
            "9".repeat(401),
            "TypeError: 'int' object is not subscriptable",
        ),
        (r#"{"x":NaN}"#.into(), "KeyError: 'canonical_check'"),
        (r#"{"x":"\ud800"}"#.into(), "KeyError: 'canonical_check'"),
        (
            r#"{"x":{"canonical_check":[]},"y":[NaN]}"#.into(),
            "KeyError: 'canonical_check'",
        ),
        (
            r#"{"canonical_check":false,"x":"\ud800","canonical\u005fcheck":{"x":Infinity}}"#
                .into(),
            "KeyError: 'profile'",
        ),
        (
            r#"{"unused":NaN,"canonical_check":-0}"#.into(),
            "TypeError: 'int' object is not subscriptable",
        ),
    ] {
        std::fs::write(root.join(host), document).unwrap();
        assert_eq!(python_command(root, &args), Err(diagnostic.into()));
    }
    for (invalid, diagnostic) in [
        (
            "[\"é\\q\"]",
            "json.decoder.JSONDecodeError: Invalid \\escape: line 1 column 4 (char 3)",
        ),
        (
            "[\"\\u0Zfa\"]",
            "json.decoder.JSONDecodeError: Invalid \\uXXXX escape: line 1 column 4 (char 3)",
        ),
        (
            "[ \"abc\\",
            "json.decoder.JSONDecodeError: Unterminated string starting at: line 1 column 3 (char 2)",
        ),
        (
            "[\"x\n\"]",
            "json.decoder.JSONDecodeError: Invalid control character at: line 1 column 4 (char 3)",
        ),
        (
            "[\"\\\"\",!]",
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 7 (char 6)",
        ),
        (
            "[\"\\udDDD\",!]",
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 11 (char 10)",
        ),
        (
            "[trueX]",
            "json.decoder.JSONDecodeError: Expecting ',' delimiter: line 1 column 6 (char 5)",
        ),
        (
            "[-Infinity!]",
            "json.decoder.JSONDecodeError: Expecting ',' delimiter: line 1 column 11 (char 10)",
        ),
        (
            "[nul]",
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 2 (char 1)",
        ),
        (
            "[{\"a\":[{\"k\":null},false]},]",
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 27 (char 26)",
        ),
        (
            "{\"a\" 1}",
            "json.decoder.JSONDecodeError: Expecting ':' delimiter: line 1 column 6 (char 5)",
        ),
        (
            "[[],{\"a\":{}},42 {}]",
            "json.decoder.JSONDecodeError: Expecting ',' delimiter: line 1 column 17 (char 16)",
        ),
        (
            "{\"a\":[1,2}",
            "json.decoder.JSONDecodeError: Expecting ',' delimiter: line 1 column 10 (char 9)",
        ),
        (
            " {} \n [] ",
            "json.decoder.JSONDecodeError: Extra data: line 2 column 2 (char 6)",
        ),
        (
            "[ { },[ ],\n {\"é\":1, x:0}]",
            "json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 2 column 10 (char 20)",
        ),
        ("null", "TypeError: 'NoneType' object is not subscriptable"),
        ("42", "TypeError: 'int' object is not subscriptable"),
        ("NaN", "TypeError: 'float' object is not subscriptable"),
        ("false", "TypeError: 'bool' object is not subscriptable"),
        ("1.75", "TypeError: 'float' object is not subscriptable"),
        (
            "[]",
            "TypeError: list indices must be integers or slices, not str",
        ),
        (
            "[1,]",
            "json.decoder.JSONDecodeError: Expecting value: line 1 column 4 (char 3)",
        ),
        (
            "{\"é\":1,\n \"x\":?}",
            "json.decoder.JSONDecodeError: Expecting value: line 2 column 6 (char 13)",
        ),
        ("-0", "TypeError: 'int' object is not subscriptable"),
        (
            r#"{"canonical_check":18446744073709551616}"#,
            "TypeError: 'int' object is not subscriptable",
        ),
        (
            r#"{"canonical_check":-Infinity}"#,
            "TypeError: 'float' object is not subscriptable",
        ),
        (
            r#"{"canonical_check":[NaN]}"#,
            "TypeError: list indices must be integers or slices, not str",
        ),
        (
            "{\"canonical_check\": null}",
            "TypeError: 'NoneType' object is not subscriptable",
        ),
    ] {
        std::fs::write(root.join(host), invalid).unwrap();
        assert_eq!(
            python_command(root, &args),
            Err(diagnostic.into()),
            "{invalid}"
        );
    }
    std::fs::write(root.join(host), b"{}").unwrap();
    assert_eq!(
        python_command(root, &args),
        Err("KeyError: 'canonical_check'".into())
    );
}

#[test]
fn traced_configuration_honors_the_cpython39_recursion_boundary() {
    use chrono_ci::landed_report::traced_python_command;
    let dir = tempfile::tempdir().unwrap();
    let harness = dir.path().join(".chrono-harness");
    std::fs::create_dir(&harness).unwrap();
    let args = [
        "copier",
        "landed_report.py",
        "no-pathlib.py",
        "3.9.6",
        "0/0/128",
        "no-os.py",
        "plain",
        "base",
        "candidate",
    ]
    .map(str::to_owned);
    let check = |input: &str| {
        std::fs::write(harness.join("config.json"), input).unwrap();
        traced_python_command(dir.path(), &args).unwrap_err()
    };
    let array = |n| format!("{}0{}", "[".repeat(n), "]".repeat(n));
    assert!(
        check(&array(122)).ends_with("TypeError: list indices must be integers or slices, not str")
    );
    let array_error = "RecursionError: maximum recursion depth exceeded while decoding a JSON array from a unicode string";
    assert!(check(&array(123)).ends_with(array_error));
    assert!(check(&format!("{}[]{}", "[".repeat(122), "]".repeat(122))).ends_with(array_error));
    assert!(check(&format!("{}{{}}{}", "[".repeat(122), "]".repeat(122))).ends_with(
        "RecursionError: maximum recursion depth exceeded while decoding a JSON object from a unicode string"
    ));
    assert!(check(&format!("[?,{}]", array(123))).contains("Expecting value"));
}

#[test]
fn traced_report_attributes_arity_to_each_historical_launcher() {
    use chrono_ci::landed_report::traced_python_command;
    let root = tempfile::tempdir().unwrap();
    for (origin, line) in [("copier", 113), ("registration", 95)] {
        let args = [
            origin,
            "/place with spaces/runner.py",
            "/unused",
            "3.9.6",
            "1",
            "unused-os.py",
            "plain",
        ]
        .map(str::to_owned);
        let expected = format!(
            "Traceback (most recent call last):\n  File \"/place with spaces/runner.py\", line {line}, in <module>\n    landed_report(*sys.argv[1:], paths=paths)\nTypeError: landed_report() missing 2 required positional arguments: 'base' and 'candidate'"
        );
        assert_eq!(traced_python_command(root.path(), &args), Err(expected));
        let mut colored = args;
        colored[3] = "3.14.3".into();
        colored[6] = "color".into();
        let error = traced_python_command(root.path(), &colored).unwrap_err();
        assert!(error.contains("\x1b[35m\"/place with spaces/runner.py\"\x1b[0m"));
        assert!(
            error.contains(
                "\x1b[31mlanded_report\x1b[0m\x1b[1;31m(*sys.argv[1:], paths=paths)\x1b[0m"
            )
        );
        assert!(error.contains(
            "\n    \x1b[31m~~~~~~~~~~~~~\x1b[0m\x1b[1;31m^^^^^^^^^^^^^^^^^^^^^^^^^^^^\x1b[0m\n"
        ));
        assert!(error.contains("\x1b[1;35mTypeError\x1b[0m: \x1b[35m"));
    }
}

#[test]
fn landed_report_rejects_cli_metadata_in_observed_order() {
    use chrono_ci::landed_report::{command, traced_python_command};
    let root = tempfile::tempdir().unwrap();
    for (settings, expected) in [
        ("1/bad/no/extra", "invalid Python integer limit"),
        ("1/640/no/extra", "invalid Python recursion limit"),
        ("1/640/128/extra", "invalid Python diagnostic settings"),
    ] {
        let args = [
            "registration",
            "reader.py",
            "pathlib.py",
            "3.9.6",
            settings,
            "os.py",
            "plain",
            "base",
            "candidate",
        ]
        .map(str::to_owned);
        assert_eq!(
            traced_python_command(root.path(), &args),
            Err(expected.into())
        );
    }
    let args = [
        "landed-report",
        "base",
        "candidate",
        "--runnerr",
        "runner",
        "--upload-prefix",
        "../*",
    ]
    .map(str::to_owned);
    assert_eq!(
        command(&args[..6]),
        Err("usage: landed-report BASE CANDIDATE --runner PATH --upload-prefix DIR".into())
    );
    assert_eq!(
        command(&args),
        Err("expected --runner PATH --upload-prefix DIR".into())
    );
    let mut args = args;
    args[3] = "--runner".into();
    assert_eq!(
        command(&args),
        Err("invalid relative path: \"../*\"".into())
    );
    args[6] = "relative/*".into();
    assert_eq!(
        command(&args),
        Err("invalid landed report upload prefix".into())
    );
}

#[test]
fn traced_json_selects_the_first_statement_in_the_named_function() {
    use chrono_ci::landed_report::traced_python_command;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::create_dir(root.join("json")).unwrap();
    fs::write(root.join(".chrono-harness/config.json"), b"{} {}").unwrap();
    let init = root.join("json/__init__.py");
    let decoder = root.join("json/decoder.py");
    fs::write(
        &init,
        concat!(
            "def decoy(s):\n",
            "    return _default_decoder.decode(s)\n",
            "def loads(s):\n",
            "    return _default_decoder.decode(s)\n",
            "    return _default_decoder.decode(s)\n",
        ),
    )
    .unwrap();
    fs::write(
        &decoder,
        concat!(
            "def decode(s):\n",
            "    raise JSONDecodeError(\"Extra data\", s, end)\n",
            "def raw_decode(s):\n",
            "    obj, end = self.scan_once(s, idx)\n",
        ),
    )
    .unwrap();
    let pathlib = root.join("pathlib.py");
    let args = [
        "registration",
        "/fixed/reader.py",
        pathlib.to_str().unwrap(),
        "3.9.6",
        "0",
        "/unused/os.py",
        "plain",
        "base",
        "candidate",
    ]
    .map(str::to_owned);
    let diagnostic = "json.decoder.JSONDecodeError: Extra data: line 1 column 4 (char 3)";
    let trace = traced_python_command(root, &args).unwrap_err();
    assert!(trace.contains(&format!(
        "  File \"{}\", line 4, in loads\n    return _default_decoder.decode(s)\n  File \"{}\", line 2, in decode\n",
        init.display(), decoder.display()
    )), "{trace}");
    assert!(!trace.contains("in raw_decode"));
    assert!(trace.ends_with(diagnostic), "{trace}");
    fs::write(
        &init,
        b"def malformed\ndef loads(s):\n    return _default_decoder.decode(s)\n",
    )
    .unwrap();
    assert_eq!(traced_python_command(root, &args), Err(diagnostic.into()));
}

#[test]
fn traced_report_enforces_the_interpreters_selected_integer_digit_limit() {
    use chrono_ci::landed_report::traced_python_command;
    let root = tempfile::tempdir().unwrap();
    let config = root.path().join(".chrono-harness/config.json");
    std::fs::create_dir(config.parent().unwrap()).unwrap();
    let digits = "9".repeat(641);
    for (metadata, document, expected) in [
        ("1/640", format!("-{digits}"), "value has 641 digits"),
        (
            "1/640",
            format!(r#"{{"unused":{digits}}}"#),
            "value has 641 digits",
        ),
        (
            "1/0",
            digits.clone(),
            "TypeError: 'int' object is not subscriptable",
        ),
        (
            "1/640",
            digits[..640].to_owned(),
            "TypeError: 'int' object is not subscriptable",
        ),
        (
            "1/640",
            format!("{digits}.0"),
            "TypeError: 'float' object is not subscriptable",
        ),
        ("1/640", format!("[!,{digits}]"), "Expecting value"),
    ] {
        std::fs::write(&config, document).unwrap();
        let args = [
            "copier",
            "/test/landed_report.py",
            "/unused/pathlib.py",
            "3.12.16",
            metadata,
            "/unused/os.py",
            "plain",
            "base",
            "candidate",
        ]
        .map(str::to_owned);
        let error = traced_python_command(root.path(), &args).unwrap_err();
        assert!(error.contains(expected), "{error:?}");
    }
}

#[test]
fn traced_report_uses_the_failing_profile_lookup_and_interpreter_message() {
    use chrono_ci::landed_report::traced_python_command;
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path().join(".chrono-harness");
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join("config.json"), r#"{"canonical_check":"bad"}"#).unwrap();
    for (version, suffix) in [("3.9.6", ""), ("3.12.16", ", not 'str'")] {
        let args = [
            "registration",
            "/fixed/reader.py",
            "/unused/pathlib.py",
            version,
            "0",
            "/unused/os.py",
            "plain",
            "base",
            "candidate",
        ]
        .map(str::to_owned);
        assert_eq!(
            traced_python_command(temp.path(), &args),
            Err(format!(
                "Traceback (most recent call last):\n  File \"/fixed/reader.py\", line 95, in <module>\n    landed_report(*sys.argv[1:], paths=paths)\n  File \"/fixed/reader.py\", line 32, in landed_report\n    profile_path = host[\"canonical_check\"][\"profile\"]\nTypeError: string indices must be integers{suffix}"
            ))
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_head_publication_uses_native_push_for_pr_admission() {
    use chrono_ci::full::OriginObservation;
    use chrono_ci::units::BranchSource;
    use serde_json::{Value, json};
    let oid = |n: &str| n.repeat(40);
    let published = "2026-12-12T19:23:16Z";
    let submitted = "2026-12-14T15:29:51Z";
    let observed = "2026-12-14T15:29:58Z";
    let birth = json!({"id":10,"ref":"refs/heads/feat/proof","activity_type":"branch_creation",
        "timestamp":published,"before":oid("0"),"after":oid("1")});
    let pushed = json!({"id":11,"ref":"refs/heads/feat/proof","activity_type":"push",
        "timestamp":submitted,"before":oid("1"),"after":oid("2")});
    let initial: OriginObservation = serde_json::from_value(json!({
        "observed_at":observed,"origin":{"branch_ref":"feat/proof","branch_started_at":published,
        "fork_point":oid("a"),"source_head":oid("1"),"run_kind":"integration",
        "source_context_sha256":"0".repeat(64),
        "publication":{"repository":"org/repo","target_repository":"org/repo",
        "source_ref":"feat/proof","target_ref":"main","publication_activity":10,
        "first_remote_commit":oid("1"),"published_at":published,"target_activity":9,"target_commit":oid("a")}}
    })).unwrap();
    let source: Option<BranchSource> =
        serde_json::from_value(json!("github-fixed-head-publication")).unwrap();
    let resolve = |pages: Value| {
        let mut round = initial.clone();
        let mut requests = 0;
        let updates = round.bind_source_history(source, &oid("a"), &oid("2"), true, |args| {
            requests += 1;
            assert_eq!(
                args,
                [
                    "api",
                    "--method",
                    "GET",
                    "repos/org/repo/activity",
                    "-f",
                    "ref=refs/heads/feat/proof",
                    "-f",
                    "direction=desc",
                    "-f",
                    "per_page=100",
                    "--paginate",
                    "--slurp"
                ]
            );
            Ok(serde_json::to_vec(&pages).unwrap())
        })?;
        assert_eq!(requests, 1);
        Ok::<_, String>((round, updates))
    };
    let (round, updates) = resolve(json!([[pushed], [birth]])).unwrap();
    assert_eq!(updates, vec![pushed.clone(), birth.clone()]);
    let origin = &round.origin;
    let publication = serde_json::to_value(&origin.publication).unwrap();
    assert_eq!(
        publication["head_publication"],
        json!({"head":oid("2"),"activity":11,"published_at":submitted})
    );
    assert_eq!(publication["published_at"], published);
    assert_eq!(origin.branch_started_at, published);
    assert_eq!(origin.source_head, oid("1"));
    assert_ne!(
        origin.source_context_sha256,
        initial.origin.source_context_sha256
    );
    assert_eq!(
        origin.source_context_sha256,
        chrono_ci::value_digest(&publication).unwrap()
    );
    let mut at_limit = pushed.clone();
    at_limit["timestamp"] = json!(observed);
    let mut same = birth.clone();
    same["timestamp"] = json!(submitted);
    let (edge, rows) = resolve(json!([[], [at_limit], [birth, null], null])).unwrap();
    assert_eq!(rows, vec![at_limit.clone(), birth.clone()]);
    assert_eq!(
        edge.origin
            .publication
            .unwrap()
            .head_publication
            .unwrap()
            .published_at,
        observed
    );
    assert_eq!(
        resolve(json!([[pushed], [same]])).unwrap_err(),
        "source activity does not end at its recorded creation"
    );
    for kind in ["pr_merge", "merge_queue_merge"] {
        let mut other = pushed.clone();
        other["activity_type"] = json!(kind);
        assert_eq!(
            resolve(json!([[other], [birth]])).unwrap_err(),
            "missing or ambiguous fixed head push"
        );
        assert_eq!(
            resolve(json!([[other], null])).unwrap_err(),
            "invalid branch activity page"
        );
    }
    let mut forced = pushed.clone();
    forced["activity_type"] = json!("force_push");
    let mut retry = initial.clone();
    let check = |round: &mut OriginObservation, pages: Value| {
        let mut calls = 0;
        let out = round.bind_source_history(source, &oid("a"), &oid("2"), false, |args| {
            calls += 1;
            assert_eq!(
                args,
                [
                    "api",
                    "--method",
                    "GET",
                    "repos/org/repo/activity",
                    "-f",
                    "ref=refs/heads/feat/proof",
                    "-f",
                    "direction=desc",
                    "-f",
                    "per_page=100",
                    "--paginate",
                    "--slurp"
                ]
            );
            Ok(serde_json::to_vec(&pages).unwrap())
        });
        assert_eq!(calls, 1);
        out
    };
    assert_eq!(
        check(&mut retry, json!([[pushed, birth]])).unwrap_err(),
        "source activity does not end at its recorded creation"
    );
    assert_eq!(retry, initial);
    assert_eq!(
        check(&mut retry, json!([[forced], [], [birth]])).unwrap(),
        vec![forced.clone(), birth.clone()]
    );
    assert_eq!(retry, round);
    assert_eq!(
        retry
            .bind_source_history(None, &oid("a"), &oid("2"), true, |_| panic!(
                "stale publication queried"
            ))
            .unwrap_err(),
        "unexpected fixed head publication"
    );
    assert_eq!(retry, round);
    let mut missing = initial.clone();
    missing.origin.publication = None;
    assert_eq!(
        missing
            .bind_source_history(source, &oid("a"), &oid("2"), false, |_| panic!(
                "missing publication queried"
            ))
            .unwrap_err(),
        "missing PR publication"
    );
    let mut denied = initial.clone();
    assert_eq!(
        denied
            .bind_source_history(source, &oid("a"), &oid("2"), true, |_| Err(
                "activity unavailable".to_string()
            ))
            .unwrap_err(),
        "activity unavailable"
    );
    assert_eq!(denied, initial);
    for (mode, repo, base, head) in [
        (
            Some(BranchSource::GithubBranchPublication),
            "org/repo",
            "a",
            "2",
        ),
        (source, "org/fork", "a", "2"),
        (source, "org/repo", "b", "2"),
        (source, "org/repo", "a", "1"),
    ] {
        let mut round = initial.clone();
        round.origin.publication.as_mut().unwrap().repository = repo.into();
        assert!(
            round
                .bind_source_history(mode, &oid(base), &oid(head), true, |_| panic!(
                    "unexpected lookup"
                ))
                .unwrap()
                .is_empty()
        );
        assert!(round.origin.publication.unwrap().head_publication.is_none());
    }
    let mut stale = pushed.clone();
    stale["timestamp"] = json!("2026-12-12T19:25:00Z");
    let (old, _) = resolve(json!([[stale, birth]])).unwrap();
    assert_eq!(
        old.origin
            .publication
            .unwrap()
            .head_publication
            .unwrap()
            .published_at,
        "2026-12-12T19:25:00Z"
    );
    for (field, value) in [
        ("after", json!(oid("3"))),
        ("before", json!(oid("3"))),
        ("id", json!(10)),
        ("timestamp", json!("2026-12-14T15:29:59Z")),
        ("timestamp", json!("2026-12-12T19:23:15Z")),
        ("ref", json!("refs/heads/other")),
        ("activity_type", json!("branch_deletion")),
    ] {
        let mut bad = pushed.clone();
        bad[field] = value;
        assert!(resolve(json!([[bad, birth]])).is_err(), "{field}");
    }
    let mut back = pushed.clone();
    back["before"] = json!(oid("2"));
    back["after"] = json!(oid("1"));
    back["id"] = json!(12);
    back["activity_type"] = json!("force_push");
    let mut repeat = pushed.clone();
    repeat["id"] = json!(13);
    assert!(resolve(json!([[repeat, back, pushed, birth]])).is_err());
    assert_eq!(
        resolve(json!([[repeat, back], [pushed, birth]])).unwrap_err(),
        "missing or ambiguous fixed head push"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rewritten_branch_requires_native_creation_and_every_intervening_source_update() {
    use chrono_ci::full::{GithubBranchPublication, publication_updates};
    use serde_json::{Value, json};
    let oid = |n: &str| n.repeat(40);
    let birth: GithubBranchPublication = serde_json::from_value(json!({
        "repository":"org/repo","target_repository":"org/repo","source_ref":"bot/dep","target_ref":"dev",
        "publication_activity":10,"first_remote_commit":oid("1"),"published_at":"2026-12-11T12:00:00Z",
        "target_activity":9,"target_commit":oid("a")
    })).unwrap();
    let row = |id: i32, kind: &str, before: &str, after: &str, minute: i32| {
        json!({"id":id,"ref":"refs/heads/bot/dep","activity_type":kind,"timestamp":format!("2026-12-11T12:{minute:02}:00Z"),
          "before":oid(before),"after":oid(after)})
    };
    let created = row(10, "branch_creation", "0", "1", 0);
    let rewrite = row(11, "force_push", "1", "2", 1);
    let pushed = row(12, "push", "2", "3", 2);
    let later = row(13, "push", "3", "4", 4);
    let accept =
        |pages: Value| publication_updates(&birth, &oid("3"), "2026-12-11T12:03:00Z", &pages, true);
    let receipt = accept(json!([[later, pushed], [rewrite, created]])).unwrap();
    assert_eq!(
        receipt,
        vec![pushed.clone(), rewrite.clone(), created.clone()]
    );
    assert_eq!(accept(json!([receipt])).unwrap(), receipt);
    let mut same = rewrite.clone();
    same["timestamp"] = pushed["timestamp"].clone();
    let mut extra = pushed.clone();
    extra["unused"] = json!("external");
    let keep = accept(json!([[], [extra], [], [same], [created], false])).unwrap();
    assert_eq!(keep, vec![pushed.clone(), same.clone(), created.clone()]);
    let mut repeated = pushed.clone();
    repeated["timestamp"] = later["timestamp"].clone();
    assert_eq!(
        accept(json!([[repeated], [pushed, rewrite, created]])).unwrap(),
        receipt
    );
    assert_eq!(
        accept(json!([[pushed], [later], null])).unwrap_err(),
        "source activity is not in descending time order"
    );
    let mut invalid = later.clone();
    invalid["id"] = json!(0);
    assert_eq!(
        accept(json!([[pushed], [invalid], null])).unwrap_err(),
        "GitHub branch activity identity mismatch"
    );
    let mut gap = rewrite.clone();
    gap["before"] = Value::Null;
    assert_eq!(
        accept(json!([[pushed], [gap], null])).unwrap_err(),
        "missing source update before commit"
    );
    gap["id"] = pushed["id"].clone();
    assert_eq!(
        accept(json!([[pushed], [gap], null])).unwrap_err(),
        "source activity chain is ambiguous or discontinuous"
    );
    assert_eq!(
        accept(json!([[pushed], [rewrite], []])).unwrap_err(),
        "source activity does not reach its recorded creation"
    );
    assert_eq!(
        accept(json!(null)).unwrap_err(),
        "invalid branch activity pages"
    );
    assert_eq!(
        accept(json!([[pushed], [], null])).unwrap_err(),
        "invalid branch activity page"
    );
    let mut ordinary = rewrite.clone();
    ordinary["activity_type"] = json!("merge_queue_merge");
    assert_eq!(
        publication_updates(
            &birth,
            &oid("3"),
            "2026-12-11T12:02:00Z",
            &json!([[pushed], [ordinary, created]]),
            false
        )
        .unwrap(),
        vec![pushed.clone(), ordinary, created.clone()]
    );
    let mut wrong_ref = rewrite.clone();
    wrong_ref["ref"] = json!("refs/heads/other");
    for bad in [
        json!([[pushed, created]]),
        json!([[pushed, rewrite]]),
        json!([[pushed, wrong_ref, created]]),
        json!([[rewrite, pushed, created]]),
        json!([[pushed, row(11, "push", "1", "2", 1), created]]),
        json!([[pushed, row(11, "branch_deletion", "1", "2", 1), created]]),
        json!([[pushed, row(12, "force_push", "1", "2", 1), created]]),
        json!([[pushed, rewrite, row(20, "branch_creation", "0", "1", 0)]]),
    ] {
        assert!(accept(bad).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_jobs_report_every_name_once_after_required_and_prerequisite_rows() {
    use serde_json::json;
    let policy = json!({"detector":"route","identity_output":"task","required":["verify"],
        "prerequisites":{"prepare":{"unit":"a","outputs":{"ready":"yes"}}}})
    .to_string();
    let mut jobs = json!({"route":{"result":"success"},"verify":{"result":"success"},
        "prepare":{"result":"success","outputs":{"ready":"yes"}},
        "a":{"result":"success","outputs":{"task":"a"}}, "m":{"result":"skipped"}});
    let check = |jobs: &serde_json::Value, selection: &str, code: u8, suffix: &str| {
        let (actual, output) =
            chrono_ci::selected_jobs::evaluate(&policy, &jobs.to_string(), Some(selection))
                .unwrap();
        assert_eq!(actual, code, "{output}");
        let prefix = concat!(
            "CI_REQUIRED unit=verify hit=true result=success outputs_match=true\n",
            "CI_REQUIRED unit=prepare hit=true result=success outputs_match=true\n",
            "CI_REQUIRED unit=a hit=true result=success outputs_match=true\n",
            "CI_REQUIRED unit=m hit=false result=skipped outputs_match=false\n",
        );
        assert_eq!(output, format!("{prefix}{suffix}"));
    };
    let selected = r#"{"z":true,"m":false,"a":true}"#;
    check(
        &jobs,
        selected,
        1,
        "CI_REQUIRED_RED unit=z hit=true result=missing outputs_match=false\n",
    );
    check(
        &jobs,
        r#"{"a":true,"z":false,"m":false}"#,
        1,
        "CI_REQUIRED_RED unit=z hit=false result=missing outputs_match=false\n",
    );
    jobs["z"] = json!({"result":"success","outputs":{"task":"z"}});
    check(
        &jobs,
        selected,
        0,
        "CI_REQUIRED unit=z hit=true result=success outputs_match=true\n",
    );
    check(
        &jobs,
        r#"{"a":true,"m":false}"#,
        1,
        "CI_REQUIRED_RED unit=z hit=missing result=success outputs_match=true\n",
    );
    jobs["z"]["outputs"]["task"] = json!("a");
    check(
        &jobs,
        selected,
        1,
        "CI_REQUIRED_RED unit=z hit=true result=success outputs_match=false\n",
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn each_prerequisite_uses_its_own_unit_and_precedes_all_selectable_rows() {
    use serde_json::json;
    let policy = json!({"detector":"route","identity_output":"unit","prerequisites":{
        "pack":{"unit":"docs","outputs":{"key":"signed"}},
        "extract":{"unit":"code","outputs":{}}
    }});
    let plan = r#"{"code":false,"docs":true}"#;
    let mut needs = json!({
        "route":{"result":"success"}, "extract":{"result":"skipped"},
        "code":{"result":"skipped"}, "docs":{"result":"success","outputs":{"unit":"docs"}}
    });
    let check = |jobs: &serde_json::Value, code, second: &str| {
        let (actual, output) =
            chrono_ci::selected_jobs::evaluate(&policy.to_string(), &jobs.to_string(), Some(plan))
                .unwrap();
        assert_eq!(actual, code, "{output}");
        assert_eq!(
            output,
            format!(
                "CI_REQUIRED unit=extract hit=false result=skipped outputs_match=true\n\
             {second}\n\
             CI_REQUIRED unit=code hit=false result=skipped outputs_match=false\n\
             CI_REQUIRED unit=docs hit=true result=success outputs_match=true\n"
            )
        );
    };
    check(
        &needs,
        1,
        "CI_REQUIRED_RED unit=pack hit=true result=missing outputs_match=false",
    );
    needs["pack"] = json!({"result":"success","outputs":{"key":"signed"}});
    check(
        &needs,
        0,
        "CI_REQUIRED unit=pack hit=true result=success outputs_match=true",
    );
    needs["pack"]["outputs"]["key"] = json!("signed ");
    check(
        &needs,
        1,
        "CI_REQUIRED_RED unit=pack hit=true result=success outputs_match=false",
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn every_required_job_must_succeed_even_if_no_units_are_selected() {
    use serde_json::json;
    let policy =
        json!({"detector":"route", "identity_output":"unit", "required":["verify","alpha"]})
            .to_string();
    let mut needs = json!({"route":{"result":"success"}, "alpha":{"result":"success"},
        "docs":{"result":"skipped"}});
    let run = |jobs: &serde_json::Value, selection: &str| {
        chrono_ci::selected_jobs::evaluate(&policy, &jobs.to_string(), Some(selection))
    };
    let skipped = r#"{"docs":false}"#;
    let (code, output) = run(&needs, skipped).unwrap();
    assert_eq!(code, 1, "{output}");
    assert_eq!(
        output,
        concat!(
            "CI_REQUIRED unit=alpha hit=true result=success outputs_match=true\n",
            "CI_REQUIRED_RED unit=verify hit=true result=missing outputs_match=true\n",
            "CI_REQUIRED unit=docs hit=false result=skipped outputs_match=false\n",
        )
    );
    needs["verify"] = json!({"result":"success"});
    assert_eq!(run(&needs, skipped).unwrap().0, 0);
    needs["alpha"]["result"] = json!("failure");
    assert_eq!(
        run(&needs, skipped).unwrap(),
        (
            1,
            concat!(
                "CI_REQUIRED_RED unit=alpha hit=true result=failure outputs_match=true\n",
                "CI_REQUIRED unit=verify hit=true result=success outputs_match=true\n",
                "CI_REQUIRED unit=docs hit=false result=skipped outputs_match=false\n",
            )
            .to_string()
        )
    );
    assert_eq!(
        run(&needs, r#"{"docs":false,"verify":false}"#).unwrap_err(),
        "unconditional job verify is also a selectable unit"
    );
    assert_eq!(
        run(&needs, r#"{"verify":true,"docs":false,"alpha":false}"#).unwrap_err(),
        "unconditional job alpha is also a selectable unit"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn policy_reports_the_first_invalid_declaration_before_decoding_jobs() {
    use chrono_ci::selected_jobs::evaluate;
    use serde_json::json;
    let mut policy = json!({"detector":"route","identity_output":"",
        "required":["zeta","alpha"], "excluded":["zeta","alpha"],
        "prerequisites":{"pack":{"unit":"route","outputs":{}},
                         "extract":{"unit":"code","outputs":{}}}});
    let error = |p: &serde_json::Value| evaluate(&p.to_string(), "{", None).unwrap_err();
    assert_eq!(
        error(&policy),
        "invalid detector or identity output in job policy"
    );
    policy["identity_output"] = json!("unit");
    assert_eq!(error(&policy), "invalid unconditional job alpha");
    policy["required"] = json!([]);
    assert_eq!(error(&policy), "invalid prerequisite pack for route");
    for unit in ["", "zeta", "extract", "pack"] {
        policy["prerequisites"]["extract"]["unit"] = json!(unit);
        assert_eq!(
            error(&policy),
            format!("invalid prerequisite extract for {unit}")
        );
    }
    policy["prerequisites"]["extract"]["unit"] = json!("code");
    policy["prerequisites"]["pack"]["unit"] = json!("docs");
    assert_eq!(
        error(&policy),
        "EOF while parsing an object at line 1 column 1"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn observation_ignores_exclusions_and_precedes_the_detector_decision() {
    use chrono_ci::selected_jobs::evaluate;
    use serde_json::json;
    let mut policy = json!({"detector":"route","identity_output":"unit","required":["always"]});
    let mut needs = json!({"b":{"result":null},"always":{"result":false},"a":{}});
    let run = |p: &serde_json::Value, n: &serde_json::Value| {
        evaluate(&p.to_string(), &n.to_string(), Some("{"))
    };
    assert_eq!(
        run(&policy, &needs).unwrap_err(),
        "NEEDS job a has no valid result"
    );
    policy["excluded"] = json!(["a"]);
    assert_eq!(
        run(&policy, &needs).unwrap_err(),
        "NEEDS job b has no valid result"
    );
    needs["route"] = json!({"result":"failure"});
    assert_eq!(
        run(&policy, &needs).unwrap_err(),
        "NEEDS job b has no valid result"
    );
    policy["excluded"] = json!(["a", "b"]);
    assert_eq!(
        run(&policy, &needs).unwrap(),
        (1, "CI_REQUIRED_RED route result=\"failure\"\n".to_string())
    );
    needs.as_object_mut().unwrap().remove("route");
    assert_eq!(run(&policy, &needs).unwrap_err(), "missing detector route");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn later_success_does_not_mask_required_or_prerequisite_failure() {
    use serde_json::json;
    let policy = json!({"detector":"route","identity_output":"task","required":["verify"],
        "prerequisites":{"prepare":{"unit":"a","outputs":{"ready":"yes"}}}})
    .to_string();
    let mut jobs = json!({"route":{"result":"success"},"verify":{"result":"failure"},
        "prepare":{"result":"success","outputs":{"ready":"yes"}},
        "a":{"result":"success","outputs":{"task":"a"}}, "m":{"result":"skipped"},
        "z":{"result":"success","outputs":{"task":"z"}}});
    let check = |jobs: &serde_json::Value, code, verify: &str, prepare: &str| {
        let (actual, output) = chrono_ci::selected_jobs::evaluate(
            &policy,
            &jobs.to_string(),
            Some(r#"{"z":true,"m":false,"a":true}"#),
        )
        .unwrap();
        assert_eq!(actual, code, "{output}");
        assert_eq!(
            output,
            format!(
                "{verify}\n{prepare}\n\
             CI_REQUIRED unit=a hit=true result=success outputs_match=true\n\
             CI_REQUIRED unit=m hit=false result=skipped outputs_match=false\n\
             CI_REQUIRED unit=z hit=true result=success outputs_match=true\n"
            )
        );
    };
    let verify_ok = "CI_REQUIRED unit=verify hit=true result=success outputs_match=true";
    let prepare_ok = "CI_REQUIRED unit=prepare hit=true result=success outputs_match=true";
    check(
        &jobs,
        1,
        "CI_REQUIRED_RED unit=verify hit=true result=failure outputs_match=true",
        prepare_ok,
    );
    jobs["verify"]["result"] = json!("success");
    jobs["prepare"]["outputs"]["ready"] = json!("yes ");
    check(
        &jobs,
        1,
        verify_ok,
        "CI_REQUIRED_RED unit=prepare hit=true result=success outputs_match=false",
    );
    jobs["prepare"]["outputs"]["ready"] = json!("yes");
    check(&jobs, 0, verify_ok, prepare_ok);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn detection_precedes_decoding_and_an_empty_selection_never_passes() {
    use chrono_ci::selected_jobs::evaluate;
    let policy = r#"{"detector":"route","identity_output":"unit"}"#;
    let needs = r#"{"route":{"result":"success"}}"#;
    for status in ["skipped", "cancelled", "failure"] {
        let failed = serde_json::json!({"route":{"result":status}}).to_string();
        for selection in [None, Some(""), Some("{"), Some("{}")] {
            assert_eq!(
                evaluate(policy, &failed, selection),
                Ok((1, format!("CI_REQUIRED_RED route result=\"{status}\"\n")))
            );
        }
    }
    assert_eq!(
        evaluate(policy, needs, Some("{}")).unwrap_err(),
        "empty unit selection"
    );
    assert_eq!(
        evaluate(policy, needs, None).unwrap_err(),
        "CHRONO_UNIT_SELECTION must be set to JSON"
    );
    for (invalid, expected) in [
        ("", "EOF while parsing a value at line 1 column 0"),
        ("{", "EOF while parsing an object at line 1 column 1"),
        (
            r#"{"build":1}"#,
            "invalid type: integer `1`, expected a boolean",
        ),
        (
            r#"{"build":true,"build":false}"#,
            "duplicate JSON member build at line 1 column 21",
        ),
    ] {
        assert_eq!(
            evaluate(policy, needs, Some(invalid)).unwrap_err(),
            expected
        );
    }
    assert_eq!(
        evaluate(policy, needs, Some(r#"{"build":false}"#)),
        Ok((
            1,
            "CI_REQUIRED_RED unit=build hit=false result=missing outputs_match=false\n".into()
        ))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn malformed_policy_precedes_job_decoding() {
    use chrono_ci::selected_jobs::evaluate;
    assert_eq!(
        evaluate("{", "", None).unwrap_err(),
        "EOF while parsing an object at line 1 column 1"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn required_status_keeps_its_spelling_even_when_unrecognized() {
    use chrono_ci::selected_jobs::evaluate;
    use serde_json::json;

    let policy = r#"{"detector":"route","identity_output":"id","required":["gate"]}"#;
    for (raw, printed) in [
        (json!("unknown"), "unknown"),
        (json!("cancelled"), "cancelled"),
        (json!("failure"), "failure"),
        (json!(""), ""),
        (json!(null), "missing"),
        (json!(false), "missing"),
    ] {
        let jobs = json!({"route":{"result":"success"},"gate":{"result":raw},
            "docs":{"result":"skipped"}})
        .to_string();
        assert_eq!(
            evaluate(policy, &jobs, Some(r#"{"docs":false}"#)),
            Ok((
                1,
                format!(
                    "CI_REQUIRED_RED unit=gate hit=true result={printed} outputs_match=true\nCI_REQUIRED unit=docs hit=false result=skipped outputs_match=false\n"
                )
            ))
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn malformed_detector_and_absent_detector_have_distinct_first_errors() {
    use chrono_ci::selected_jobs::evaluate;
    let policy = r#"{"detector":"route","identity_output":"unit"}"#;
    for (needs, expected) in [
        (
            r#"{"z":{},"route":{}}"#,
            "NEEDS job route has no valid result",
        ),
        (
            r#"{"route":{"result":"failure"},"z":{}}"#,
            "NEEDS job z has no valid result",
        ),
        (r#"{"z":{"result":"success"}}"#, "missing detector route"),
    ] {
        assert_eq!(evaluate(policy, needs, Some("{")).unwrap_err(), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn incremental_receipts_carry_the_bound_candidate_and_actual_exit() {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{fs, process::Command};

    let dir = tempfile::tempdir().unwrap();
    let bin = std::env::var("CHRONO_TEST_CI").unwrap();
    let invoke = |args: &[&str], vars: &[(&str, &str)], error: &str| {
        let out = Command::new(&bin)
            .current_dir(dir.path())
            .env_clear()
            .args(args)
            .envs(vars.iter().copied())
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(i32::from(!error.is_empty())),
            "{args:?} {out:?}"
        );
        if error.is_empty() {
            assert!(out.stderr.is_empty());
            assert!(out.stdout.ends_with(b"\n"));
        } else {
            assert_eq!(out.stderr, format!("E_CI: {error}\n").as_bytes());
            assert!(out.stdout.is_empty());
        }
        String::from_utf8(out.stdout).unwrap()
    };
    fs::write(dir.path().join("contract"), b"manifest").unwrap();
    fs::write(dir.path().join("paths"), b"changed\0").unwrap();
    let base = "a".repeat(40);
    let head = "b".repeat(64);
    let selection = r#"{"z":true,"ignored":false,"a":true}"#;
    let bind = |run: &str, selected: &str, error: &str| {
        invoke(
            &[
                "bind-units",
                "contract",
                "paths",
                &base,
                &head,
                run,
                selected,
            ],
            &[],
            error,
        )
    };
    let run = "18446744073709551615-2";
    let bound = bind(run, selection, "");
    let sha = |data: &[u8]| {
        Sha256::digest(data)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    let plan = format!(
        r#"{{"contract":"{}","paths":"{}","units":{{"a":true,"ignored":false,"z":true}}}}"#,
        sha(b"manifest"),
        sha(b"changed\0")
    );
    let expected = json!({"base":base,"candidate":head,"plan":sha(plan.as_bytes()),"run":run});
    assert_eq!(serde_json::from_str::<Value>(&bound).unwrap(), expected);
    let record = |unit: &str, code: &str, error: &str| {
        invoke(
            &["record-unit", unit, code],
            &[("CHRONO_UNIT_BINDING", &bound)],
            error,
        )
    };
    let a = record("a", "+00", "");
    let z = record("z", "0", "");
    let failed = record("z", "-2147483648", "");
    let check = |jobs: Value, error: &str| {
        invoke(
            &["check-unit-receipts"],
            &[
                ("CHRONO_UNIT_BINDING", &bound),
                ("CHRONO_UNIT_SELECTION", selection),
                ("CHRONO_CI_NEEDS", &jobs.to_string()),
            ],
            error,
        )
    };
    let jobs = |output: &str| {
        json!({
            "first":{"result":"success","outputs":{"receipt":output}},
            "second":{"result":"failure","outputs":{"receipt":""}},
            "third":{"result":"skipped"},
            "last":{"result":"success","outputs":{"receipt":a}}
        })
    };
    assert_eq!(check(jobs(&z), ""), "required CI receipts accepted\n");
    check(
        jobs(&failed),
        "missing, extra, unsuccessful or mismatched CI unit receipt",
    );
    assert_eq!(
        serde_json::from_str::<Value>(&failed).unwrap(),
        json!({"binding":expected,"unit":"z","exit_code":i32::MIN})
    );
    let mut wrong = jobs("not JSON");
    wrong["first"]["result"] = json!("cancelled");
    wrong["last"]["outputs"]["receipt"] = Value::Null;
    check(wrong.clone(), "receipt from unsuccessful job first");
    wrong["first"]["outputs"]["receipt"] = json!("");
    check(wrong, "receipt must be JSON text");
    record("bad/name", "oops", "invalid receipt unit");
    record("a", "2147483648", "invalid unit exit");
    bind("1", selection, "expected a run ID and attempt");
    for bad in ["18446744073709551616-2", "01-2", "1-0", "1-+2", "1-2-3"] {
        bind(bad, selection, "invalid CI receipt binding");
    }
    bind("1", r#"{"a":true,"/":false}"#, "invalid selected units");
    invoke(&["check-unit-receipts"], &[], "missing CHRONO_UNIT_BINDING");
    invoke(
        &["record-unit", "a"],
        &[],
        "invalid incremental CI receipt arguments",
    );
}

#[cfg(verus_keep_ghost)]
use policy::incremental_receipts as receipts;

#[cfg(verus_keep_ghost)]
verus! {
fn receipt_no_attempt(b:receipts::Binding)
    requires vstd::utf8::encode_utf8(b.run@) == seq![49u8,50u8],
{
    let s = b.run.as_str().as_bytes();
    let out = b.validate();
    assert(receipts::first_dash(s@,2));
    let ghost i = choose|i:int| receipts::first_dash(s@,i);
    assert(i == 2);
    assert(out matches Err(e) && e@ == "expected a run ID and attempt"@);
}

fn receipt_leading_zero(b:receipts::Binding)
    requires vstd::utf8::encode_utf8(b.run@) == seq![49u8,45u8,48u8,49u8],
{
    let s = b.run.as_str().as_bytes();
    let out = b.validate();
    assert(receipts::first_dash(s@,1));
    let ghost i = choose|i:int| receipts::first_dash(s@,i);
    assert(i == 1);
    assert(!receipts::positive(s@.skip(2)));
    assert(out matches Err(e) && e@ == "invalid CI receipt binding"@);
}

fn receipt_preserves_exit(b:receipts::Binding, unit:&str, code:&str)
    requires receipts::binding_error(&b) is None, receipts::unit_name(unit@),
{
    let result = receipts::record(b,unit,code,
        |s:&str| -> (n:Option<i32>) ensures n == Some(-9i32) { Some(-9) });
    assert(result matches Ok(row) && row.exit_code == -9 && row.binding == b && row.unit@ == unit@);
}

fn receipt_bad_unit_before_exit(b:receipts::Binding, code:&str)
    requires receipts::binding_error(&b) is None,
{
    proof { reveal_strlit(""); }
    let result = receipts::record(b,"",code,|s:&str| -> Option<i32> requires false { None });
    assert(result matches Err(e) && e@ == "invalid receipt unit"@);
}

fn receipt_rejected_before_decode(job:&String, text:&str)
    requires text@.len() > 0,
{
    proof { reveal_strlit(""); reveal_strlit("success"); reveal_strlit("failure"); }
    let decode = |raw:&str| -> (out:Result<receipts::Receipt,String>)
        ensures out matches Err(e) && e@ == "parse"@ { Err("parse".to_string()) };
    let failed = receipts::admit(job,receipts::Output::Text(text,Some("failure")),&decode);
    assert(failed matches Err(e) && e@ == "receipt from unsuccessful job "@ + job@);
    let ignored = receipts::admit(job,receipts::Output::Text("",None),&decode);
    assert(ignored == Ok::<Option<receipts::Receipt>,String>(None));
    let bad = receipts::admit(job,receipts::Output::Text(text,Some("success")),&decode);
    assert(bad matches Err(e) && e@ == "parse"@);
}

fn receipt_original_failure(rows:&[receipts::Receipt], expected:&[Vec<u8>], k:usize)
    requires k < rows.len(), rows[k as int].exit_code != 0,
{
    let encode = |b:&receipts::Binding,u:&String| -> (out:Result<Vec<u8>,String>)
        ensures out is Ok { Ok(Vec::new()) };
    let result = receipts::compare_rows(expected,rows,encode);
    proof {
        assert forall|ids:Seq<(Vec<u8>,i32)>| #[trigger] receipts::observed(rows,encode,ids)
                && ids.len() == rows.len() implies ids[k as int].1 != 0 by {
            assert(encode.ensures((&rows[k as int].binding,&rows[k as int].unit),Ok(ids[k as int].0)));
            assert(ids[k as int].1 == rows[k as int].exit_code);
        }
        assert forall|ids:Seq<(Vec<u8>,i32)>| #[trigger] receipts::observed(rows,encode,ids)
                && ids.len() == rows.len() && expected.len() == ids.len()
            implies !(forall|i:int| 0 <= i < ids.len() ==> #[trigger] expected@[i]@ == ids[i].0@ && ids[i].1 == 0) by {
            assert(ids[k as int].1 != 0);
            let _bytes = expected@[k as int]@;
        }
    }
    assert(result is Err);
}

fn receipt_unselected_invalid_key(map:&std::collections::BTreeMap<String,bool>, k:String)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(map),
        map@.contains_key(k), !map@[k], !receipts::unit_name(k@),
{
    let result = receipts::selection(map,true);
    assert(result is None);
}

fn receipt_wrong_arity(args:&[String])
    requires args.len() == 2,
{
    let result = receipts::route(args,
        |c:&String,p:&String,b:&String,h:&String,r:&String,s:&String| -> Result<String,String>
            requires false { Ok(String::new()) },
        |u:&String,e:&String| -> Result<String,String> requires false { Ok(String::new()) },
        || -> Result<String,String> requires false { Ok(String::new()) });
    assert(result matches Err(e) && e@ == "invalid incremental CI receipt arguments"@);
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sibling_files_walk_each_pattern_and_keep_alias_spelling() {
    use std::{fs, os::unix::fs::symlink};

    let sandbox = tempfile::tempdir().unwrap();
    let root = sandbox.path().join("work");
    for dir in ["lib", "lib/child/deep", "lib/.private"] {
        fs::create_dir_all(root.join(dir)).unwrap();
        for file in ["lock.json", "unit.proj", ".second.proj", "unit.proj.bak"] {
            fs::write(root.join(dir).join(file), "").unwrap();
        }
    }
    let select = |patterns: &[&str], expected: &[&str]| {
        let out = run_stdin_command(
            &root,
            &["sibling-files", ".proj"],
            &serde_json::to_string(patterns).unwrap(),
        );
        assert_eq!(out.status.code(), Some(0), "{patterns:?} {out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(
            out.stdout,
            serde_json::to_vec(expected).unwrap(),
            "{patterns:?}"
        );
    };
    // A second glob agreeing on these files would hide a missing recursive descent.
    select(
        &["lib/**/lock.json"],
        &[
            "lib/.second.proj",
            "lib/child/deep/.second.proj",
            "lib/child/deep/unit.proj",
            "lib/unit.proj",
        ],
    );
    select(&["", "lib/missing/lock.json"], &[]);
    select(&["lib/*/lock.json"], &[]);
    select(
        &["lib/.*/lock.json"],
        &["lib/.private/.second.proj", "lib/.private/unit.proj"],
    );

    symlink("lib/child/deep", root.join("alias")).unwrap();
    select(
        &["alias/lock.json", "./alias/lock.json"],
        &["alias/.second.proj", "alias/unit.proj"],
    );
    symlink(".", root.join("lib/child/deep/self")).unwrap();
    // Try the remaining segment even at a repeated directory, then stop descending.
    select(
        &["alias/**/lock.json"],
        &[
            "alias/.second.proj",
            "alias/self/.second.proj",
            "alias/self/unit.proj",
            "alias/unit.proj",
        ],
    );

    let outside = sandbox.path().join("outside");
    fs::create_dir(&outside).unwrap();
    fs::write(outside.join("lock.json"), "").unwrap();
    symlink(&outside, root.join("jump")).unwrap();
    let reject = |suffix: &str, expected: &str| {
        let out = run_stdin_command(
            &root,
            &["sibling-files", suffix],
            r#"["lib/lock.json","jump/lock.json"]"#,
        );
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, format!("E_CI: {expected}\n").as_bytes());
    };
    reject("", "expected a filename suffix");
    reject("bad/name", "expected a filename suffix");
    reject(".proj", "input pattern leaves its working directory");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sibling_files_repair_pattern_offsets_as_characters() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    for name in ["文[", "文a", "文b"] {
        fs::create_dir(dir.path().join(name)).unwrap();
        for file in ["lock", "app.proj"] {
            fs::write(dir.path().join(name).join(file), "").unwrap();
        }
    }
    for (pattern, expected) in [
        ("文[/lock", "文[/app.proj"),
        ("文**a/lock", "文a/app.proj"),
        ("文[b]/lock", "文b/app.proj"),
    ] {
        let out = run_stdin_command(
            dir.path(),
            &["sibling-files", ".proj"],
            &serde_json::to_string(&[pattern]).unwrap(),
        );
        assert_eq!(out.status.code(), Some(0), "{pattern} {out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(out.stdout, serde_json::to_vec(&[expected]).unwrap());
    }
}

#[cfg(verus_keep_ghost)]
verus! {
fn sibling_repair_prioritizes_brackets_then_the_first_star_pair() {
    use policy::input_siblings::{repair,double_star};
    let mut chars = vec!['文','*','*','['];
    let bracket = repair(&mut chars,usize::MAX);
    assert(bracket && chars@ =~= seq!['文','*','*','[','[',']']);
    let ghost escaped = chars@;
    let star = repair(&mut chars,0);
    assert(double_star(escaped,1));
    assert(star);
    proof {
        let i = choose|i:int| double_star(escaped,i) && chars@ == escaped.remove(i)
            && forall|j:int| 0 <= j < i ==> !double_star(escaped,j);
        assert(i == 1);
    }
    assert(chars@ =~= seq!['文','*','[','[',']']);
    let unchanged = repair(&mut chars,0);
    assert(!unchanged);
}

fn sibling_cycle_checks_the_tail_and_propagates_its_error() {
    use policy::input_siblings::{step,child,Step,Child};
    let tail = ["lock"];
    let seen = || -> (yes:bool) ensures yes { true };
    let fail = |rest:&[&str]| -> (r:Result<(),String>)
        requires rest@ == tail@,
        ensures r matches Err(e) && e@ == "tail"@,
    { Err("tail".to_string()) };
    let rejected = step("**",&tail,true,true,seen,fail);
    assert(rejected matches Err(e) && e@ == "tail"@);
    let repeated = step("**",&tail,true,true,seen,
        |_:&[&str]| -> (r:Result<(),String>) ensures r.is_ok() { Ok(()) });
    assert(repeated matches Ok(Step::Stop));
    let descend = step("**",&[],true,true,|| -> (yes:bool) ensures !yes { false },
        |_:&[&str]| -> Result<(),String> requires false { Ok(()) });
    assert(descend matches Ok(Step::Descend));
    let hidden = child(&[46u8,120],&[],|| -> Option<u8> requires false { None });
    let file = || -> (path:Option<u8>) ensures path.is_none() { None };
    let parent = child(&[120u8],&[],file);
    let skip = child(&[120u8],&tail,file);
    assert(hidden is Skip && parent is Parent && skip is Skip);
}

fn sibling_parent_keeps_the_spelling_and_rejects_escape(alias:u8) {
    use policy::input_siblings::checked_parent;
    let inside = checked_parent(alias,|p:u8| -> (ok:Option<bool>)
        requires p == alias, ensures ok == Some(true), { Some(true) });
    let outside = checked_parent(alias,|_:u8| -> (ok:Option<bool>)
        ensures ok == Some(false), { Some(false) });
    let missing = checked_parent(alias,|_:u8| -> (ok:Option<bool>)
        ensures ok.is_none(), { None });
    assert(inside == Ok::<_,&str>(Some(alias)));
    assert(outside == Err::<Option<u8>,_>("input pattern leaves its working directory"));
    assert(missing == Ok::<Option<u8>,&str>(None));
}

fn sibling_patterns_try_directories_in_order_and_keep_the_first_error() {
    use policy::input_siblings::{parents,expanded,suffix_ok};
    let nul = suffix_ok(&[1u8,0,1]);
    assert(!nul);
    let patterns = ["".to_string(), "x/".to_string(), "y".to_string(), "z".to_string()];
    let patterns:&[String] = &patterns;
    let init = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false) { Ok(false) };
    let expand = |prior:bool,p:&String,dir:bool| -> (r:Result<bool,String>)
        ensures if !prior && p@ == "x/"@ && dir { r == Ok::<bool,String>(true) }
            else if prior && p@ == "y"@ && !dir { r matches Err(e) && e@ == "first"@ }
            else { r matches Err(e) && e@ == "other"@ },
    {
        if !prior && p.as_str() == "x/" && dir { Ok(true) }
        else if prior && p.as_str() == "y" && !dir { Err("first".to_string()) }
        else { Err("other".to_string()) }
    };
    let out = parents("x",patterns,init,expand);
    proof {
        reveal_strlit("x"); reveal_strlit(""); reveal_strlit("x/");
        reveal_strlit("y"); reveal_strlit("z");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("x") && vstd::string::is_ascii("")
            && vstd::string::is_ascii("x/") && vstd::string::is_ascii("y"));
        assert("x".spec_bytes() =~= seq![120u8]);
        assert("".spec_bytes() =~= seq![]);
        assert("x/".spec_bytes() =~= seq![120u8,47]);
        assert("y".spec_bytes() =~= seq![121u8]);
        assert(policy::input_siblings::valid_suffix("x".spec_bytes()));
        let (end,trace) = choose|end:int,trace:Seq<bool>| 0 <= end <= patterns.len()
            && trace.len() == end+1 && init.ensures((),Ok(trace[0]))
            && (forall|i:int| 0 <= i < end ==>
                #[trigger] expanded(expand,trace[i],&patterns[i],Ok(trace[i+1])))
            && match out {
                Ok(state) => end == patterns.len() && state == #[trigger] trace[end],
                Err(e) => end < patterns.len() && expanded(expand,trace[end],&patterns[end],Err(e)),
            };
        assert(forall|i:int| 0 <= i < end ==>
            #[trigger] expanded(expand,trace[i],&patterns[i],Ok(trace[i+1])));
        assert(end > 0);
        assert(expanded(expand,trace[0],&patterns[0],Ok(trace[1])));
        assert(end > 1);
        assert(expanded(expand,trace[1],&patterns[1],Ok(trace[2])));
        if end > 2 {
            let i = 2int;
            assert(expanded(expand,trace[i],&patterns[i],Ok(trace[i+1])));
        }
        assert(end == 2);
        assert(out matches Err(e) && e@ == "first"@);
    }
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn same_mode_still_reads_only_the_first_candidate(path:&str) {
    use policy::worktree_manifest::first_change;
    proof { reveal_strlit("old"); reveal_strlit("new"); }
    let mut visited = vstd::hash_set::StringHashSet::new();
    assert(visited@ == Set::<Seq<char>>::empty());
    let first = first_change(&mut visited,path,
        |key:&str| -> (yes:bool) requires key == path, ensures yes, { true },
        |key:&str| -> (r:Result<Option<(u32,String)>,String>)
            requires key == path,
            ensures r matches Ok(Some((mode,id))) && mode == 0o100644u32 && id@ == "new"@,
        { Ok(Some((0o100644,"new".to_owned()))) },
        |key:&str| -> (b:Option<(u32,&'static str)>)
            requires key == path, ensures b == Some((0o100644u32,"old")),
        { Some((0o100644,"old")) });
    assert(first == Ok::<bool,String>(true));
    let again = first_change(&mut visited,path,
        |_:&str| -> bool requires false, { false },
        |_:&str| -> Result<Option<(u32,String)>,String> requires false, { Ok(None) },
        |_:&str| -> Option<(u32,&'static str)> requires false, { None });
    assert(again == Ok::<bool,String>(false));
}
}
