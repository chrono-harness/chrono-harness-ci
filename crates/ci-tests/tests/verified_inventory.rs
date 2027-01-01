#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/inventory.rs"]
mod inventory_output_expectations;

use std::collections::{BTreeMap, BTreeSet};

#[cfg(verus_keep_ghost)]
#[path = "../../ci/src/verified_inventory.rs"]
mod policy;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::view::DeepView;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

broadcast use policy::group_inventory_names;

fn expect_true(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

fn listing_keeps_the_separator_and_filter_before_ignored_mode(filter: String) {
    use policy::inventory_output::listing_request;
    let mut args = Vec::new();
    args.push("cargo".to_owned());
    args.push("--".to_owned());
    args.push(filter);
    assert(args@[1]@ == "--"@);
    let (argv, name) = listing_request(args, "all", true);
    assert(argv.len() == 5);
    assert(argv@[0]@ == "cargo"@ && argv@[1]@ == "--"@ && argv@[2] == filter);
    assert(argv@[3]@ == "--ignored"@ && argv@[4]@ == "--list"@);
    assert(name@ == "all"@ + "-ignored"@);
}

fn listing_inserts_a_separator_after_options_and_empty_arguments() {
    use policy::inventory_output::listing_request;
    proof { reveal_strlit("--quiet"); reveal_strlit("--"); reveal_strlit(""); }
    let mut args = Vec::new();
    args.push("--quiet".to_owned());
    args.push("".to_owned());
    let (argv, name) = listing_request(args, "group", false);
    assert(argv.len() == 4);
    assert(argv@[0]@ == "--quiet"@ && argv@[1]@ == ""@);
    assert(argv@[2]@ == "--"@ && argv@[3]@ == "--list"@ && name@ == "group"@);
}

fn listing_executes_the_original_tail_with_both_time_limits() {
    use policy::inventory_output::observe_listing;
    let argv = vec!["configured".to_owned(),"".to_owned(),"--list".to_owned()];
    let result = observe_listing("resolved",&argv,1250u16,2,8192,
        |program:&str,args:&[String],duration:u16,seconds:u64,limit:usize| -> (out:Result<(),u8>)
            requires program@ == "resolved"@, args.len() == 2, args@[0]@ == ""@,
                args@[1]@ == "--list"@, duration == 1250, seconds == 2, limit == 8192,
            ensures out == Err(5u8),
        { Err(5) });
    assert(result == Err(5u8));
}

fn listing_keeps_stream_failure_ahead_of_a_missing_operation() {
    use policy::inventory_output::listing_receipt;
    let out = [1u8];
    let err = [2u8];
    let refused = listing_receipt(
        "all",&out,&err,
        |label:&str,stdout:&[u8],stderr:&[u8]| -> (out:Result<(String,String),u8>)
            requires label@ == "all"@, stdout@ == seq![1u8], stderr@ == seq![2u8],
            ensures out == Err(3u8),
        { Err(3) },
        || -> (out:Result<&'static str,u8>) ensures out == Err(4u8), { Err(4) },
        |_:&'static str,_:String,_:String| -> (out:u8) ensures out == 5u8, { 5 },
    );
    assert(refused == Err(3u8));
}

fn checked_destination_controls_the_only_write(data: &[u8], published: bool) {
    use policy::inventory_output::write_inventory;
    let refused = write_inventory("reports", "all.stdout", data, published,
        |_: &str| -> (r: Result<u8, u8>) ensures r == Err::<u8,u8>(1), { Err(1) },
        |_: &str, _: &str, _: &[u8]| -> Result<(), u8> requires false, { Ok(()) },
        |_: u8, _: &[u8]| -> Result<(), u8> requires false, { Ok(()) });
    assert(refused == Err::<String,u8>(1));

    let managed = write_inventory("dir", "file", data, true,
        |p: &str| -> (r: Result<u8, u8>) requires p@ == "dir"@ + "/"@ + "file"@,
            ensures r == Ok::<u8,u8>(7), { Ok(7) },
        |d: &str, n: &str, b: &[u8]| -> (r: Result<(), u8>)
            requires d@ == "dir"@, n@ == "file"@, b == data,
            ensures r == Err::<(),u8>(2), { Err(2) },
        |_: u8, _: &[u8]| -> Result<(), u8> requires false, { Ok(()) });
    assert(managed == Err::<String,u8>(2));

    let local = write_inventory("dir", "file", data, false,
        |_: &str| -> (r: Result<u8, u8>) ensures r == Ok::<u8,u8>(9), { Ok(9) },
        |_: &str, _: &str, _: &[u8]| -> Result<(), u8> requires false, { Ok(()) },
        |d: u8, b: &[u8]| -> (r: Result<(), u8>) requires d == 9, b == data,
            ensures r == Ok::<(),u8>(()), { Ok(()) });
    assert(local is Ok && local->Ok_0@ == "dir"@ + "/"@ + "file"@);
}

fn listing_keeps_stream_order_and_first_failure(out: &[u8], err: &[u8]) {
    use policy::inventory_output::write_listing_streams;
    let failed = write_listing_streams("all", out, err,
        |p: &str, b: &[u8]| -> (r: Result<String, u8>)
            requires p@ == "all"@ + ".stdout"@, b == out,
            ensures r == Err::<String,u8>(3), { Err(3) });
    assert(failed == Err::<(String, String),u8>(3));
    let second = write_listing_streams("group", out, err,
        |p: &str, b: &[u8]| -> (r: Result<String, u8>)
            requires (p@ == "group"@ + ".stdout"@ && b == out)
                || (p@ == "group"@ + ".stderr"@ && b == err),
            ensures p@ == "group"@ + ".stdout"@ ==> r is Ok,
                p@ == "group"@ + ".stderr"@ ==> r == Err::<String,u8>(4),
        {
            proof { reveal_strlit("group"); reveal_strlit(".stdout"); reveal_strlit(".stderr"); }
            assert(("group"@ + ".stdout"@)[9] == 'o');
            assert(("group"@ + ".stderr"@)[9] == 'e');
            let mut name = "group".to_owned();
            name.push_str(".stdout");
            if str::eq(p, name.as_str()) { Ok(name) } else { Err(4) }
        });
    assert(second == Err::<(String,String),u8>(4));
}

fn listing_uses_the_accumulated_receipts_and_original_streams(
    receipts: &Vec<u64>, stdout: &[u8], stderr: &[u8], interpretation: Result<u64, u8>,
) {
    use policy::inventory_output::listing_after_receipts;
    let refused = listing_after_receipts(receipts, stdout, stderr,
        |rows: &Vec<u64>| -> (saved: Result<(), u8>)
            requires rows == receipts, ensures saved == Err::<(), u8>(7), { Err(7) },
        |_: &[u8], _: &[u8]| -> Result<u64, u8> requires false, { Ok(0) });
    assert(refused == Err::<u64, u8>(7));

    let saved = listing_after_receipts(receipts, stdout, stderr,
        |rows: &Vec<u64>| -> (saved: Result<(), u8>)
            requires rows == receipts, ensures saved == Ok::<(), u8>(()), { Ok(()) },
        |out: &[u8], err: &[u8]| -> (result: Result<u64, u8>)
            requires out == stdout, err == stderr, ensures result == interpretation, { interpretation });
    assert(saved == interpretation);
}

fn listing_stops_at_the_first_bad_stream<'a>(stdout: &'a [u8], stderr: &'a [u8]) {
    use policy::inventory_output::decode_listing;
    let result = decode_listing(stdout, stderr,
        |bytes: &'a [u8]| -> (decoded: Result<&'a str, u8>)
            requires bytes == stdout, ensures decoded == Err::<&str, u8>(1), { Err(1) },
        || -> Result<&[String], u8> requires false, { Err(2) },
        |_: &str, _: &str, _: &[String]| -> Result<u64, u8> requires false, { Ok(0) });
    assert(result == Err::<u64, u8>(1));
}

fn listing_decodes_stderr_before_looking_up_binary_names<'a>(
    stdout: &'a [u8], stderr: &'a [u8], text: &'a str,
)
    requires stdout.len() == 1, stderr.len() == 2,
{
    use policy::inventory_output::decode_listing;
    let result = decode_listing(stdout, stderr,
        |bytes: &'a [u8]| -> (decoded: Result<&'a str, u8>)
            requires bytes == stdout || bytes == stderr,
            ensures decoded == if bytes.len() == 1 { Ok::<&str, u8>(text) } else { Err(2) },
            { if bytes.len() == 1 { Ok(text) } else { Err(2) } },
        || -> Result<&[String], u8> requires false, { Err(3) },
        |_: &str, _: &str, _: &[String]| -> Result<u64, u8> requires false, { Ok(0) });
    assert(result == Err::<u64, u8>(2));
}

fn listing_parses_the_decoded_streams_and_configured_names<'a, 'b>(
    stdout: &'a [u8], stderr: &'a [u8], output: &'a str, diagnostic: &'a str,
    names: Result<&'b [String], u8>, parsed: Result<u64, u8>,
)
    requires stdout.len() == 1, stderr.len() == 2,
{
    use policy::inventory_output::decode_listing;
    let result = decode_listing(stdout, stderr,
        |bytes: &'a [u8]| -> (decoded: Result<&'a str, u8>)
            requires bytes == stdout || bytes == stderr,
            ensures decoded == Ok::<&str, u8>(if bytes.len() == 1 { output } else { diagnostic }),
            { Ok(if bytes.len() == 1 { output } else { diagnostic }) },
        || -> (configured: Result<&'b [String], u8>) ensures configured == names, { names },
        |out: &'a str, err: &'a str, binaries: &'b [String]| -> (result: Result<u64, u8>)
            requires out == output, err == diagnostic, names == Ok(binaries),
            ensures result == parsed, { parsed });
    assert(result == match names { Err(error) => Err(error), Ok(_) => parsed });
}

fn collect_stops_after_the_first_failed_listing(
    all: &String, complete_fails: bool, error: String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    use policy::inventory_output::{collect_inventory, GroupListings, TestNames};
    let groups: BTreeMap<String, String> = BTreeMap::new();
    let ghost original = error;
    let result = collect_inventory(0u8, all, &groups,
        &|state: u8, action: &String, ignored: bool| -> (step: (u8, Result<TestNames, String>))
            requires action == all,
                if ignored { !complete_fails && state == 1 } else { state == 0 },
            ensures if ignored || complete_fails {
                step.0 == 2 && (step.1 matches Err(message) && message@ == original@)
            }
                else { step.0 == 1 && step.1 is Ok },
            {
                if ignored || complete_fails {
                    (2, Err(String::from_str(error.as_str())))
                } else {
                    (1, Ok(BTreeSet::new()))
                }
            },
        |_: u8, _: TestNames, _: TestNames, _: GroupListings| -> Result<u8, String>
            requires false, { Ok(0) });
    assert(result matches Err(actual) && actual@ == original@);
}

fn collect_does_not_finish_after_a_failed_group()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    use policy::inventory_output::{
        collect_inventory, collected_group_listings, group_listing_at, group_listing_prefix, group_listing_steps,
        inventory_listing_steps, inventory_listings_result, listing_group_result, GroupListings,
        Listings, TestNames,
    };
    proof { policy::string_comparison_uses_text(); }
    let all = "all".to_owned();
    let mut groups = BTreeMap::new();
    let id = "group-id".to_owned();
    let action = "group-action".to_owned();
    let ghost entry = (id, action);
    groups.insert(id, action);
    let list = |state: u8, _action: &String, ignored: bool| -> (step: (u8, Result<TestNames, String>))
            requires if ignored { state == 1 } else { state == 0 || state == 2 },
            ensures
                if state == 2 { step.0 == 3 && (step.1 matches Err(message) && message@ == "group failed"@) }
                else if ignored { step.0 == 2 && step.1 is Ok }
                else { step.0 == 1 && step.1 is Ok },
            {
                if state == 2 { (3, Err(String::from_str("group failed"))) }
                else if ignored { (2, Ok(BTreeSet::new())) }
                else { (1, Ok(BTreeSet::new())) }
            };
    proof {
        assert forall|rows: Seq<(&String, &String)>, states: Seq<u8>, observed: Map<String, TestNames>|
            #[trigger] group_listing_prefix(rows, states, observed, list)
            && rows.unref().to_set() == groups@.kv_pairs()
            && vstd::std_specs::btree::increasing_seq(rows.map_values(|row: (&String, &String)| *row.0))
            && states[0] == 2u8 && states.len() <= rows.len()
            implies list.requires((states.last(), rows[states.len() - 1].1, false)) by {
            if states.len() > 1 {
                group_listing_at(rows, states, observed, list, 0);
                assert(false);
            }
        }
        assert(group_listing_steps(&groups, 2u8, list));
        assert(inventory_listing_steps(0u8, &all, &groups, list));
        assert forall|grouped: Result<(u8, GroupListings), String>|
            #[trigger] collected_group_listings(&groups, 2u8, list, grouped)
            implies (grouped matches Err(error) && error@ == "group failed"@) by {
            let (rows, states, observed, after) = choose|rows: Seq<(&String, &String)>,
                states: Seq<u8>, observed: Map<String, TestNames>, after: u8|
                    rows.unref().to_set() == groups@.kv_pairs()
                    && vstd::std_specs::btree::increasing_seq(rows.map_values(|row: (&String, &String)| *row.0))
                    && #[trigger] group_listing_prefix(rows, states, observed, list)
                    && #[trigger] listing_group_result(rows, states, observed, list, after, grouped)
                    && states[0] == 2;
            assert(groups@.contains_pair(entry.0, entry.1));
            assert(rows.unref().to_set().contains(entry));
            assert(rows.len() > 0);
            if states.len() > 1 {
                assert(group_listing_prefix(rows, states, observed, list));
                assert(0int < states.len() - 1);
                group_listing_at(rows, states, observed, list, 0);
                assert(false);
            }
            assert(states.len() == 1);
            assert(grouped is Err);
            assert(list.ensures((2u8, rows[0].1, false), (after, Err(grouped->Err_0))));
        }
        assert forall|listed: Listings<u8>|
            #[trigger] inventory_listings_result(0u8, &all, &groups, list, listed)
            implies (listed matches Err(error) && error@ == "group failed"@) by { }
    }
    let result = collect_inventory(0u8, &all, &groups, &list,
        |_: u8, _: TestNames, _: TestNames, _: GroupListings| -> Result<u8, String>
            requires false, { Ok(0) });
    assert(result matches Err(actual) && actual@ == "group failed"@);
}

fn collect_reports_partition_or_write_failure_before_any_summary(
    config: &[u8], projects: &[u8], complete: &BTreeSet<String>, ignored: &BTreeSet<String>,
    groups: &BTreeMap<String, BTreeSet<String>>, state: &u8, reject_partition: bool,
) {
    use policy::inventory_output::complete_inventory_report;
    let result = complete_inventory_report(
        state, config, projects, complete, ignored, groups,
        |all: &BTreeSet<String>, skipped: &BTreeSet<String>, grouped: &BTreeMap<String, BTreeSet<String>>|
            -> (checked: Result<(), String>)
            requires all == complete, skipped == ignored, grouped == groups,
            ensures if reject_partition {
                checked matches Err(error) && error@ == "partition error"@
            } else { checked is Ok },
            {
                if reject_partition { Err(String::from_str("partition error")) } else { Ok(()) }
            },
        |received: &u8, settings: &[u8], declarations: &[u8],
            all: &BTreeSet<String>, grouped: &BTreeMap<String, BTreeSet<String>>|
            -> (written: Result<(), String>)
            requires !reject_partition, received == state, settings == config, declarations == projects,
                all == complete, grouped == groups,
            ensures written matches Err(error) && error@ == "report write error"@,
            { Err(String::from_str("report write error")) },
        |_: &BTreeSet<String>, _: &BTreeMap<String, BTreeSet<String>>| -> u8
            requires false, { 0 });
    assert(result matches Err(error) && error@ ==
        if reject_partition { "partition error"@ } else { "report write error"@ });
}

fn listing_fields_preserve_original_strings_and_normalize_only_hex_suffixes<'a>(
    value: &'a str, clean: &'a str, name: &'a str,
) {
    use policy::inventory_output::{listing_binary_name, required_inventory_string};
    let present = required_inventory_string(Some(value));
    let missing = required_inventory_string(None);
    assert(present == Ok::<&str, &str>(value));
    assert(missing == Err::<&str, &str>("inventory string field missing"));
    let bare = listing_binary_name(name, None);
    proof { reveal_strlit(""); }
    let suffix = listing_binary_name(name, Some((clean, "")));
    assert(bare == name && suffix == name);
}

fn test_rows_never_consult_suite_counts_and_unexpected_text_stays_distinct(name: &str) {
    use policy::inventory_output::{ListingRow, listing_row};
    let test = listing_row(Some(name), false,
        || -> Option<(usize, usize)> requires false, { None });
    let summary = listing_row(None, false,
        || -> (counts: Option<(usize, usize)>) ensures counts == Some((2, 0)), { Some((2, 0)) });
    let blank = listing_row(None, true,
        || -> (counts: Option<(usize, usize)>) ensures counts is None, { None });
    let unexpected = listing_row(None, false,
        || -> (counts: Option<(usize, usize)>) ensures counts is None, { None });
    assert(test == ListingRow::Test(name) && summary == ListingRow::Suite(2, 0));
    assert(blank == ListingRow::Empty && unexpected == ListingRow::Unexpected);
}

fn cargo_path_uses_the_last_opening_and_requires_the_final_close() {
    use policy::inventory_output::{cargo_listing_path, cargo_path_open, cargo_running_marker,
        first_cargo_running, listing_marker_at};
    proof {
        reveal_strlit("x Running (a(b)");
        reveal_strlit("x Running (a(b)!");
        reveal_strlit("b");
        vstd::string::is_ascii_spec_bytes("x Running (a(b)");
        vstd::string::is_ascii_spec_bytes("x Running (a(b)!");
        vstd::string::is_ascii_spec_bytes("b");
        reveal_strlit("Running ");
        vstd::string::is_ascii_spec_bytes("Running ");
    }
    let found = cargo_listing_path("x Running (a(b)");
    let malformed = cargo_listing_path("x Running (a(b)!");
    proof {
        let good = "x Running (a(b)".spec_bytes();
        let bad = "x Running (a(b)!".spec_bytes();
        assert(good.subrange(2, 10) =~= cargo_running_marker());
        assert(bad.subrange(2, 10) =~= cargo_running_marker());
        assert(listing_marker_at(good, cargo_running_marker(), 2));
        assert(listing_marker_at(bad, cargo_running_marker(), 2));
        assert(cargo_running_marker()[0] == 82u8);
        assert forall|i: int| 0 <= i < good.len() && #[trigger] good[i] == 82u8 implies i == 2 by {};
        assert forall|first: int| #[trigger] first_cargo_running(good, first) implies first == 2 by {
            assert(good.subrange(first, first + cargo_running_marker().len()) == cargo_running_marker());
            assert(good[first] == cargo_running_marker()[0]);
        }
        assert(cargo_path_open(good, 2, 12));
        assert forall|open: int| #[trigger] cargo_path_open(good, 2, open) implies open == 12 by {
            if open < 12 {
                assert(good[12] == 40u8);
            } else if open > 12 {
                assert(open == 13 && good[open] != 40u8);
            }
        }
        assert(good.subrange(13, 14) =~= "b".spec_bytes());
        assert(bad.last() != 41u8);
    }
    assert(found matches Ok(Some(path)) && path.spec_bytes() == "b".spec_bytes());
    assert(malformed matches Err(error) && error@ == "malformed listing executable"@);
}

fn listing_mismatch_does_not_call_the_stdout_parser(observed: String, expected: String)
    requires observed@ != expected@,
{
    use policy::inventory_output::listing_for_cargo_names;
    let observed_names = [observed];
    let expected_names = [expected];
    let actual = observed_names.as_slice();
    let expected = expected_names.as_slice();
    let outcome = listing_for_cargo_names(actual, expected,
        |_: &[String]| -> Result<u8, String> requires false, { Ok(4) },
        |names: &[String]| -> (text: String)
            requires names == actual,
            ensures text@ == observed@,
        { names[0].as_str().to_owned() },
    );
    assert(outcome matches Err(text) && text@ == observed@);
}

fn listing_completion_requires_both_a_closed_suite_and_no_unfinished_tests()
    requires vstd::laws_cmp::obeys_cmp::<&'static str>(),
        vstd::laws_cmp::obeys_cmp::<String>(),
{
    use policy::inventory_output::{LibtestListing, ListingRow, libtest_test_names};
    let binaries = ["alpha".to_owned()];

    let missing = LibtestListing::new().finish(binaries.as_slice());
    assert(missing matches Err(error) && error@ == "incomplete libtest listing"@);

    let empty = LibtestListing::new();
    assert(empty.pending_names() =~= Seq::<&str>::empty());
    assert(libtest_test_names(empty.pending_names()) =~= Set::<Seq<char>>::empty());
    let closed = empty.accept("0 tests, 0 benchmarks", ListingRow::Suite(0, 0));
    assert(closed is Ok);
    let closed = closed.unwrap();
    assert(closed.closed_suites().len() == binaries@.len());

    let pending = closed.accept("leftover: test", ListingRow::Test("leftover"));
    assert(pending is Ok);
    let pending = pending.unwrap();
    assert(pending.closed_suites().len() == binaries@.len());
    assert(pending.pending_names().len() == 1);
    let unfinished = pending.finish(binaries.as_slice());
    assert(unfinished matches Err(error) && error@ == "incomplete libtest listing"@);
}

fn listing_rejects_repeated_names_and_preserves_the_original_unexpected_line()
    requires vstd::laws_cmp::obeys_cmp::<&'static str>(),
{
    use policy::inventory_output::{LibtestListing, ListingRow, libtest_test_names};
    proof { reveal_strlit("same"); }
    let empty = LibtestListing::new();
    let first = empty.accept("same: test", ListingRow::Test("same"));
    assert(first is Ok);
    let first = first.unwrap();
    let repeated = first.accept("same: test", ListingRow::Test("same"));
    assert(repeated is Ok);
    let repeated = repeated.unwrap();
    assert(repeated.pending_names() =~= seq!["same", "same"]);
    let ghost pair = seq!["same"@, "same"@];
    assert(repeated.pending_names().map_values(|name: &str| name@) =~= pair);
    assert(pair.to_set() =~= set!["same"@]);
    assert(libtest_test_names(repeated.pending_names()) =~= set!["same"@]);
    let invalid = repeated.accept("2 tests, 0 benchmarks", ListingRow::Suite(2, 0));
    assert(invalid matches Err(error) && error@ == "malformed/duplicate libtest listing"@);

    let bad = LibtestListing::new().accept("  unexpected row \t", ListingRow::Unexpected);
    assert(bad matches Err(error) && error@ == "unexpected libtest listing: "@ + "  unexpected row \t"@);
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[should_panic]
fn runtime_expectation_keeps_its_failure_branch() {
    expect_true(false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binary_suffix_accepts_only_nonempty_lower_hex() {
    expect_true(policy::valid_binary_hash_suffix(&[48u8, 49, 50, 57]));
    expect_true(policy::valid_binary_hash_suffix(&[97u8, 98, 99, 100, 101, 102]));
    expect_true(!policy::valid_binary_hash_suffix(&[]));
    expect_true(!policy::valid_binary_hash_suffix(&[65u8, 48]));
    expect_true(!policy::valid_binary_hash_suffix(&[97u8, 45, 103]));
    expect_true(!policy::valid_binary_hash_suffix(&[47u8]));
    expect_true(!policy::valid_binary_hash_suffix(&[58u8]));
    expect_true(!policy::valid_binary_hash_suffix(&[96u8]));
    expect_true(!policy::valid_binary_hash_suffix(&[103u8]));
    expect_true(!policy::valid_binary_hash_suffix(&[255u8]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ordered_names_preserve_length_duplicates_and_full_text() {
    proof { reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("a\0"); }
    proof { assert("a"@[0] != "b"@[0]); }
    let first = ["a".to_owned(), "b".to_owned()];
    let same = ["a".to_owned(), "b".to_owned()];
    let changed = ["b".to_owned(), "a".to_owned()];
    let duplicate = ["a".to_owned(), "a".to_owned()];
    let short = ["a".to_owned()];
    let nul = ["a\0".to_owned(), "b".to_owned()];
    proof { assert(first@[0]@.len() == 1); assert(nul@[0]@.len() == 2); }
    expect_true(policy::same_name_sequence(&first, &same));
    expect_true(!policy::same_name_sequence(&first, &changed));
    expect_true(!policy::same_name_sequence(&first, &duplicate));
    expect_true(!policy::same_name_sequence(&first, &short));
    expect_true(!policy::same_name_sequence(&first, &nul));
    expect_true(policy::same_name_sequence(&duplicate, &duplicate));
    expect_true(policy::same_name_sequence(&[], &[]));
    let text = ["中\0\n".to_owned()];
    let same_text = ["中\0\n".to_owned()];
    expect_true(policy::same_name_sequence(&text, &same_text));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn suite_and_completion_counts_reject_incomplete_inventory() {
    expect_true(policy::valid_suite_counts(2, 0, 2, 2));
    expect_true(policy::valid_suite_counts(0, 0, 0, 0));
    expect_true(policy::valid_suite_counts(usize::MAX, 0, usize::MAX, usize::MAX));
    expect_true(!policy::valid_suite_counts(2, 1, 2, 2));
    expect_true(!policy::valid_suite_counts(1, 0, 2, 2));
    expect_true(!policy::valid_suite_counts(3, 0, 2, 2));
    expect_true(!policy::valid_suite_counts(2, 0, 2, 1));
    expect_true(!policy::valid_suite_counts(2, 0, 2, 3));
    expect_true(policy::valid_complete_listing(true, 3, 3));
    expect_true(policy::valid_complete_listing(true, 0, 0));
    expect_true(policy::valid_complete_listing(true, usize::MAX, usize::MAX));
    expect_true(!policy::valid_complete_listing(false, 3, 3));
    expect_true(!policy::valid_complete_listing(true, 2, 3));
    expect_true(!policy::valid_complete_listing(true, 4, 3));
}

}

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_set_equality_checks_members_not_only_counts() {
    let empty: BTreeSet<usize> = BTreeSet::new();
    let mut first = BTreeSet::new();
    first.insert(0usize);
    first.insert(usize::MAX);
    let mut same = BTreeSet::new();
    same.insert(usize::MAX);
    same.insert(0usize);
    let mut changed = BTreeSet::new();
    changed.insert(0usize);
    changed.insert(1usize);
    proof {
        assert(first@ =~= set![0usize, usize::MAX]);
        assert(same@ =~= set![0usize, usize::MAX]);
        assert(changed@ =~= set![0usize, 1usize]);
        assert(usize::MAX > 1);
        assert(first@.contains(usize::MAX));
        assert(!changed@.contains(usize::MAX));
        assert(first@ != changed@);
        assert(first@.contains(0usize) && same@.contains(0usize));
        assert(!first@.disjoint(same@));
    }
    expect_true(policy::inventory_members_empty(&empty));
    expect_true(!policy::inventory_members_empty(&first));
    expect_true(policy::same_inventory_members(&empty, &empty));
    expect_true(policy::same_inventory_members(&first, &same));
    proof { assert(first.deep_view().contains(usize::MAX)); assert(!changed.deep_view().contains(usize::MAX)); }
    expect_true(!policy::same_inventory_members(&first, &changed));
    expect_true(!policy::same_inventory_members(&first, &empty));
    expect_true(!policy::same_inventory_members(&empty, &first));
    expect_true(policy::disjoint_inventory_members(&first, &empty));
    proof { assert(first.deep_view().contains(0usize)); assert(same.deep_view().contains(0usize)); }
    expect_true(!policy::disjoint_inventory_members(&first, &same));
    let mut separate = BTreeSet::new();
    separate.insert(1usize);
    separate.insert(2usize);
    expect_true(policy::disjoint_inventory_members(&first, &separate));
    expect_true(policy::disjoint_inventory_members(&separate, &first));
    separate.insert(usize::MAX);
    expect_true(!policy::disjoint_inventory_members(&first, &separate));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_requires_complete_and_every_group_to_be_nonempty() {
    let empty: BTreeSet<usize> = BTreeSet::new();
    let mut complete = BTreeSet::new();
    complete.insert(7usize);
    let mut groups: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    expect_true(!policy::inventory_groups_nonempty(&complete, &groups));
    groups.insert(0, BTreeSet::new());
    expect_true(!policy::inventory_groups_nonempty(&complete, &groups));
    let mut first = BTreeSet::new();
    first.insert(7usize);
    groups.insert(0, first);
    expect_true(policy::inventory_groups_nonempty(&complete, &groups));
    expect_true(!policy::inventory_groups_nonempty(&empty, &groups));
    groups.insert(usize::MAX, BTreeSet::new());
    proof {
        assert(groups@.contains_key(usize::MAX));
        assert(groups@[usize::MAX]@.is_empty());
    }
    expect_true(!policy::inventory_groups_nonempty(&complete, &groups));
    let mut last = BTreeSet::new();
    last.insert(8usize);
    groups.insert(usize::MAX, last);
    expect_true(policy::inventory_groups_nonempty(&complete, &groups));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_group_merge_preserves_full_text_and_rejected_state()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { policy::string_comparison_uses_text(); }
    let alpha = "a\0\n".to_owned();
    let beta = "中".to_owned();
    let gamma = "a".to_owned();
    proof {
        reveal_strlit("a\0\n"); reveal_strlit("中"); reveal_strlit("a");
        assert(alpha@.len() == 3);
        assert(beta@.len() == 1);
        assert(gamma@.len() == 1);
        assert(beta@[0] != gamma@[0]);
    }
    let mut union = BTreeSet::new();
    union.insert(alpha.clone());
    let empty = BTreeSet::new();
    expect_true(policy::merge_disjoint_inventory_group(&mut union, &empty));
    let mut group = BTreeSet::new();
    group.insert(beta.clone());
    group.insert(gamma.clone());
    expect_true(policy::merge_disjoint_inventory_group(&mut union, &group));
    let mut expected = BTreeSet::new();
    expected.insert(alpha.clone());
    expected.insert(beta.clone());
    expected.insert(gamma.clone());
    proof {
        assert(union@ =~= set![alpha, beta, gamma]);
        assert(expected@ =~= set![alpha, beta, gamma]);
    }
    expect_true(policy::same_inventory_members(&union, &expected));
    let before = union.clone();
    proof { assert(before@ == union@); }
    let mut conflict = BTreeSet::new();
    conflict.insert(alpha.clone());
    conflict.insert("unseen".to_owned());
    proof {
        assert(union.deep_view().contains(alpha@));
        assert(conflict.deep_view().contains(alpha@));
        assert(!union.deep_view().disjoint(conflict.deep_view()));
    }
    expect_true(!policy::merge_disjoint_inventory_group(&mut union, &conflict));
    expect_true(policy::same_inventory_members(&union, &before));
    let mut initially_empty = BTreeSet::new();
    expect_true(policy::merge_disjoint_inventory_group(&mut initially_empty, &group));
    proof { assert(initially_empty@ =~= group@); }
    expect_true(policy::same_inventory_members(&initially_empty, &group));
}

}

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn partition_rejects_ignored_before_empty_and_empty_before_coverage()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { policy::string_comparison_uses_text(); }
    let empty: BTreeSet<String> = BTreeSet::new();
    let mut ignored = BTreeSet::new();
    ignored.insert("ignored\0中".to_owned());
    let mut groups: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    expect_true(match policy::decide_inventory_partition(&empty, &ignored, &groups) {
        policy::InventoryPartitionDecision::Ignored => true,
        _ => false,
    });
    expect_true(match policy::decide_inventory_partition(&empty, &empty, &groups) {
        policy::InventoryPartitionDecision::Empty => true,
        _ => false,
    });
    proof {
        assert(policy::inventory_all_members(groups@) =~= empty@);
        assert(policy::inventory_groups_disjoint(groups@));
    }
    expect_true(match policy::decide_result_partition(&empty, &groups) {
        policy::InventoryPartitionDecision::Complete => true,
        _ => false,
    });
    let mut complete = BTreeSet::new();
    complete.insert("one".to_owned());
    expect_true(match policy::decide_inventory_partition(&complete, &empty, &groups) {
        policy::InventoryPartitionDecision::Empty => true,
        _ => false,
    });
    groups.insert("empty\0中".to_owned(), BTreeSet::new());
    expect_true(match policy::decide_inventory_partition(&complete, &empty, &groups) {
        policy::InventoryPartitionDecision::Empty => true,
        _ => false,
    });
    expect_true(match policy::decide_inventory_partition(&complete, &ignored, &groups) {
        policy::InventoryPartitionDecision::Ignored => true,
        _ => false,
    });
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn partition_single_group_preserves_success_omission_addition_and_diagnostic_members()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { policy::string_comparison_uses_text(); }
    let alpha = "a\0中".to_owned();
    let beta = "b".to_owned();
    let id = "group\0\n中".to_owned();
    proof {
        reveal_strlit("a\0中"); reveal_strlit("b");
        assert(alpha@.len() == 3); assert(beta@.len() == 1);
        assert(alpha != beta);
    }
    let ignored: BTreeSet<String> = BTreeSet::new();
    let mut group = BTreeSet::new(); group.insert(alpha.clone());
    let mut complete = BTreeSet::new(); complete.insert(alpha.clone());
    let mut groups = BTreeMap::new(); groups.insert(id.clone(), group);
    proof {
        assert(policy::nonempty_inventory(complete@, groups@));
        assert(policy::inventory_all_members(groups@) =~= complete@);
        assert forall|key: String| !policy::inventory_overlapping_group(groups@, key) by {
            if groups@.contains_key(key) { assert(key == id); }
        }
    }
    expect_true(match policy::decide_inventory_partition(&complete, &ignored, &groups) {
        policy::InventoryPartitionDecision::Complete => true,
        _ => false,
    });
    complete.insert(beta.clone());
    proof {
        assert(policy::inventory_all_members(groups@) =~= set![alpha]);
        assert(complete@ =~= set![alpha, beta]);
        assert(!policy::inventory_all_members(groups@).contains(beta));
    }
    match policy::decide_inventory_partition(&complete, &ignored, &groups) {
        policy::InventoryPartitionDecision::Difference(observed) => {
            expect_true(observed.len() == 1);
            expect_true(observed.contains(&alpha));
            expect_true(!observed.contains(&beta));
        },
        _ => expect_true(false),
    }
    let mut missing = BTreeSet::new(); missing.insert(beta.clone());
    match policy::decide_inventory_partition(&missing, &ignored, &groups) {
        policy::InventoryPartitionDecision::Difference(observed) => {
            expect_true(observed.len() == 1);
            expect_true(observed.contains(&alpha));
            expect_true(!observed.contains(&beta));
        },
        _ => expect_true(false),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn partition_overlap_precedes_coverage_and_later_empty_group_precedes_overlap()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { policy::string_comparison_uses_text(); }
    let name = "shared\0中".to_owned();
    let first = "a".to_owned();
    let second = "long\0中".to_owned();
    let ignored: BTreeSet<String> = BTreeSet::new();
    let unrelated = "unrelated".to_owned();
    let mut complete = BTreeSet::new(); complete.insert(unrelated.clone());
    let mut one = BTreeSet::new(); one.insert(name.clone());
    let mut two = BTreeSet::new(); two.insert(name.clone());
    let mut groups = BTreeMap::new(); groups.insert(first.clone(), one);
    groups.insert(second.clone(), two);
    proof {
        reveal_strlit("shared\0中"); reveal_strlit("unrelated");
        reveal_strlit("a"); reveal_strlit("long\0中");
        assert(first@.len() != second@.len()); assert(first != second);
        assert(name@.len() != "unrelated"@.len());
        assert(name != unrelated);
        assert(groups@[first]@.contains(name));
        assert(groups@[second]@.contains(name));
        assert forall|key: String| groups@.contains_key(key)
            implies groups@[key]@ == set![name] by {
            assert(key == first || key == second);
        }
        assert forall|member: String| policy::inventory_all_members(groups@).contains(member)
            <==> member == name by {
            if policy::inventory_all_members(groups@).contains(member) {
                let key = choose|key: String| groups@.contains_key(key) && groups@[key]@.contains(member);
                assert(groups@[key]@ == set![name]);
            } else if member == name {
                assert(groups@[first]@.contains(member));
            }
        }
        assert(policy::inventory_all_members(groups@) =~= set![name]);
        assert(!groups@[first]@.disjoint(groups@[second]@));
        assert(groups@[first].deep_view().contains(name@));
        assert(groups@[second].deep_view().contains(name@));
        assert(!groups@[first].deep_view().disjoint(groups@[second].deep_view()));
        assert(!policy::inventory_groups_disjoint(groups@));
        assert(policy::nonempty_inventory(complete@, groups@));
    }
    match policy::decide_inventory_partition(&complete, &ignored, &groups) {
        policy::InventoryPartitionDecision::Overlap(id) => {
            expect_true(policy::same_name_sequence(&[id.clone()], &[first.clone()])
                || policy::same_name_sequence(&[id.clone()], &[second.clone()]));
        },
        policy::InventoryPartitionDecision::Difference(_) => expect_true(false),
        _ => expect_true(false),
    }
    let empty_id = "empty".to_owned();
    groups.insert(empty_id.clone(), BTreeSet::new());
    proof {
        assert(groups@.contains_key(empty_id));
        assert(groups@[empty_id]@.is_empty());
        assert(!policy::nonempty_inventory(complete@, groups@));
    }
    expect_true(match policy::decide_inventory_partition(&complete, &ignored, &groups) {
        policy::InventoryPartitionDecision::Empty => true,
        _ => false,
    });
}

}

verus! {

fn render_partition_detail(parts: [&str; 2]) -> (text: String)
    ensures text@ == parts[1]@,
{
    parts[1].to_owned()
}

fn format_partition_difference(_items: BTreeSet<String>) -> (text: String)
    ensures text@ == "difference\0中\n"@,
{
    "difference\0中\n".to_owned()
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn partition_response_keeps_fixed_errors_full_payload_and_success()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { policy::string_comparison_uses_text(); }
    match policy::inventory_partition_result(policy::InventoryPartitionDecision::Ignored,
        format_partition_difference, &render_partition_detail) {
        Err(message) => expect_true(policy::same_name_sequence(&[message],
            &["ignored tests cannot establish complete coverage".to_owned()])),
        Ok(()) => expect_true(false),
    }
    match policy::inventory_partition_result(policy::InventoryPartitionDecision::Empty,
        format_partition_difference, &render_partition_detail) {
        Err(message) => expect_true(policy::same_name_sequence(&[message],
            &["empty inventory/group".to_owned()])),
        Ok(()) => expect_true(false),
    }
    let id = "group\0中\n".to_owned();
    match policy::inventory_partition_result(policy::InventoryPartitionDecision::Overlap(&id),
        format_partition_difference, &render_partition_detail) {
        Err(message) => expect_true(policy::same_name_sequence(&[message], &[id.clone()])),
        Ok(()) => expect_true(false),
    }
    match policy::inventory_partition_result(policy::InventoryPartitionDecision::Difference(BTreeSet::new()),
        format_partition_difference, &render_partition_detail) {
        Err(message) => expect_true(policy::same_name_sequence(&[message], &["difference\0中\n".to_owned()])),
        Ok(()) => expect_true(false),
    }
    expect_true(policy::inventory_partition_result(policy::InventoryPartitionDecision::Complete,
        format_partition_difference, &render_partition_detail).is_ok());
    let ignored: BTreeSet<String> = BTreeSet::new();
    let mut complete = BTreeSet::new(); complete.insert(id.clone());
    let mut group = BTreeSet::new(); group.insert(id.clone());
    let mut groups = BTreeMap::new(); groups.insert("only".to_owned(), group);
    proof {
        assert(policy::nonempty_inventory(complete@, groups@));
        assert(policy::inventory_groups_disjoint(groups@));
        assert(policy::inventory_all_members(groups@) =~= complete@);
    }
    expect_true(policy::check_inventory_partition(&complete, &ignored, &groups,
        format_partition_difference, &render_partition_detail).is_ok());
    expect_true(policy::check_inventory_partition(&ignored, &ignored, &groups,
        format_partition_difference, &render_partition_detail).is_err());
}

}
