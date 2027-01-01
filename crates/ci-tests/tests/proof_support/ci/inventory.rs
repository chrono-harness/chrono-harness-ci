#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
fn failed_inventory_keeps_its_failed_outcome() {
    use super::policy::inventory_output::{inventory_summary, listing_status};
    let failed: Result<u8, u8> = Err(7);
    let valid: Result<u8, u8> = Ok(3);
    let status = listing_status(&failed);
    let passed = listing_status(&valid);
    let unsealed = inventory_summary(failed, Err(9u8));
    let sealed: Result<(), u8> = Ok(());
    assert(status@ == "failed"@);
    assert(passed@ == "passed"@);
    assert(unsealed is Err && unsealed->Err_0 == (Err::<u8, u8>(7u8), 9u8));
    let failed_but_sealed = inventory_summary(Err::<u8, u8>(7), sealed);
    let sealed_valid = inventory_summary(valid, sealed);
    assert(failed_but_sealed->Ok_0 == Err::<u8, u8>(7u8));
    assert(sealed_valid->Ok_0 == Ok::<u8, u8>(3u8));
}

fn only_the_unique_inventory_project_can_supply_groups() {
    use super::policy::inventory_output::bind_inventory_project;
    let projects = [1u8, 7, 0, 2];
    let missing = bind_inventory_project(projects.as_slice(), Ok(None),
        |_: &u8| -> bool requires false, { false });
    assert(missing == Err::<&u8, &str>("inventory group binding drift"));

    let matched = bind_inventory_project(projects.as_slice(), Ok(Some(1)),
        |row: &u8| -> (matched: bool) requires *row == 7, ensures matched, { true });
    assert(matched == Ok(&projects[1]));
    let drift = bind_inventory_project(projects.as_slice(), Ok(Some(1)),
        |row: &u8| -> (matched: bool) requires *row == 7, ensures !matched, { false });
    assert(drift == Err::<&u8, &str>("inventory group binding drift"));

    let repeated = [1u8, 7, 0, 9];
    let duplicate = bind_inventory_project(repeated.as_slice(), Err(()),
        |_: &u8| -> bool requires false, { false });
    assert(duplicate == Err::<&u8, &str>("inventory group binding drift"));
    let outside = bind_inventory_project(projects.as_slice(), Ok(Some(4)),
        |_: &u8| -> bool requires false, { false });
    assert(outside == Err::<&u8, &str>("inventory group binding drift"));
}

fn inventory_directory_uses_only_an_adopted_path() {
    use super::policy::inventory_output::inventory_report_directory;
    let local = inventory_report_directory(false,
        || -> Result<(String, bool), String> requires false, { Err(String::new()) });
    assert(local == Ok::<Option<String>, String>(None));
    let rejected = inventory_report_directory(true,
        || -> (created: Result<(String, bool), String>)
            ensures created matches Ok((_, adopted)) && !adopted,
            { Ok((String::from_str("reports-owned"), false)) });
    assert(rejected matches Err(error) && error@ == "inventory retention policy disappeared"@);
    let admitted = inventory_report_directory(true,
        || -> (created: Result<(String, bool), String>)
            ensures created matches Ok((path, adopted)) && adopted && path@ == "reports-owned"@,
            { Ok((String::from_str("reports-owned"), true)) });
    assert(admitted matches Ok(Some(path)) && path@ == "reports-owned"@);
}

fn inventory_complete_failure_skips_retain_and_keeps_listing_error_first() {
    use super::policy::inventory_output::finish_inventory;
    let unsealed = finish_inventory(
        true,
        "reports-owned",
        Err::<u8, String>(String::from_str("listing failed")),
        |directory: &str, status: &'static str| -> (completed: Result<(), String>)
            requires directory@ == "reports-owned"@, status@ == "failed"@,
            ensures completed matches Err(error) && error@ == "complete refused"@,
            { Err(String::from_str("complete refused")) },
        |_: &str| -> Result<(), String> requires false, { Ok(()) },
        |_: u8, _: &str| -> u8 requires false, { 0 },
    );
    assert(unsealed matches Err(error) && error@ ==
        "listing failed"@ + "; "@ + "inventory publication: "@ + "complete refused"@
            + "; report_directory="@ + "reports-owned"@);
}

fn inventory_retain_failure_stops_summary_and_local_bypasses_publication() {
    use super::policy::inventory_output::finish_inventory;
    let local = finish_inventory(
        false, "reports", Ok::<u8, String>(3),
        |_: &str, _: &'static str| -> Result<(), String> requires false, { Ok(()) },
        |_: &str| -> Result<(), String> requires false, { Ok(()) },
        |_: u8, _: &str| -> u8 requires false, { 0 },
    );
    assert(local == Ok::<u8, String>(3));

    let not_retained = finish_inventory(
        true, "reports-owned", Ok::<u8, String>(3),
        |directory: &str, status: &'static str| -> (completed: Result<(), String>)
            requires directory@ == "reports-owned"@, status@ == "passed"@,
            ensures completed is Ok, { Ok(()) },
        |directory: &str| -> (retained: Result<(), String>)
            requires directory@ == "reports-owned"@,
            ensures retained matches Err(error) && error@ == "retain refused"@,
            { Err(String::from_str("retain refused")) },
        |_: u8, _: &str| -> u8 requires false, { 0 },
    );
    assert(not_retained matches Err(error) && error@ ==
        "inventory publication: "@ + "retain refused"@ + "; report_directory="@ + "reports-owned"@);
}

fn inventory_retain_failure_preserves_an_earlier_listing_error() {
    use super::policy::inventory_output::finish_inventory;
    let not_retained = finish_inventory(
        true, "reports-owned", Err::<u8, String>(String::from_str("listing failed")),
        |directory: &str, status: &'static str| -> (completed: Result<(), String>)
            requires directory@ == "reports-owned"@, status@ == "failed"@,
            ensures completed is Ok, { Ok(()) },
        |directory: &str| -> (retained: Result<(), String>)
            requires directory@ == "reports-owned"@,
            ensures retained matches Err(error) && error@ == "retain refused"@,
            { Err(String::from_str("retain refused")) },
        |_: u8, _: &str| -> u8 requires false, { 0 },
    );
    assert(not_retained matches Err(error) && error@ ==
        "listing failed"@ + "; "@ + "inventory publication: "@ + "retain refused"@
            + "; report_directory="@ + "reports-owned"@);
}
}
