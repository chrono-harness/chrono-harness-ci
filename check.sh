#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  /bin/sh .chrono-harness/ci/install.sh
  export PATH="$PWD/.chrono-harness/bin:$PATH"
  export CHRONO_CHECK_SOURCE=${CHRONO_CHECK_SOURCE:-local}
  exec .chrono-harness/bin/chrono-harness check
fi
if [[ $# -ne 1 || $1 != --native ]]; then
  echo 'usage: ./check.sh [--native]' >&2
  exit 2
fi
scratch_root=$(pwd -P)/.chrono-harness/state/native-check
mkdir -p "$scratch_root"
scratch=$(mktemp -d "$scratch_root/check.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$scratch/cargo}"
cargo fmt --check --manifest-path crates/ci/Cargo.toml
product=crates/ci/Cargo.toml
cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/build.jsonl"
cargo fmt --check --manifest-path crates/ci-tests/Cargo.toml
CHRONO_TEST_CI="$CARGO_TARGET_DIR/debug/chrono-ci" cargo test --locked --manifest-path crates/ci-tests/Cargo.toml
coverage_failure() {
  echo "E_VERUS_COVERAGE: $*" >&2
  exit 1
}

# Read the exact library selected by Cargo in the build of the tested executable.
stem=$(chrono-host-bootstrap select-native-cargo-library "$(pwd -P)/$product" "$scratch/build.jsonl") ||
  coverage_failure "native library was not identified"
chrono-host-bootstrap check-compiler-sources native "$stem" src/actions_lock.rs src/units.rs src/migrate.rs src/check_inputs.rs src/native_inputs.rs src/codec.rs src/files.rs src/landed_report.rs src/verified_literals.rs src/cache.rs src/downloads.rs src/gating.rs \
  src/branch_creation.rs src/allocation.rs src/path_units.rs src/budget.rs src/incremental_receipts.rs src/scoped.rs src/selected_checkout.rs src/selected_jobs.rs src/input_siblings.rs src/worktree_manifest.rs src/release.rs src/lib.rs src/startup.rs src/verified_download.rs \
  src/verified_inventory.rs src/inventory.rs src/full.rs src/cache_action.rs src/artifact_source.rs src/gather.rs src/observed.rs src/requirements.rs src/runtime_session.rs src/storage.rs src/initial.rs src/preparation.rs src/event_git.rs src/active_publisher.rs src/publisher_transport.rs ||
  coverage_failure "native library differs from required sources"

src=crates/ci/src
tests=crates/ci-tests/tests
include=$tests/../../ci/src
support=$tests/proof_support/ci
literals_operation=verify.ci-literals
downloads_operation=verify.ci-downloads
inventory_operation=verify.ci-inventory
downloads_tests_operation=verify.ci-downloads-tests
literals_tests_operation=verify.ci-literals-tests
inventory_tests_operation=verify.ci-inventory-tests

chrono-host-bootstrap check-compiler-sources proof ".chrono-harness/state/ci-proofs/$literals_operation.rlib" "$src/verified_literals.rs" \
  "$src/actions_lock.rs" "$src/allocation.rs" "$src/branch_creation.rs" "$src/budget.rs" "$src/cache_action.rs" "$src/cache.rs" "$src/check_inputs.rs" "$src/codec.rs" "$src/downloads.rs" "$src/files.rs" "$src/gating.rs" "$src/incremental_receipts.rs" "$src/landed_report.rs" "$src/input_siblings.rs" "$src/migrate.rs" "$src/native_inputs.rs" "$src/path_units.rs" "$src/release.rs" "$src/scoped.rs" "$src/selected_checkout.rs" "$src/selected_jobs.rs" "$src/lib.rs" \
  "$src/startup.rs" "$src/units.rs" "$src/worktree_manifest.rs" "$src/runtime_session.rs" "$src/main.rs" "$src/event_git.rs" "$src/full.rs" "$src/initial.rs" "$src/preparation.rs" "$src/storage.rs"
chrono-host-bootstrap check-compiler-sources proof ".chrono-harness/state/ci-proofs/$downloads_operation.rlib" "$src/verified_download.rs" "$src/observed.rs" "$src/requirements.rs" "$src/active_publisher.rs" "$src/publisher_transport.rs" "$src/artifact_source.rs" "$src/gather.rs"
chrono-host-bootstrap check-compiler-sources proof ".chrono-harness/state/ci-proofs/$inventory_operation.rlib" "$src/verified_inventory.rs" \
  "$src/inventory.rs"
chrono-host-bootstrap check-compiler-sources proof ".chrono-harness/state/ci-proofs/$downloads_tests_operation.rlib" "$tests/verified_download.rs" "$include/verified_download.rs" "$include/observed.rs" "$include/requirements.rs" "$include/active_publisher.rs" "$include/publisher_transport.rs" "$include/artifact_source.rs" "$include/gather.rs" "$tests/active_publisher.rs" "$tests/fixtures/mock_publisher_gh.rs"
chrono-host-bootstrap check-compiler-sources proof ".chrono-harness/state/ci-proofs/$literals_tests_operation.rlib" "$tests/verified_literals.rs" "$tests/native_inputs.rs" \
  "$tests/fixtures/mock_diagnostics.rs" "$tests/fixtures/mock_timeout.rs" "$tests/fixtures/mock_worktree_git.rs" "$tests/native_cache_action.rs" "$tests/actions_lock.rs" "$support/cache.rs" "$support/gating.rs" "$support/initial_short.rs" \
  "$include/verified_literals.rs" "$include/actions_lock.rs" "$include/allocation.rs" "$include/branch_creation.rs" "$include/budget.rs" "$include/cache_action.rs" "$include/cache.rs" "$include/check_inputs.rs" "$include/codec.rs" "$include/downloads.rs" "$include/files.rs" "$include/gating.rs" "$include/incremental_receipts.rs" "$include/landed_report.rs" \
  "$include/input_siblings.rs" "$include/migrate.rs" "$include/native_inputs.rs" "$include/path_units.rs" "$include/release.rs" "$include/scoped.rs" "$include/selected_checkout.rs" "$include/selected_jobs.rs" "$include/lib.rs" "$include/startup.rs" "$include/units.rs" "$include/worktree_manifest.rs" "$include/runtime_session.rs" "$include/main.rs" "$include/event_git.rs" "$include/full.rs" "$include/initial.rs" "$include/preparation.rs" "$include/storage.rs" "$support/release.rs" \
  "$support/retained_receipts.rs" "$support/short.rs" \
  "$support/../worktree/support/diagnostic_copy.rs" "$support/startup.rs"
chrono-host-bootstrap check-compiler-sources proof ".chrono-harness/state/ci-proofs/$inventory_tests_operation.rlib" "$tests/verified_inventory.rs" \
  "$support/inventory.rs" "$include/verified_inventory.rs" "$include/inventory.rs"
