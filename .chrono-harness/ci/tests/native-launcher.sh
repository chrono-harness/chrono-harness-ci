#!/usr/bin/env bash
set -eu

# Run the Bash entry itself, with every command boundary replaced.
dirname() { [[ $# == 1 && $1 == "$0" ]] || return 71; printf '.\n'; }
function /usr/bin/uname { [[ $# == 1 && $1 == -sm ]] || return 72; printf '%s\n' "$platform"; }
function exec {
    [[ $1 == ".chrono-harness/ci/seeds/chrono-host-bootstrap-$expected_asset" ]] || return 73
    [[ $2 == component-check-v1 && $3 == "$0" && $4 == "${BASH_VERSINFO[0]}" && $5 == --bash-messages ]] || return 74
    shift 9
    [[ $1 == .chrono-harness/ci/native-check.json ]] || return 75
    shift
    [[ $# == "$argc" && ${1-} == "$mode" && ${2-} == "$extra" ]] || return 76
    if [[ ${CARGO_INCREMENTAL+x} ]]; then
        [[ $(declare -p CARGO_INCREMENTAL) == 'declare -x '* ]] || return 77
    fi
    [[ $before == "$(overrides)" ]] || return 78
    printf 'incremental=%s\n' "${CARGO_INCREMENTAL-unset}"
    if [[ $status != 0 ]]; then printf 'child error\n' >&2; fi
    return "$status"
}

overrides() {
    printf '%s\n' "${CARGO_TARGET_DIR-unset}" "${CARGO_BUILD_TARGET_DIR-unset}" "${CARGO_BUILD_BUILD_DIR-unset}" \
        "${CARGO_BUILD_INCREMENTAL-unset}" "${CARGO_PROFILE_DEV_INCREMENTAL-unset}" "${CARGO_PROFILE_TEST_INCREMENTAL-unset}"
}

run_case() {
    local mode=$1 setting=$2 want=$3 status=${4-0} extra=${5-} argc=1 rc=0 result before
    [[ $mode ]] || argc=0
    [[ ! $extra ]] || argc=2
    result=$(
        unset CARGO_INCREMENTAL CARGO_TARGET_DIR CARGO_BUILD_TARGET_DIR CARGO_BUILD_BUILD_DIR
        unset CARGO_BUILD_INCREMENTAL CARGO_PROFILE_DEV_INCREMENTAL CARGO_PROFILE_TEST_INCREMENTAL
        if [[ $setting ]]; then export "$setting"; fi
        before=$(overrides)
        set --
        if [[ $mode ]]; then set -- "$mode"; fi
        if [[ $extra ]]; then set -- "$@" "$extra"; fi
        . ./check.sh 2>&1
    ) || rc=$?
    if [[ $status != 0 ]]; then want="$want"$'\nchild error'; fi
    if [[ $rc != "$status" || $result != "incremental=$want" ]]; then
        printf 'platform=%s mode=%s setting=%s expected=%s exit=%s actual=%s exit=%s\n' \
            "$platform" "$mode" "$setting" "$want" "$status" "$result" "$rc" >&2
        return 79
    fi
}

for platform in 'Darwin arm64' 'Linux x86_64'; do
    case $platform in Darwin*) expected_asset=macos-aarch64 ;; Linux*) expected_asset=linux-x86_64 ;; esac
    run_case '' '' unset
    run_case --native-in-directory '' unset 2
    run_case --native '' unset 2 'extra argument'
    run_case --native 'CARGO_TARGET_DIR=caller target' unset
    run_case --native 'CARGO_BUILD_TARGET_DIR=shared target' unset
    run_case --native 'CARGO_BUILD_BUILD_DIR=shared build' unset
    run_case --native CARGO_BUILD_INCREMENTAL=true unset
    run_case --native CARGO_PROFILE_DEV_INCREMENTAL=true unset
    run_case --native CARGO_PROFILE_TEST_INCREMENTAL=true unset
    run_case --native CARGO_INCREMENTAL=1 1
    run_case --native CARGO_INCREMENTAL=0 0
    run_case --native CARGO_INCREMENTAL= ''
    run_case --native '' 0
    run_case --native '' 0 101
done
