<a id="chrono-harness-ci-使用说明"></a>
# Work on chrono-harness-ci

[中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Project directory](https://github.com/chrono-harness/chrono-harness-main)

## Set up a checkout

Use `dev` for development and pull requests. Stable releases come from `main`. With mise installed, run these commands at the repository root.

```sh
mise trust
mise run harness-setup
```

Setup resolves the latest stable Chrono releases, verifies the platform checksums and refreshes [CLAUDE.md](../CLAUDE.md), also available at [AGENTS.md](../AGENTS.md). Reread the guide after setup. If synchronization fails, the previous rules remain available. Restore access to the upstream source and run setup again.

[Template answers](template-answers.yml) select `stable`. Keep the [installation request](installer/request.json) in sync. The [mise selector](../.config/mise/conf.d/selected-chrono-harness.toml) reads versions and platform checksums from the receipt. The `tool_versions` map accepts `stable`, `preview` or an exact release tag per tool. For a temporary switch, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. This selects the latest preview of each selected organization tool. Substitute `stable` or an exact `v` tag when appropriate. Repeat ordinary setup to restore the repository selection. [The CI installer](ci/install.sh) installs the registered check tools. Version selection applies equally to branches, tags and detached HEAD.

<a id="本仓验证"></a>
## Check a change

The [product](../crates/ci) and [native tests](../crates/ci-tests) build independently. Run `mise exec -- ./check.sh` at the repository root. The Git changes determine which proofs and native consumers to check for download admission, inventories and workflow generation. The aggregate reads the original unit outputs for the pinned candidate. On failure, inspect the original receipts and [recovery instructions](../README.md) before retrying.

Use `mise exec -- chrono-pr pr-reminders` to find outstanding work. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the PR number and full head commit. Use the [default PR template](../.github/PULL_REQUEST_TEMPLATE.md) or [Chinese template](../.github/PULL_REQUEST_TEMPLATE.zh-CN.md). Submit against `dev` and verify the required `check` on the PR and on landing.

Checks select platform-specific configuration and record the tools used. Git revision parsing needs Git 2.30 or later for `rev-parse --end-of-options`. The entry supports Bash 3 on macOS. Rust and Verus recipes select compatible versions and validate release downloads. See [dependency admission](https://github.com/chrono-harness/chrono-harness-main/pull/278).

For hosts using full worktree provenance and a standalone profile, a development push matching a registered `collection.push_baselines[].ref_prefix` runs the existing standalone check against the rule’s baseline. The job runs the selected business checks with the aggregate’s component installation Action. Ordinary PRs and dev/main merges retain unit and aggregate provenance receipts.

<a id="单元工作流的-actions-依赖"></a>
## Pin Actions for unit workflows

Set `"actions_lock": ".github/workflows/actions.lock"` at the top level of `.chrono-harness/ci/units.json` and remove `collection.checkout_action` and `collection.upload_artifact_action`. Generate the lock with GitHub’s `gh actions-lock`. Commit the lock and workflow together. The generator reads this workflow’s GitHub.com checkout and upload-artifact entries from the v0.0.3 lock and verifies repository identity and commit digest. Detection reads the same path at the event commit. You may also pin both Actions directly by full commit SHA.

Under `job_gating.component_actions`, map each job ID to a local composite Action directory, for example `{"detect":".chrono-harness/ci/fixed-components"}`. The generated workflow runs it between checkout and the registered bootstrap. Include it in detector `sparse_checkout` and in Dependabot’s github-actions `directories`. Pin upstream installers by full SHA. Update references in the composite Action when upgrading.

Hosts with workflow locks may use `{"detect":"$/.chrono-harness/ci/fixed-components"}`. This generates a same-repository Action reference. `gh actions-lock` reads the composite and records its remote dependencies. Refresh the lock using the host’s registered entry after changing a reference. Regenerate and verify the workflow.

This repository shares the [composite Action](ci/fixed-components/action.yml) and [installer](ci/install.sh) across detection, native verification and aggregation. The Action pins available component installers. The script uses the mise recipe for the remaining tools. Both verify platform release digests.

After local checks, push the branch and describe changes and verification in the PR. [Unit configuration](ci/units.json) selects `github-branch-publication` for `full_contexts.worktree_origin.source`. Hosted jobs use GitHub branch activity to verify provenance and first publication. PR prose explains the change.

<a id="github-actions-已选作业的检出"></a>
## Isolate a GitHub Actions checkout

**Use a disposable checkout with exclusive access.** Isolation removes remotes and remaining remote-tracking refs. For each command below, supply `EVENT CANDIDATE EVENT_REVISION` in that order. Use the event name, GitHub checkout commit and PR head or push before. For other events, pass an empty revision.

- `chrono-ci isolate-selected-job` verifies HEAD and both parents of a PR merge commit. It prints step outputs `hit` and `base`. A PR differing from the first parent returns true with that parent as base. Pushes and other events return true with an empty base. Event, Git or cleanup errors exit 2 with empty stdout.
- `chrono-ci isolate-optional-job` takes an additional `PATTERNS` argument, one full-path pattern per line. Blank lines and # comments are ignored. A leading ! excludes matches. Comparable pushes use before, fetching the fixed commit from origin as needed. New branches or unavailable before values yield true and an empty base. PRs use the verified first parent. In comparable ranges at least one included, unexcluded change yields true. Chrono matches common patterns. Runner Bash handles extended patterns.
- `chrono-ci isolate-required-job` takes an additional `CHANGED_PATHS` filename for detection. Use push before or the verified first PR parent. For a new branch, check the creation event and commit list against GITHUB_EVENT_PATH, GITHUB_REF, GITHUB_SERVER_URL and GITHUB_REPOSITORY. Choose the baseline from the comparison link. For multiple commits, authenticated gh checks fixed endpoints page by page. Duplicates, reaching the push payload limit, comparison conflicts or an unavailable baseline exit 2.
- `chrono-ci isolate-detected-job` takes two more arguments, `EXPECTED_BASE CHANGED_PATHS`. Require the first PR parent or ordinary push before to match the expected baseline. New branches use the detector’s verified baseline. Write NUL-separated UTF-8 paths in Git order, keeping both rename endpoints and first occurrences. An empty diff creates an empty file with `hit=false`. A retry clears the previous list first. Baseline mismatch or unavailability exits 2.

## Inspect the local worktree

`chrono-ci worktree-paths BASE OUTPUT` writes changes since BASE as NUL-delimited UTF-8 paths. It keeps both rename endpoints, ordinary untracked files, mode changes and link changes. Git and read failures exit 2.

`chrono-ci worktree-tree sha1|sha256` computes a candidate tree ID in memory from indexed paths and unignored untracked files. Hash disk bytes, symlink targets and executable bits with the selected format for both blobs and trees. Any execute bit, including mode 0654, gives 100755. Paths and link targets must be UTF-8. Omit missing paths and reject gitlink directories. Git and read failures exit 2.

`chrono-ci worktree-inventory` reads the stage-zero index and ordinary unignored, untracked files at the current Git worktree root. It prints a JSON array sorted by UTF-16 path code units. Each item has `path`, Git octal `index_mode` (null for untracked), `kind`, `effective_mode` and `link_target`.

| Kind | Effective mode | Link target |
| --- | --- | --- |
| absent (indexed deletion) | null | null |
| regular | 100644 or 100755 with any execute bit | null |
| symlink | 120000 | original UTF-8 target including trailing newlines |

An empty inventory prints `[]` and exits 0. Read errors, invalid UTF-8, unmerged entries, unsupported types or symlink ancestors exit 2 with empty stdout.

## Check results and keep evidence

`chrono-ci check-selected-jobs` reads GitHub jobs from `CHRONO_CI_NEEDS` and unit booleans from `CHRONO_UNIT_SELECTION`. Set `CHRONO_JOB_POLICY` to name the detector, identity output and prerequisites. With `{"detector":"detect","identity_output":"unit","prerequisites":{"prepare":{"unit":"build","outputs":{"ready":"true"}}},"excluded":["comparison"]}`, a selected build requires prepare to succeed with ready set to the string true and build to succeed with its own name in unit. Otherwise both must skip. The host checks excluded jobs separately. Exit 0 indicates agreement, 1 a scheduling or identity mismatch and 2 malformed input.

In a dependency landing workflow, run `chrono-ci landed-report BASE CANDIDATE --runner .chrono-harness/bin/chrono-harness --upload-prefix host` from the pinned host root. Use the revisions just checked and the upload job’s relative checkout directory. The pinned runner reads a local report or retained reference and checks commits and verdicts. Configured full local verdicts may be pass or warn. Success exits 0. Read or verdict failures exit 1. When GITHUB_OUTPUT is writable the command appends multiline `paths` for located evidence even on failure, so the job can preserve originals.

<a id="本地工作树维护"></a>
## Maintain local worktrees

In the primary checkout, `mise run harness-setup` installs or refreshes maintenance every two hours for this clone using the [pinned worker](maintenance-worker.toml). CI and linked checkouts skip installation. To skip this installation only, use `CHRONO_WORKTREE_TIMER=off mise run harness-setup`. Remove an existing service in the primary checkout with `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`.

After upgrading, run `mise exec -- chrono-worktree status --host-root .` to inspect registrations and protections. Existing registrations remain unchanged. Review ownership, outstanding work and the [cleanup policy](cleanup.json) first. In the primary checkout set path to each registered checkout’s absolute path and run `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy` separately. If refused, preserve the files and follow the receipt.

The previous policy evaluated reuse and deletion 23 and 24 hours after creation. Both now require 24 consecutive idle hours since first observation, managed use and last write. Take a lease for read-only access. Preserve active or unidentified work, undelivered diagnostics and unsuccessful preservation attempts. Maintenance keeps the original branch. Use original_ref, index_ref and retained_ref in the source_preservation receipt to [restore and compare in a fresh directory](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50).

### Cargo caches in handed-off task directories

Install Worktree 0.5.0 or newer on the primary before enabling [linked maintenance](worktree.json). The two-hour service runs the [primary checkout's adapter](maintain-linked.sh) under the machine and checkout leases. It looks only under `.chrono-harness/state/<number>-<task>/target/debug/incremental/`. The parent state directory is the dispatch trigger. It stays in place.

After more than 24 hours without writes or metadata changes, the adapter can remove single-link rustc object files, pre-LTO bitcode and known incremental tables. It checks the Cargo tag, build lock file, volume, physical path, Git index and readers. Active or unmarked caches, links, locks, unknown files, build diagnostics, release tools and original reports stay in place. An unreadable index or an incomplete deletion fails the operation.

Check the selected program, exit and output in `linked_scratch_maintenance` and compare the actual cache size before and after the round. For a changed primary registration, check its ownership and use the migration above for that path only. To roll back, remove the selection while the new reader is still installed, verify the old configuration and then restore the previous worker. Cargo rebuilds released files on demand.
