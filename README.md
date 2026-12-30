# chrono-harness-ci

[中文](README.zh-CN.md) · [Setup and contribution](.chrono-harness/USAGE.md) · [Product specification](spec/catalog.json)

`chrono-ci` generates host workflows and selects the jobs that need to run. Use this guide to configure a host, [trace a report](#trace-unit-reports-by-run) or [share compute time](#share-a-compute-budget).

CI exchanges requirements, process projections and trace results over pipes or files. The 1 MiB requirements request and 64 KiB trace request limits still apply. Both directions select the file channel independently at 64 MiB or above a smaller pipe budget. The caller supplies a private directory in `CHRONO_BULK_V1`. Check the operation, length, file identity and SHA-256 before decoding. Only a successful process can return a file. Keep existing validation and never rerun a failed command to switch channels.

CI verifies the complete export from capture, capture-delta, pair and compose after the process succeeds. The process receipt keeps the actual stdout bytes, including any file receipt. The snapshot remains at the requested output path.

## Get started

Follow the [setup guide](.chrono-harness/USAGE.md). Run `mise exec -- chrono-ci --version` to identify the installed release. In a build from this source, use `chrono-ci --help` for English and `chrono-ci --help zh-CN` for Chinese. For `E_HISTORY_MISSING`, fetch the missing fixed commit and repeat the original check.

Run `mise exec -- ./check.sh` at this repository’s root. The mise recipe pins Verus. The changes select checks for download admission, inventories and generation.

Hosts using units need [chrono-judge-ci](https://github.com/chrono-harness/chrono-harness-judge-ci) with `requirements-v1`. Pin versions and checksums with the host package manager. Scoped checks use the judge registered in the check configuration. Full checks resolve it on PATH. Override either with top-level `requirements_program`, for example `.chrono-harness/bin/chrono-judge-ci`. Detection and aggregation both query it. Ordinary workflow generation and verification can run independently.

Local collection rereads the installed runner and checks SHA-256 for unit reports. The registered file may link to a package manager installation. Its parent directories must be real directories inside the repository.

The product and dedicated tests build separately using this repository’s manifests. The host’s `chrono-harness` supplies Git event operations, input preparation, collection and test inventories. For hosts with rolling logs, `chrono-diagnostics cli-events-v1` receives process start, completion and diagnostic events. This repository owns workflow rendering, unit selection and GitHub event handling.

## Configure a workflow

**Prepare a selected check.** A single `chrono-github-ci/v4` job with a scoped check may declare `"selected_preparation":{"test":"test:library","argv":["ci/prepare-library","restore"],"timeout_seconds":120}`. Register the test in the scoped check units and the executable and preparation inputs in the host registry. The CI input producer queries the registered judge's `requirements-v1` for the fixed candidate and base. It runs the tracked executable in the checkout only if the declared test is selected, using the declared deadline and omitting acquisition credentials. The original selection and any preparation process are retained with the input originals. For a recoverable cache miss, the preparation command returns success and reports the miss. The canonical check still runs the original build and tests. A preparation error is a check-input failure with its own original.

**Bind branches.** In `template_branch_binding`, register an `answers` path and `template_repository` in owner/repo form. The template source and unconfigured copies select the default branch from events. Once setup writes the answers, regenerate to project the bound default and other registered names into case-sensitive native `branches` filters. After renaming the default branch, rerun setup and commit the result.

**Reuse native checks and caches.** Register `chrono-github-cache-actions/v1` under `.chrono-harness/ci/`. Set `jobs.<job>.command` to the native argument array, `action_path` to `.github/actions/<name>/action.yml` and `persistent_cache` to the existing `chrono-github-cache/v1` registration. Run the following from the host root with CONFIG set to that path.

```sh
chrono-ci generate --host-root . --config "$CONFIG"
chrono-ci verify --host-root . --config "$CONFIG"
```

Call the generated Action with `uses: ./.github/actions/<name>` after installing tools. Duplicate savers fail before writing any Actions. The planner checks cache directories. Register the native Action’s download directory as a planner cache too.

**Call from a parent workflow.** For single jobs, set `workflow_call_only: true`. The parent subscribes to PRs and pushes, calls `uses: ./.github/workflows/file-checks.yml` and uses `needs` to gate releases. The generated job checks fixed commits from the caller event. Declare base, candidate and initial for manual ranges. Standalone jobs check out the candidate in the original dispatch even if the run ref differs.

**Cache registered build outputs in the single `check` job.** In `chrono-github-ci/v4`, register `persistent_cache.jobs.check` using `chrono-github-cache/v1`. Name the existing planner program, its host registry, the consumer, and its cache IDs. The job runs the consumer's `prepare` arguments in a step before planning, so the planner and its input probes are available before the original bootstrap. GitHub Actions applies the preparation's `GITHUB_PATH` and `GITHUB_ENV` updates before the planner step. In the `chrono-cache/v2` registry, register the platform, toolchain and build inputs and the producer's output directories. Enable `verify_contents`, `recover_failed_restores`, and `recover_unconfirmed_restores`. Select `restore: "exact"` or select `restore: "compatible"` with `refresh_sources: true` for a native incremental producer. Declare every file whose timestamp the producer uses to decide whether to rebuild. The planner verifies restored contents, discards rejected restores, and refreshes input timestamps for verified compatible hits before the normal bootstrap and canonical check. The job remains `check` and uploads its original evidence.

Set `persistent_cache.protected_save` to an object such as `{"repository_id":123,"branch":"dev"}` for saving. A successful producer can save sealed outputs on a push to that exact protected branch in that repository. Use `save_after_bootstrap` for outputs produced by bootstrap. Use `save_caches: []` for a restore-only consumer. Regenerate and verify using the same config path with the commands above.

When `protected_save` is set, a download cache's `save_job` also requires a successful push job for that repository and exact protected branch. Restore still runs before preparation and bootstrap. The installer verifies the restored downloads against its own pins.

For reusable unit workflows set `collection.workflow_call_only` to true and register a top-level `reusable_caller` such as `{"workflow":".github/workflows/verify-files.yml","job":"files"}`. Use the calling job’s displayed name. Grant `contents: read` and `actions: read` in the caller. Aggregation uses the caller workflow and fully qualified job names to retrieve original records.

**Run standalone checks.** In `chrono-github-units/v2`, point `standalone_profile` to an existing `chrono-ci-check/v3` profile. Use a runner that can select this profile for bare `chrono-harness check`. Branch creation and manual runs use that command and reuse aggregate’s component installer. The first commit inventories the candidate. A new branch with history uses the registered baseline. Manual runs accept full base and candidate IDs or `initial=true` and a parentless candidate. Ordinary PRs and landing pushes use full units and aggregation.

**Select the default branch.** Include `":default"` in `collection.push_branches` or `collection.pull_request_branches` alongside literal names. For example, `["dev",":default"]` selects dev and the current default. GitHub evaluates push branches or PR targets against `repository.default_branch` before assigning runners. Set `collection.branch_creation_base_ref` to `":default"` to take the new branch baseline ref from the same event. Ordinary pushes use before and after.

**Select integration targets.** Put `"integration/**"` in both `push_branches` and `pull_request_branches` in a v4 config or a unit workflow’s `collection`. Use static names such as `["dev","integration/**"]`. A reusable caller must subscribe to the same events. A PR from `feature/fix` to `integration/release/a` checks the pinned merge commit. Later pushes check the actual before/after range. Branch creation keeps its own baseline, which may use `":default"`.

Keep development `push_baselines` outside `refs/heads/integration/`. Avoid exclusions covering integration branches and PR filters covering `feature/`. Use disjoint literal prefixes such as `dependabot/**` because an ambiguous wildcard can also select a feature branch. A push-only registration leaves the development baseline policy in effect.

With `generated_template_baseline: true`, a parentless initial default-branch push checks the recorded template repository, branch activity during creation and the pinned source commit’s push workflow and successful native steps. For an identical complete Git tree, standalone verification compares both file inventories at source and candidate. Evidence includes the source, workflow, jobs and original queries. If no source or tree matches, use the ordinary parentless inventory.

**Set job names and credentials.** Enable `job_gating.aggregate_name_by_event: true` for names such as `<collection.name> / pull_request` and `<collection.name> / push`. Branch protection can require the PR name and pushes still run their checks. If detector bootstrap needs original Actions artifacts, opt into `job_gating.detector.bootstrap_github_token: true` to pass the workflow’s existing read-only token as GH_TOKEN. The default omits it.

## Verify push and PR provenance

Full hosts register `retained_inputs` and other input paths in `full_contexts.worktree_origin`, and an upload directory in `job_gating.detector.evidence_directory`. An ordinary target push checks the complete native before/after range. Units and aggregate share v2 context with `run_kind` push, `base` and `dev_tip` equal to before and `candidate` equal to after. Pin compatible versions of chrono-ci, the [registration judge](https://github.com/chrono-harness/chrono-harness-judge-registration/issues/392) and the [workflow judge](https://github.com/chrono-harness/chrono-harness-judge-workflow/issues/197) together. Registration checks the push range and originals first. Older versions fail on missing `branch_ref` before workflow evaluation. PRs handle branch admission. Pushes verify current code and originals.

Ordinary PRs default to `github-branch-publication`. The detector ignores PR prose and local worktree records. It reads source and target branch activity, finds the unique source branch creation, then follows GitHub cursors until the last target update before publication is unambiguous. A fixed commit comparison verifies ancestry. Missing activity, same-second target updates, source mismatch or unprovable history cause errors. After a bot force-push rebuild, trace activity from the fixed head through after/before pairs to the same creation and verify the original fork remains an ancestor. The host runs integration checks here. `github_branch_publication` preserves remote repository, branch, first commit, time and activity ID. The workflow judge applies the host’s branch categories and freshness thresholds.

For [revisions on a fixed target](https://github.com/chrono-harness/chrono-harness-ci/issues/388), use `full_contexts.worktree_origin.source = "github-fixed-head-publication"`. In a same-repository PR, baseline, fork point and target at branch creation must agree. When head differs from first publication, follow branch activity back to creation. Store head, activity and published_at under `github_branch_publication.head_publication`. Keep the original time and branch start. Repeated publication of one head, broken activity chains and time conflicts fail. The workflow judge checks input age on the PR.

For [initial publication](https://github.com/chrono-harness/chrono-harness-ci/issues/189), register numeric GitHub IDs in `full_contexts.worktree_origin.initial_publication` in the parentless first commit. Lean4Human uses owner_id 363726305, template_id 1479728351 and actor_id 363727369. To record the first publication SHA, optionally specify one registration file such as `"registration_path":"lean/targets.json"`. The second range applies only to the same publisher’s immediate direct single-parent push to that file. Verify the organization, template and first two default-branch activities for branch creation and advancement to the only child. Run the registered standalone profile across before/after with original activity IDs.

For a [data correction](https://github.com/chrono-harness/chrono-harness-ci/issues/352), set `"correction_path":"problem.json"` in the same declaration at both endpoints. Use a distinct path. A direct default-branch push from the original publisher qualifies for full standalone checking only if a validly signed single-parent commit authored by that bot changes only that existing regular file’s contents. The receipt binds path, signed commit and parent. The host validates data format and allowed business states.

For promotion, map destination to source in `full_contexts.worktree_origin.promotions`, for example `{"main":"dev"}`. Read the push workflow and successful aggregate on the source branch for the fixed commit. A fast-forward uses actual before/after. A promotion PR checks both merge parents and landing rechecks the original PR. After confirmation, the same required aggregate checks the complete range using `standalone_profile`. Detector artifacts retain original GitHub responses. Aggregate inputs retain source run, attempt and job. Ordinary delivery PRs keep their registered units and aggregation.

## Transfer inputs between units and aggregation

**Cross-platform checks.** Set `units.<unit>.judge_config` to the candidate’s registered host configuration when native units run on another platform. Aggregation checks the seven actual executables and digests using that candidate’s Git selection, configuration and judge registration. Without the field, all seven digests must match the aggregate. Keep one governance context across jobs.

**Shared inputs.** Hosts such as Copier can set `job_gating.detector.shared_input_unit` to a registered unit ID. When that unit and another are selected, the detector captures both endpoints using the chosen unit’s configuration and stores the originals once. Other units check each file before omitting duplicate uploads. Aggregation restores original paths from the producing detector attempt after checking SHA-256 and length. A failed unit still uploads its full diagnostic directory. Match the detector’s platform and tools to the selected unit. Hosts relying on a single upload receipt for delivery retain complete, separate unit artifacts.

**Different platforms.** The aggregate verifies original input pair digests, fixed policies at both endpoints and source jobs. Unit reports keep business originals. Run chrono-inputs with `capture-delta --scope collection` locally against the same two commits. Install the local tools in `collection.bootstrap`. For example, a macOS aggregate reading Verus’s Rust sysroot needs matching Rust. Keep the captured pair in the registered collection upload directory and link each source unit by digest.

**Capture a baseline.** Current Inputs captures the selected unit or delta at the candidate. For a fresh baseline, CI invokes `capture` or `capture-delta` in the separate checkout with the absolute `--candidate-root`, fixed `--base` and `--candidate`, and the baseline as `--commit`. The candidate session supplies both registrations. Inputs checks the baseline root, HEAD and selected tracked files before pairing.

Historical installation declarations remain data. Fresh capture neither links nor downloads historical tools. Registered protected unit originals still require source, platform, scope, digest and length checks.

**No selected units.** With `retained_inputs`, detection runs `chrono-inputs capture-delta` at both actual fixed checkouts. Registration computes required files across the DELTA. Publish the pair, original map, one blob per digest and original receipts in `evidence_directory`. Pin map path, digest and production attempt in detector outputs. Bootstrap must supply pinned chrono-inputs with capture-delta and registration with `collection-inputs-v1`. Check out fixed configuration and required workspace files. Preserve original capture errors.

**Reuse a successful push during compiler migration.** In `full_contexts.worktree_origin.baseline_unit_originals`, key each entry by unit ID. Supply baseline commit, protected branch, GitHub run, attempt, artifact_id, a 64-character hexadecimal archive_sha256 and a full-commit download_action for actions/download-artifact. Include RUNNER_TEMP in the managed check’s `environment.inherit` for the official download directory. Artifacts must remain available on GitHub. Detection verifies endpoints and source. The unit uses the official Action and checks effective configuration, successful same-unit report, original candidate snapshot and each file’s SHA-256 and length before pairing with current tools. This applies only to the registered baseline commit. Remove the entry after migration lands.

If the detector uploaded shared inputs, include `detector_artifact` with artifact_id and archive_sha256. Check both archives against repository, successful push, commit and attempt. Recover shared files and manifest digest from the original event. Verify bytes against the unit report.

For an unprotected default release branch with independent builds, use `protected_registration`. Its branch, pinned commit and repository path identify a JSON registration landed on protected history. Set schema to `chrono-ci-default-branch-baseline/v1` and list repository, workflow, unit, branch, commit, run, attempt, artifact_id and archive_sha256 for each original. Detection checks the GitHub default branch, registration commit’s protected ancestry and artifact identity. The same collector verifies the actual default-branch push, unit and originals. Retire the temporary registration with those originals on expiry or migration completion.

**Compose inputs.** When all selected units share the aggregate’s platform or the detector supplies a zero-unit projection, `check --collect` calls `chrono-inputs compose` and keeps source manifests and receipts. Take pairs and blob maps from verified unit reports of the same parent run, or the detector upload for zero units. Partial reruns use the actual producing attempt. Missing originals, digest mismatches and expired uploads fail with retained evidence. Keep business environments aligned with their registrations. Put transport variables such as CHRONO_CI_NEEDS, GITHUB_JOB and attempt in `canonical_check.inputs.inherit_environment`. Keep credentials under host custody. Bootstrap must put pinned chrono-inputs and current dependencies on PATH. The current runner state paths have no input retention policy. Find original bytes, process status and transfer addresses in the upload directory.

<a id="按运行查询单元原件"></a>
## Trace unit reports by run

Install chrono-harness and authenticate gh for Actions read access to the target repository. Run `chrono-ci trace-run-v1` with a single JSON object of at most 64 KiB on stdin. This historical example illustrates the request shape. Availability depends on artifact retention.

```json
{"repository":"chrono-harness/chrono-harness-example","run_id":48983451344,"attempt":2,"unit":"harness"}
```

Use the aggregate attempt for `attempt`. Optional unit and job_id identify the unit and job in the collection record. Set failure_id to a finding’s code or ID, or a failed operation name. The query reads GitHub originals without changing them, downloads an available bundle as needed and removes its temporary directory afterwards. Older manifests without a latest attempt use the original job ID. Each gh call has a 300-second limit and 16 MiB output cap. Downloaded bundles also need temporary disk space.

1. A valid query returns `chrono-ci-trace/v1` on stdout and exits 0. Only `status=resolved` confirms a match. For missing, transport or conflict, read diagnostics. Invalid requests exit 2.
2. Inspect `gather.json` for collection status, `manifest.json` for paths and digests and `check.json` for judgment.status and reasons. A gathered-unjudged collection still needs the aggregate verdict. Unit attempt is the producer attempt. latest_job_attempt identifies the job attempt. The default check covers unit bytes collected in the aggregate bundle. Artifact IDs locate producer archives.
3. To compare independently, add `"verify_originals":true`. Fetch check.json separately from each producer archive. Inspect original_report_sha256 and report_bytes_equal. If unavailable, original_gap records the missing original while the aggregate copy and other evidence stay readable. Unit inputs.identity comes from the original report. The process field comes from `chrono-harness judge-evidence-v1` on PATH using process-trace. Missing or unsupported observations remain unknown.

Standalone uploads may declare `.chrono-harness/state/collection/`. Use original github.run_id and github.run_attempt in artifact names. For failure_id, judgment.failure keeps the original result and location. judgment.exit_code is the judge exit. A failure before scheduling can leave operations empty.

Without an aggregate, read standalone upload declarations from the run’s fixed workflow commit. Accept only a unique explicit upload of `.chrono-harness/state/check.json` matching job and upload time. The standalone and operations fields identify the archive and actual processes. judgment.candidate comes from the original request and verdict. Units failing before collection retain verifiable preparation steps and digests. The aggregate stays missing.

## Compare one registered unit

Run `chrono-ci compare-scoped-unit CONFIG BASE CANDIDATE RUN SELECTED NATIVE_STATUS NATIVE_UNIT` in the candidate Git checkout. The registration specifies the unit, operation, program/args/version_args, unit contract file, new evidence directory under `.chrono-harness/state/`, timeout and output limits, and explicitly declared and inherited environment. Supply both native and Chrono executions with the same registered operation. Install the pinned `chrono-harness`, `chrono-judge-routes` and `chrono-judge-projects` on PATH.

The command uses the two judges to prepare and check the scoped plan, execute the operation, replay its receipt and compare its actual exit with the native job result. When both runs report a failed operation, agreement succeeds and the retained process receipt includes the nonzero exit. Use a fresh evidence directory for each comparison.

`chrono-ci bind-units CONTRACT CHANGED_PATHS BASE CANDIDATE RUN JSON_SELECTION` binds the candidate, path-manifest digest and registered selection to this run. The producer exports that JSON as `CHRONO_UNIT_BINDING`. Each observed job runs `chrono-ci record-unit UNIT EXIT` to emit an original job output named `receipt`. The aggregate sets `CHRONO_UNIT_SELECTION` and `CHRONO_CI_NEEDS` to the selected units and native job observations and runs `chrono-ci check-unit-receipts`. Every selected unit requires one successful receipt with identical base, candidate, plan, run and unit. The host also enforces its native prerequisite and job status policy. In the `CHRONO_JOB_POLICY` for `check-selected-jobs`, declare unconditionally required jobs with `"required":["comparison"]`. Every listed job must be present and successful even when no units are selected.

<a id="共享计算预算"></a>
## Share a compute budget

`chrono-ci run-budget FILE MAX_SECONDS ACTIVE_ENV [--shell-status] -- PROGRAM [ARG...]` holds the balance file lock while running the child and charges elapsed monotonic seconds. The child inherits stdin, stdout and stderr. ACTIVE_ENV is set to 1 so the outermost call measures nested execution. GNU Coreutils terminates the process group on timeout. Use timeout on Linux and gtimeout from `brew install coreutils` on macOS. With --shell-status, SIGTERM returns 143. The default takes the low eight bits of the raw process return value and returns 241 for that signal.

### Carry a compute allowance between jobs

Run `chrono-ci budget-seconds read FILE MAX_SECONDS` to print the remaining seconds under a nonblocking exclusive file lock. Pass that value to `chrono-ci budget-seconds restore FILE MAX_SECONDS VALUE` in the receiving job. Both commands accept finite binary64 seconds in the inclusive interval from zero through the unsigned whole-second cap. Restore publishes the validated decimal text atomically and fails if the destination exists. The host owns the cap, command timing and job output name.

Run `chrono-ci budget-seconds charge FILE MAX_SECONDS LIMIT_FILE` after a job to obtain the assigned `limit` and whole `remaining` seconds as JSON. The timer is read under the same exclusive lock. The assigned file contains a positive integer at most `MAX_SECONDS`. A finite balance is rounded down and must be between zero and the assigned limit, inclusive. For example, a final balance of 6.5 against a six-second limit yields six remaining seconds.

### Divide a compute allowance across worker batches

Run `chrono-ci allocate-batches` with a JSON request on stdin. Supply positive whole `seconds`, a `minimum_batch_size`, a `displaced_stage` and ordered `waves`. Each wave lists batches with a globally unique string `id`, a positive `size`, an additional `load`, a `stage` and a `tail_weight`. The response maps each ID to its whole seconds, stage and deferred flag. Input order determines ties and cumulative rounding.

`chrono-ci batch-dependencies` reads a selected ID and an ordered schedule from stdin, for example `{"selected":"b","batches":[{"id":"a","phase":[0,0],"inputs":[]},{"id":"b","phase":[1,0],"inputs":["a"]}]}`. It returns the selected batch’s direct `inputs`, `prior` batch IDs in declaration order, `has_later`, and `is_prerequisite` if any batch names the selection as an input. The two unsigned phase coordinates are ordered lexicographically. Unknown selections and duplicate batch IDs fail the query.

`chrono-ci allocate-weighted-seconds` redistributes a whole-second allowance in the supplied order. Pass `{"seconds":7,"weights":[1,2,3]}` on stdin to receive `[1,2,4]`. The command takes unsigned 32-bit seconds and positive unsigned 32-bit weights with a total that fits in 64 bits. Each share is the difference between adjacent rounded-down cumulative allocations. Every share must be positive. An empty list returns `[]`. An unfunded weight reports its zero-based index and exits before writing an allocation.

In a wave with multiple batches, the first largest batch becomes the initial tail when its size exceeds both the minimum and the integer square root of the total size across waves. Another batch can take that slot with a tail weight strictly greater than the initial tail's size plus load. With no initial tail, the first maximum positive tail weight wins. Moving the initial tail raises its stage to at least the displaced stage. A deferred batch uses stage zero and its deferred flag selects it for last execution.

Each batch receives a weight equal to its size plus the rounded-up mean batch size across waves. Add its load unless an initial tail kept the last slot. The command rounds down the allowance at each cumulative weight boundary and returns the difference between consecutive boundaries. A zero-second share or an invalid batch fails the whole request.

## Check groups, paths and protected artifacts

Run `chrono-ci check-result-partition` with a JSON object on stdin, for example `{"members":["a"],"groups":{"first":["a"],"idle":[]}}`. Each array represents a set of member names. The command exits 0 when the named groups are pairwise disjoint and their union equals the complete set, including an empty plan. It exits 1 for an overlap, omission, addition or malformed request.

`chrono-ci read-changed-paths CHANGED_PATHS` prints the manifest as a JSON array, preserving path order and duplicates. An empty file produces `[]` and a missing file produces `null`. Read errors, malformed UTF-8, unterminated records and paths containing empty, `.` or `..` components fail the command.

`chrono-ci select-path-unit UNIT CHANGED_PATHS` reads a JSON array of pattern lines on stdin and a NUL-terminated list of changed relative UTF-8 paths from the named file. A `[unit-id]` section declares the job's patterns and `[*]` adds shared includes. On each path, a leading `!` excludes it from that job, `*` matches any text including directory separators, and `?` matches one Unicode character. The command prints `true` if any included path survives that job's exclusions and `false` otherwise.

`chrono-ci protected-artifacts --stage-parent DIR` stages verified GitHub Actions archives in newest-artifact-ID order. Its JSON request names the repository and numeric repository ID, artifact, allowed branches, workflow path, job, and upload step. Set `max_candidates`, `archive_bytes`, `total_bytes`, `metadata_bytes`, `timeout_ms` and `request_timeout_ms` for the scan. Set `provenance_workers` to a value from 1 through 4 to check independent producers concurrently. The default is 1. Downloads follow artifact-ID order within the shared byte budget. The command examines the first 100 matching artifacts and the first 100 jobs of each selected attempt. A matching artifact must come from a successful push on protected branch history and carry the downloaded archive’s size and SHA-256. The result identifies the staged directory, ordered archives and verified producer fields. The caller owns that temporary directory.

### Verify an active publisher attempt

After a workflow dispatch, `chrono-ci classify-workflow-dispatch` classifies one `gh api --include` observation offline. Send a JSON object on stdin with `success` (gh exited zero), `attempt` (1 through 4), `now` (Unix seconds), `stdout` (including HTTP headers) and `stderr`. Keep request inputs with the caller. The JSON reply contains an `action` field.

| Action | Caller behavior |
| --- | --- |
| `run` | Track the positive `id` from the response. |
| `retry` | Wait `seconds` before resending. Only confirmed rate rejections on attempts 1 through 3 qualify. |
| `reject` | Report the explicit rejection. |
| `observe` | Look up the child by its workflow identity. Never resend on an uncertain reply, including an empty 204 or a classifier failure. |

Run `chrono-ci verify-active-publisher RUN ATTEMPT SOURCE BATCH` before downloading the publisher's plan and again immediately before writing checkpoints. Supply `GITHUB_REPOSITORY` and an authenticated `gh` on PATH with permission to read Actions runs on GitHub.com. Set `CHRONO_PUBLISHER_POLICY` to a JSON object in the protected worker workflow. This example enables a named manual publisher.

```json
{
  "workflow": ".github/workflows/publish.yml",
  "default_branch": "dev",
  "automatic_events": ["push", "schedule"],
  "manual_actor": "release-operator"
}
```

Each invocation makes a fresh GET for the current run. It retries only temporary transport failures and rate limits, with at most four requests, a 120-second limit per request, and a 65-minute deadline for the invocation's read. Rate-limit backoff honors GitHub's retry and reset headers. The first successful observation is final for that invocation. Its run ID, attempt, workflow path, branch, repository and head repository must match, and its status must be `in_progress`. A `workflow_dispatch` requires `manual_actor` to match both GitHub actor fields. Omit that field or set it to null to disable manual admission.

`RUN`, `ATTEMPT` and `BATCH` use positive decimal notation. `SOURCE` is the worker's selected target revision, encoded as 40 lowercase hexadecimal characters. The caller binds that revision and batch to the downloaded publisher plan. Exit 0 admits the call. Invalid input, a failed read, or a rejected observation exits 2 with a diagnostic on stderr. Stdout is empty on success and failure.

## Locate sibling files and select tools

`chrono-ci sibling-files SUFFIX` reads a JSON array of registered path patterns from stdin. It returns the sorted, unique sibling paths ending in the literal suffix. For example, lock files can select the project descriptors beside them. A recursive `**` segment visits visible directories. A segment beginning with a dot can select hidden entries. Sibling names may themselves begin with a dot. Searches stay in the working directory, including when an input names a directory alias. An empty match returns an empty JSON array.

`chrono-ci source-tool-route PROFILE --controller SHA` inspects the committed configuration path type in the selected Git checkout. A checked-out regular file yields `route=pinned`. Absence at a historical commit yields `route=historical`. Explicit replay workflows may pass `--exact true` or `--exact false` in place of the controller SHA. Exit 2 covers a missing required current profile, a registered file absent from checkout, symlinks and Git read failures. The caller selects the corresponding tool. The installer verifies configuration content and release digests.

<a id="工作流判定的证明"></a>
## Verify workflow decisions

Run `mise exec -- ./check.sh` here. After building the actual library and running native tests, the entry invokes pinned Verus separately for production and test roots. Compare the actual arguments, process output and compiler dependency lists for each operation.

| Production root | Consumer and independent expectations |
| --- | --- |
| `verified_literals.rs` | gating.rs checks native job status and identity. Generation, cache, release and startup use registered projections. ci-tests/tests/verified_literals.rs covers predicates and production projections. |
| `verified_download.rs` | gather.rs parses HTTP status from original download stderr. Attempts, time budget and registered statuses control retries. ci-tests/tests/verified_download.rs checks conflicts, success, failure and budget boundaries. |
| `verified_inventory.rs` | test-inventory checks real test listings, ignored tests and groups. Nonempty, disjoint groups must cover the full list. ci-tests/tests/verified_inventory.rs covers list and set boundaries. |

Generation and detection share a preflight. Check GitHub’s 500,000-byte limit on rendered workflows before checking paths and reading files. Only NotFound counts as absence. Propagate decoding and other I/O errors. Verus uses the decoding result, leading ownership marker and complete content to accept, flag drift or schedule writing. Detection also compares pinned Git objects and checkout files with verified byte equality.

The proofs cover data returned by processes. Host acceptance still checks GitHub transfers, the selected test executable, its listing and actual file contents against their producers’ originals.

<a id="本仓本地检查的清理"></a>
## Retain evidence and clean up

A worktree lease spans the entire local check. Under `.chrono-harness/state/`, look in `preparation/` for preparation inputs and original reports, `ci/` for unit results and `collection/` for aggregation. Proof libraries and compiler dependency lists remain in `ci-proofs/` through native consumption and receipt handoff. Native builds use `native-check/`. Copy evidence you still need to durable storage before daily cleanup.

From the primary checkout, run one maintenance pass with

```sh
mise exec -- chrono-worktree maintain --host-root . --config .chrono-harness/worktree.json
```

An exclusive worker checks identity, leases and source preservation before reclaiming eligible outputs. A calendar batch shares one deadline. When running with an exclusive lease, the scheduler reclaims registered idle directories. Inspect and transfer earlier contents before explicitly taking over directories predating registration. Ordinary task worktrees idle for 24 consecutive hours can be reclaimed after preserving unique sources. Retain originals still in use. Rotate worktree logs and disposition reports after the one-day window and once current readers finish. mise holds the shared packages. The repository’s bin/ contains links.

Update behavior, acceptance and dependencies with implementation PRs. At the [project entry](https://github.com/chrono-harness/chrono-harness-main) run `mise exec -- chrono-spec list ci`. See the [catalog](spec/catalog.json) and [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
