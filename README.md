# chrono-harness-ci

## 按运行查询单元原件

独立报告上传可声明 `.chrono-harness/state/collection/`，工件名中的 `github.run_id` 与 `github.run_attempt` 使用当次原值。按 `failure_id` 查询时，`judgment.failure` 保留原结果及位置，`judgment.exit_code` 是判官退出码。若在调度前失败，`operations` 可以为空。

运行未提供汇总包时，查询从该次工作流的固定提交读取独立上传声明。只采用唯一明确上传 `.chrono-harness/state/check.json`、作业与上传时间匹配的原件。独立报告的 `standalone` 和 `operations` 分别指向上传归档和实际进程，`judgment.candidate` 来自原始请求和裁决。收集前失败的单元保留可核实的准备操作和摘要，汇总仍标为缺失。

需要独立比对时，在请求中加入 `"verify_originals":true`。查询从各原生产尝试的归档分别取得 `check.json`，输出 `original_report_sha256` 与 `report_bytes_equal`。没有取到原件时返回 `original_gap`，已取得的汇总副本、作业与其他单元证据继续可读。单元的 `inputs.identity` 取自原报告，操作的 `process` 由 PATH 中的 `chrono-harness judge-evidence-v1` 按 `process-trace` 返回。缺失或不支持时该操作保留未知。

在装有 `chrono-harness` 和已获目标仓 Actions 读取权限的 `gh` 的环境运行 `chrono-ci trace-run-v1`。标准输入是一个不超过 64 KiB 的 JSON 对象，例如

```json
{"repository":"chrono-harness/chrono-harness-example","run_id":48983451344,"attempt":2,"unit":"harness"}
```

`attempt` 指汇总尝试。可选的 `unit`、`job_id` 指单元及收集记录中的作业 ID，`failure_id` 指汇总 finding 的 code 或 id，或失败操作名。查询按需下载现有汇总包到临时目录，只读 GitHub 原件，结束后释放目录。旧收集清单缺少最新尝试时按作业原 ID 读取。每次调用 gh 的时限为 300 秒，输出限制为 16 MiB，下载包另占临时磁盘。

合法请求在标准输出返回 `chrono-ci-trace/v1` 并退出 0。先读 `status`。只有 `resolved` 表示查询命中，`missing`、`transport` 和 `conflict` 的具体原因见 `diagnostics`。无效请求退出 2。汇总包中的 `gather.json` 给出收集状态，`manifest.json` 给出单元原件的路径和摘要，`check.json` 给出 `judgment.status` 及采纳或拒绝依据。单元 `attempt` 是原生产尝试，`latest_job_attempt` 是作业尝试。此处核对的是汇总包内已收取的单元报告字节，原生产归档通过工件 ID 定位。

生成宿主 CI 工作流并计算执行范围。

在仓库根目录运行 `mise exec -- ./check.sh`。本仓的 mise 配置固定 Verus 版本，按变更验证下载准入、库存和工作流生成。

使用执行单元的宿主还须安装支持 `requirements-v1` 的 `chrono-judge-ci`。宿主通过自己的包管理器固定版本和校验值。scoped 默认使用检查配置中登记的判官程序，full 默认从 PATH 解析 chrono-judge-ci。自定义判官或安装位置可在单元工作流配置的顶层以 `requirements_program` 指定安装位置，例如 `.chrono-harness/bin/chrono-judge-ci`。scoped 和 full 的检测、汇总都使用这个查询入口。普通工作流的生成和核对可单独运行。

本地收集会重新读取已安装 runner 的字节，为单元报告核对 SHA-256。登记的 runner 文件可以是指向包管理器安装位置的符号链接，父目录须在本仓真实目录内。

`chrono-ci` 和其专属测试以本仓清单独立构建。执行 Git 事件、准备检查输入、收集报告和核对测试清单时，CI 使用宿主选定的 `chrono-harness` 可执行程序。宿主启用滚动日志时，`chrono-diagnostics cli-events-v1` 接收 CI 进程的起止状态与诊断。CI 的工作流投影、单元选择和 GitHub 事件处理由本仓维护。

单元工作流提供 `template_branch_binding`，登记 `answers` 路径和 `template_repository`（owner/repo）。模板源和未设置的副本按事件选择默认分支。新宿主设置写入答案后，同一生成器把已绑定的默认分支与其他登记名称投影到 GitHub 的原生 `branches` 过滤器，区分大小写。默认分支改名后重新运行宿主设置并提交生成结果。

独立仓库可以在现有 GitHub 作业中使用自己的原生检查命令和编译缓存。在 `.chrono-harness/ci/` 登记 `chrono-github-cache-actions/v1`，其中 `jobs.<job>.command` 是原命令的参数数组，`action_path` 是本仓 `.github/actions/<名称>/action.yml`，`persistent_cache` 采用现有 `chrono-github-cache/v1` 登记。运行 `chrono-ci generate --host-root . --config <登记路径>`，在工具已安装的 GitHub 作业中以 `uses: ./.github/actions/<名称>` 调用生成的 action。相同登记使用 `chrono-ci verify` 检查。重复保存者会在写任何 action 前报错，缓存目录由规划器核对。原生 action 的下载目录也作为规划器缓存登记。

已有 PR 和发布汇总的宿主可在单作业配置设置 `workflow_call_only: true`。生成器将文件检查登记为 GitHub 可复用工作流。父作业用 `uses: ./.github/workflows/file-checks.yml` 调用，再用 `needs` 把结果纳入发布条件。父工作流负责订阅 PR 和 push，生成的作业使用调用方事件和原有固定提交检查。父工作流支持手动范围时声明原有的 base、candidate、initial 输入。独立作业从原始手动事件检出 candidate，允许它与工作流运行的 ref 不同。

可复用的单元工作流在 `collection.workflow_call_only` 设置 `true`，并在顶层登记 `reusable_caller`，例如 `{"workflow":".github/workflows/verify-files.yml","job":"files"}`。其中 `job` 是调用作业在 GitHub 上显示的名称。调用方授予 `contents: read` 和 `actions: read`。汇总按调用方工作流和完整作业名称收取原始执行记录。

完整单元宿主可在 `chrono-github-units/v2` 顶层填写 `standalone_profile`，指向已有的 `chrono-ci-check/v3` 检查配方。生成工作流在创建分支或手工运行时执行裸 `chrono-harness check`。首次提交盘点候选树。创建有历史的分支时使用登记的基线，手工运行接受完整的 `base` 和 `candidate`，或 `initial=true` 与无父的 `candidate`。普通 PR 和落地推送执行登记的完整单元与汇总。Runner 需要支持按该字段选择裸检查配方。 独立作业复用 aggregate 已登记的组件安装 Action。

从同一模板创建、默认分支各异的宿主，可以在 `collection.push_branches` 和 `collection.pull_request_branches` 数组中登记 `":default"`。例如 `["dev", ":default"]` 为开发分支及当前 GitHub 仓库的默认分支执行检查。选择该项时，同组其他项使用分支名称。GitHub 在作业分配运行器前按事件的 `repository.default_branch` 选择 push 分支或 PR 目标。将 `collection.branch_creation_base_ref` 也设为 `":default"`，创建其他分支时便从同一宿主事件确定基线引用。普通落地推送仍用固定的 before 和 after。

通过 GitHub 模板生成新仓库的宿主可同时设置 `generated_template_baseline: true`。默认分支的无父首个 push 会核对 GitHub 记录的来源仓库、创建期间的分支活动、固定源提交的 push 工作流和成功执行的原生检查步骤。检出相同的完整 Git 树后，裸检查以该源提交和候选提交为端点，核对两端的文件登记。来源、工作流、作业及其原始查询随作业证据保留。没有匹配来源或树时执行原有的无父清单检查。

宿主可设置 `job_gating.aggregate_name_by_event: true`，让汇总作业报告 `<collection.name> / pull_request` 或 `<collection.name> / push`。同一分支接收两类事件时，分支保护可指定 PR 名称，分支 push 继续运行已登记的检查。

需要在 detector 的启动步骤读取 Actions 原始产物时，宿主可登记 `job_gating.detector.bootstrap_github_token: true`。生成的步骤通过 `GH_TOKEN` 接收该工作流已有的只读凭据，默认不传递。

完整判官宿主可在 `full_contexts.worktree_origin` 登记 `retained_inputs` 和交付时使用的 `integration_evidence` 路径，同时在 `job_gating.detector.evidence_directory` 登记上传目录。在带有实际本地工作树上下文的分支上，`chrono-ci worktree-origin --context .chrono-harness/state/local/context.json` 输出可放到 PR 正文首行的来源记录。它保留工作树分支、起点、出生时间、角色和来源摘要。各 GitHub 作业从本次 detector 取得统一观察时间，读取自己登记的输入路径。普通合并推送从原 PR 检查的 detector 产物恢复来源。两父关系不符、产物已过期或来源冲突时，报错和 GitHub 命令回执写在 detector 的上传目录。

从 GitHub 首次发布分支核对来源的宿主，可在上述登记中选择 `full_contexts.worktree_origin.source = "github-branch-publication"`。检测器分别读取 PR 源仓和目标仓的分支活动，按来源分支筛选创建活动并确认其唯一，再沿 GitHub 游标读取目标提交，直到确认发布前最后一次更新的时间没有歧义，并用 GitHub 的固定提交比较核对共同祖先。缺少活动、同秒目标更新、来源错配或无法证明提交历史时会报错。机器人强推重建分支时，检测器从本次固定 head 沿原生分支活动的 after/before 逐项追溯至同一创建记录，核对原分叉点仍是当前 head 的祖先。在 PR 检测回执中保留这条链，合并后即使源分支已删除，也可按原观察时间验收。宿主在这个入口运行集成检查，原生上下文的 `github_branch_publication` 保留远端的仓库、分支、首次提交、时间和活动 ID。工作流判官仍使用宿主登记的分支类别和新鲜度阈值。作者本机的工作树创建时间与角色由已有的本地工作树入口提供。

在固定目标上反复修订投稿的宿主，可选择 `full_contexts.worktree_origin.source = "github-fixed-head-publication"`。同仓 PR 的基线、分叉点与分支创建时的目标提交必须一致。head 与首次发布提交不同时，检测器从 GitHub 取得该分支的活动，沿当前 head 追溯到原始创建记录。在 `github_branch_publication.head_publication` 保留 `head`、`activity` 和 `published_at`，首次发布时间和分支起点保持原值。重复发布同一 head、活动断链或时间冲突会导致检查失败。落地重放原 PR 接纳时的活动，工作流判官据此核对输入年龄。[固定目标上的证明修订](https://github.com/chrono-harness/chrono-harness-ci/issues/388)

生成宿主的发布服务可在 `full_contexts.worktree_origin.initial_publication` 登记三个 GitHub 数字 ID。Lean4Human 的 `owner_id` 为 363726305，`template_id` 为 1479728351，`actor_id` 为 363727369。登记须已存在于无父的首提交。如果登记必须引用首次发布的 SHA，可加上唯一的登记文件路径，如 `"registration_path":"lean/targets.json"`。检查器只在下一次活动是同一发布者对该文件的直接单亲推送时选中第二个范围。检测器核对仓库所属组织和源模板，读取默认分支最早的两条活动，确认该服务创建分支并将首提交直接推进至唯一子提交。汇总作业随后使用已登记的 `standalone_profile` 检查推送的完整 before/after 范围，输入包含原始活动 ID。[首次发布需求](https://github.com/chrono-harness/chrono-harness-ci/issues/189)

如需在宿主生成内容后校正一份已有数据文件，在同一 `initial_publication` 中选择 `"correction_path":"problem.json"`。路径不能与登记文件相同。基线和候选须使用同一声明。仅当原发布者在默认分支直接推送一个签名有效、由该 Bot 编写的单亲提交，且两个固定树之间只修改该普通文件的内容时，检测器才为这次校正选择完整 `standalone_profile` 检查。回执绑定路径、签名提交和父提交。数据格式和允许校正的业务状态由宿主验证。[校正需求](https://github.com/chrono-harness/chrono-harness-ci/issues/352)

对于从开发分支晋升到稳定分支的宿主，可在 `full_contexts.worktree_origin.promotions` 登记目标和来源，例如 `{"main":"dev"}`。检测器读取固定提交在来源分支的 push 工作流和已执行成功的汇总作业。快进使用实际 push 的 before 和 after，晋升 PR 校验合并提交的双亲；合并落地再核对原 PR。确认晋升后，分支保护所需的同一汇总作业使用已登记的 `standalone_profile` 验证完整范围。检测器的产物保留 GitHub 原始响应，汇总作业的输入保留来源 run、attempt 和汇总 job。普通工作树交付 PR 继续由已登记的单元和汇总检查。

当原生单元与汇总作业运行在不同平台时，在 `units.<单元>.judge_config` 填写该单元在候选提交中登记的宿主配置路径。汇总使用同一候选提交的 Git 选择表、该配置和判官登记，核对单元实际使用的七个可执行文件及其摘要。各单元与汇总仍须使用同一份治理上下文。省略该字段时，单元的七项摘要须与汇总完全一致。

Copier 等多个单元使用同一工具链的宿主可在 `job_gating.detector.shared_input_unit` 填写一个登记的单元 ID。该单元和另一单元同时入选时，detector 按所选单元的配置取得两端输入，随自己的原始工件保存一次。其他单元逐个核对实际字节，再从上传列表排除已有副本。汇总读取原 detector attempt，以 SHA-256 和长度复核内容并恢复各单元的原地址。单元执行失败仍上传其完整诊断目录。这个选项要求 detector 使用所选单元的运行平台和工具安装，采用单个上传回执确认交付的宿主继续使用独立完整的单元工件。

当原生单元的已登记平台与汇总端不同时，汇总核对原始输入对的摘要、两端固定政策与来源作业。各单元的报告继续保留业务原件。汇总使用本机登记和支持 `capture-delta --scope collection` 的 chrono-inputs 采集同一对提交。宿主须在 `collection.bootstrap` 安装该投影依赖的本机工具。例如，macOS 汇总读取 Verus 的 Rust sysroot 时，需要在该作业安装对应版本的 Rust。汇总把采集到的输入对保留在登记的 collection 上传目录，并按摘要关联各来源单元。

原生单元的 `check --unit` 用当前安装的 `chrono-inputs` 对固定候选执行带单元的 `capture`，在独立检出的固定基线采集原件，再用 `pair` 写入登记路径。基线已登记同名单元时沿用其范围。首次迁移没有同名单元时采集基线自身的声明。若当前安装无法满足基线的摘要或其他声明，采集返回原错误。首迁移的两个提交均须包含可读取的输入配置。用同一份登记引导安装当前工具，基线临时检出仅用于读取。

基线登记的工具链与候选不同时，CI 也能读取发行文件。Verus 使用基线 mise 配方中的官方 ZIP 和 SHA-256。Rust 使用对应版本在 static.rust-lang.org 发布的清单及组件归档。CI 只将所需的普通文件写入本次基线临时目录，按宿主登记逐项核对摘要及已声明的长度。当前 Inputs 和 Registration 依据固定提交、平台与单元选择生成原件。存在受保护原件登记的单元继续使用该次 push 的原件。

启用 `retained_inputs` 后，零单元 DELTA 由 detector 对实际检出的两个固定端点分别执行 `chrono-inputs capture-delta`。所需文件由登记判官针对整个 DELTA 计算。detector 在已有 `evidence_directory` 中发布 pair、原件映射、每个摘要对应的一份 blob 和原命令回执。检测输出固定映射的路径、摘要及实际生产 attempt。引导须提供支持 `capture-delta` 的固定 `chrono-inputs` 和支持 `collection-inputs-v1` 投影的登记判官。detector 的检出须包含固定配置和采集所需的工作区文件。若当前安装不能满足基线声明，采集保留原错误。工具安装不同的端点可能需要各自保留的原件。

更换归档形式的编译器时，可以采用上一份成功 push 的单元原件。在 `full_contexts.worktree_origin.baseline_unit_originals` 中以单元 ID 为键，登记基线提交 `commit`、受保护分支 `branch`、GitHub 的 `run`、`attempt`、`artifact_id`、64 位十六进制 `archive_sha256` 和以完整提交固定的 `download_action`（`actions/download-artifact`）。在托管检查配置的 `environment.inherit` 中登记 `RUNNER_TEMP`，让受管输入生产者读取官方 Action 的下载目录。原件必须仍在 GitHub 保留期内。检测器核对端点与来源，单元通过官方 Action 获取该工件，核对有效配置、同一单元的成功报告、原候选快照和各个文件的 SHA-256、长度，再用当前程序配对。此选择只适用于登记的基线提交，迁移落地后可从宿主登记移除。

若原单元把共享输入交给同次 detector 上传，在该单元的来源登记中添加 `detector_artifact`，填写 `artifact_id` 和 `archive_sha256`。检测器同时核对两个归档的仓库、成功 push、提交和 attempt。单元从原事件读出共享文件和 manifest 摘要，再按单元报告核对文件字节。

默认发布分支采用独立构建且没有分支保护时，可在来源中指定 `protected_registration`。其 `branch`、固定 `commit` 和仓内 `path` 指向已落地受保护分支的一份 JSON 登记。登记写入 `schema: chrono-ci-default-branch-baseline/v1`，并逐项列出原件的 `repository`、`workflow`、`unit`、`branch`、`commit`、`run`、`attempt`、`artifact_id`、`archive_sha256`。检测器从 GitHub 核对仓库默认分支、登记提交在受保护历史内，以及登记与所选原件的身份。实际默认分支 push、单元与原件仍由相同采集器核对。登记用于本次工具链迁移，原件到期或迁移完成后可一同退役。

当全部已选单元与汇总使用相同平台，或 detector 提供零单元投影时，`check --collect` 调用 `chrono-inputs compose` 并保留来源清单与回执。有选中单元时从同一次父运行的已核对单元原报告取 pair 和 blob 映射。零单元时使用 detector 的原上传，同一父运行的局部重跑沿用实际生产 attempt。缺少原件、摘要不符或上传过期时汇总失败并保留证据。组合输入要求生产作业和汇总的业务环境符合相应的登记。将 `CHRONO_CI_NEEDS`、`GITHUB_JOB` 和 attempt 等作业传输信息放在 `canonical_check.inputs.inherit_environment`，凭据仍按宿主保管声明传递。引导须把固定的 `chrono-inputs` 及其当前依赖放进 PATH。当前集成使用尚未采用输入保留策略的 runner 状态路径。原字节、进程状态和传输地址位于作业上传目录。

## 共享计算预算

`chrono-ci run-budget FILE MAX_SECONDS ACTIVE_ENV [--shell-status] -- PROGRAM [ARG...]` 在持有余额文件锁期间执行命令，以单调时钟扣减秒数。子进程继承标准输入、输出和错误流。它的环境变量 `ACTIVE_ENV` 取值为 `1`，嵌套调用由外层计时。GNU Coreutils 负责按时终止进程组。Linux 使用 `timeout`，macOS 使用 `brew install coreutils` 提供的 `gtimeout`。需要按 shell 状态分类时传入 `--shell-status`。例如，子进程被 SIGTERM 终止时返回 143。默认模式保留原始进程返回值的低八位，同一信号返回 241。

## 工作流判定的证明

在本仓运行 `mise exec -- ./check.sh`。构建实际库和运行原生测试后，该入口按生产根与测试根分别执行固定的 Verus，再核对每个操作的实际参数、进程输出与编译器依赖清单。

| 生产根 | 业务调用与独立预期 |
| --- | --- |
| `verified_literals.rs` | `gating.rs` 核对原生 job 的状态和身份，生成器与缓存、发布、启动步骤按登记选择其投影。`ci-tests/tests/verified_literals.rs` 覆盖相应谓词及生产投影。 |
| `verified_download.rs` | `gather.rs` 从原下载进程的 stderr 解析 HTTP 状态，以次数、时间预算和登记的状态码决定是否重试。`ci-tests/tests/verified_download.rs` 核对冲突状态、成功、失败和预算边界。 |
| `verified_inventory.rs` | `test-inventory` 校验真实测试程序的列表、忽略项和分组，核对分组非空、互不重叠、并集等于完整清单。`ci-tests/tests/verified_inventory.rs` 核对列表与集合的边界。 |

生成和检测调用同一预检。它先按渲染字节数核对 GitHub 工作流的 500,000 字节上限，再由文件接口检查路径和读取文件。读取接口只将 `NotFound` 表示为缺失，并把 UTF-8 解码失败和其他读取错误如实传递。Verus 判法按解码结果、文件开头的所有权标记和完整内容决定接受、报告漂移或安排写入。检测器也使用已证明的字节相等判断核对固定 Git 对象和检出文件。

上述证明处理进程所返回的数据。GitHub 的传输、宿主选择的测试程序、它的列表输出和实际文件内容由各自的生产者提供，宿主验收须核对那些原件。

## 本仓本地检查的清理

开发者运行 `mise exec -- ./check.sh` 时，工作树租约覆盖整个检查。准备输入和原报告写入 `.chrono-harness/state/preparation/`，单元结果在 `.chrono-harness/state/ci/`，汇总在 `.chrono-harness/state/collection/`。证明编译库和依赖清单进入 `ci-proofs/`，保留至原生检查读取完毕并交接回执，原生构建使用专属的 `native-check/` 临时目录。需要保留的结果应在当日清理前复制到持久存储。

在主检出运行 `mise exec -- chrono-worktree maintain --host-root . --config .chrono-harness/worktree.json
```` 可执行一轮工作树维护。独占执行者核对身份、租约与源码保全情况，然后回收符合条件的产物。

同一日历批次共用截止时刻。调度器在运行且取得排他租约时回收已登记的空闲目录。首次登记前已有的目录需要核对、转存并显式接管。普通任务工作树在超过 24 小时且唯一源码已保全后可整树回收；仍在使用的原件继续保管。工作树日志和处置报告在一天的窗口及当前使用方结束后滚动。工具包位于 mise 共享安装目录，本仓的 bin/ 只保存链接。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list ci` 浏览本仓条款。[本产品规范](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)

## Compare one registered unit

Run `chrono-ci compare-scoped-unit CONFIG BASE CANDIDATE RUN SELECTED NATIVE_STATUS NATIVE_UNIT` in the candidate Git checkout. The registration specifies the unit, operation, program/args/version_args, unit contract file, new evidence directory under `.chrono-harness/state/`, timeout and output limits, and explicitly declared and inherited environment. Supply both native and Chrono executions with the same registered operation. Install the pinned `chrono-harness`, `chrono-judge-routes` and `chrono-judge-projects` on PATH.

The command uses the two judges to prepare and check the scoped plan, execute the operation, replay its receipt and compare its actual exit with the native job result. When both runs report a failed operation, agreement succeeds and the retained process receipt includes the nonzero exit. Use a fresh evidence directory for each comparison.

`chrono-ci bind-units CONTRACT CHANGED_PATHS BASE CANDIDATE RUN JSON_SELECTION` binds the candidate, path-manifest digest and registered selection to this run. The producer exports that JSON as `CHRONO_UNIT_BINDING`. Each observed job runs `chrono-ci record-unit UNIT EXIT` to emit an original job output named `receipt`. The aggregate sets `CHRONO_UNIT_SELECTION` and `CHRONO_CI_NEEDS` to the selected units and native job observations and runs `chrono-ci check-unit-receipts`. Every selected unit requires one successful receipt with identical base, candidate, plan, run and unit. The host also enforces its native prerequisite and job status policy. In the `CHRONO_JOB_POLICY` for `check-selected-jobs`, declare unconditionally required jobs with `"required":["comparison"]`. Every listed job must be present and successful even when no units are selected.

### Carry a compute allowance between jobs

Run `chrono-ci budget-seconds read FILE MAX_SECONDS` to print the remaining seconds under a nonblocking exclusive file lock. Pass that value to `chrono-ci budget-seconds restore FILE MAX_SECONDS VALUE` in the receiving job. Both commands accept finite binary64 seconds in the inclusive interval from zero through the unsigned whole-second cap. Restore publishes the validated decimal text atomically and fails if the destination exists. The host owns the cap, command timing and job output name.

Run `chrono-ci budget-seconds charge FILE MAX_SECONDS LIMIT_FILE` after a job to obtain the assigned `limit` and whole `remaining` seconds as JSON. The timer is read under the same exclusive lock. The assigned file contains a positive integer at most `MAX_SECONDS`. A finite balance is rounded down and must be between zero and the assigned limit, inclusive. For example, a final balance of 6.5 against a six-second limit yields six remaining seconds.

### Divide a compute allowance across worker batches

Run `chrono-ci allocate-batches` with a JSON request on stdin. Supply positive whole `seconds`, a `minimum_batch_size`, a `displaced_stage` and ordered `waves`. Each wave lists batches with a globally unique string `id`, a positive `size`, an additional `load`, a `stage` and a `tail_weight`. The response maps each ID to its whole seconds, stage and deferred flag. Input order determines ties and cumulative rounding.

`chrono-ci batch-dependencies` reads a selected ID and an ordered schedule from stdin, for example `{"selected":"b","batches":[{"id":"a","phase":[0,0],"inputs":[]},{"id":"b","phase":[1,0],"inputs":["a"]}]}`. It returns the selected batch’s direct `inputs`, `prior` batch IDs in declaration order, `has_later`, and `is_prerequisite` if any batch names the selection as an input. The two unsigned phase coordinates are ordered lexicographically. Unknown selections and duplicate batch IDs fail the query.

`chrono-ci allocate-weighted-seconds` redistributes a whole-second allowance in the supplied order. Pass `{"seconds":7,"weights":[1,2,3]}` on stdin to receive `[1,2,4]`. The command takes unsigned 32-bit seconds and positive unsigned 32-bit weights with a total that fits in 64 bits. Each share is the difference between adjacent rounded-down cumulative allocations. Every share must be positive. An empty list returns `[]`. An unfunded weight reports its zero-based index and exits before writing an allocation.


In a wave with multiple batches, the first largest batch becomes the initial tail when its size exceeds both the minimum and the integer square root of the total size across waves. Another batch can take that slot with a tail weight strictly greater than the initial tail's size plus load. With no initial tail, the first maximum positive tail weight wins. Moving the initial tail raises its stage to at least the displaced stage. A deferred batch uses stage zero and its deferred flag selects it for last execution.

Each batch receives a weight equal to its size plus the rounded-up mean batch size across waves. Add its load unless an initial tail kept the last slot. The command rounds down the allowance at each cumulative weight boundary and returns the difference between consecutive boundaries. A zero-second share or an invalid batch fails the whole request.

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

`chrono-ci sibling-files SUFFIX` reads a JSON array of registered path patterns from stdin. It returns the sorted, unique sibling paths ending in the literal suffix. For example, lock files can select the project descriptors beside them. A recursive `**` segment visits visible directories. A segment beginning with a dot can select hidden entries. Sibling names may themselves begin with a dot. Searches stay in the working directory, including when an input names a directory alias. An empty match returns an empty JSON array.


`chrono-ci source-tool-route PROFILE --controller SHA` 在所选 Git 检出中读取已提交的配置路径类型。检出中存在对应常规文件时输出 `route=pinned`。历史提交没有该路径时输出 `route=historical`。支持显式回放的工作流可传 `--exact true` 或 `--exact false` 代替控制器 SHA。要求当前配置却缺失、已登记的配置没有检出、路径是符号链接或 Git 读取失败时退出 2。调用方按输出调用对应工具，安装器负责校验配置内容和发行摘要。
