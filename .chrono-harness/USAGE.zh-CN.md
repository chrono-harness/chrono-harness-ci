# chrono-harness-ci 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md) · [中文贡献说明](../CLAUDE.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

生成宿主 CI 工作流并计算执行范围。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓的[安装请求](installer/request.json)与[模板答案](template-answers.yml)默认跟随最新正式版，修改选择时请同步两处。[mise 选版配置](../.config/mise/conf.d/selected-chrono-harness.toml)读取收据中的版本和平台摘要。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。本仓 CI 由 `.chrono-harness/ci/install.sh` 安装登记的检查工具。各分支、标签和 detached HEAD 使用相同规则。

开始任务时运行 `mise run harness-setup` 刷新根指南，同步失败时保留原有规则，恢复网络后重试。成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见根 [CLAUDE.md](../CLAUDE.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。使用[中文 PR 模板](../.github/PULL_REQUEST_TEMPLATE.zh-CN.md)向 `dev` 提交，在 PR 和落地提交上分别核实 `check`。

启用完整工作树来源和独立检查配置的宿主，按已登记的 `collection.push_baselines[].ref_prefix` 对开发分支推送运行既有独立检查。它读取该规则的基线并运行选中的业务检查。普通 PR 和 dev/main 合并使用各单元和汇总的原始来源回执。独立作业使用登记给汇总作业的组件安装 Action。

## 本仓验证

产品位于 [`crates/ci`](../crates/ci)。原生测试位于 [`crates/ci-tests`](../crates/ci-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 按 Git 变更检查下载准入、库存和工作流生成的证明与原生消费者。汇总读取固定候选的单元原件。

检查配置按操作系统和架构选择，并记录实际运行的工具。CI 的 Git 修订解析需要 Git 2.30 起提供的 `rev-parse --end-of-options`。检查入口支持 macOS 自带的 Bash 3。Rust 与 Verus 的配方继续选择能一起构建和验证的工具链，并校验发行下载。组织的依赖准入决定见 [chrono-harness-main#278](https://github.com/chrono-harness/chrono-harness-main/pull/278)。

## 单元工作流的 Actions 依赖

宿主可以在 `.chrono-harness/ci/units.json` 顶层指定 `"actions_lock": ".github/workflows/actions.lock"`，并删除 `collection.checkout_action` 和 `collection.upload_artifact_action`。使用 GitHub 的 `gh actions-lock` 生成锁文件，将该文件与工作流一起提交。生成器读取该工作流在 v0.0.3 锁中的 GitHub.com checkout 和 upload-artifact 引用，并核对仓库身份及提交摘要。CI 检测器从事件固定提交读取同一个路径。直接指定这两个 Action 的完整提交 SHA 仍是可选配置。

在 `job_gating.component_actions` 按作业 ID 登记检出内的复合 Action 目录，例如 `{"detect":".chrono-harness/ci/fixed-components"}`。生成的工作流在检出完成后调用该 Action，再执行已登记的 bootstrap。检测器的 `sparse_checkout` 必须包含这个目录。仓库在自己的 Dependabot 中把该目录加入 `github-actions` 的 `directories`。组件的上游安装 Action 用完整 Git SHA 固定，升级提交只需更新复合 Action 中的引用。

启用了 GitHub 工作流依赖锁的宿主可以使用显式 `$/`，例如 `{"detect":"$/.chrono-harness/ci/fixed-components"}`。生成器输出同仓 Action 引用，`gh actions-lock` 会读取复合 Action 并登记其内部的远端依赖。修改组件引用后，用宿主的锁更新入口更新锁文件，然后运行同一个工作流生成和验证命令。

本仓的检测器、原生验证单元和汇总共用 [.chrono-harness/ci/fixed-components/action.yml](ci/fixed-components/action.yml) 和 [安装脚本](ci/install.sh)。复合 Action 按提交固定可用的组件安装器，脚本从本仓的 mise 配方安装其余检查工具。两种安装均校验平台发行摘要。

在本地工作树通过 `mise exec -- ./check.sh` 后，推送分支并在 PR 正文写明改动与验证结果。本仓在 [CI 登记](ci/units.json) 的 `full_contexts.worktree_origin.source` 中选择了 `github-branch-publication`。托管作业从 GitHub 分支活动核对来源与首次发布的提交，PR 正文只用于说明改动。


## GitHub Actions 已选作业的检出

在独占的一次性检出中执行 `chrono-ci isolate-selected-job EVENT CANDIDATE EVENT_REVISION`。参数依次为事件名、GitHub 的检出提交和事件修订。PR 传入触发它的 head，push 传入 before，其他事件传空字符串。命令核对 HEAD 和 PR 合并提交的两个父提交，移除所有 remote 及遗留的远端跟踪引用，然后向标准输出写入 GitHub 步骤输出 `hit` 和 `base`。PR 与第一父提交之间有文件变化时 `hit=true`，`base` 是第一父提交。push 和其他事件返回 `hit=true` 和空 `base`。事件身份、Git 或清理失败时退出 2，标准输出为空。

发布验证可用 `chrono-ci isolate-optional-job EVENT CANDIDATE EVENT_REVISION PATTERNS`。PATTERNS 每行一个全路径模式，空行和以 # 开头的注释会被忽略，! 开头的模式排除匹配路径。可比较的 push 使用 before，并按需要从 origin 获取该固定提交。新分支和无法取得 before 的 push 返回 `hit=true` 和空 base。PR 使用已核对的第一父提交。可比较的范围内至少一条变化路径被包含且未被排除时返回 `hit=true`。常用模式由 Chrono 的路径选择器处理，扩展模式用运行器 Bash 的模式匹配规则。

后续作业通过 `chrono-ci isolate-detected-job EVENT CANDIDATE EVENT_REVISION EXPECTED_BASE CHANGED_PATHS` 复验检测基准。PR 的第一父提交、普通 push 的 before 必须与 EXPECTED_BASE 相同。新分支 push 使用检测器已验证的 EXPECTED_BASE。命令在给定文件中写出 Git 顺序的 NUL 分隔 UTF-8 路径，保留改名两端及首次出现的位置。空 diff 产生空文件和 `hit=false`。重试先清除旧清单，基准不符或无法取得时退出 2。

本地验证通过 `chrono-ci worktree-paths BASE OUTPUT` 将比较提交与当前工作树的差异写为 NUL 分隔的 UTF-8 路径。清单保留重命名两端、索引外的普通文件以及文件模式和符号链接变化。Git 或文件读取失败时返回 2。

`chrono-ci worktree-tree sha1|sha256` 读取索引中存在的路径和未忽略的未跟踪文件，按磁盘内容、符号链接目标和可执行位计算候选树 ID。普通文件任一执行位置位时记录 100755，例如权限 0654；文件内容保留原始字节。路径与符号链接目标须为 UTF-8，缺失路径从树中略去，gitlink 目录会被拒绝。所选格式同时用于 blob 和 tree；计算仅在内存中进行，Git 或文件读取失败时返回 2。

`chrono-ci worktree-inventory` 无需参数，从当前目录所属的 Git 工作树根读取阶段零索引和普通未忽略的未跟踪文件。标准输出是一个按路径 UTF-16 码元序排序的 JSON 数组。每项包含 `path`、`index_mode`、`kind`、`effective_mode` 和 `link_target`。模式为 Git 八进制字符串。未跟踪项的 `index_mode` 为 null。索引中仍有记录的删除项为 `absent`，磁盘模式及目标均为 null。普通文件为 `regular`，有效模式为 `100644`，任一执行位置位时为 `100755`，链接目标为 null。符号链接为 `symlink`，有效模式为 `120000`，保留原始 UTF-8 目标，含末尾换行。空清单输出 `[]` 并退出 0。读取失败、非 UTF-8、未合并索引、不支持的条目或符号链接祖先导致退出 2，标准输出为空。

检测作业使用 `chrono-ci isolate-required-job EVENT CANDIDATE EVENT_REVISION CHANGED_PATHS` 生成比较基准和路径清单。普通 push 使用 before，PR 使用已核验的第一父提交。新分支 push 读取运行器提供的 GITHUB_EVENT_PATH、GITHUB_REF、GITHUB_SERVER_URL 和 GITHUB_REPOSITORY，核对创建事件与提交清单，并按比较链接选择基准。多提交比较使用已认证的 gh 逐页核对固定端点。清单有重复、达到推送载荷上限、与比较结果不符或基准无法取得时退出 2。

`chrono-ci check-selected-jobs` 从 `CHRONO_CI_NEEDS` 读取 GitHub 的作业结果，从 `CHRONO_UNIT_SELECTION` 读取单元名到布尔值的选择表。宿主在 `CHRONO_JOB_POLICY` 指定检测作业、身份输出和前置作业。例如 `{"detector":"detect","identity_output":"unit","prerequisites":{"prepare":{"unit":"build","outputs":{"ready":"true"}}},"excluded":["comparison"]}` 要求 build 命中时 prepare 成功并输出指定字符串，build 成功并在 unit 输出中写入自身名称。build 未命中时两者均须跳过。宿主另行验证显式排除的作业。命令成功返回 0，调度或身份不符返回 1，格式错误返回 2。

依赖落地工作流可以在固定候选的宿主根目录运行 `chrono-ci landed-report BASE CANDIDATE --runner .chrono-harness/bin/chrono-harness --upload-prefix host`。BASE 和 CANDIDATE 是刚执行检查的提交，host 是上传作业中宿主检出的相对目录。命令通过固定的 runner 读取本地报告或保留引用，核对提交与判官结果，再向 GITHUB_OUTPUT 追加多行输出 paths。配置的全量本地判定可以是 pass 或 warn。成功退出 0。报告读取或判定失败时退出 1。只要 GITHUB_OUTPUT 可写，命令就追加已经定位的证据路径，供失败作业保全原件。

## 本地工作树维护

在主检出运行 `mise run harness-setup` 会按[发行固定值](maintenance-worker.toml)安装或刷新本克隆每两小时一次的维护。CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。要停用已有服务，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

升级后用 `mise exec -- chrono-worktree status --host-root .` 查看登记与保护原因。旧登记不会自动改写。核对目标检出的归属、尚未交接的工作和[清理策略](cleanup.json)后，在主检出逐项运行 `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy`，其中 `path` 是已登记检出的绝对路径。若迁移被拒绝，保留现场并按回执处理。

原策略以创建后 23 小时和 24 小时分别判定复用与删除。现在两者都要求连续空闲 24 小时，首次观察、受管使用和最近写入均须满足窗口。只读访问需使用租约。仍在使用、身份未知、诊断未交接或保全失败的工作继续保留。维护不删除原分支。按回执 `source_preservation` 中的 `original_ref`、`index_ref` 和 `retained_ref` 在新目录[恢复并核对差异](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50)。

### 已交接任务目录中的 Cargo 缓存

主检出先安装 Worktree 0.5.0 或更新版本，再启用[关联维护](worktree.json)。两小时服务持有整机和工作树租约，运行[主检出的维护脚本](maintain-linked.sh)。它只检查 `.chrono-harness/state/编号-任务/target/debug/incremental/`。上层 state 目录仅用于判断是否需要派发，原目录保留。

没有写入和元数据变化超过 24 小时后，脚本可删除只有一个硬链接的 rustc 目标文件、预链接位码和已知增量表。它核对 Cargo 标记、构建锁文件、卷、物理路径、Git 索引和读者。保留活跃或缺少标记的缓存、链接、锁、未知文件、故障诊断、发行工具与原始报告。索引读取失败或删除不完整会报错。

查看 `linked_scratch_maintenance` 中的实际程序、退出码和输出，对照运行前后缓存占用。主检出登记变化时，核实归属后只对该地址执行上面的迁移。回退时先用新程序撤销选择并核旧配置，再恢复旧工作器。Cargo 会在需要时重建已释放文件。
