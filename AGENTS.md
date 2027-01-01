# TensorLean 工作约定

## AMDGPU 适配

主仓和证书 fork 的适配分支均为 `amdgpu`。开发在该分支进行，跟进官方更新时对比 `upstream/main`。主仓用 `proofs` gitlink 固定配套的证书提交，CI 与签收按该 SHA 回放。

目标是在 AMDGPU 上提供与 TensorLean 公开 PTX 版本等强的形式化验证能力。当前按 **gfx950 → gfx942** 推进，各自验收。gfx1250 暂缓，保留清单，MI455X 与 target 的对应关系待实机确认。

开始工作先读 [任务与范围](docs/amdgpu/README.md)、[官方库和 Lean 目标对照](docs/amdgpu/library-support.md)、[目录和接口](docs/amdgpu/architecture.md)、[验证规程](docs/amdgpu/verification.md)，再查 [逐项进度](docs/amdgpu/coverage.tsv)。交付按 [验收与上游复测](docs/amdgpu/acceptance.md) 提供每个架构的逐性质矩阵及实际回放报告。上游 main 更新时保留旧基线，先运行 `upstream.py`。

### ISA 依据与静态检查

- 两仓提交时由 pre-commit 串行调用 [离线 lint](scripts/lint/pre_commit.py)。首次安装、配套路径及上游手动检查见 [提交前检查](docs/amdgpu/verification.md#提交前检查)。新增验证用例时记录来源、预期命题、负测和信任边界。局部用例不得计入生产覆盖。

- 从 [离线 ISA 与 ABI 资料](docs/amdgpu/isa/README.md) 选择目标。记录 XML 的具体编码和操作数、ISA 手册章节、ABI 字段、编译选项和实机对应关系。每个 gfx 分别核查，尤其区分 `gfx1250` 与 `gfx1250-strict`。语义证据缺失时保留未决项。
- 自动化静态规则统一维护在 [scripts/lint](scripts/lint/)，文档只引用命令。交付前按 [验证规程](docs/amdgpu/verification.md) 串行执行 `isa.py`、`layout.py`、`coverage.py`、`lean.py`。涉及 fork 时指定实际 checkout。检查通过后仍须按范围运行 Lean 回放与设备验证。
- 主仓在 [contracts.py](scripts/lint/contracts.py) 独立登记每个目标、清单行、预期命题和定理的所属模块，生产证明还需绑定实际程序与启动摘要。禁止从候选证书或进度记录生成预期命题。PTX 固定输入见 [baseline.py](scripts/lint/baseline.py)，升级须复核文件差异和声明类型。gfx1250 暂缓期间全部保持 todo。

### 两仓协作与真实 kernel 来源

- `~/TensorLean.proof` 是用户的证书 fork。核对它与 `proofs` gitlink，清点所有 Lowered、共享模块、实例及内部证明。主仓维护验证框架、规格与总清单，证书 fork 在 `AMDGPU/<gfx>/` 存放 AMD 证书。先读两仓的 AGENTS.md。
- **有 AMD 官方支持的对应实现就必须适配，没有就按实例和架构记录有依据的 skip**。先查官方仓库、上游接入、实际分派和目标规格。仅有相似名称或相似数学运算不够。候选、缺机器、验证器未支持、证明失败不能直接 skip。
- **严禁 agent 自写、改写、移植、拼装或重命名 kernel 冒充 AMD 版 DeepGEMM、FA2、FA3、FA4**。只允许原样使用受支持的官方实现。可以写绑定、提取工具、规格、证明及独立测试。测试替身、变异样例和静默 fallback 一律禁止计入生产覆盖。证书用真实提供方和真实符号名，追溯到固定版本、实际调用和产物哈希。
- skip 仅适用于无官方对应的库目标或子义务。后端能力、Lean 核心、指令语义与原 PTX 全量回放仍须覆盖。上游更新或发现对应实现时重新打开相关项。

### 开发和验收

按清单行逐项交付。开工前列出本次目标架构、清单键和全部子义务。每行须完成全部适用子义务、独立合同和验证回放后才能标记 `pass`。只通过构建、样例或部分性质时仍记 `todo`，继续补齐该行。外部阻塞记 `blocked@证据`，写明复现步骤和解除条件。原有实验记录保留在 evidence 目录。禁止以部分完成交付、把待办改为阻塞来结项，或用其他行的通过抵消缺口。

AMD 命题与原 PTX 命题不完全一致的 Goal 由用户审批。大规模证明前，先在 [differences](docs/amdgpu/differences/) 按差异原因提交范围说明。证明完成后登记为 `review@证据`（待用户审批），用户批准全部差异后登记为 `approved@证据`（用户已批准的差异）。两者都不计入 `pass`。**agent 不得自行批准，也不得创建、代填或修改 `docs/amdgpu/approvals/` 中的记录**。等待审批期间继续其他工作。格式见 [差异审批](docs/amdgpu/verification.md#差异审批)。

1. 先核对当前分支、工作区、`proofs` gitlink 和已有证据。优先处理最高优先级架构可推进的缺口。一次变更明确对应哪些清单行、待证命题、正例和反例。若外部阻塞，记录复现步骤并继续其余可做工作。
2. 保持现有 PTX import、Lake target、spec 和证书回放入口兼容。AMD 实现放入独立命名空间和目录。共享层只能依赖与 ISA 无关的定义。禁止 AMD 经 PTX 解释执行、复制整个 PTX 树或每个 gfx 复制一套后端。
3. 用目标 ISA、ABI 和实际编译产物定义语义。遇到未知指令、修饰符、模式、元数据或未经证明的变换，明确拒绝并报告位置。禁止静默跳过、默认成功或回退到别的架构。
4. 保持规格的输入域、可观测结果、状态更新、内存保护、误差界、执行量词和进展保证。禁止靠加强前置条件、排除合法调度、放宽容差或空命题通过。新增证明禁止 `sorry`、`admit`、`sorryAx`、`Smt.trust` 和代替证明的新公理。逐个审计最终定理的类型和传递公理。
5. 通过同一公开入口验证真实 AMD 产物，交付可复现的 Lean 正证、反证和拒绝测试。构建成功、抽样数值一致、模拟或一张卡的结果均只支持对应的检查。按验证规程保留实机和 PTX 回归证据。
6. 每次交付更新受影响的清单格及其证据，分开报告通过、待用户审批、用户已批准的差异、经核实跳过、待核实、阻塞和失败。证据过期须重验。禁止删行、按实例目录合并、把 skip 计为通过或擅自缩小基线。单架构签收前运行 `coverage.py --proofs <checkout> --require-complete <gfx>`，并核对独立回放与硬件证据。只有满足全部验收条件才能宣称完整适配。

## NFS I/O

- `/apps` 和 `~/.cache` 在 NFS 上。新建 worktree、`TMPDIR` 和临时文件放本机 `/tmp` 或 `/var/tmp`。大型构建在本地 worktree 运行，下载和构建缓存优先放本地磁盘。
- 大量文件读写或多进程任务前先查 `pgrep -u $(id -u) -af "pre-commit run"` 和相关构建进程。与其他会话协调，同一时间仅运行一项重 I/O 工作，包括全树搜索、测试、下载、安装和拷贝。
- 限制 CPU 和并发，例如 `taskset -c 0-3 nice -n 19 pre-commit run --files <changed-files>`。即使要求提速，也遵守串行 I/O 约束。
