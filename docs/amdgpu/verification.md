# 验证规程

按 [验收与上游复测](acceptance.md) 生成逐性质矩阵、检查签收报告并复测新的官方 main。

## 提交前检查

主仓和证书 fork 各自运行一次 `pre-commit install`。两个配置调用主仓的 [同一入口](../../scripts/lint/pre_commit.py)，按 ISA、目录、覆盖清单、Lean 依赖顺序执行。Git 普通提交和创建合并提交时运行。发起提交的仓库中，若验证脚本、用例、AMD 实现或证据仍有未跟踪文件，钩子会列出路径，避免用未纳入提交的文件补齐验收输入。仅暂存本次需要提交的文件，临时文件放入 `/tmp`。

配套仓的文件取自其当前工作区。主仓 CI 按 gitlink 重新检出证书并核查，证书 fork 单独推送不会触发主仓 CI。快进合并、rebase 和 cherry-pick 后手动执行以下命令。手动工作区检查允许检查尚未暂存的新文件。

```bash
export TMPDIR=/tmp
taskset -c 0-3 nice -n 19 pre-commit run tensorlean-lint --all-files
```

主仓优先使用已初始化的 `proofs/`，其次为 `~/TensorLean.proof`。设置 `TENSORLEAN_PROOFS` 可指定证书路径。证书仓钩子始终检查自己。主仓按 `TENSORLEAN_ROOT`、Git 识别的父项目、用户目录下的固定配对 `~/TensorLean.proof` 和 `~/TensorLean` 依次定位。其他独立 worktree 需指定 `TENSORLEAN_ROOT`，例如 `export TENSORLEAN_ROOT=/tmp/my-checkout/TensorLean`。两仓均需有固定基线的 Git 历史。

上游对比依赖最近 fetch 的引用。按 [上游复测](acceptance.md#4-上游-main-更新后复测) 取回后，在主仓运行 `pre-commit run --hook-stage manual tensorlean-upstream --all-files`。常规提交离线执行。Lean 编译、设备采集和全量签收各有独立入口。

## 现在可运行的清单检查

在主仓根目录用 Python 3.10+ 和 Git 运行下列离线检查。测试还需要 `llvm-readobj` 和项目固定的 Lean/Lake。LLVM 工具从 `$ROCM_PATH/llvm/bin`（默认 `/opt/rocm/llvm/bin`）或 PATH 取得。缺少 Lake 时 unittest 会跳过实际的证书模块回放，CI 在安装工具链后运行。按 NFS 约束依次执行。

```bash
python3 scripts/lint/isa.py
proof_checkout=~/TensorLean.proof
taskset -c 0-3 nice -n 19 python3 scripts/lint/layout.py --proofs "$proof_checkout"
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs "$proof_checkout"
taskset -c 0-3 nice -n 19 python3 scripts/lint/lean.py --proofs "$proof_checkout"
taskset -c 0-3 nice -n 19 python3 -m unittest discover -s tests/amdgpu
```

- [ISA 检查](../../scripts/lint/isa.py) 校验 [离线资料](isa/README.md) 摘要、XML 架构、版本、指令和编码引用。
- [目录检查](../../scripts/lint/layout.py) 依据 [目录边界](architecture.md#代码归属) 核对主仓实现、测试、脚本和证书仓实例路径。
- [清单检查](../../scripts/lint/coverage.py) 校验 [覆盖清单](coverage.tsv) 的全部键、列、状态、跳过范围和证据引用。对照主仓工作区的 PTX 模块与 `Instr` 构造子，并比较候选证书仓和基线的 Lean、PTX 文件集合。基线升级时同时复核新旧键差异和摘要，保留变更记录。
- [Lean 静态检查](../../scripts/lint/lean.py) 检查主仓后端传递 import 边界和证明占位符，也扫描指定证书仓的 AMD 模块。正式签收还要运行 Lake、核验定理类型和传递公理。

若使用初始化后的子模块，将 `proof_checkout` 改为 `proofs`。若同时有独立 fork 和子模块，应明确指定本次构建所用的 checkout。普通 lint 允许存在未完成工作。交付单架构前还要运行下列命令，其他架构分别替换目标。存在 `todo` 或 `blocked` 即非零退出。该命令只判定清单是否结清。

```bash
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs "$proof_checkout" --require-complete gfx950
```

用下列命令导出 925 条基线声明引用，逐项匹配实际类型、前提和结论。静态检查对入口和声明的组合做摘要核对，声明类型和依赖的变化仍需 Lean 审计。

```bash
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs "$proof_checkout" --list-exports
```

每格只允许 `todo`、`blocked@相对路径`、`pass@相对路径`、`review@相对路径`、`approved@相对路径` 或 [官方支持表](library-support.md) 规定的 `skip@理由`。证据路径相对 `docs/amdgpu/evidence/`。一份记录可覆盖多行，须逐个列出键及子义务。以上命令检查基线文件归属与记录格式。候选版本的差异、证据内容、定理和日志由回放流程检验。

所有 `pass`、`review`、`approved` 证据必须为 JSON 对象，提供 `target` 和 `sources`。单配置在同层提供 `declarations` 和 `certificate`，生产 `goal` 和 `disproof` 还须提供 `launches`。

同一入口存在多种实测分派时，在同一个 `(target, source)` 键下登记多个 `Contract` 组成的元组，每种配置单独绑定 `capture_sha256`。证据在 `variants` 中以各摘要为键，每个值包含该配置的 `certificate`、`declarations` 和 `launches`。摘要集合必须完全相同，每个配置证明同一组独立命题，使用不同定理，跳过依据保持一致。按配置展开回放，清单分母仍按原行和原声明计数。全量签收必须匹配本次实际分派并回放所有登记的证明，未知配置须另行核实和证明。

采集记录中的 `revision` 是源码匹配的候选提交。生产签收要求 `verified_revision` 与它一致，并核对两棵源码树。采集器校验本地 Git HEAD 及包目录的已跟踪改动时记为 `git-head`，通过安装目录及 PEP 610 的官方 Git URL 和提交核实时记为 `pep610`。仅匹配目录内容记为 `source-match`，旧记录缺失核实方式记为 `legacy`，两者限于局部复测。各次启动的 `abi.launch_config` 包括 Triton 的 `num_warps`、`num_ctas`、`num_stages`，与代码对象一起纳入摘要。

每个 `(target, source)` 先在主仓 [contracts.py](../../scripts/lint/contracts.py) 登记由规格独立确定的 `Contract`。七类均要指定证明模块和预期子义务。一个 `Check` 指定主仓命题模块、命题名、定理名及结论方向。按 PTX 声明或独立子义务键逐条登记。生产入口允许按已有官方依据登记 `Skip`。局部验证通过后仍保持 `todo`，全部适用子义务经独立回放通过后才可结项。登记新合同时需审查输入域、程序语义、执行量词和误差界，禁止从证书或清单反向生成命题。

### 差异审批

| 状态 | 条件 |
| --- | --- |
| `pass` | 全部命题与 PTX 一致，合同声明 `differences=()` |
| `review` | 命题已证明并可回放，合同列出的差异尚待用户审批 |
| `approved` | 合同列出的每类差异都有有效批准，且批准包含该 Goal 所在的范围 |

差异按「架构、Goal、kernel」登记。同一个 Goal 可以由两条官方路线承接，它们的差异分开计算。合同的 kernel 取自证明模块的路径 `AMDGPU/<gfx>/<provider>/<kernel>/<实例>/Goal.lean` 或 `BugDisproof.lean`。[清单检查](../../scripts/lint/coverage.py) 在以下情况报错：

- 生产行没有合同，合同没有填写 `differences`，或 `goal`、`disproof` 合同的模块不符合上述路径。
- `served` 或 `restricted` 结果没有列差异，或有差异却记 `pass`。
- 一行由多个代码对象承接，合同没有登记齐，却记 `pass` 或 `approved`。
- 某类的一个范围同时包含合同的架构、Goal 和 kernel，而合同没有列出该类。
- 合同列出了一类，而该类没有这样的范围。
- [required.py](../../scripts/lint/required.py) 没有合同的架构、kernel 和 Goal 的条目。
- 说明页和 `unwritten.json` 与 `required.py` 不一致，缺少或多出都报错。

一行有多个配置时，每个配置的合同单独检查，一个配置列出的类不能抵消另一个配置的遗漏。任一配置有差异，整行就按差异处理。

每条声明的结论类别如下，[清单检查](../../scripts/lint/coverage.py) 按类别分开计数。

| `outcome` | 已证明的内容 | 可用的状态 |
| --- | --- | --- |
| `proved`、`disproved` | 在 PTX 声明的整个定义域上的证明或反证 | 全部 |
| `served` | 在部分定义域上的证明，以及其余部分上的反证 | `review`、`approved` |
| `restricted` | 在所列差异页的范围内的证明。对其余部分不作声明 | `review`、`approved` |

Triton 把一个 kernel 编译成许多代码对象时，一行需要每个对象各一份合同，数目登记在 `contracts.py` 的 `CODE_OBJECTS`。登记齐以前该行只能是 `review`。清单检查逐行打印「已登记几份、共几份」，`--json` 在 `incomplete_rows` 中列出，矩阵在 `code_objects` 列中列出。

每类差异在 `differences/` 有两个文件。`<类>.md` 是中文说明，`<类>.json` 的字段为 `title`、`modules`（范围的 Lean 定义）和 `scopes`。每个范围写明 `targets`、`goals`、`kernels`、`included`、`excluded`。同一架构、Goal 和 kernel 在一类内只能属于一个范围。合同的命题模块必须导入这些范围定义。

`instr` 和 `lean` 行没有官方 kernel。它们的范围用 `rows` 代替 `goals` 和 `kernels`，填 `coverage.tsv` 的 `source`，类别写在 `required.py` 的 `ROWS`。合同须在 `differences` 中列出该行的全部类别，至少一条命题的模块导入范围定义。

供用户一次看完的总表是 [differences/README.md](differences/README.md)，不计入摘要。测试检查每类和每条未成文条目在其中恰有一行，Goal 数与 JSON 一致。

已知但还没有说明页的差异登记在 `differences/unwritten.json`。每条以短名为键，`reason` 写原因，`scopes` 列出若干组 `targets`、`goals`、`kernels`。符合条目的合同不得记为 `pass` 或 `approved`，可以记为 `review`。

`required.py` 按 kernel 分组，固定每个架构、kernel 和 Goal 必须出现的差异类别，以及用 `?短名` 表示的 `unwritten.json` 条目。同一 kernel 和 Goal 的多行相加。改动页面范围、把 kernel 换成另一个名字、删除一页或一条 `unwritten.json` 条目，都须同时修改这张表，由合同评审核对。写成新页面时，把表中的 `?短名` 换成类名。登记没有差异的证书前，先为它加一个空字符串条目。

`kernels` 是 `<provider>/<kernel>` 的列表，与证书目录同名。还没有证书的路线用官方符号名。名字必须在 `required.py` 的 `KERNELS` 中，那里还写明它的架构。检查逐个确认该架构的 [isa-kernels.tsv](evidence/isa-kernels.tsv) 有同一提供方的这个符号，没有采集的 AITER 代码对象列在差异检查的 `UNCAPTURED` 中。一个范围同时列出两个架构的 kernel 时，每个 kernel 只在自己的架构上生效。

批准记录 `approvals/<类>.json` 只由用户填写，字段如下。

| 字段 | 内容 |
| --- | --- |
| `difference` | 类名，与文件名相同 |
| `scopes` | 批准的范围名数组，可以只批准一部分 |
| `quote` | 用户原话 |
| `date` | 批准日期，格式 `YYYY-MM-DD` |
| `scope_sha256` | `python3 scripts/lint/differences.py <类>` 输出的摘要 |

摘要覆盖说明页、JSON、范围的 Lean 定义，以及这些定义从 `specs/` 和 `lean/` 导入的全部模块。任一内容变化后批准失效，检查报错，相关行须改回 `review`，由用户重新审批。后续加入的证明不影响摘要。

[差异检查](../../scripts/lint/differences.py) 核对记录的完整性、日期、范围和摘要，并打印用户原话和最后修改该记录的提交。它有三个限制。它无法确认记录由谁写入，由用户核对原话和提交历史。`unwritten.json` 和 `required.py` 不在摘要内，两者同时删改时检查不会报错，由合同评审核对每次删改。摘要只锁定范围定义，命题模块在批准后仍可修改，所以登记时由合同评审核对命题恰好只排除了批准的部分。

### 指令行的设备用例

`instr` 行的命题和设备用例登记在 [instructions.py](../../scripts/lint/instructions.py)。证据的 `hardware` 引用 `isa_hardware.py` 的单条指令报告，`hardware_rows` 引用 `isa_rows.py` 的整行序列报告。登记的每个用例都须在同架构报告中存在且 `failure_count` 为 0。

验证器按行分别导入证书，用 Lean 核对命题和定理的所属模块、定理类型与公理，拒绝重复复用同一个定理名。共享证明需要逐个实例化。生产合同另填 `capture_sha256`，由 `capture_digest` 从已校验的采集结果计算，覆盖源码、目标、输入配置、启动顺序、所有代码对象 SHA-256、ABI 和指令清单。生产命题接受该摘要作为参数，必须把摘要对应的实际程序纳入规格。全量签收时重新实测并比对。审查合同定义时须确认命题确实约束了该程序，`verify.py` 拒绝语法上未使用参数的定义，但无法识别 `words = words` 一类恒真的使用，这一点由合同评审负责。

| 字段 | 内容 |
| --- | --- |
| `target`、`sources` | 与列名一致的目标字符串，以及包含所有对应 `source` 原路径的数组 |
| `declarations` | 以 `--list-exports` 输出的完整 PTX 声明名为键，每个值给出 `outcome`。官方程序只在部分定义域内正确时，声明本身记 `served`，另加 `<声明>/exceeded`（`disproved`，在其余定义域上的反证）和 `<声明>/domain`（`proved`，两部分的并集等于 PTX 声明的定义域），三条都须通过回放。只在合同所列差异页的范围内已证、对其余部分没有结论时记 `restricted`，不加这两条。含 `served` 或 `restricted` 的行属于与 PTX 的差异，只能登记为 `review` 或 `approved`。对 `proved`、`disproved`、`served` 或 `restricted`，提供 AMD 的 `theorem`、`statement`、`axioms_log`。`statement` 是独立定义的预期命题的 Lean 全名，回放时按 `example : statement := @theorem` 核对。对 `skip` 提供 `reason` 和 `official_reference`。这些字段均为非空字符串。整行全跳过禁止记 pass |
| `certificate` | 非生产行填写相对主仓 `lean/` 或 `specs/` 的模块路径。生产行填写相对证书仓的 `AMDGPU/<gfx>/<provider>/<kernel>/<instance>/Goal.lean` 或同目录 `BugDisproof.lean`。文件必须存在、非空且属于对应目标。原 Goal 对应 Goal。原 BugDisproof 若改由安全性证明覆盖，使用 Goal 并记录差异 |
| `code_objects` | 只用于 [contracts.py](../../scripts/lint/contracts.py) 的 `CODE_OBJECTS` 所列的 kernel，其他行不写。键是 kernel 的证书目录，值为 `registered`（本行已登记的代码对象数）和 `required`（本行共需的数目），须与合同一致。`required` 另与证书仓该目录的 `all_served/AllServed.lean` 核对 |
| `program` | 从代码对象读出的描述符、参数区、wave 数、LDS 大小和 `places`。合同另行固定完整 HSACO 的 SHA-256、描述符、`places` 和定理名，证据或证书中的任一值不同都报错。一行需要多个代码对象时，每条命题都须以 `places` 为参数，只写「存在某个版本和配置」的命题会被拒绝 |
| `launches` | 非空数组，每个实际启动的相关 kernel 一条记录 |
| 每条的 `repository`、`revision` | 官方仓库 `owner/repo` 和 40 位小写 Git SHA。新增提供方时在 [支持表](library-support.md) 补充依据并同步维护 lint |
| 每条的 `entry`、`backend`、`symbol`、`dispatch_log` | 调用入口、实际后端、kernel 符号和可复查的分派日志位置，均为非空字符串 |
| 每条的 `code_object_sha256` | 实际运行的代码对象的 64 位小写十六进制摘要 |

静态检查只验证这些字段的格式、来源名单和关联关系。实际签收时必须从固定源码重建或取得官方产物，核对日志、分派、字节和证明对象。Lean 静态检查读取本仓源码中的常规 import 声明，外部包、宏展开和证明的传递公理由 Lean 环境检查。

## PTX 基线与回归

[baseline.py](../../scripts/lint/baseline.py) 将两仓实际工作区与固定提交逐文件对照。保护范围包括原 PTX 模块、内部证明、规格、输入、工具、Lake 配置和工具链。单独核准新增 AMDGPUCore 的 Lake 文件和按固定依赖生成的证书 manifest。变更 PTX 或注册新 Lake 库时先审查差异，再同步更新固定值。Git 历史须包含两仓基线。回放在前后核对 HEAD、gitlink、工作区状态和含未跟踪文件的补丁摘要，写入 `inputs.json`。单架构全量签收要求两个工作区干净，证书提交与 gitlink 一致。

完整回放可用 [replay_ptx.py](../../tools/amdgpu/replay_ptx.py) 执行。先将证书仓放在主仓 `proofs/`，按下方说明预取匹配的 mathlib 缓存。脚本要求两仓的相邻目录布局，设置 `MATHLIB_NO_CACHE_ON_UPDATE=1` 避免证书仓初始化时重复取缓存。默认输出到本地临时目录，`progress.jsonl` 记录每步命令、时间和退出码，各批单独保留日志。只有所有步骤成功才写入 `report.json`。失败后在原 checkout 中用新输出目录重跑，Lake 复用其已校验的构建缓存。

脚本用 `--list-exports` 取出 925 条引用。构建全部模块并运行证书仓的 `verify.py --build` 后，对 202 个入口分别启动 Lean，只导入对应入口和 Lean 工具库。由 Lean 解析原声明、输出类型并调用 `collectAxioms`。每条记录在 `declarations.jsonl` 中保留原入口路径、原引用、解析后的名称、类型和传递公理。声明缺失、记录数不符、出现许可列表以外的公理会阻止签收。比较候选和基线时按 `source` 和 `declaration` 对齐，逐项复核类型与前提的语义变化。

```bash
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/replay_ptx.py --proofs proofs
```

在本地磁盘的干净 checkout 里，按 [NFS 约束](../../AGENTS.md) 逐条运行，任一步失败先记录并处理。需要 Git、Python、elan/Lake、项目固定的 Lean 版本及依赖。初次基线使用 [锁定提交](README.md)，变更后在候选提交重跑。初始化前检查已有子模块本地修改。

```bash
export TMPDIR=/tmp
git rev-parse HEAD
git ls-tree HEAD proofs
git submodule sync -- proofs
git submodule update --init --recursive proofs
git -C proofs remote get-url origin
git -C proofs rev-parse HEAD
taskset -c 0-3 nice -n 19 python3 scripts/lint/layout.py --proofs proofs
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs proofs
taskset -c 0-3 nice -n 19 python3 scripts/lint/lean.py --proofs proofs
lake -d lean env lean --version
taskset -c 0-3 nice -n 19 lake -d lean exe cache get
taskset -c 0-3 nice -n 19 lake -d lean build
taskset -c 0-3 nice -n 19 lake -d specs build
taskset -c 0-3 nice -n 19 lake -d proofs build FA2.flash_bwd_convert_dq_kernel.sm90_0a3cf1ea0b.Goal
taskset -c 0-3 nice -n 19 lake -d proofs build DeepGEMM.pack_fp32_into_ue8m0.sm100_cfe0c7309e.BugDisproof
taskset -c 0-3 nice -n 19 python3 proofs/tools/verify.py --build
```

基线提交早于本仓新增的 lint。首次复现时用包含检查脚本的工作区运行 lint，将 `--proofs` 指到实际基线证书目录，在基线 checkout 执行其余命令。

全量回归还须覆盖没有被上述入口导入的模块。固定版 `proofs/lakefile.toml` 在四个库的 globs 中显式列出了不存在的根模块，如 `FA2.lean`。用 Bash 枚举真实文件，按 Lake 的 `+模块名` 语法串行分批构建。先核对上一步通过的文件集合，基线共 6,349 个模块。

```bash
set -o pipefail
git -C proofs ls-files -- 'Lowered/*.lean' 'FA2/*.lean' 'FA3/*.lean' 'FA4/*.lean' 'DeepGEMM/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/+/' |
  xargs -r -n 64 -P 1 taskset -c 0-3 nice -n 19 lake -d proofs build
```

核对 gitlink 与实际子模块 SHA。首版要求 169 个 Goal、33 个 BugDisproof **路径集合**与清单相等。用 `git ls-tree -r --name-only <主仓基线> lean specs` 枚举所有 `.lean` 文件。对 `Instr` 枚举构造子，另查解析器实际接受的变体。用 `git -C proofs ls-tree -r --name-only <证书基线>` 匹配 `*/*/*/Goal.lean` 与 `*/*/*/BugDisproof.lean`，加上 `proofs/` 前缀。基线和候选的差异都要列出。

固定版本的 [verify.py](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/tools/verify.py) 扫描整个证书仓的 Lean 源码，按固定目录深度发现 PTX 入口。它没有核对预期数量，且不会自动构建更深层的 AMD 入口。独立检查漏项、空目录、定理类型和传递公理。若 PTX 基线本身失败，保留基线与候选的日志和差异，回归门槛保持未过。

### 在本地磁盘验证证书 fork 的候选提交

证书仓的 lakefile 引用 `../lean` 和 `../specs`。使用另一个全新的主仓 checkout，保留空的 `proofs/` 子模块位置。在这个 checkout 内执行下列命令，使候选证书与配套依赖相邻。命令以 fork 已提交的 HEAD 为例。测试未提交内容时另行带入变更并记录补丁哈希。

```bash
git -C ~/TensorLean.proof worktree add --detach "$PWD/proofs" HEAD
git -C proofs rev-parse HEAD
git -C proofs diff --name-status 948dc9e985b96bd908e6a716c627393b2a728504 HEAD
```

在此布局从 `layout.py --proofs proofs` 开始重跑上面的 lint、Lake 和验证命令。禁止在候选 checkout 再执行 submodule update 覆盖候选版本。主仓的 [.gitmodules](../../.gitmodules) 与 CI 均指向 [用户证书 fork](https://github.com/zhenhuang12/TensorLean.proof)，独立记录候选 SHA 和 gitlink。新增 AMD 入口时同步补齐 fork 的扫描和构建支持，保留原 PTX 检查。候选版本新增的 Lean 文件、内部声明和实际调用均需归入对应清单，并重新核查 skip。

## AMD 验证入口

[verify.py](../../tools/amdgpu/verify.py) 使用互斥模式。将下表中的 `gfx950` 替换为 `gfx942` 即可验证另一架构。`--output` 指向尚不存在的新目录，默认在 `/tmp` 创建，结果写入 `report.json`，失败返回非零。检查生产证书时使用上面的两仓布局。

| 命令 | 当前检查范围 |
| --- | --- |
| `python3 tools/amdgpu/verify.py --target gfx950 --case vector-copy` | 用 Lean 4.34.1 重建独立 wave64 数组模型，证明读掩码、覆盖、单写者、输出与 frame，重放缺掩码反例，拒绝篡改命题并审计公理。该模型假设独立数组和已完成的访存 |
| `python3 tools/amdgpu/verify.py --target gfx950 --case fa2-launch` | 离线读取固定摘要的 [官方 FA2 采集包](evidence/fa2-delta.md)，复核 ELF 及反汇编，生成每个描述符的 Lean 检查和错误输入负测 |
| `python3 tools/amdgpu/verify.py --target gfx950 --hardware` | 用 ROCm 版 PyTorch、Triton 3.8、固定 AITER 与 LLVM 在真机执行一组 BF16 FA2 前后向，检查 Delta，导出实测调用与产物。需要 `/opt/rocm/llvm/bin` 或匹配的 `ROCM_PATH` |
| `python3 tools/amdgpu/verify.py --target gfx950 --check-capture /path/to/run` | 无 GPU 复核已有采集的来源字段、目标、固定样例配置、三次启动顺序、HSACO 哈希、代码字节、入口与参数区间。外部目录须另行核实来源和保管链，数值结果须由硬件命令复现 |
| `python3 tools/amdgpu/verify.py --target gfx950 --check-capture /path/to/run --source /path/to/aiter` | 另核对归档源码与采集记录的摘要、固定的源码树标识，以及 TTIR 中的源码位置。见 [源码与采集件的对应](frontend.md#源码与采集件的对应) |
| `python3 tools/amdgpu/verify.py --target gfx950 --case fa2-launch --capture-dir /path/to/run` | 对本次实机采集的描述符运行 Lean 正反例，报告保留清单摘要和实际启动的代码对象摘要 |
| `python3 tools/amdgpu/verify.py --target gfx950 --replay-passed --proofs proofs` | 执行四项 lint，逐行回放所有 `pass` 合同。零行可通过此检查。缺定理、命题类型或公理错误、缺登记的证书文件均失败。未完成的入口列入 `pending`，结果始终为 `signed_off=false` |
| `python3 tools/amdgpu/verify.py --target gfx950 --offline --proofs proofs` | 另执行两种局部检查。自动识别尚未完成的 Goal、BugDisproof，允许对应行保持 `todo`。外部阻塞可在 `blocked` 的 JSON 中登记 `target`、`sources`、`certificate`。存在未结项、待验证证书或空生产证书仓时保留回放记录，报告 `failed` 并非零退出 |
| `python3 tools/amdgpu/verify.py --target gfx950 --full --proofs proofs` | 先验证单架构清单结清，再要求实机、逐行回放、核对程序与启动、Lean 内核复查和 PTX 全量回放。当前只有 FA2 Delta 硬件采集器，其他生产启动在有相应采集器前无法签收 |

上表命令在本地磁盘工作区运行。共享主机使用 `taskset -c 0-3 nice -n 19` 前缀并设置 `TMPDIR=/tmp`、`LEAN_NUM_THREADS=4`。两个 vector-copy 用例实例化同一 wave64 定理，架构差异另由真实采集核对。新采集器必须记录对应的正常 API 和实际分派，保持各自的独立参考、输入和负测。扩展范围时同步补充 ABI 与语义负测。现有局部检查无法代替下表其余验收要求。Lean 的自动公理审计只接受 `propext`、`Quot.sound`、`Classical.choice` 或无公理。

### FP8 实机对照

在 ROCm 设备上运行 `python3 tests/amdgpu/fp8_hardware.py --target gfx950 --output /tmp/fp8.json`。它解码全部 256 个编码，并对每个有限值、相邻值中点及中点两侧的 FP32 输入做编码，核对就近取偶。结果与 [Lean 中的格式](../../lean/AMDGPU/Semantics/FloatFormat.lean) 使用同一组参数。[gfx950](evidence/fp8-gfx950.json) 与 [gfx942](evidence/fp8-gfx942.json) 的结果均无差异。

### CI

[工作流](../../.github/workflows/amdgpu.yml) 在 GitHub 托管 CPU runner（4 核、16 GB）上把检查分给多个任务，每个任务用两个 Lean 线程，单个模块的内存峰值须低于 7 GB。

| 任务 | 内容 | 依赖 |
| --- | --- | --- |
| `lint` | [pre_commit.py](../../scripts/lint/pre_commit.py) 的四项离线检查 | 无 |
| `compile` | `lake -d lean build AMDGPUCore`，编译结果打包为 `amdgpu-build` | `lint` |
| `kernel-check` | 6 片，各自取得编译结果，用 [kernel_check.py](../../tools/amdgpu/kernel_check.py) 运行 `leanchecker` | `compile` |
| `tests` | 取得编译结果，运行 `tests/amdgpu` 的全部单测 | `compile` |
| `contracts` | 每个架构一个任务，从源码重编合同涉及的模块，运行 `--replay-passed` 和两个局部用例 | `lint` |
| `checks` | 以上任务全部成功才通过，手动的 PTX 与设备任务依赖它 | 以上全部 |

Lean 任务先用 `lake -d lean exe cache get` 取得 Mathlib 缓存。各片互不重叠，合起来包含 `lean/AMDGPU` 的每个模块，包括夹具未导入的模块。某片实际复查的模块与应查的不一致，或有模块未编译时，该片失败。两份回放报告归档为 `contract-replay-gfx950` 和 `contract-replay-gfx942`。AMD 和 Common 源码禁止用 `debug.skipKernelTC`、`unsafe`、`native_decide` 绕开内核复查。

时限按 2027-01-01 在 a16-31 上的实测推算。测量限制为 4 个硬件线程、16 GB 内存和 2 个 Lean 线程，均未触发 OOM。同一项合同回放在 GitHub 用 160 秒，在 a16-31 用 135 秒，因此实测秒数乘以 1.19，再加 10 分钟准备时间。这个比例只测过一次，10 分钟是估计值。

| 任务 | a16-31 实测 | 内存峰值 | 推算时长 | 时限 | 余量 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `compile` | 7068 秒 | 12.8 GB | 150 分钟 | 240 分钟 | 37% |
| `kernel-check`，最慢的一片 | 3504 秒 | 13.9 GB（六片中最高） | 80 分钟 | 120 分钟 | 33% |
| `tests` | 757 秒 | 2.3 GB | 25 分钟 | 45 分钟 | 44% |
| `contracts`，每个架构 | 尚未测完，按模块大小折算不超过 7900 秒 | 尚未测完 | 167 分钟 | 300 分钟 | 44% |

内存峰值是整个 cgroup 的用量，包含文件缓存。

工作流从主仓提交读取 `proofs` 的 gitlink，按这个 SHA 检出用户的 [公开证书 fork](https://github.com/zhenhuang12/TensorLean.proof)。两仓适配分支均为 `amdgpu`。`.gitmodules` 的 `branch` 供显式更新远端版本时使用，常规检出和 CI 按 gitlink 固定版本。证书升级时先确保该提交可在 fork 取得，并保留固定基线的历史。PR 和推送到 `amdgpu`、`main` 时，GitHub 托管 CPU runner 会运行 lint、依赖越界与采集篡改回归测试、两个目标的局部 Lean 检查。

手动 `workflow_dispatch` 可选 `ptx`、`hardware` 和 `full`。PTX 回放需要 Linux 自托管 runner 标签 `tensorlean-ptx`，设备任务需要 `gfx950` 或 `gfx942`。2026-12-30 UTC 查询用户 fork 时，自托管 runner 数为 0。手动触发前需在仓库注册对应 runner。PTX 和 full 需要本地大容量磁盘、固定 Lean 工具链以及项目依赖。设备任务需要上述 GPU 运行环境。手动任务上传实际日志或采集包。自动 PR 检查通过只代表局部检查成功。

对其余目标替换 `--target`。验证器应从锁定清单发现**预期**义务，独立枚举代码和证书中的**实有**义务，对账后逐项执行，输出机器可读报告。实际执行结果决定通过与否，再据此更新进度格。禁止从手填的 `pass` 反推测试成功。CI 保留局部开发结果和全量验收结果，只有全量可签收。

### 每一层如何查错

| 检查 | 必须通过的样例 | 必须检出的缺陷 |
| --- | --- | --- |
| 输入与目标 | 正确目标的真实汇编、元数据和入口，重建 PC、CFG 和参数偏移 | 非法修饰符、未知 opcode、截断输入、错误 target、参数错位、插桩改变代码 |
| 具体语义 | 对照独立参考和实机的整数边界、进位、位操作、分支、空/部分 EXEC、跨半 wave 通信、尾部与多 wave | 误写失活 lane、掩码截断、错误分支或地址空间、混淆标量和向量寄存器 |
| 并发与进展 | 正确的 LDS producer/consumer、原子、等待、双缓冲及多组调度。小规模枚举交错辅助诊断 | 数据竞争、错误的作用域、缺 wait 或 barrier、屏障轮次不匹配、死锁与可达无限执行 |
| 规格与结构 | 带 stride、别名条件、原地状态、非整块尾部、变长输入的合法读写、完整输出与 frame | 空前提、越界、溢出、错位、漏写、非授权覆盖、错误的循环不变量或 cut |
| 数值与矩阵 | 精确整数及位模式比较，逐格式验证边界值和舍入。矩阵用单点输入检查每个 lane 和累加位置，再验证误差定理 | 错误 FP8 格式、舍入或 flush 模式、tile 转置、累加精度下降、超出原容差 |
| 证书完整性 | 固定版本独立环境只凭公开输入和依赖完成重放 | 替换程序、规格、目标或定理，伪造 summary、删除证明、注入未授权公理、漏掉一个入口 |

只在设备上运行行为已定义且安全的用例。越界、死锁等负例走 Lean 见证、静态拒绝或受控模型。非确定性行为检查实测值是否属于模型允许的结果集合。对有定义的浮点结果使用原规格的绝对、相对或其他误差谓词，记录最坏误差及输入。跨后端差分比较逻辑输出、状态和约束，分别与独立参考对照。禁止以 PTX 的偶然输出定义 AMD 语义。

### 证明和反证的判据

1. 从 PTX 入口沿 import 跟到实际声明，记录完整类型、前提、输入域、结论和公理。对照 [FA2 Goal 示例](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA2/flash_bwd_convert_dq_kernel/sm90_0a3cf1ea0b/Goal.lean) 检查 DRF、DLF/终止、Structural、Concrete、Functional 和 Tolerance。按每个入口的实际命题比较。若某项缺失，说明其适用性及等价保证。
2. AMD 证书目录保留相应 `Goal.lean` 或 `BugDisproof.lean`、被验证程序及可重建的绑定。生成 Lean 检查模块，用 `example : <预期命题> := <导出定理>` 或经证明的蕴含核对结论，预期命题独立于证书生成。对每个最终声明执行 `#print axioms` 并与基线审计清单比较。检查 `#check`、别名、导入链背后的实际证明。搜索器和外部求解器只能提供可重建的材料，记录原生计算等引入的额外信任。
3. 正例证明规格前提可满足、目标启动合法、相应输入和布局确实被覆盖。验证结构化语义与原程序对应，独立检查无错误、无竞争、无死锁、终止、功能和数值性质。明确安全域之外的已知缺陷，并保留同目录反证。
4. 对原 PTX 缺陷，若官方 AMD 实现也有该缺陷，给出可回放的具体反证。若实现已消除该缺陷，证明对应性质并记录结果差异。若缺陷依赖 AMD 实现中不存在的机制，仅对该反证子项记录有依据的 skip。禁止为获得反证自行编写或修改生产 kernel。合成反例只能用于独立验证器测试。解析失败、构建失败、证明搜索超时均不能充当反证。
5. 每个负测指定预期失败阶段和诊断，防止无关的环境错误被算作成功拒绝。变更定理、输入、依赖或目标模式后，重放其全部影响范围。

## 证据和最终签收

每份证据记录以下内容。大产物使用可访问的不可变存档地址和 SHA-256，避免把本地临时路径当成长期证据。

- **身份**。清单键及子项、架构与特性、UTC 时间、候选源码 SHA、未提交补丁摘要、PTX 与 proofs 基线、Lean/Lake/依赖、编译器、驱动和设备身份。
- **输入**。规格及前提、实例参数、种子、原始编译命令、ISA 与 ABI 依据、程序和元数据摘要、AMD 与 PTX 义务的映射及差异。
- **复现**。构建和验证命令、退出码、逐项结果、原始日志、定理名与类型、公理列表、硬件比对和负测诊断。阻塞项写明最小复现和解除条件。
- **有效性**。报告绑定被测代码、工具链、规格、证书与产物。只改进度记录时可核对被测内容摘要复用证据。相关输入变化时撤回旧通过状态并重跑。

单个架构签收要求七类清单逐项有结论，适用项与适用子义务 100% 通过，跳过项逐一有官方来源与不适用依据。分别报告总数、pass、skip、待办与阻塞。适用项通过率为 `pass / (总数 − 合法 skip)`，分母为零时标记无适用项。核心能力和 PTX 回归禁止跳过。要求依赖隔离、实机证据、已完成目标回归与干净环境复现全部通过。当前只签收 gfx950 和 gfx942。报告时列明各自范围，gfx1250 待核实产品映射后另行签收。论文和自动化引擎另见 [发布范围和缺口](README.md#发布范围和缺口)。
