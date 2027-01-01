# 如何验收一次 AMDGPU 交付

先确定准备验收的主仓和证书仓提交，以及对应的公开 PTX 基线。每个 gfx 单独跑。以下示例在主仓根目录执行，使用本机磁盘上的工作区，按 [NFS 约束](../../AGENTS.md) 串行运行。实际签收要在主仓的 `proofs/` 检出配套证书提交。日常只查清单可以直接指定独立 fork。

## 1. 查还缺什么

```bash
export TMPDIR=/tmp LEAN_NUM_THREADS=4
proof_checkout=~/TensorLean.proof
target=gfx950
out=$(mktemp -d /tmp/tensorlean-accept.XXXXXXXX)
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs "$proof_checkout"
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs "$proof_checkout" --json > "$out/coverage.json"
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs "$proof_checkout" --matrix "$target" > "$out/$target.tsv"
rg 'flash_bwd_dot_do_o_kernel/d091f5de45/' "$out/$target.tsv"
```

| 读数 | 计算方式 | 当前公开基线 |
| --- | --- | --- |
| `rows` | 清单中登记通过的行数 / 适用行数 | 537 项，现有 85 项按官方支持依据跳过，452 项适用 |
| `kinds` | 对每一类分别计算同一比率 | Lean 模块、Instr、规格、Lowered、共享证明、Goal、BugDisproof 共七类 |
| `exports` | 已通过入口中的适用声明引用 / 全部适用声明引用 | 202 个入口共 925 条引用，现有 199 条随入口跳过，726 条适用 |

分母按架构计算。只有经核实的 skip 才能扣除，`blocked` 和 `todo` 都在分母内。每行全部适用性质通过，且命题与 PTX 一致，才计为通过。与 PTX 有差异的行单独统计为「待用户审批」（`review`）或「用户已批准的差异」（`approved`）。`review` 计入未完成，`approved` 计为已结清。

`exports by outcome` 把已登记的声明按结论分开计数。`restricted` 表示只在所列差异页的范围内已证，对其余启动没有结论，不会计为通过。`incomplete` 逐行写明需要多个代码对象的行已登记几份、共几份，登记齐以前该行只能是 `review`，仍计入未完成。

混合入口的子项跳过须独立登记。分母为零时标为无适用项。暂缓的 gfx1250 单独显示。上述数字描述已公开的范围，论文和私有生成器另见 [发布范围](README.md#发布范围和缺口)。

TSV 可以用表格软件筛选。先按 `state` 查未完成和跳过的行，再按 `source` 回到原任务。入口逐条展开 PTX 声明和已登记的分派摘要 `capture_sha256`，其他行按已登记的子义务展开，未拆分时保留原行。展开后的行数不作为覆盖分母。对照 `statement`、`theorem`、`module` 和 `evidence` 查看 AMD 对应物，`outcome` 列是结论类别，`code_objects` 列是已登记的代码对象数和总数。清单和矩阵表示登记进度，独立执行结果见第 3 步。

## 2. 用一个实例实际检查

先按 [上游原版测试与实测日志](evidence/upstream/README.md) 直接运行 TensorLean.proof、ROCm/aiter、Triton 和 LLVM 自带的测试。这些命令可以脱离本仓的 `verify.py` 执行。要求 agent 记录上游版本、原测试名、实际后端、通过和跳过数，单独列出与待证性质的差异。

### 两个 case 的依据

`--case` 的两个选项由本仓验证工具显式定义。原 PTX 入口和声明由 [coverage.py](../../scripts/lint/coverage.py) 从证书 fork 读取。两个 case 单独通过时均返回 `signed_off=false`。

| 用例 | 输入来源 | 独立核对方法 | 结论范围 |
| --- | --- | --- | --- |
| `vector-copy` | 本仓编写的 [抽象 wave64 拷贝模型](../../lean/AMDGPU/Semantics/VectorCopy.lean)，使用独立的源、目标数组，假定访存已完成 | [期望命题](../../tests/amdgpu/VectorCopySpec.lean) 直接约束读、下标、每个位置的写者、目标值和未写区域。长度 1 的 lane 1 有掩码时必须无读取，去掉掩码后会读取。另将带掩码的定理强用于无掩码命题，要求 Lean 报类型不匹配 | 验证抽象模型和拒绝路径。两架构共享该模型，未执行 GPU 拷贝指令 |
| `fa2-launch` | 本仓选择 BF16 形状和种子，经 [采集器](../../tools/amdgpu/capture.py) 调用 AMD 官方 AITER。默认读取[两台设备的固定采集包](evidence/fa2-delta.md)，可指定自己采集的目录 | 按 [AMD ISA、LLVM ABI](isa/README.md) 复查 HSACO、反汇编与嵌入元数据，再用 [单独写出的 Lean 启动条件](../../tests/amdgpu/LaunchSpec.lean) 检查真实描述符。故意改架构、wave 宽度、入口、参数区长度或参数重叠，均须拒绝 | 真实代码对象的部分启动条件。Python 提取器和 LLVM 仍在信任边界内。离线回放不会重新执行数值运算 |

复核 `report.json` 的 `source`、`expectations`、`expectations_sha256` 和 `axioms`。摘要用于复现同一输入。预期条件由本仓维护，审查时须单独对照规范，特别检查是否随实现一起被改弱。外部目录的来源字段须结合实际设备调用和源码检查判断。硬件数值参考来自 [原规格的逐行点积](../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L74)，使用同一次前向输出 O 和 dO 做独立的 FP32 乘加归约，只对 Delta 作比较。种子、形状和采样阈值由本仓选定。

### 逐项核对生产性质

示例 `d091f5de45` 的 Goal 有六条引用。检查无数据竞争、无死锁、结构反证、访存范围和未修改区域、最终值、误差界。特别看 `not_writes_land_issue3162`。若 AMD 同样有问题，应有真实程序的反证。若已修复，需证明对应性质并说明差异。[原 Goal](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Goal.lean)

没有 GPU 时可复核归档的真实产物。第一条检查掩码正例、缺掩码反例和错误命题拒绝。第二条检查官方分派、机器码、嵌入的元数据及 Lean 启动条件。第三条运行包含篡改与目录越界的回归测试。工具链和依赖见 [验证规程](verification.md)。

```bash
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/verify.py --target "$target" --case vector-copy
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/verify.py --target "$target" --case fa2-launch
taskset -c 0-3 nice -n 19 python3 -m unittest discover -s tests/amdgpu
```

有对应设备时，在 [已核对的 ROCm 镜像](evidence/fa2-delta.md) 中运行第一条。把完整输出目录交给安装了 Lean 与 LLVM 的环境，第二条会回放本次实际启动。输出路径每次使用新目录。

```bash
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/verify.py --target "$target" --hardware --output "$out/hardware"
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/verify.py --target "$target" --case fa2-launch --capture-dir "$out/hardware" --output "$out/abi"
```

在 `hardware/report.json` 看 `capture.device`、`target_id`、`revision_method`、`verified_revision`、选中的符号和代码对象、`max_abs_error`。对照 `abi/report.json` 的每个 `code_object_sha256`、`abi.launch_config` 和公理。当前硬件数值检查只比较一个 BF16 样本的 Delta。这个实例的原规格还有 `dq_accum` 状态义务。即使这两条命令通过，六条声明仍须逐项处理。

## 3. 决定是否签收

开发中可以单独复核已登记的通过项。对照报告中 `coverage.rows` 的 `pass`、`review`、`approved` 之和与 `audits` 的行数，查看每行的命题、定理和公理。零行时只说明清单里没有待回放的通过项。`pending` 列出尚未签收的生产入口。此模式始终返回 `signed_off=false`。

```bash
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/verify.py --target "$target" --replay-passed --proofs "$proof_checkout" --output "$out/replay-$target"
```

在独立干净 checkout 中按 [两仓布局](verification.md#在本地磁盘验证证书-fork-的候选提交) 准备 `proofs/`，检查主仓 gitlink 和证书 HEAD 一致。用相同的主仓及证书提交，先在 gfx950 上运行，换到 gfx942 主机后设置 `target=gfx942` 重跑。分别保留报告。

```bash
taskset -c 0-3 nice -n 19 python3 scripts/lint/layout.py --proofs proofs
taskset -c 0-3 nice -n 19 python3 scripts/lint/coverage.py --proofs proofs --require-complete "$target"
taskset -c 0-3 nice -n 19 python3 tools/amdgpu/verify.py --target "$target" --full --proofs proofs --output "$out/full-$target"
```

只在命令退出码为 0，且对应的 `report.json` 同时满足 `scope=full`、`status=passed`、`signed_off=true` 时进入人工签收。核对以下证据。

- `inputs` 是本次交付的两仓提交，`baseline` 是验收用的公开基线。每类适用项和声明都已通过，或属于你批准的差异，`coverage.rows.open=0`。逐条核对 [批准记录](verification.md#差异审批) 中的原话和日期。逐项复查 [skip 对应的官方依据](library-support.md#当前跳过依据)。
- `audits` 按原路径给出本次实际回放的合同与公理。对照独立规格检查是否覆盖所有合法输入、调度和可观测状态。重点复核是否收窄了前提、放宽了误差界、遗漏指令变体，或让命题忽略实际程序。Lean 核对的是写出的命题，规格等价性需要审查合同定义。
- `capture`、`hardware_abi`、`program_sha256` 对应本轮实际分派，`regression_tests` 包含拒绝测试。查 [分层验证表](verification.md#每一层如何查错) 确认每个新增功能有能通过的正例和能检出错误的负例。
- `ptx` 记录原有 6,349 个证书模块、202 个入口和 925 条声明的回归结果。原始类型和公理见 `ptx/declarations.jsonl`。清单、CPU CI、局部样例或单张卡成功都只覆盖各自的检查范围。

### 审批与 PTX 的差异

`python3 scripts/lint/differences.py` 列出每类差异的状态。每类在 [differences](differences/) 有一页说明，写明 PTX 要求、AMD 实际行为、排除的输入、官方代码、实测和各 Goal 的范围。同意某些范围时，由你按 [差异审批](verification.md#差异审批) 写入批准记录。不同意时无需操作，相关行保持未完成。

## 4. 上游 main 更新后复测

本仓的 `origin` 是 fork。用下面的命令把 TensorLean 官方 main 取到本地独立引用，当前 checkout 可继续工作。

```bash
git fetch --no-tags https://github.com/TensorLean/TensorLean.git refs/heads/main:refs/remotes/upstream/main
python3 scripts/lint/upstream.py
```

该检查使用最近 fetch 的提交，列出新旧 SHA、证书 gitlink 和文件变化。退出码 0 表示输入相同或仅 README、LICENSE 更新。仍需阅读新增缺陷报告，判断是否补负测。退出码 1 表示需复核基线变化，退出码 2 表示引用、历史或 gitlink 无法核对。检查只读 Git 对象。

1. 固定本次上游 SHA。保留旧的验证报告，在本地磁盘独立 checkout 对比新旧树。若 gitlink 变化，按新指针获取上游证书，核对 fork 中的 AMD 提交和新增原始证明。
2. 列出新增、删除、改名和内容改变的模块、指令及变体、规格、入口、内部证明、命题类型与依赖。给新增项建 `todo`，保留旧项映射。变更项及受影响的使用者撤销旧通过状态，重新核对官方支持和 skip。
3. 在升级分支同步更新 [固定输入](../../scripts/lint/baseline.py)、[清单及摘要](../../scripts/lint/coverage.py)、[回放计数](../../tools/amdgpu/replay_ptx.py) 和对应合同。审查分母变动，保留旧版本以便重放。先按 [PTX 回归](verification.md#ptx-基线与回归) 执行两版回放，按 `source`、`declaration` 对照两份 `declarations.jsonl` 的类型和传递公理。
4. 在新的匹配提交上重新生成矩阵、运行正反例和两架构全量验证，报告新增能力、保留项和回归。旧基线的签收只适用于旧版本。
