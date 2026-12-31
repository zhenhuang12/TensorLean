# TensorLean AMDGPU 适配任务

[验收与上游复测](acceptance.md) 提供覆盖率统计、逐性质 TSV、实机采集、独立回放和上游 main 增量检查的操作步骤。

从一份真实 AMD 内核产物、启动信息和张量规格出发，让使用者能在 Lean 中复核该实例的安全性、终止性、功能与误差界，也能复核违反具体性质的反例。PTX 与 AMD 对同一任务使用同一数学合同。允许指令序列、数据物理布局和证明实现不同，每个差异都要能追溯到目标语义和对应的证明义务。

## 优先级和目标身份

先查 [已下载的 ISA、ABI 与编译器资料](isa/README.md)，按对应目标选取编码、寄存器、同步和数值规则。静态检查入口见 [验证规程](verification.md)。

当前实施和 CI 目标为 gfx950、gfx942。gfx1250 暂缓，保留原清单和 ISA 资料，恢复前先确认设备。首批可回放的 [官方 FA2 实机采集](evidence/fa2-delta.md) 包括两个架构的 6 个 HSACO 和启动信息检查。采集结果作为实验记录保留，对应行在全部适用子义务通过前保持 `todo`。

| 顺序 | target | 首选核对对象 | 进入该阶段的工作 |
| --- | --- | --- | --- |
| 1 | `gfx950` | CDNA 4，MI350X / MI355X | 完成第一条端到端证明链，扩到全量，建立回归基线 |
| 2 | `gfx942` | CDNA 3，MI300X / MI325X | 逐项核对指令、矩阵布局、数据格式和同步差异，重跑全量及 gfx950 回归 |
| 3 | `gfx1250`（暂定） | MI455X 映射待实机确认 | 核对设备、编译器与 code object 后独立建模，重跑全量及前两架构回归 |

AMD 的公开表列出前两组对应关系。LLVM 列出了 `gfx1250`。第三阶段先记录实机产品名、`rocminfo` 的 GPU agent、HIP 的 `gcnArchName`、编译器 target 和 ELF target/feature flags。若冲突，保留原始输出并标为阻塞，核实后再更改目标，禁止把 `gfx1259` 当成别名。[AMD GPU 规格](https://rocm.docs.amd.com/en/latest/reference/gpu-arch-specs.html) · [LLVM AMDGPU Usage](https://llvm.org/docs/AMDGPUUsage.html)

## 完整性的分母

锁定主仓 `9e03717f2bf3d7130065ffcc8865964287a5a218`、证书 fork `~/TensorLean.proof` 与主仓 `proofs` gitlink 的共同基线 `948dc9e985b96bd908e6a716c627393b2a728504`、Lean `v4.34.1` 及各 Lake manifest。以 Git 树和 `Instr` 定义生成 [coverage.tsv](coverage.tsv)。每个 target 有 537 个追踪项。对库目标执行 [官方版本适用性判定](library-support.md)。同一提交只清点一次。[主仓快照](https://github.com/zhenhuang12/TensorLean/tree/9e03717f2bf3d7130065ffcc8865964287a5a218) · [用户证书 fork](https://github.com/zhenhuang12/TensorLean.proof/tree/948dc9e985b96bd908e6a716c627393b2a728504)

| kind | 行数 | 每行要交付的证据 |
| --- | ---: | --- |
| lean | 140 | 公开 Lean 模块的职责、导出接口和依赖，逐项对应到共享实现或 AMD 实现及测试，含未被 umbrella 导入的模块 |
| instr | 99 | [Instr](../../lean/PtxSem/Semantics/Syntax.lean) 的构造子，展开实际支持的类型、修饰符、宽度、地址空间、形状与组合限制，证明 AMD 实现能覆盖对应行为 |
| specs | 36 | CUDA 和 CuTe 各文件的规格、辅助定义、布局、断言与特化条件，绑定到等价 AMD 任务并核验输入域 |
| lowered | 49 | fork 的 Lowered 下 DeepGEMM 18、FA2 8、FA3 6、FA4 17，逐个核对参数、特化、布局和对应实现，含未单独导出 Goal 的目标 |
| shared | 11 | FA3 的跨实例辅助模块，包含 FwdCombine 9、FwdSm90 和 BwdSm90 各 1。按使用者检查覆盖 |
| goal | 169 | FA2 54、FA3 80、FA4 17、DeepGEMM 18 个 Goal 入口，逐实例匹配每项定理、反例及其适用条件 |
| disproof | 33 | FA2 9、FA3 6、DeepGEMM 18 个 BugDisproof 入口，逐个匹配缺陷机制、被否定的命题和见证 |

202 个入口分布在 186 个实例目录中，16 个目录同时含 Goal 和 BugDisproof。固定版本中 Goal 有 875 个 `#check`，BugDisproof 有 40 个。另有 6 个只含 import 的 BugDisproof，通过内部模块重导出 10 个反证声明。共计 925 条入口与声明的对应关系。按 [验证规程](verification.md) 导出逐条检查，另外审计内部依赖。

58 个 Goal 引用了 `not_*` 声明。以 FA2 的 `flash_bwd_dot_do_o_kernel/d091f5de45` 为例，Goal 同时检查 DRF、最终值、数值和 `not_writes_land_issue3162`。后者明确给出满足前提但违反 `WritesLand` 的见证。必须逐个读取命题与适用域，禁止用文件名或构建退出码判断 kernel 正确。[Goal](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Goal.lean) · [定理](https://github.com/TensorLean/TensorLean.proof/blob/948dc9e985b96bd908e6a716c627393b2a728504/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Internal/Structural/Structural.lean#L3252)

证书 fork 共 6,349 个 Lean 文件。除上述 49 和 11 个独立文件外，6,289 个文件按原实例目录归入对应证书任务，包括 Functional、Concrete、Structural、Tolerance、Internal 等。完整枚举这些文件和声明，跟踪共享依赖、未被入口导入的模块和同目录的不同命题。按 [验证规程](verification.md) 构建五个原库的所有实际模块和全部入口。

清单行是索引，一行可以有多个子义务。首次处理一行时列出对应声明、指令变体或实际定理类型，建立可枚举的子清单。共享实现可引用同一份证明，需逐目标检查实例化条件。库项只有在所有子项均无官方对应时才能整行 skip。混合行必须适配所有受支持子项，单列其余跳过的依据。未决子项阻止该行签收。

### 发布范围和缺口

[论文评测](../../README.md) 涵盖五个库、143 个 kernel、2,078 个实例，包括 Liger。当前固定的公开证书覆盖四个库。[ProofCore](../../lean/ProofCore.lean) 也明确划分了公开回放内核和私有分析引擎。执行时记录下面两类结果。

- **公开版本对齐**要求上表逐项有结论，全部后端能力和有官方对应的库目标通过 [功能要求](architecture.md) 与 [验收门槛](verification.md)。缺少对应版本的库目标有可复核的 skip 记录。包括从真实产物到可独立复核证书的完整示例与复现命令。
- **论文全量与自动化能力**单列跟踪缺失的实例清单、规格、原始输入、生成器接口和预期结果。取得材料或实现可核验的等价能力后，补齐对应测试与证据。材料不齐时明确标为待验证，禁止把公开版本通过外推成论文全部实例或私有生成链已复现。

PTX 后续新增功能时，对比基线和当前树，追加或拆分清单并保留旧项映射、变更原因和回归证据。不能直接从当前工作树重算较小的分母。清单覆盖率按种类、架构分别统计，禁止用总百分比掩盖某一层缺失。

## 执行顺序

| 阶段 | 交付与退出条件 |
| --- | --- |
| 基线 | 在本地磁盘复现 PTX 构建及全部入口。固定工具版本、输入哈希、定理类型与公理清单。建立 AMD 独立构建、依赖检查、用例发现和结果汇总，验证漏项会失败 |
| gfx950 首条证明链 | 先用独立的向量拷贝用例检查尾部、frame、越界反证和篡改拒绝，仅记验证器测试。首个生产任务从 FA2 的 `flash_bwd_dot_do_o_kernel` 对应的官方 CK 或 AITER 预处理开始，绑定真实分派并回放证书 |
| gfx950 扩展 | 依次覆盖多 wave 的 LDS 归约与同步、低精度矩阵乘、异步流水与 attention。按官方支持逐项适配，实机验证、PTX 回归和合成负测分别记账 |
| gfx942、gfx1250 | 依优先级各自重复首条证明链和全量验收。相同源码重新编译，复用已证明且前提匹配的引理。单独发布每个架构的证据 |

以高优先级可推进工作为先。硬件或外部材料暂缺时，保留未过门槛和恢复条件，继续离线证明、测试或下一目标的准备。交接时指出下一条可执行的清单行和命令。
