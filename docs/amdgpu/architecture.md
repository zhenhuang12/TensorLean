# 目录边界与功能对照

## 代码归属

下图约定新代码的落点，随实现创建。现有 PTX 文件保留原路径以兼容已导出的证明。沿用仓库的 Lean 工具链与 Lake 依赖版本。

```text
lean/
  Spec/                          已有张量规格，按模块审查共享资格
  Common/                        两端确实复用的定义与引理
  PtxSem/ Frontend/ Reconstruct/ 现有 PTX 实现
  PtxSemSemantics.lean ProofCore.lean
  AMDGPU/
    Target.lean                  共用目标标识与基础定义
    Target/                      目标标识、特性、指令合法性和分派
      Gfx950/ Gfx942/ Gfx1250/   各目标特有的规则、表和证明
    Frontend/                    汇编、元数据、断言、CFG 与结构化
    Semantics/                   具体状态、步进、并发与进展
    Lowering/                    规格到 AMD 启动参数与内存的对应
    Symbolic/                    符号求值与化简
      MetaTheory/                符号层可靠性证明
    Reconstruct/                 证书回放、结构、同步、数值和反证
    Semantics.lean ProofCore.lean
specs/
  CUDA/ CuTe/                    已有规格
  AMDGPU/                        AMD 绑定、布局与必要的特化
proofs/                          子模块，开发仓为 TensorLean.proof fork
  Lowered/ FA2/ FA3/ FA4/ DeepGEMM/  原 PTX 证明
  AMDGPU/<gfx>/<provider>/<kernel>/<instance>/  真实 AMD 实现的证书
tests/amdgpu/                    最小用例、变异、差分和硬件对照
tools/amdgpu/                    编译、提取、清单、验证与报告入口
scripts/lint/                    目录、依赖、基线、清单和 ISA 静态检查
docs/amdgpu/differences/         与 PTX 命题的差异，每类一页说明和一份范围定义
docs/amdgpu/approvals/           用户的批准记录，只由用户填写
```

[目录 lint](../../scripts/lint/layout.py) 检查两个工作区相对固定基线新增的文件，包括已提交、暂存和 Git 未忽略的未跟踪文件。层级名称和大小写按上图，允许各层同名的 Lean 汇总模块。目标专属规则归入 `Target/Gfx*/`，符号可靠性证明归入 `Symbolic/MetaTheory/`。规格和证书分别写入对应仓库，`Goal.lean`、`BugDisproof.lean` 直接放在实例目录中，内部证明可放在实例子目录中。

证书目录的架构名为 `gfx950` 或 `gfx942`。提供方使用 `AITER`、`CK`、`FlashAttention`，证据中的官方仓库必须与之对应。引入新官方提供方时同步登记来源。路径检查配合传递 import、实际源码和分派检查使用。现有 PTX 文件的内容和删除由基线检查负责。

证书仓允许在根目录放置 `AMDGPU.lean` 汇总模块。各实例的生产入口仍须按上述路径独立登记和验证。

- 在 [lean/lakefile.toml](../../lean/lakefile.toml) 注册可单独构建的 AMD 目标，显式覆盖根模块与子模块。为 AMD specs 和证书 fork 的 `AMDGPU` 分别注册独立 Lake 目标。验证脚本必须发现全部目标。保持原来的包名、PTX 构建命令和 [specs 的 CUDA/CuTe globs](../../specs/lakefile.toml) 可用。
- 证书的 provider 按 [官方实现](library-support.md) 命名，例如 AITER。跨库对应关系放在清单和证据里。使用原版官方构建与分派，记录主机调用产生的全部相关 kernel。中间阶段被融合时，给出真实程序中该性质的对应证明。禁止自行拆写或补写 kernel 来凑齐原阶段。
- 依赖方向为「证书 → AMDGPU.ProofCore → 回放、符号、前端与 lowering → 具体语义 → 目标规则和共享定义」。`AMDGPU.Semantics` 只能依赖目标规则、共享数学定义和必要基础库。具体语义禁止反向依赖符号层、证书、搜索器或 SMT。目标规则间不得互相导入。共用能力提到各目标之上，通过显式参数传入。
- 对**传递 import 闭包**做自动检查，包含 `public import` 和 umbrella。AMD 生产路径禁止引入 `PtxSem.*`、`PtxSemSemantics`、`Frontend.*`、`Reconstruct.*`、`ProofCore` 及这些根模块。PTX 禁止反向依赖 AMD。共享层禁止依赖任一后端。双端比较只在独立测试中做。CI 用故意跨界的样例验证检查器能报出依赖链。
- 中立的 `Spec` 模块由 AMD 直接导入。预期命题写在 [Lowering/Shared](../../lean/AMDGPU/Lowering/Shared) 的 `*Spec.lean`，证明写在同名模块。gfx942 与 gfx950 的 FP8、BF8 格式及绑定名见 [FloatFormat](../../lean/AMDGPU/Semantics/FloatFormat.lean)。原 `FloatFormat.name` 对 gfx942 的 BF8 与 OCP E5M2 都返回 `e5m2`，AMD 绑定使用 `formatName`。
- 首先审查并复用 [KernelSpec](../../lean/Spec/SpecDefinition.lean)、[Layout](../../lean/Spec/Lowering/Layout.lean)、TensorOps 和 Numerics。现有 [Binding](../../lean/Spec/Lowering/Binding.lean)、[Lower](../../lean/Spec/Lowering/Lower.lean)、[MemSpec](../../lean/Spec/Lowering/MemSpec.lean) 绑定了 PTX 类型。抽取中立部分时保留旧 import 和定理名，并用原证书重放验证兼容。共享定义须说明其假设为何在两端都成立。

允许 AMD 证书复用 `CUDA`、`CuTe` 中经传递闭包检查的中立规格。指向 PTX 执行层的间接路径仍由 lint 拒绝。证书仓 `AMDGPU.gfx942` 与 `AMDGPU.gfx950` 之间禁止互相导入，也禁止导入另一个目标的规则。把可共享的证明抽到公共模块，分别实例化。

## 从产物到定理

按 [离线资料与实施顺序](isa/README.md) 记录每一条规则的证据，先运行 [资料检查](../../scripts/lint/isa.py)。共享层、PTX 和 AMD 的传递依赖由 [Lean 静态检查](../../scripts/lint/lean.py) 初筛。

对固定的目标配置、程序、启动配置和规格，证明覆盖所有满足前置条件的输入和初态。对模型允许的每条执行证明安全与无数据竞争，对所有合法结束状态证明输出、状态更新、frame 和误差界，对规定的公平执行证明终止，并排除可达死锁与未定义行为。每个命题都要写清量词、适用层级、前提及其来源。

### 1. 固定所验证的程序

以目标原生 AMDGPU ISA 和配套 ABI 为语义入口。保存可重现的编译命令、汇编、kernel 符号、descriptor、kernarg 布局、目标特性和 code object 摘要。可由 HIP、Triton 或其他编译器产生。明确验证边界是汇编文本还是字节解码后的程序。若只验证文本，列出汇编器、链接器、反汇编器等受信环节。用代码段、指令边界、重定位、元数据和入口对应检查把实机运行绑定到同一程序。源码名或同名 kernel 无法建立这种对应。

对每个目标记录 AMD ISA 手册版本和章节、ABI 版本、LLVM/ROCm 版本与特性开关。编译器接受某条指令只能佐证语法，硬件观测只能佐证被测输入。语义假设须可审查，未决行为保持显式未覆盖。[CDNA 4 ISA](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/amd-instinct-cdna4-instruction-set-architecture.pdf) · [CDNA 3 ISA](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/amd-instinct-mi300-cdna3-instruction-set-architecture.pdf) · [AMD ISA 目录](https://gpuopen.com/amd-isa-documentation/) · [AMDGPU ABI 与内存模型](https://llvm.org/docs/AMDGPUUsage.html)

### 2. 逐层对照

| PTX 参照 | AMD 必须覆盖的行为与证明 |
| --- | --- |
| [Frontend](../../lean/Frontend.lean) 的 Lex、Env、Instr、Kernel | 解析真实汇编、标签、寄存器类别、立即数、操作数约束、目标版本、入口和启动元数据。诊断指出目标、位置、原指令与原因 |
| [Translate](../../lean/Frontend/Translate.lean)、SourceAsserts、AssertedPtx、Anchors | CFG、分支、循环、提前退出、结构化与原 PC 对应。保留断言位置、变量锚点、归纳与分情况提示。核验插桩前后代码对应，拒绝改变程序含义或寄存器绑定的锚点 |
| [Syntax](../../lean/PtxSem/Semantics/Syntax.lean)、InstrRegs、ThreadState、ThreadStep | 以 wave 为执行单位，表达 SGPR、VGPR、适用的累加寄存器、EXEC/VCC/SCC、标量控制流、活跃 lane、部分 wave 和退出。覆盖读写集合、整数位宽、溢出、进位、打包、转换、特殊值和异常 |
| Launch、Memory、MemoryCells、Structured.Accesses | kernarg、work-item/workgroup ID、grid、global、LDS、private/scratch、flat 和 buffer 寻址。检查偏移、别名、访问宽度、对齐、越界、掩码、原子读改写、作用域与可见性 |
| WarpStep、CTAStep、GridStep、[Structured](../../lean/PtxSem/Semantics/Structured) | 原始和结构化程序的执行对应，跨 lane 通信、workgroup 和 grid 交错、未完成访存、等待、barrier、fence、调度公平性、错误与卡死。覆盖合法调度并明确进展假设 |
| MBar、Tma、MmaLayout、Wgmma、Tcgen05、cluster 与异步指令 | 按目标实现矩阵运算与累加布局、分片、协作搬运、完成事件、同步阶段、资源生命周期及跨组协作。逐个比较可观察效果和危险交错，给出等价实现与证明 |
| [Spec](../../lean/Spec.lean)、Spec.Lowering、[specs](../../specs) | 将同一 `Pre`、`f_math`、`f_machine` 与布局映射到真实启动。覆盖结构体字段、编译期参数、别名、stride、workspace、原地更新、张量描述、量化、随机及有状态规格。证明 lowering 前后条件和输出之外的内存约束 |
| [Symbolic](../../lean/PtxSem/Symbolic)、Simplify、MetaTheory | 符号项、寄存器、访存、舍入、化简、求值以及单步、循环、结构化、多 workgroup 到 grid 的可靠性。桥接真实执行和符号读写、最终值及 frame |
| [Reconstruct](../../lean/Reconstruct)、Structural、Footprint、FinalValue | 重放规则、tactic、summary、cut、循环、不变量与 SMT 证明重建。证明每次读写合法、输出覆盖、单写者或合法原子累加、访问范围、最终值、未修改区域及具体程序对应 |
| [DlfDrf](../../lean/Reconstruct/DlfDrf) | 证明同步模型与具体步进对应，覆盖 happens-before、跨 wave 与跨组冲突、屏障轮次、流水线和嵌套循环。分别给出无数据竞争、无死锁与终止的结论 |
| [Numerics](../../lean/Reconstruct/Numerics)、ApproxBridge | 将精确值、机器值和容差连起来。覆盖近似超越函数、归约顺序、混合精度、矩阵乘、量化、前后向误差和最终写回。逐格式检查舍入、饱和、溢出、非正规数、NaN、无穷与符号零 |
| [Disproof](../../lean/Reconstruct/Disproof.lean)、Goal、BugDisproof | 从具体产物回放正证与反证。反证给出满足前提的输入、对应事件或轨迹，证明指定性质失败。保留原证书的条件性结论和缺陷范围 |

### 3. 处理架构差异

- **无一对一指令时**，在子清单中写出 PTX 机制的行为、AMD 原生指令或组合实现、抽象关系和证明。对于安全性，抽象必须涵盖所有相关具体执行。对于终止性，另证进展和公平性传递。对于反例，给出具体可达见证。只在抽象上找到的额外轨迹不能直接作为真实缺陷。无等价实现时保留缺口。
- **示例**。对 `cpAsyncWait`，列出原操作等待的集合、写入何时可读以及哪些参与者可见。按实际编译结果建模 AMD 访存、计数器和组间同步，分别证明数据就绪与消费者可见性。用少等一次和遗漏跨 wave 同步的变体测试。禁止直接把 `s_waitcnt` 解释为整个 workgroup 的 barrier。
- **目标差异必须显式参数化**。从目标和元数据确定 wave 宽度、可用指令、矩阵形状、lane 到元素的映射及浮点模式。核对 gfx942 与 gfx950 的 FP8 编码、特殊值与累加路径。对 gfx1250 重新核验所有假设。禁止沿用 PTX warp 常量或依赖 gfx 数字大小推断特性。
- **模型要有边界**。PTX 的 [Float](../../lean/PtxSem/Semantics/Float.lean) 将精确语义与舍入误差分层。AMD 必须明确对应误差模型如何约束实际硬件值，证明满足原规格容差。明确 [Fairness](../../lean/PtxSem/Semantics/Structured/Fairness.lean) 中终止允许的错误分支，并独立排除错误。用合法启动和输入见证排除 [缺少布局导致的假前提](../../lean/Spec/Lowering/LoweredSpec.lean)。
