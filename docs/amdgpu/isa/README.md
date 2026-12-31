# AMDGPU ISA 与 ABI 离线资料

2026-12-30 UTC 获取。先在主仓执行 `python3 scripts/lint/isa.py`。两份压缩包可离线使用。XML 确定指令、字段与编码候选。LLVM 给出目标特性、汇编语法、ABI 和编译器采用的内存模型。建立 Lean 执行规则还需核对 ISA 手册、实际程序及目标特有行为。

## 选择资料

| 优先级 | XML 文件 | Schema | 主指令名 / 编码条目 | 首批需要区分的行为 |
| --- | --- | --- | ---: | --- |
| gfx950 | `amdgpu_isa_cdna4.xml` | 1.1.1 | 1,240 / 2,568 | wave64、MFMA 与带 scale 的 F8/F6/F4、OCP FP8、`GLOBAL_LOAD_LDS_DWORDX4`、`S_WAITCNT` |
| gfx942 | `amdgpu_isa_cdna3.xml` | 1.1.1 | 1,150 / 2,465 | wave64、MFMA 的形状和累加布局、FP8 FNUZ、LDS 和访存等待差异 |
| gfx1250 暂定 | `amdgpu_isa_cdna5.xml` | 1.2.0 | 1,325 / 6,424 | LLVM 默认 wave32、WMMA、`TENSOR_LOAD_TO_LDS`、独立 wait 计数器、`S_BARRIER_SIGNAL` 与 `S_BARRIER_WAIT` |

统计按 XML 的 `Instruction` 和 `InstructionEncoding` 元素计数，别名不重复计入。这些数字描述参考资料，项目验收分母仍以 [覆盖清单](../coverage.tsv) 与受支持的真实内核为准。一个家族的 XML 可能含有具体设备或模式不支持的指令。

GPUOpen 将 CDNA 5 与 MI450 系列关联。LLVM 的 `gfx1250` 和 `gfx1250-strict` 具有不同的处理器名、ELF 机器标识和特性集，即使两者均写作 12.5.0 也须独立核实。MI455X 设备映射待实机确认，保留 `rocminfo`、HIP、编译器和 ELF 的原始身份信息。[GPUOpen 机器可读 ISA](https://gpuopen.com/machine-readable-isa/) · [LLVM 处理器定义](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNProcessors.td#L310)

用 [FA2 实机采集复查命令](../evidence/fa2-delta.md) 取得按符号统计的编码清单。采集检查调用 [isa.py](../../../scripts/lint/isa.py) 的 `InstructionIndex`，在已核对函数字节的基础上校验 XML 主名或别名、指令宽度、编码标识掩码、OP 位域，并按 SRC0 区分涉及的 VOP 字面量、DPP、SDWA。无法唯一匹配时报告 PC 并拒绝。完整操作数、其他条件表达式、修饰符合法性和执行语义仍需另行验证。

## 如何查一条指令

在仓库根目录运行。用局部变量保存本地临时目录，按需解压，避免将解压后的 XML 写入 NFS。

```bash
isa_dir=$(mktemp -d /tmp/tensorlean-isa.XXXXXXXX)
unzip -q docs/amdgpu/isa/amd-isa.zip -d "$isa_dir/amd"
unzip -q docs/amdgpu/isa/llvm-amdgpu.zip -d "$isa_dir/llvm"
rg -n 'FeatureISAVersion9_5_Common|FeatureISAVersion9_4_2|FeatureISAVersion12_50' "$isa_dir/llvm/lib/Target/AMDGPU/GCNFeatures.td"
rg -n '^#### (Kernel Dispatch|Kernel Descriptor|Initial Kernel Execution State|Memory Model)' "$isa_dir/llvm/docs/AMDGPUUsage.md"
```

下面的 gfx950 示例可直接读取压缩包，输出主名、别名、每种编码的 opcode、显式与隐式操作数，以及对应编码的位域定义。查询其他指令时替换 XML 文件名和主名。LLVM 汇编拼写可能与 XML 名称不同，需核对别名、编码后缀与操作数约束。

```bash
python3 - <<'PY'
from xml.etree import ElementTree as ET
from zipfile import ZipFile

with ZipFile("docs/amdgpu/isa/amd-isa.zip") as archive:
    with archive.open("amdgpu_isa_cdna4.xml") as stream:
        root = ET.parse(stream)
name = "V_MFMA_F32_16X16X32_F16"
instruction = root.find(f"./ISA/Instructions/Instruction[InstructionName='{name}']")
if instruction is None:
    raise SystemExit(f"unknown primary name: {name}")
ET.dump(instruction)
for encoding in sorted({e.text for e in instruction.findall(".//EncodingName")}):
    ET.dump(root.find(f"./ISA/Encodings/Encoding[EncodingName='{encoding}']"))
PY
```

## 实施顺序与交付证据

| 需要的信息 | 本地资料中的入口 | 后续 agent 需要交付 |
| --- | --- | --- |
| 目标合法性与启动 | LLVM `lib/Target/AMDGPU/GCNProcessors.td`、`GCNFeatures.td`、`AMDGPUFeatures.td` 和 `docs/AMDGPUUsage.md` | 固定 target ID、特性、wave 宽度、code object 版本、ELF flags、kernel descriptor、kernarg 偏移与对齐、初始 SGPR/VGPR、work-item ID、grid、LDS、scratch。错误目标或布局必须拒绝 |
| 解码和 CFG | XML `Encodings`、`Instructions`、`InstructionFlags`、`OperandTypes`、`DataFormats`。LLVM `AMDGPUInstructionSyntax.md`、`AMDGPUInstructionNotation.md`、`AMDGPUOperandSyntax.md`、`AMDGPUModifierSyntax.md` | 保存编码宽度、掩码、条件、opcode 进制、字面量、隐式读写、修饰符、分支与退出。对照目标编译器和反汇编，证明原 PC 与结构化程序对应 |
| 执行状态 | XML 中该指令的描述和操作数，再查手册的执行模型与逐指令规则 | 按 wave 表达 EXEC、VCC、SCC、SGPR、VGPR 和适用的累加寄存器。覆盖空掩码、失活 lane、标量控制、跨 lane 交换、部分 wave 与异常。对每种模式给出状态转移和读写集合 |
| 地址与并发 | LLVM `AMDGPUUsage.md` 的 Address Spaces、AMDHSA、Memory Model，以及 `AMDGPUMemoryModel.md`、`AMDGPUExecutionSynchronization.md` | 建模 flat/global/buffer/LDS/scratch、descriptor、边界与别名、原子顺序和 scope。分别证明可见性、无竞争、屏障轮次、无死锁及公平终止。GFX942 专节中的规则须逐项核实对 gfx950 的适用性 |
| 异步完成 | LLVM `AMDGPUAsyncOperations.md`、`AMDGPUDMAOperations.md`、`AMDGPUWaitcntUtils.cpp` 和 `Utils/AMDGPUBaseInfo.cpp` | 记录谁发出事件、哪些计数器递增、何时完成、哪些地址可读和哪些参与者可见。区分 IR asyncmark 与实际 ISA wait。用缺等待、错误阈值和跨 wave 缺同步的独立测试验证 |
| 浮点与矩阵 | XML 指令、数据格式、手册浮点/矩阵章节、真实编译模式 | 给出舍入、饱和、denorm、NaN、无穷、符号零、FP8 编码、scale、累加精度和误差依据。逐形状建立 lane、寄存器、元素和修饰符的映射，使用单点输入与实机对照，再完成 Lean 证明 |

每条实现的证据要能回到 **目标与模式、规范版本与章节、XML 主名及编码条件、程序字节位置、Lean 定义与定理、正反测试**。对描述过短、未定义、相互冲突或缺少手册依据的行为保留未决项。禁止根据单次实测指定所有合法执行，也禁止用测试 kernel 顶替 [官方库证明](../library-support.md)。

## CDNA 3 与 CDNA 4 手册

两份手册均已在本机 `/tmp/isa-docs` 核对，版本为 2025-08-05。手册第 2 页的 Specification Agreement 限制复制和再分发，仓库保存校验值与索引。其他环境请从 AMD 取得相同版本，按原文件名放在本地目录。运行 `python3 scripts/lint/isa.py --manuals /tmp/isa-docs` 检查两份 PDF。临时目录可能被清理。

以下是从 1 开始的 PDF 页序，先按章节找语义，再到第 12、13 章核对指令、限制与位域。

| 模型所需内容 | 章节 | [CDNA 4，608 页](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/amd-instinct-cdna4-instruction-set-architecture.pdf) | [CDNA 3，561 页](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/amd-instinct-mi300-cdna3-instruction-set-architecture.pdf) |
| --- | --- | ---: | ---: |
| 程序组织、内核状态、控制流 | 2、3、4 | 13、16、26 | 13、16、26 |
| 标量、向量 ALU | 5、6 | 32、39 | 32、39 |
| 矩阵算术 | 7 | 49 | 48 |
| 标量、向量、flat 访存 | 8、9、10 | 78、82、98 | 67、71、87 |
| LDS | 11 | 103 | 92 |
| 指令与编码 | 12、13 | 108、566 | 96、520 |

## 来源与更新

- [amd-isa.zip](amd-isa.zip) 保留 AMD 原包中的三份 CDNA XML 字节及各自的 MIT 许可标记，附 GPUOpen schema 文档与 LICENSE。CDNA 3/4 文档发布日期为 2026-02-20，CDNA 5 为 2026-08-03。原始整包 SHA-256 为 `82404f1126761b7877595b622afa7e1f311f2f41e89a3abe9aaf8ad045c082e2`。[AMD 原包](https://gpuopen.com/download/AMD_GPU_MR_ISA_XML_2026_08_06.zip) · [schema 文档 5230a5a](https://github.com/GPUOpen-Tools/isa_spec_manager/blob/5230a5a67163a59095940def9fbf20011d4b8f17/documentation/spec_documentation.md)
- [llvm-amdgpu.zip](llvm-amdgpu.zip) 保留 LLVM 的 9 份文档、5 份特性与计数器源码以及 `LICENSE.TXT`。路径相对上游的 `llvm/`，适用 Apache-2.0 WITH LLVM-exception。具体 ROCm 工具链若使用不同 LLVM 分支，记录差异并重验。[LLVM fed1c49](https://github.com/llvm/llvm-project/tree/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm)
- gfx1250 及其 PDF 手册待定。[CDNA 5](https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/instruction-set-architectures/amd-instinct-cdna5-instruction-set-architecture.pdf)
- 更新时保留上游原文件内容与许可，记录新版本、文件差异及受影响证明。用 [isa.py](../../../scripts/lint/isa.py) 核对资料包摘要和结构，版本变化须同步审查预期值。禁止把 XML 中新增的指令直接标为已实现。
