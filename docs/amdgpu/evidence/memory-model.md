# gfx942 与 gfx950 的内存模型依据

[Machine.lean](../../../lean/AMDGPU/Semantics/Machine.lean) 用同一套规则描述两个目标。LLVM 的 AMDGPUUsage 只有 GFX942 的内存模型一节，没有 gfx950 的专节。本文逐条给出 gfx950 的依据，并与 gfx942 对照。

**结论** 机器模型包含的可见性、完成顺序、等待和屏障规则，在所查资料中两个目标没有差别，因此 `Machine` 不带目标参数。差别在 LDS 容量、LDS 直接加载、GWS 和等待状态，见“差别”一节。没有来源的内容列在“信任假设”一节。

## 资料

| 资料 | 版本 |
| --- | --- |
| LLVM | 提交 `fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a`，与 [离线资料](../isa/README.md) 相同。行号以该提交为准 |
| CDNA4 手册（gfx950） | 2025-08-05，600 页，PDF 的 SHA-256 为 `c459fb8db759006da52df57b5d7b913686ed7a68b52dc76e3f557f553a5d667f` |
| CDNA3 手册（gfx942） | 2025-08-05，553 页，PDF 的 SHA-256 为 `0cec4237cd93ce7dd76ee8502771429eb2308ab47dfa389f5bcc34f5903a6e2a` |

LLVM 的结论是编译器采用的规则。编译器对两个目标生成相同的同步代码，说明 LLVM 认为同一套规则对 gfx950 足够。它不是硬件的直接规格。

## LLVM 怎样处理 gfx950

- `gfx950` 使用 `FeatureISAVersion9_5_0`。该特性集和 gfx942 的特性集都从 `FeatureISAVersion9_4_Common` 展开，因此都含 `FeatureGFX940Insts`、`FeatureGFX90AInsts`、`FeatureBufferInvInst`、`FeatureTgSplitSupport` 和 `FeatureBackOffBarrier`。[GCNProcessors.td:158](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNProcessors.td#L158)，[GCNFeatures.td:2235](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L2235-L2240)，[GCNFeatures.td:2283](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L2283-L2284)，[GCNFeatures.td:2306](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L2306-L2307)，[GCNFeatures.td:2329](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L2329)
- `SICacheControl::create` 只看代次。GFX10 之前的目标都用 `SIGfx6CacheControl`，两个目标走同一个类。[SIMemoryLegalizer.cpp:950](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L950-L957)
- `SIMemoryLegalizer.cpp` 和 `SIInsertWaitcnts.cpp` 中没有 `GFX950` 条件。前者只检查两个目标共有的 `hasGFX940Insts`、`hasGFX90AInsts`、`hasBufferInvInst` 和 `hasTgSplitSupport`。
- 等待计数器的位宽只取决于主版本号 9。`vmcnt` 有 6 位，`lgkmcnt` 有 4 位。[AMDGPUBaseInfo.cpp:71](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/Utils/AMDGPUBaseInfo.cpp#L71-L100)

## 逐条对照

手册的对照方法是取出两份手册的同名小节，去掉分页，逐词比较。“一致”表示该小节除表和图的编号外全文相同。

| 规则 | 模型中的位置 | gfx942 | gfx950 | 差别 |
| --- | --- | --- | --- | --- |
| 向量读写按发出顺序完成，读写混合也如此 | `Step.completeVm` 只完成队首 | CDNA3 4.4，[AMDGPUUsage.md:10736](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10736-L10741) | CDNA4 4.4，[GCNFeatures.td:1417](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L1417-L1418)，[GCNFeatures.td:1905](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L1905) | 无 |
| 写入到达 L2 后才减 `VM_CNT` | `complete` 同时更新内存并移出队列 | CDNA3 4.4 | CDNA4 4.4 | 无 |
| 同一 wave 的 LDS 操作按发出顺序完成，标量读取可乱序，两类之间也可乱序 | `Step.completeLgkm` 的 `first` | CDNA3 4.4，[AMDGPUUsage.md:10723](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10723-L10725) | CDNA4 4.4，[SIMemoryLegalizer.cpp:1213](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L1213-L1229) | 无。CDNA3 另有 GWS 的例子 |
| `LGKM_CNT` 对一个字的标量读取计 1，更长的计 2，部分结果可先返回 | `Pending.lgkmCount`、`Wave.waited` | CDNA3 4.4、8.3 | CDNA4 4.4、8.3 | 8.3 一致 |
| 直接加载到 LDS 的读取计入 `VM_CNT`，完成时才写 LDS，此前读到的值任意 | `Pending.fill`、`Pending.arrived`、`LdsLoadLandsExpected`、`LdsLoadEarlyExpected` | CDNA3 4.4、9.1.9，[SIInsertWaitcnts.cpp:1104](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp#L1104-L1105) | CDNA4 4.4、9.1.9，同左 | `M0` 位宽和每 lane 字数，见“差别”一节 |
| 等待使计数不高于给定值 | `Issue.wait` | CDNA3 4.4 | CDNA4 4.4，[SIMemoryLegalizer.cpp:1254](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L1254-L1264) | 无 |
| 同一工作组的 wave 共用向量 L1，组内无须刷新 | `complete` 清除本组向量缓存的旧值 | [AMDGPUUsage.md:10743](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10743-L10751) | [SIMemoryLegalizer.cpp:1200](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L1200-L1207)，[SIMemoryLegalizer.cpp:992](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L992-L1001) | 无 |
| 其他工作组可能读到旧值，须 `buffer_inv sc1` 才能排除 | `Machine.stale`、`Visible` | [AMDGPUUsage.md:10752](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10752-L10754)，CDNA3 9.1.10.2 | CDNA4 9.1.10.2 表 49，[SIMemoryLegalizer.cpp:1342](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L1342-L1351) | 9.1.10 一致。AMDGPUUsage 的正文此处写 `sc0`，代码和两份手册的 `BUFFER_INV` 表都表明非 `TG_SPLIT` 时须用 `sc1` |
| 不同 L1 的操作可在 L2 前重排 | `Visible` 允许看到未完成的写入 | [AMDGPUUsage.md:10772](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10772-L10778) | 没有 gfx950 专门的说明 | 见假设 2 |
| 标量 L1 与向量 L1 不一致 | `Cache.scalar` 的旧值从不清除 | [AMDGPUUsage.md:10760](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10760-L10763) | 没有 gfx950 专门的说明 | 模型取更弱的保证，不依赖一致性 |
| 全局原子操作绕过 L1，`sc0` 表示返回旧值，`sc1` 为 0 时作用域为设备 | 原子操作在 `Machine.Held` 列出的值上执行，不读取 L1 中的旧值 | [AMDGPUUsage.md:10755](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10755-L10758)，CDNA3 9.1.10.2 | CDNA4 9.1.10.2，[SIMemoryLegalizer.cpp:1079](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L1079-L1093) | 9.1.10 一致 |
| 普通写入完成后只到本 workgroup 的 L2，`buffer_wbl2 sc1` 完成后其他 workgroup 才一定读到 | `Cache.l2`、`Cache.memory`、`Machine.found`、`Cleans`，命题见 [MachineCoherenceSpec.lean](../../../lean/AMDGPU/Semantics/MachineCoherenceSpec.lean) | CDNA3 4.4、9.1.10.2 表 50，[AMDGPUUsage.md:10797](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10797-L10808) | CDNA4 4.4、9.1.10.2 表 51，[SIMemoryLegalizer.cpp:1342](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIMemoryLegalizer.cpp#L1342-L1351) | 无 |
| `s_barrier` 不等待计数器，只等尚未结束的 wave | `Issue.barrier`、`Step.release` | CDNA3 4.3、`S_BARRIER` | CDNA4 4.3、`S_BARRIER` | 4.3 一致 |
| `s_endpgm` 先等待所有计数器 | `Issue.exit` 要求没有未完成操作 | CDNA3 `S_ENDPGM` | CDNA4 `S_ENDPGM` | 无 |
| `flat` 操作同时计入两个计数器，只能等待到零 | `Queue.flat`、`Step.completeFlat`、`Wave.waited`，命题见 [MachineFlatSpec.lean](../../../lean/AMDGPU/Semantics/MachineFlatSpec.lean) | CDNA3 10.2 | CDNA4 10.2，[SIInsertWaitcnts.cpp:2863](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp#L2863-L2876) | 10.2 一致 |
| 同一 lane 的 scratch 操作按发出顺序生效，读取得到先前尚未完成的写入 | `Pending.spills` 在发出时写入，命题见 [MachineScratchSpec.lean](../../../lean/AMDGPU/Semantics/MachineScratchSpec.lean) | CDNA3 4.4、10.5、10.7，AMDGPUUsage 的 GFX942 内存模型 | CDNA4 4.4、10.5、10.7 | 三节一致。最后一步是假设 11 |
| 前一次读取未完成时，后一次同类读取可以写同一寄存器，最终值取后一次读取。scratch 是一类，不经 `flat` 的全局和缓冲区整字读取是另一类 | `Pending.blocks`、`Wave.Blocked`、`Plan.Next.replace`，命题见 [MachineReloadSpec.lean](../../../lean/AMDGPU/Semantics/MachineReloadSpec.lean) 的 `RegisterUseExpected`、`GlobalOverwriteExpected`，[MachineScratchSpec.lean](../../../lean/AMDGPU/Semantics/MachineScratchSpec.lean) 的 `ScratchOverwriteExpected` 和 [ReloadSpec.lean](../../../lean/AMDGPU/Reconstruct/ReloadSpec.lean) 的 `LoadStepExpected` | CDNA3 4.4、10.5，[AMDGPUUsage.md:10736](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10736-L10741) | CDNA4 4.4、10.5，[GCNFeatures.td:1417](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L1417-L1420)，[SIInsertWaitcnts.cpp:2631](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp#L2631-L2650) | 无。依据见“同类操作写同一寄存器”一节 |

普通读写的 `SC0`、`SC1`、`NT` 只选择所经的缓存。模型对所有读取都允许陈旧值和未完成写入的值，覆盖每种取值，因此解码器接受这些位但不记录。原子操作的 `sc0` 表示返回旧值。`sc1` 为 0 时作用域为设备，为 1 时为系统，机器对两者都一步完成，所用的值是 `Machine.Held` 列出的任意一个。其他 workgroup 的普通写入都已写回时，这个值只能是 `global`。`nt` 必须为零。`buffer_wbl2` 和 `buffer_inv` 在 `sc1` 为 1 时解码为 `Instr.cacheControl`，计入 `VM_CNT`，完成时分别清除本 workgroup 未写回的状态和向量 L1 中的旧值。`sc1` 为 0 时解码为只占一个等待状态的指令，证明不能依靠它。

机器的队列没有长度上限。硬件计数器满时停止发出指令，这只会减少可能的交错，所以模型包含硬件的行为。

### 同类操作写同一寄存器

两份手册的 4.4 节写道：“Instructions of a given type return in order, but instructions of different types can complete out-of-order.” `VM_CNT` 一条另写明：“Memory reads and writes return in the order they were issued, including mixing reads and writes.” 读取在数据写回 VGPR 后才减计数，所以后发出的读取后写寄存器。10.5 节规定 scratch 只计入 `VM_CNT`。

LLVM 直接依赖这一点。两个目标都从 `FeatureGFX9` 得到 `FeatureVmemWriteVgprInOrder`，其说明为 “VMEM instructions of the same type write VGPR results in order”（[GCNFeatures.td:1417](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L1417-L1420)，[GCNFeatures.td:1905](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L1905)）。等待指令的插入规则是写后读总要等待，写后写在两者为同一类向量内存指令时不等待（[SIInsertWaitcnts.cpp:2631](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/SIInsertWaitcnts.cpp#L2631-L2650)）。

规则分两类，各自内部允许覆盖。一类是 scratch 读取，另一类是缓冲区和 `global_load` 的整字读取，两者都访问全局内存并只计入 `VM_CNT`。`RegisterUseExpected` 用充要条件写出一条指令何时因寄存器判故障。未完成的读取将写的寄存器被读取时总是故障，被写入时只有同类读取例外。以下情况仍判故障。

- scratch 与全局读取互相覆盖。条文支持，捕获的代码没有用到，规则没有放宽到这里。
- 8 位、16 位读取和直接载入 LDS。捕获的代码没有用到。
- 先发出的操作在 `LGKM_CNT` 队列或是 `flat`。10.2 节说明 `flat` 指令之间可以乱序完成，`ds_bpermute_b32` 也属于这种情况。

在两个目标的 127 个捕获对象上按静态控制流查找未等待的覆盖，得到下面的使用处。查找是近似的，不排除实际不会走到的路径。

| 覆盖 | gfx942 | gfx950 |
| --- | --- | --- |
| scratch → scratch | CK `attn_fwd` `02be8104`、`11cb7667`、`69a85111` | CK `attn_fwd` `01a13dde`、`916fea70` |
| 缓冲区 → 缓冲区 | CK `FmhaBwdConvertQGrad` group 模式 `7f3ed231`（0x2a00），AITER `mhc` `f4ed8bd7` | `86146a9d`（0x2a00），`6a60c8f7` |
| global → global | CK `FmhaBwdDQDKDV` group 模式 `0cba104a`、`23589d1c`（在 `__assert_fail` 内），`f4ed8bd7` | `343c2f4e`、`e59de6aa`（同上），`6a60c8f7` |
| global → 缓冲区 | `f4ed8bd7`（0x12a04c → 0x12a784） | `6a60c8f7`（0x117a4c → 0x118184） |

`FmhaBwdConvertQGrad` 的一处是循环中的同一条 `buffer_load_dwordx4`，每次只对资源描述符相同的 lane 执行。

设备用例为 `isa_hardware.py` 的 `scratch_overwrite*`、`buffer_overwrite*`、`global_overwrite*`、`global_buffer_overwrite*` 和 `buffer_global_overwrite*`。gfx942 上各跑 20 轮，每轮 512 个 lane，结果都与模型一致。gfx950 尚未实测。

## 已登记命题对“普通写入立即可见”的依赖

本节写于修正之前，说的是 `a94cb32d` 中的模型。当时 `Machine` 在普通写入完成时更新唯一的一份 `global`，之后所有 workgroup 的原子操作都从它读取，派发的终态也取自它。信任假设第 3 条的反例表明设备不是这样。本节查明 `a94cb32d` 中登记的命题哪些依赖这一点。

**查询方法** 从 `contracts.py`、`lean_rows.py` 和 `instructions.py` 取出全部 513 个不同的命题，两个目标的 214 行都在内。对每个命题在 Lean 环境中求定义闭包，展开定义、结构和归纳类型，不进入定理的证明。闭包含 `Machine.global`、`complete`、`Allows`、`Step` 或 `Visible` 的有 54 个，下面逐个阅读原文判断。另有 21 个只用到 `Machine.Issue` 等单个 wave 的定义或空间的匹配函数，其余 438 个不含机器的定义，都不受影响。闭包在主机 smc300x-ccs-aus-a16-31 上计算。

**须退回的行**，两个目标相同，共 11 行：`DlfDrf/MqaPipe.lean`、`DlfDrf/PipeDlf.lean`、`GridBridge.lean`、`Summary.lean`、`cpAsync`、`ld`、`ldmatrix`、`ldv`、`st`、`stmatrix`、`stv`。

| 命题 | 登记在 | 依赖之处 |
| --- | --- | --- |
| `AsyncCopyEverywhereExpected` | `cpAsync` | 同 `CopyWords`，结尾的 `m.memory` 在目的地为全局内存时是共享的那一份 |
| `CopyWordsEverywhereExpected` | `cpAsync` | 复制的目的地在全局内存时同上，来源在全局内存时依赖 `Visible` 列全读到的值 |
| `FillByteEverywhereExpected` | `cpAsync` | 同 `CopyWords` |
| `LoadConvertedEverywhereExpected` | `ld`、`ldv` | 同 `LoadWords` |
| `LoadNarrowConvertedEverywhereExpected` | `ld`、`ldv` | 同 `LoadWords` |
| `LoadNarrowEverywhereExpected` | `ld`、`ldmatrix` | 同 `LoadWords` |
| `LoadWordsEverywhereExpected` | `ld`、`ldv` | 断言读到的字节是 `Visible` 值。两个 workgroup 先后普通写入同一字节时，后写的 workgroup 可能再读到先写的值，`Visible` 没有列出 |
| `StoreConvertedEverywhereExpected` | `st`、`stv` | 同上，先转换后写入 |
| `StoreNarrowEverywhereExpected` | `st`、`stmatrix` | 同上，8 位和 16 位写入 |
| `StoreWordsEverywhereExpected` | `st`、`stmatrix`、`stv` | 完成一次普通全局写入后，`m'.global` 立即等于写入值，这份内存对所有 workgroup 相同 |
| `Machine.FinalUniqueExpected` | `GridBridge.lean` | 同 `PostExpected`，唯一性来自这份共享内存 |
| `Machine.FrameExpected` | `GridBridge.lean` | 同 `PostExpected`，只有 `final` 一项与此有关 |
| `Machine.PostExpected` | `GridBridge.lean` | 对任意程序把 `m.global` 当作派发结束后的内存。两个 workgroup 经原子计数器同步后先后普通写入同一字节时，`m.global` 只有后写的值，设备上可能留下先写的值 |
| `Machine.TerminationExpected` | `DlfDrf/PipeDlf.lean` | 结论 `m'.global = final` 同 `PostExpected` |
| `Pipeline.OneWriterExpected` | `DlfDrf/MqaPipe.lean` | 断言全局字节只在写入方的步骤中改变，其他 workgroup 看到的改变实际发生在写回时 |
| `Pipeline.RoutineEndsExpected` | `DlfDrf/MqaPipe.lean` | 无死锁和终止只依赖原子计数器，不受影响。无竞争一项允许经计数器交接普通写入的全局数据，没有要求写回 |
| `Summary.SummaryExpected` | `GridBridge.lean`、`Summary.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Symbolic.Contracts.ComposedGridExpected` | `GridBridge.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Symbolic.Contracts.GridExpected` | `GridBridge.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Timeline.FlowGridExpected` | `GridBridge.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Timeline.FlowMeetsExpected` | `GridBridge.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Timeline.PathsGridExpected` | `GridBridge.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Timeline.PathsMeetsExpected` | `GridBridge.lean`、`Summary.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |
| `Timeline.Rows.RowsGridExpected` | `GridBridge.lean`、`Summary.lean` | 结论是 `Correct` 或 `Meets`，用 `m.global` 表示终态。前提保证每个字只有一个写入方，所以推断修正后仍成立，须重证 |

不受影响的命题如下。

| 命题 | 登记在 | 理由 |
| --- | --- | --- |
| `ClusterCountEverywhereExpected` | `movSReg` | 同 `ExtentRegister` |
| `ExtentRegisterEverywhereExpected` | `movSReg` | 前提直接约束标量读取，写入方不在命题内 |
| `GroupWaitEverywhereExpected` | `bulkCommit`、`bulkWait`、`cpAsyncCommit`、`cpAsyncWaitAll`、`cpAsyncWait` | 只涉及本 wave 的队列和等待 |
| `GroupedCompleteEverywhereExpected` | `bulkCommit`、`cpAsyncCommit` | 同 `GroupWait` |
| `LoadMatrixRowEverywhereExpected` | `ldmatrix` | 只访问 LDS |
| `LoadParamEverywhereExpected` | `ld`、`movSReg` | 标量读取可以返回该字节持有过的每个值，已经包含旧值 |
| `MatrixLoadEverywhereExpected` | `ldmatrix` | 只访问 LDS |
| `MatrixOrderEverywhereExpected` | `wgmmaCommit`、`wgmmaFence`、`wgmmaWait` | 只涉及寄存器指令 |
| `ReturnEverywhereExpected` | `ret` | 只涉及本 wave 的状态 |
| `SharedAfterWaitEverywhereExpected` | `bulkWait`、`cpAsyncWaitAll`、`cpAsyncWait` | 只涉及 LDS |
| `StoreMatrixRowEverywhereExpected` | `stmatrix` | 只写 LDS，并断言自己的全局字节没有被改 |
| `WalkReachableEverywhereExpected` | `bra` | 只涉及本 wave 的寄存器步骤 |
| `WarpSyncEverywhereExpected` | `warpSync` | 同 `GroupWait` |
| `Machine.ChangedExpected` | `GridBridge.lean` | 只断言改变的字节曾有未完成的写入，写回不产生新的写入方 |
| `Machine.NoStuckExpected` | `DlfDrf/PipeDlf.lean` | 只涉及能否前进，与内存的值无关 |
| `Pipeline.FwdPipe2DExpected` | `DlfDrf/FwdPipe2D.lean` | 同 `RingLoopExpected` |
| `Pipeline.GearedEndsExpected` | `DlfDrf/PipeDlf.lean` | 轮询的计数器只用原子操作访问，结论不含内存的值 |
| `Pipeline.Mqa2LoopModelExpected` | `DlfDrf/Mqa2LoopModel.lean` | 同 `RingLoopExpected` |
| `Pipeline.MqaPipeModelExpected` | `DlfDrf/MqaPipeModel.lean` | 同 `RingLoopExpected` |
| `Pipeline.RingLoopExpected` | `DlfDrf/MqaPipe.lean` | 全局内存只有用原子操作访问的计数器 |
| `Pipeline.RoutineExpected` | `DlfDrf/MqaPipe.lean` | 只把带循环的程序对应到直线程序 |
| `Plan.CarryRaceExpected` | `DlfDrf/NestedBarLoopDrf.lean` | 只有一个 workgroup，字节在 LDS |
| `Separation.CheckExpected` | `DlfDrf/TileModeDrf.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Separation.RoutesExpected` | `DlfDrf/TileModeDrf.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Summary.ElementExpected` | `GridBridge.lean`、`Summary.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Summary.FinalMemoryExpected` | `Summary.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Summary.WritesExpected` | `Summary.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Timeline.ContentExpected` | `GridBridge.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Timeline.LdsLeavesExpected` | `GridBridge.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |
| `Timeline.PathStoresExpected` | `GridBridge.lean`、`Summary.lean` | 只用启动时的内存或计划中的内存，不含机器的步骤 |

“先写的值在后写之后仍可能出现”由多个 L2 各自写回推断，写清单时还没有设备用例。反例第 3 条只覆盖原子读取。

`stmatrix` 和 `ldmatrix` 本身只访问 LDS，退回是因为它们登记的 `StoreWords`、`StoreNarrow` 和 `LoadNarrow` 也对全局内存下结论。现在这两行只登记 LDS 的命题，整行由 `MatrixLoadExpected`、`LoadMatrixRowExpected` 和 `StoreMatrixRowExpected` 给出。

### 修正之后的命题

退回的行在定稿模型上按下表补充。写回可能留下的每一种内存都用 `Machine.Leaves` 表示。

| 行 | 派发留下的内存 | 其他 workgroup 的读取 |
| --- | --- | --- |
| `st`、`stv` | `StoreWordsForAllExpected`、`StoreNarrowForAllExpected`：没有别的 workgroup 留有未写回的写入时，写入完成后 `Leaves` 只含写入值，不需要写回 | 同两条命题：`Released` 之后所有 workgroup 的原子操作读到写入值，再经 `Acquired` 后普通读取也读到。序列为 `ReleaseCodeExpected` |
| `ld`、`ldv` | 不写内存 | `LoadWordsHandedExpected`、`LoadNarrowHandedExpected`：字节已写回且读取方已失效时读到最后值。序列为 `AcquireCodeExpected` |
| `cpAsync` | `PerformsLeavesExpected`：用 `Performs` 陈述的结论对每种 `Leaves` 成立 | 目的地在全局内存时同 `st`，来源在全局内存时同 `ld` |
| `GridBridge`、`Summary` | `PostExpected`、`FrameExpected`、`LeftExpected`，以及结论为 `Correct` 或 `Meets` 的各条，都对每种 `Leaves` 陈述 | 不涉及，单写者的字节没有其他 workgroup 读取 |
| `PipeDlf` | `TerminationExpected` 和 `Setup.Ends` 对每种 `Leaves` 陈述 | 不涉及，`Setup.Ends` 的说明指向 `CrossGroupExpected` |
| `MqaPipe`、`FwdPipe2D`、`MqaPipeModel`、`Mqa2LoopModel` | `OneWriterExpected` 和 `TilesPass` 对每种 `Leaves` 陈述 | `RoutineCrossGroupExpected`：写入方在到达前写回、读取方在等待后失效时，读到写入方最后的值。`TwoGroupsExpected` 给出满足全部前提的程序 |

`SampleSharedExpected` 是一个字、两个 workgroup 的例子：写回之后普通读取仍可能得到旧值，失效之后只得到新值。

没有登记但同样受影响的有 `Lowering.Rows.ClusterSyncExpected`、`Pipeline.RemoteExpected`、`Pipeline.AddZeroExpected`，以及全部以 `Machine.Meets` 陈述的生产 Goal。推断生产 Goal 的全局字都只有一个写入方或允许其中任一写入的值，修正后结论不变，但终态的定义会变，须重放。

## 假设 14 的范围

假设 14 只在一种程序上起作用：一条全局原子操作发出时，同一 wave 先发出的 `VM_CNT` 操作还没有完成，并且其他 wave 根据这条原子操作的结果决定自己何时访问前面那些操作的字节。

**证书** 现有证书都不依赖它。用 `isa_inventory.py` 的提取方法反汇编两个采集包中被启动的 126 个 kernel，按静态控制流求每条全局原子操作和缓存指令处可能未完成的 `VM_CNT` 操作。`FmhaBwdOGradDotO` 中经 `s_swappc_b64` 的间接调用没有跟入。`_bwd_preprocess`、`attn_fwd`、`bwd_kernel_fused_noncausal`、`dq_convert` 和 CK `FmhaBwdConvertQGrad` 的产物没有全局原子操作、`buffer_wbl2` 和 `buffer_inv`。有这些指令的 kernel 如下，目前都没有证书。

| kernel | gfx942 | gfx950 | 原子操作或写回处未完成的操作 | 是否依赖假设 14 |
| --- | --- | --- | --- | --- |
| CK `FmhaBwdDQDKDV`，group 模式 | `23589d1c64f1` | `343c2f4e1340` | 同一 wave 更早的 `buffer_atomic_add_f32`，最多 15 条 | 否。原子操作只做累加，不返回旧值 |
| CK `GroupedFlatmm`，BF16 | `2ffaf84f6e72` | `5c18722895f2` | `buffer_load_dwordx4`、`buffer_store_dwordx2`、更早的 `*_atomic_pk_add_bf16` | 否，同上 |
| CK `GroupedFlatmm`，FP8 | `39e81ccf5dc2` | `82c6c45717f7` | 前一条 `*_atomic_pk_add_bf16` | 否，同上 |
| CK `FmhaBwdOGradDotO` | `53dd611e1aca` | `73ed0b05944c` | 4 条 `buffer_store_dword` | 否，同上 |
| Opus 的 MXFP8 矩阵乘 | 没有采集 | `477c26f8abcc` | `buffer_wbl2 sc1`（0xedb4）处有 48 条 `buffer_store` | 否。写回之后、发出信号之前有等待 |

前四行的“否”是按指令得出的推断：没有指令读回累加的字，程序内没有 wave 根据它决定次序。Opus 是其中唯一在 workgroup 之间传递信号的 kernel，代码为 `buffer_wbl2 sc1`、`s_waitcnt vmcnt(0)`、`s_barrier`、`flat_store_dword sc1`。读取方轮询 `flat_load_dword sc1`，每次都等待两个计数器，离开循环后执行 `buffer_inv sc1`（0xa640）。这与 AMDGPUUsage 的 release 和 acquire 序列一致。`buffer_wbl2` 前不等待同一 wave 的写入也是该序列的规定，所以 `WriteBackExpected` 中同一 wave 的情形有单独的依据，不属于假设 14。

**行的命题** 由行给出指令序列的命题都不依赖它，因为序列在全局原子操作之前已有 `s_waitcnt`，或者前提要求 wave 没有未完成的操作。

| 命题 | 原子操作之前的等待 |
| --- | --- |
| `Pipeline` 的全部命题，包括 `RoutineEndsExpected`、`OneWriterExpected`、`RoutineCrossGroupExpected`、`TwoGroupsExpected`、`SetupEndsExpected`、`GearedEndsExpected` 和三个模型的命题 | `Serial.leave` 要求每段工作结束时没有未完成的操作。`touch` 在原子操作之后执行 `waitAll`，`Copy.code` 和 `control` 以 `waitAll` 结尾 |
| `ClusterSyncExpected`、`PollExpected` | `ClusterRun.code` 要求到达时没有未完成的操作，`PollReady.idle` 要求轮询开始时没有，每一轮以 `waitAll` 等待 |
| `ArriveRowExpected`、`CountBarrier`、`AsyncCopy` 之后的到达 | `arriveCode` 以 `waitAll` 开头 |
| `RemoteCodeSpec`、`NumberedCodeSpec`、`WordCodeSpec`、`TensorPairSpec`、`TensorAllocSpec` | 起点是没有未完成操作的 `Rests`，复制和每条原子操作之后都有 `waitAll` |
| `ReleaseCodeExpected`、`AcquireCodeExpected` | 序列本身以 `waitAll` 结尾 |

**对任意程序的命题** `PostExpected`、`TerminationExpected`、`FinalUniqueExpected`、`FrameExpected`、`GridExpected`、`SummaryExpected` 及同类命题的结论说的是 `Machine` 的执行。它们的前提若由 `Plan` 得到，也不涉及假设 14：`Plan` 不把原子操作当作同步，一个 wave 写入的全局字节不允许其他 wave 读取，多个 wave 都更新的字只能由同一种原子操作累加。直接对一个未等待就发信号的程序证明 `Machine.Correct` 时，结论才依赖假设 14。现有登记中没有这样的使用。

因此假设 14 可以从现有全部证书和上表各行的前提中去掉。它只保留给今后对“未等待就发信号”的程序使用机器模型的证明。本节的前两部分是对指令和定义逐个核对的结果，没有写成 Lean 定理。

## 差别

| 内容 | gfx942 | gfx950 | 处理 |
| --- | --- | --- | --- |
| LDS 容量 | 64 KiB，32 个 bank。CDNA3 11.1，[GCNFeatures.td:2309](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L2309-L2312) | 160 KiB，64 个 bank。CDNA4 11.1，[GCNFeatures.td:2285](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNFeatures.td#L2285-L2288) | 机器检查的是派发声明的 `Access.ldsBytes`，越界判为出错。声明值不得超过目标容量，这一检查属于启动描述符。bank 数只影响时间 |
| 从全局内存直接加载到 LDS | 一个字以内 | 另有 3 个和 4 个字的形式。[FLATInstructions.td:1237](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/FLATInstructions.td#L1237-L1245)，[BUFInstructions.td:1165](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/BUFInstructions.td#L1165-L1168) | MUBUF 的 `lds` 形式解码为 `Instr.ldsLoad`，机器按 `Pending.fill` 执行。`M0` 的 LDS 地址在 gfx942 上取 16 位，在 gfx950 上取 18 位（CDNA3、CDNA4 9.1.9）。`GLOBAL_LOAD_LDS_*` 的 opcode 不被解码 |
| GWS | 手册描述 GWS，并用 `EXP_CNT` 跟踪 | 手册删去 GWS，`EXP_CNT` 未使用 | 两个目标都不解码 GWS |
| 等待状态 | CDNA3 4.5 | CDNA4 4.5 | [WaitStates.lean](../../../lean/AMDGPU/Semantics/WaitStates.lean) 带目标参数，`Machine.Certified` 要求满足 |

## TG_SPLIT

机器模型不含 `TG_SPLIT` 模式。该模式允许一个工作组的 wave 位于不同 CU，此时不能使用 LDS 和 `s_barrier`，组内也不再共用 L1（[AMDGPUUsage.md:7833](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L7833-L7836)，[AMDGPUUsage.md:10747](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10747-L10751)）。模型中组内可见性的规则在该模式下不成立。

启动检查因此必须拒绝 `compute_pgm_rsrc3` 第 16 位为 1 的描述符。[Launch.lean](../../../lean/AMDGPU/Frontend/Launch.lean) 的 `modes` 含 `TG_SPLIT` 一项，要求该位为 0，不满足时 `Launch.check` 失败。它由提交 `d80d2f0` 加入。

## 跨 workgroup 的 release 与 acquire

| 步骤 | gfx942 | gfx950 |
| --- | --- | --- |
| release，写入方在发出信号之前 | `buffer_wbl2 sc1`，`s_waitcnt vmcnt(0)`。CDNA3 表 50：`SC1=1`、`SC0=0` 时，有多个 L2 则写回脏数据 | 指令相同。CDNA4 表 51 |
| acquire，读取方看到信号之后 | `s_waitcnt vmcnt(0)`，`buffer_inv sc1`。CDNA3 表 51：`SC1=1` 时清除 CU 缓存，有多个 L2 则同时清除其中不保持一致的行 | 指令相同。CDNA4 表 52 |
| 读取方只用原子操作时 | 只需要 release。原子操作绕过 L1 | 同左 |

两条指令都须在它所依赖的操作完成之后发出。`flat` 写入不按顺序完成，所以写回前要先等待它。同一 workgroup 的其他 wave 也可以执行写回，这时写入须在写回发出前完成。

两个目标由 `SIMemoryLegalizer.cpp` 的同一份代码生成这两条指令。`SC1=0` 时它们在非 `TG_SPLIT` 模式下不起作用，所以解码为 `nop`。`InstrFormsSpec.ChangedBitExpected` 检查改变 `SC1` 会得到另一条指令。

`MachineCoherenceSpec.lean` 的命题由 `Reconstruct/CoherenceProof.lean` 证明。

| 命题 | 内容 | gfx942 用例 |
| --- | --- | --- |
| `OldValueExpected` | 没有写回时，其他 workgroup 的原子操作允许读到旧值 | `handoff`，异 XCC 的 96000 对中 69107 次旧值 |
| `WriteBackExpected` | 写回在写入完成后发出，或与写入在同一 wave 且写入不是 `flat` 时，写回完成后所有 workgroup 的原子操作只读到新值 | `handoff_writeback`，0 次旧值 |
| `LateStoreExpected` | 同组另一个 wave 的写入在写回发出后才完成时，写回可能没有覆盖它 | 没有观察到，见下 |
| `InvalidateExpected` | 读取方在写回之后发出 `buffer_inv sc1`，它完成后普通读取只得到新值或未完成写入的值 | `load_synchronized`，0 次旧值 |
| `OldLoadExpected` | 读取方没有执行 `buffer_inv sc1` 时，普通读取允许得到旧值 | `load`、`load_writeback`，全部为旧值 |
| `OverwriteExpected` | 两个 workgroup 先后写同一字，中间没有写回时终态可以是先写的值，有写回时只能是后写的值 | `overwrite` 3054 次先写的值，`overwrite_writeback` 0 次 |
| `OwnAtomicExpected` | workgroup 自己的原子操作不会漏掉本组已完成的写入 | `own_atomic`，0 次 |
| `SampleExpected` | 一个字、两个 workgroup 的具体程序，用充要条件列出每种情况允许的值。写入方写回后只剩新值，读取方写回或失效都不能排除旧值 | `handoff` 系列 |
| `HiddenExpected` | A 写 1，B 写 2，依次写回，B 再写 3。用充要条件说明 A 能读到 1、2、3，读不到自己写入前的 0 | `hidden_atomic` 读到 2 有 14765 次，`hidden_load` 有 8823 次 |
| `MixedExpected` | A 写 `0x010101`，B 写 `0x020202`，B、A 依次写回，B 把字节 1 写为 3。用充要条件列出派发留下的字节，其中有 B 的新字节和 A 的旧字节混合的结果 | `mixed_older` 留下 `0x0301` 有 2585 次 |

### 写回的时刻和范围

- **其他 workgroup 写回的值不会被遮住。** 一个 workgroup 的普通写入可能早已写回，也可能还在 L2。两个 workgroup 都写过同一字节而次序未定时，模型同时保留两种可能，所以后来的写入不会遮住内存中别人写回的值。
- **写回覆盖哪些写入。** 覆盖发出前已完成的写入，以及同一 wave 先发出的、计入 `VM_CNT` 的写入。后者在 `VM_CNT` 中先于写回完成。`Cache.late` 记录写回发出后才完成的同组写入，写回完成后它们仍算作未写回。LLVM 只要求写回之前的写入可见，没有说明之后的写入。评审的用例在四种延迟下共 640000 个样本都没有读到旧值，所以模型在这里比观察到的硬件弱。
- **失效清除哪些值。** 清除发出前可能在 L1 中的值。`Cache.kept` 记录失效期间同组其他 wave 可能重新载入的值，失效完成后仍允许读到。
- **一次写回写哪些字节。** 同一 workgroup 最后一次写入同一单元的字节一起写回（`Machine.Tied`），单元是该写入的 1、2 或 4 个对齐字节。不同写入的字节可以分开写回，也可能只有一部分更早写回过。共享单元保持完整，依据是假设 10。

用例在 [isa_memory.py](../../../tests/amdgpu/isa_memory.py)，共 44 类，结果在 [memory-gfx942.json](shared/memory-gfx942.json)，主机为 smc300x-ccs-aus-a16-40 的 GPU 7，所有值都在模型允许的集合内。允许的集合写在脚本中，是人工从模型得出的，`SampleExpected`、`HiddenExpected` 和 `MixedExpected` 对应的用例另有 Lean 证明。gfx950 只测过 `cluster_sync` 和 `cluster_sync_writeback`，`isa_memory.py` 尚未在 gfx950 上运行，见下。

### gfx950 缺少的证据

以下规则在 gfx950 上没有设备结果，现有依据只有文档和 gfx942 的用例。

| 规则 | 用例 |
| --- | --- |
| 原子操作和普通读取可能读到其他 workgroup 写回前的值，写回、失效各自排除哪些值 | `isa_memory.py` 的 `handoff*`、`load*`、`own_atomic`。gfx950 只测过 `isa_rows.py` 的 `cluster_sync`、`cluster_sync_writeback` |
| 写回不遮住其他 workgroup 的值，后写的值可能被先写的值取代 | `isa_memory.py` 的 `hidden_*`、`overwrite*` |
| 一次写回写哪些字节 | `isa_memory.py` 的 `mixed_*` |
| `VM_CNT` 操作不经等待时的次序（假设 14） | `isa_memory.py` 的 `*_order`、`busy_*` |
| 同类读取覆盖同一寄存器 | `isa_hardware.py` 的 `scratch_overwrite*`、`buffer_overwrite*`、`global_overwrite*`、`global_buffer_overwrite*`、`buffer_global_overwrite*` |
| 计数器的原子读取（假设 13） | `isa_waves.py` 的 `fresh`、`turns`、`claims` |

## 派发结束后的写回

登记的生产命题说明宿主在派发结束后看到的内存。分为两部分，前一部分已证明，后一部分是假设 5。

**写回留下什么** 证书命题对每个满足 `m.Leaves memory` 的 `memory` 陈述。`Leaves` 允许各 workgroup 的缓存按任意顺序写回，每个字的顺序可以不同。程序满足 `Machine.Correct` 时，每种顺序留下的内存都等于 `m.global`（`Machine.Correct.leaves`，用于 `Machine.Meets` 的形式是 `meets_leaves_expected`）。允许多个值的程序由 `Machine.CorrectWith.leaves` 得到：每种顺序留下的内存都是计划允许的结果。

**谁来写回** 由 AQL 包的 release fence 完成，kernel 代码不参与。HSA 规定 release fence 在 kernel 完成之后、包完成之前执行，使同一 agent 上任何队列中已完成 active phase 的派发所写的全局数据对 fence 的作用域可见（`hsa.h` 中 `HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE` 的说明）。作用域 1 为 agent，2 为 agent 和 system。宿主读取需要 system 作用域，或经过一个更晚的 system 作用域的包。

官方采集的实际取值如下。在 gfx942 上用 `AMD_LOG_LEVEL=5` 重跑六个采集用例，统计在 [aql-gfx942.json](shared/aql-gfx942.json)，运行主机为 smc300x-ccs-aus-a16-40 的 GPU 7。

| 包 | 头 | acquire | release | 数量 |
| --- | --- | --- | --- | --- |
| kernel 派发 | `0xb02` | agent | agent | 8252 |
| 复制用的派发 `__amd_rocclr_copyBuffer` | `0x1502` | system | system | 85 |
| Barrier-AND | `0x1503` | system | system | 108 |
| BarrierValue | `0x1500` | system | system | 7062 |

官方 kernel 自己的包只有 agent 作用域。每个这样的派发之后，同一硬件队列上都有一个 system 作用域的包，没有例外。所有包都设了 barrier 位，所以后面的包在 kernel 完成后才处理。`attn_fwd`、`_bwd_preprocess`、`bwd_kernel_fused_noncausal`、`dq_convert`、`mqa-logits` 和 `_gemm_a16_w16_kernel` 都在统计之内。gfx950 没有测。

**对 `attn_fwd` 等 kernel 的意义** 首批四类 kernel 在两个目标的产物中都没有 `buffer_wbl2`，`s_endpgm` 前也没有其他写回。命题没有把这一点写成前提，因为结论对每种写回顺序都成立。派发记录也没有约束它：`capture.json` 记录网格、参数和代码对象，不含 AQL 包头。因此“宿主读取前已有 system 作用域的 release”只由上面的实测和 HSA 条文支持，属于假设 5。在采集中加入包头可以使它逐次受检，是否加入由 lead 决定。

## 信任假设

以下内容没有找到来源，或来源不足以直接推出模型的规则。它们是证书结论的前提。

1. AMDGPUUsage 对 GFX942 缓存结构的描述也适用于 gfx950。间接依据是上面的共用代码和相同的手册小节。没有 AMD 或 LLVM 的文字直接这样说。
2. gfx950 的 L2 分通道排队，不同 L1 的请求可重排。模型允许这种重排，所以若 gfx950 实际更强，结论仍成立。模型没有列出的更弱行为则不受此保护。
3. 内存按设备作用域保持一致。一个设备含多个 L2 时，这要求运行时使用 [AMDGPUUsage.md:10786](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10786-L10792) 所述的 MTYPE 和探测机制。模型只有一份全局内存，没有描述跨 L2 的写回顺序。

    **原来的模型在这一条上比硬件强，已修正。** 原模型在普通写入完成时就让所有 workgroup 的原子操作读到新值。一个 workgroup 用普通写入改写一个字，执行 `s_waitcnt vmcnt(0)`，再对计数器做原子加 1。另一个 workgroup 轮询到该计数后对这个字做加 0 的原子操作，gfx942 和 gfx950 的设备都读到旧值，两机均为 SPX 分区。写入方在 `s_waitcnt` 之前加 `buffer_wbl2 sc1` 后，两个目标都没有读到旧值。用例为 [isa_rows.py](../../../tests/amdgpu/isa_rows.py) 的 `cluster_sync` 和 `cluster_sync_writeback`，以及 [isa_memory.py](../../../tests/amdgpu/isa_memory.py) 的 `handoff` 系列，后者的 gfx942 结果在 [memory-gfx942.json](shared/memory-gfx942.json)。推断原因是 SPX 分区含多个 L2，完成的普通写入停留在写入方的 L2。

    `Machine` 现在记录每个 workgroup 已完成而未写回的字节（`Cache.l2`）和每个 workgroup 在内存中可能遇到的其他值（`Cache.memory`）。其他 workgroup 的原子操作可以读到写回前的值，派发结束后的内存由 `Machine.Leaves` 给出。写入方执行 `buffer_wbl2 sc1` 和 `s_waitcnt vmcnt(0)` 后，旧值不再可见。普通读取还需要读取方执行 `buffer_inv sc1`。依据是 [AMDGPUUsage.md:10797](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10797-L10808)。
4. 全局原子操作在所用内存上确实是原子的，包括多个 L2 的配置。手册称 `sc1` 为 0 时是“device scope atomic”，没有说明对远端或细粒度内存的限制。
5. 派发结束后、宿主读取之前，运行时会让缓存写回。见“派发结束后的写回”一节。模型用 `Machine.Leaves` 描述写回可能留下的每一种内存，写回确实发生这件事是假设。
6. 向量读取不会返回 `Visible` 以外的值。资料说明了可能出现旧值，没有给出旧值的完整界限。模型允许该字节自启动以来持有过的值，减去本工作组覆盖过的值。
7. 写入数据在发出时已读出，之后改写源寄存器不影响写入。LLVM 只对 Sea Islands 之前的目标等待 `EXP_CNT`（[GCNSubtarget.h:463](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/lib/Target/AMDGPU/GCNSubtarget.h#L463-L465)），CDNA4 手册称 `EXP_CNT` 未使用。等待状态表另行规定了紧随其后的改写。
8. 同一条写入指令的多个 lane 写同一地址时，最终值是其中之一。手册没有给出顺序，模型允许任意顺序。
9. 不含陷阱处理、上下文切换，以及宿主或其他 dispatch 对同一内存的写入。
10. 不同 wave 用普通写入指令写同一个对齐的 1、2 或 4 字节单元时，每次写入是整体的，最终值是其中一个写入的值。LLVM 把 `store atomic monotonic` 编译为一条 `buffer/global/flat_store`，单线程和 wavefront 作用域不加位，workgroup 用 `sc0`，agent 用 `sc1`，system 两位都加（[AMDGPUUsage.md:10980](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10980-L11008)）。这说明带作用域位的单条写入不会撕裂。对不带作用域位的跨 wave 普通写入，没有找到明文保证。`Machine.CorrectWith` 依赖这一条，`Machine.Correct` 不依赖。
11. 同一 lane 的 scratch 读取得到先前写入同一字的值，即使该写入还没有离开 `VM_CNT`。两份手册的 4.4 节规定向量读写按发出顺序返回，“including mixing reads and writes”。10.5 节规定 scratch 只计入 `VM_CNT`，10.7 节称这段内存为线程私有。手册没有直接写明读取会得到未完成写入的值。LLVM 依赖这一点：AMDGPUUsage 的 GFX942 内存模型称私有地址空间“is only accessed by a single thread, and is always write-before-read”，gfx942 的 `attn_fwd` 产物（`6a31b9f9…`）在写入（字 268、272）和读取（字 581、583）同一位置之间没有要求等待写入完成。实测依据是 `isa_hardware.py` 的 `scratch_in_order`：8 次四字写入后不经等待重叠读写，两个目标各 512 个 lane 全部符合。
12. 每个 wave 的私有段后备内存在其运行期间不与其他 wave 或程序的缓冲区重叠，由运行时分配保证。`Dispatch.scratchBase` 是 `FLAT_SCRATCH` 的启动值（AMDGPUUsage 的 “Flat Scratch”，`ENABLE_PRIVATE_SEGMENT` 为 1 时）。私有内存的初始内容任意，命题见 [LaunchSpec.lean](../../../lean/AMDGPU/Lowering/Contract/LaunchSpec.lean) 的 `ScratchContentsFree`。`isa_launch.py` 用 180 字节私有段在两个目标各启动 381 个 wave，核对其他启动寄存器不变，并经全局内存在 `FLAT_SCRATCH + 256 * (offset / 4) + 4 * lane` 读到 scratch 写入的字。探针没有检查不同 wave 的后备内存互不重叠。
13. 一个工作组用全局原子操作读取计数器时，读到的是 L2 及其后内存中的值，不受本 CU 向量 L1 中旧值的影响。计数器只用原子操作修改，所以这个值就是最新的，前面也不需要 `buffer_inv`。依据是 AMDGPUUsage 对 GFX942 的描述“Atomic read-modify-write instructions implicitly bypass the L1 cache”（[AMDGPUUsage.md:10755](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10755-L10758)），以及代码序列表中 agent 作用域的 `atomicrmw monotonic` 只有一条 `buffer/global/flat_atomic`（[AMDGPUUsage.md:11014](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L11014-L11022)）。gfx950 沿用第 1 条的假设。模型中对应 `Machine.AtomicOrderExpected` 和 `Machine.StaleExpected`，流水线、编号屏障和领取 cluster 编号的命题都依赖它。普通读取没有这一保证，轮询因此使用加 0 的 `global_atomic_add`。这条假设只涉及计数器本身，其他地址的数据仍按第 6 条可能读到旧值。由其他 workgroup 普通写入的字不在此列，见第 3 条。

    实测依据是 [isa_waves.py](../../../tests/amdgpu/isa_waves.py) 在主机 smc300x-ccs-aus-a16-40 的 GPU 7（gfx942）上的 200 轮并发运行，报告为 [waves-gfx942.json](shared/waves-gfx942.json)。`fresh` 让 64 个工作组先用普通读取把旧值留在 L1，再由其中一组改写该字。看到标志后，其余 63 组的 12600 次普通读取全部返回旧值，紧接着的原子读取全部返回新值。`turns` 让 64 个工作组按编号依次通过同一计数器，`claims` 让 128 个 wave 领取 150 个编号，每个编号发出一次，每个 wave 恰有一次领空，两者都没有错误。gfx950 尚未运行这三个用例。
14. 同一 wave 在 `VM_CNT` 中的操作按发出顺序对其他 workgroup 生效，中间没有等待时也如此。模型让这个队列依次完成，原子操作在完成时生效。因此它不允许其他 workgroup 看到后一个原子操作时，前面的操作还没有生效。这涉及三种程序：
    - 两个原子操作。其他 workgroup 不会先看到后一个。
    - 读取后接原子操作。其他 workgroup 看到原子操作后再写入的值，不会被前面的读取读到。
    - `buffer_wbl2 sc1` 后接原子操作。其他 workgroup 看到原子操作时，写回已经完成。

    两份手册的 4.4 节规定向量读写按发出顺序返回，没有说明其他计算单元看到它们生效的顺序。AMDGPUUsage 说明 L2 各通道的队列相互独立，不同计算单元之间的定序需要 `s_waitcnt vmcnt(0)`（[AMDGPUUsage.md:10772](https://github.com/llvm/llvm-project/blob/fed1c49a74c1e96d6f569e57a6b1db876eaa8f2a/llvm/docs/AMDGPUUsage.md#L10772-L10778)），因此这条规则可能比硬件强，模型也不把这些程序报告为竞争。程序在原子操作之前执行 `s_waitcnt vmcnt(0)` 时不依赖它。

    用例 `atomic_order`、`atomic_read_order`、`load_order`、`writeback_order` 和对应的 `busy_*` 在同 XCC 和异 XCC 各 96000 次，都没有看到乱序。评审另测了两个原子操作，各 640000 次，也没有看到。没有放宽的原因是 `Plan` 和它的可靠性证明都以 `VM_CNT` 队列按序完成为基础。

    依赖它的命题和证书见“假设 14 的范围”一节。

除第 3 条、第 5 条、第 11 条、第 13 条和第 14 条外，这些规则没有做针对性的硬件对照。`isa_hardware.py` 只检查单个 wave 的指令效果。
