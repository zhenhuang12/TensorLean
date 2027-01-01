# 竞争、终止和内存保护的陈述对象

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 28 个 Goal，只针对下表列出的实现的证书。

请你审批的是三类命题的写法。PTX 对同步计划、内存事件图和任意的 CTA 子集作陈述，AMD 对「从启动状态出发能到达的每个机器状态」作陈述。本页不排除启动，但 PTX 的一部分结论在 AMD 命题中没有对应。AMD 的陈述形式由 [ExecutionForm.lean](../../../specs/AMDGPU/Shared/ExecutionForm.lean) 的 `Ends`、`NoConflict`、`Keeps` 给出，本页的摘要锁定它。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## 终止

| | PTX `dlf_all_ctas` | AMD `Terminates` |
| --- | --- | --- |
| 起点 | 每个 CTA，以及任意与同步模型对应（`SyncBridge`）的状态 | 整个 grid 在 ABI 规定的启动状态，含缓存与内存一致 |
| 结论 | 同步计划的六项条件、无死锁、模型终止。对应的状态都不死锁（[Summary.lean 6799](../../../lean/Reconstruct/DlfDrf/Summary.lean#L6799)） | 每次启动的所有执行共用一个步数上界，公平与否都算。每个可达状态都能走到全部 wave 结束 |
| AMD 没有的部分 | | 六项同步条件。从其他起点出发的结论，这些起点未必从启动可达 |

## 数据竞争

| | PTX `drf_holds`（[ProofTrack.lean 2575](../../../lean/Reconstruct/DlfDrf/ProofTrack.lean#L2575)） | AMD `DataRaceFree` |
| --- | --- | --- |
| 共享内存 | 每两次访问有先后次序，或字节不重叠，或属于允许的重叠 | 任何可达状态中，两个 wave 没有互相冲突的未完成操作，[同一个数的 LDS 写入](lds-same-value.md)除外。未结束时总有下一步 |
| 全局内存 | 每个字节只有一个写入者，以 `WritesPlaced` 为前提 | 同上，对全局内存也成立 |
| 内存事件图 | 满足 `PTXValid`、`SyncModelEmbed` 和 `SpoKernelDRFCond` 的每个图有一个顺序一致的执行，各种次序的结果相同，每次读取来自初值或最后一次写 | 没有对应的命题 |

AMD 没有陈述的内容：

- **读取来源**：没有单独陈述。机器模型中内存按步更新，终值的命题约束了最后的结果。
- **唯一写入者**：两次写入若被同步隔开，就不算冲突，命题不禁止它们写同一处。
- **同一 wave 内的 lane**：PTX 逐线程比较，AMD 只比较不同的 wave。
- **重叠写入**允许的情形见 [lds-same-value.md](lds-same-value.md)。

反向的 6 个 Goal（`sm90_1eb1a555e6` 和 `sm90_4c8bf76e69` 除外）只导出共享内存部分 `shared_drf`，没有全局内存和事件图的结论，例如 `cc284c516e` 以 `SafePosSeqlenQ` 为前提。

## 内存保护

| | PTX `sgrid_frame_and_footprint` | AMD `FrameAndFootprint` |
| --- | --- | --- |
| 执行的范围 | 任意不超过总数的 `m` 个 CTA，初始寄存器任意。Delta 的 4 个 Goal 每个 CTA 为 256 个线程 | 整个 grid，初始寄存器按 ABI。首批两份 Delta 证书每个 workgroup 为 512 个 work-item |
| 前提 | cluster 为 1，内存单元不超过 8 字节，没有跨边界的成对单元，输出区已分离，部分 Goal 另有防回绕条件。Delta 的 4 个 Goal 还要求定长（[709–723](../../../proofs/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Internal/Concrete/Concrete.lean#L709)） | 各实现自己的启动范围。内存按字节建模，不需要单元条件 |
| 结论 | 输出以外的内存不变，途中的异步操作在允许范围内 | 同样的两项，并对每种缓存写回次序成立 |

AMD 没有对 CTA 子集或任意初始寄存器作陈述。AMD 的起点是 `Starts` 描述的启动状态，执行按 `Machine.Step` 前进。`Dispatch.Legal` 的其他条件不在命题中，例如没有单独要求 `kernargBase + 80 ≤ 2^64`。整个 grid 的可达状态包含只有一部分 workgroup 已经前进的情形。

## 与登记命题的关系

[ExecutionFormProof.lean](../../../specs/AMDGPU/Shared/ExecutionFormProof.lean) 证明 `_bwd_preprocess` 的终止和竞争命题与上述形式等价，它的内存保护命题、`attn_fwd` 与反向主 kernel 的终止和内存保护命题推出上述形式。`dq_convert` 的命题写法相同，没有另证。

## 实测

这类性质没有设备测试。

## 各 Goal 的范围

| 范围 | 架构 | Goal |
| --- | --- | --- |
| `fa2-delta` | 两者 | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` |
| `fa2-convert-gfx950` | gfx950 | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` |
| `fa2-forward` | 两者 | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` |
| `fa2-backward` | 两者 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
| `fa2-forward` | `AITER/attn_fwd` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
