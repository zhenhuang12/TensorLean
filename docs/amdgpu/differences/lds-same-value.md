# 两个 wave 向同一 LDS 地址写入同一个数

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 12 个 Goal，只针对下表列出的实现的证书。

请你审批的是「没有数据竞争」在 AMD 上的例外。命题允许同一工作组的两个 wave 同时向同一 LDS 地址写入同一个数，不同 wave 的其他未完成操作都不得冲突。不排除任何输入。

对 `_bwd_preprocess`，确切的条件是：两个 wave 的未完成操作在某个 LDS 字节上冲突时，两个操作都不读该字节，宽度相同，并且各有一次覆盖该字节的写入，两次写入地址相同、每 4 字节的数相同。这一条件逐个冲突字节检查，不要求两个操作的全部 lane 两两相同。

「同一个数」的 Lean 定义是 [Float32Same.lean](../../../lean/AMDGPU/Semantics/Float32Same.lean) 的 `F32.SameNumber`：两个 binary32 数逐位相同，或者都是 NaN。`+0` 与 `-0` 的位不同，不算同一个数。`_bwd_preprocess` 的 `Benign` 把写入按每 4 字节一个 binary32 数比较，用的是同一条件（`Number.fp32.Same`）。本页的摘要锁定 `F32.SameNumber`。同一地址、同一宽度、都不读取三项条件，`_bwd_preprocess` 写在 [BwdPreprocessSplit.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSplit.lean) 的 `Benign` 中，反向写在 [MachineRun.lean](../../../lean/AMDGPU/Semantics/MachineRun.lean) 的 `Pending.SameWord` 中。两者不在摘要内，由合同评审核对。

首批两份 `_bwd_preprocess` 证书（gfx950 `9367e91f`、gfx942 `bcc995a5`）有两组命题：

- 直接以 kernel 参数为前提的一组证明完全没有竞争。
- 登记用的一组（`Goal.lean` 的 `Served.Placed`，命题在 [BwdPreprocessPlacedGoal.lean](../../../specs/AMDGPU/AITER/BwdPreprocessPlacedGoal.lean)）采用本页放宽的形式。未登记的 `Uniform` 一组也采用它。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

PTX 的 `TrackedDRF` 也允许重叠写入。[BenignSharedOverlap](../../../lean/Reconstruct/DlfDrf/Summary.lean#L9903) 要求地址和字节数相同，并满足下列之一：

- 两次都是原子操作。
- 两次都标记为 `morallyStrong`。
- 两次都是写入，各写一个值，并且两个值相等。

## AMD 的实际行为

Triton 编译的 kernel 在汇总或转置数据时，让多个 wave 把同一份数据写到 LDS 的同一位置。两者的条件对照如下。

| 条件 | PTX | AMD |
| --- | --- | --- |
| 地址和宽度相同 | 要求 | 要求 |
| 值相同 | 两个符号表达式求出同一个整数 | 两次写入的数相同 |
| NaN | 没有单独说明 | 命题把写入看作 binary32 时，两个 NaN 的位可以不同。反向证书要求每一位相同 |
| 两次写入都不读取该位置 | 读取另作一次访问检查 | 要求 |
| 原子操作重叠 | 允许 | 机器模型不把两次原子操作算作冲突 |
| `morallyStrong` 的重叠 | 允许，不要求值相同 | 没有对应的例外，值不同就算竞争 |

位不同的两个 NaN 被重叠写入时，LDS 里留下哪一个取决于执行次序，所以最终结果中 NaN 的位也不确定，见 [result-form.md](result-form.md)。AMD 与 PTX 两个定义之间的强弱关系没有在 Lean 中证明。PTX 竞争命题中的事件图、读取来源和唯一写入者见 [execution-form.md](execution-form.md)。

## 官方代码

这些写入由编译器生成，AITER 源码中没有对应的语句。`_bwd_preprocess` 来自 `tl.sum`（[gfx950 2840](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2840)、[gfx942 2835](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2835)）。696 份证书中有 192 份使用多个 barrier，按代码字去重为 128 组。部分多 barrier 程序存在这种重叠写，现有记录没有逐程序统计。首批两份另有严格无竞争证明。见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md)。

## 实测

没有针对重叠写入的设备测试。

## 各 Goal 的范围

| 范围 | 实现 | Goal | 命题中的写入比较方式 |
| --- | --- | --- | --- |
| `fa2-delta` | AITER `_bwd_preprocess` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | 登记用的命题按 binary32 数比较。首批两份另证没有任何竞争 |
| `fa2-backward` | AITER `bwd_kernel_fused_noncausal` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `safe` 要求每一位相同，`results` 允许任一格式的数 |

gfx950 与 gfx942 相同。`dq_convert` 和定长 `attn_fwd` 的证书证明没有任何竞争，不在本页。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
