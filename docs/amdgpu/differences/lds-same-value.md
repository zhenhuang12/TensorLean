# 两个 wave 向同一 LDS 地址写入同一个数

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 12 个 Goal，只针对下表列出的实现的证书。

请你审批的是「没有数据竞争」在 AMD 上的陈述方式。命题允许同一工作组的两个 wave 同时向同一 LDS 地址写入同一个数，其他竞争一律禁止。不排除任何输入。`_bwd_preprocess` 的首批两份证书（gfx950 `9367e91f`、gfx942 `bcc995a5`）证明的是更强的结论，即完全没有竞争。放宽的形式用于其余证书和合并全部证书的 `Served`。「同一个数」的 Lean 定义是 [Float32Same.lean](../../../lean/AMDGPU/Semantics/Float32Same.lean) 的 `F32.SameNumber`：两个 binary32 数逐位相同，或者都是 NaN。本页的摘要锁定这个定义。同一地址、同一宽度、都不读取三项条件写在机器模型 [MachineRun.lean](../../../lean/AMDGPU/Semantics/MachineRun.lean) 的 `Pending.SameWord` 中，不在摘要内，由合同评审核对。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

PTX 的 `TrackedDRF` 也允许这种写入。[BenignSharedOverlap](../../../lean/Reconstruct/DlfDrf/Summary.lean#L9903) 的条件是地址相同、字节数相同，并且两个值相等。

## AMD 的实际行为

Triton 编译的 kernel 在汇总或转置数据时，让多个 wave 把同一份数据写到 LDS 的同一位置。两者的条件对照如下。

| 条件 | PTX | AMD |
| --- | --- | --- |
| 地址和宽度相同 | 要求 | 要求 |
| 值相同 | 两个符号表达式求出同一个整数 | 两次写入的数相同 |
| NaN | 没有单独说明 | 命题把写入看作 binary32 时，两个 NaN 的位可以不同。反向证书要求每一位相同 |
| 两次写入都不读取该位置 | 读取另作一次访问检查 | 要求 |
| 原子操作重叠 | 允许 | 不在本条内 |

位不同的两个 NaN 被重叠写入时，LDS 里留下哪一个取决于执行次序，所以最终结果中 NaN 的位也不确定，见 [result-form.md](result-form.md)。AMD 与 PTX 两个定义之间的强弱关系没有在 Lean 中证明。

## 官方代码

这些写入由编译器生成，AITER 源码中没有对应的语句。`_bwd_preprocess` 来自 `tl.sum`（[gfx950 2840](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2840)、[gfx942 2835](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2835)）。696 份证书中有 104 个程序存在这种写入，见 证书仓 `work-certs` 分支的 `bwd-preprocess-variants.md`。

## 实测

没有针对重叠写入的设备测试。

## 各 Goal 的范围

| 范围 | 实现 | Goal | 命题中的写入比较方式 |
| --- | --- | --- | --- |
| `fa2-delta` | AITER `_bwd_preprocess` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | 首批两份证书没有任何竞争。其余证书和 `Served` 按 binary32 数比较 |
| `fa2-backward` | AITER `bwd_kernel_fused_noncausal` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `safe` 要求每一位相同，`results` 允许任一格式的数 |

gfx950 与 gfx942 相同。`dq_convert` 和定长 `attn_fwd` 的证书证明没有任何竞争，不在本页。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
