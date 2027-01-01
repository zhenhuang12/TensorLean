# 误差界的设备前提

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 20 个 Goal，只针对下表列出的实现的证书。

请你审批的是误差命题的前提：接受三条关于设备的命题，它们由手册和实测支持，没有在 Lean 中证明。本页不排除任何输入。定义在 [DevicePremises.lean](../../../lean/AMDGPU/Semantics/DevicePremises.lean)。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

PTX 的 `write_fits`（[1228](../../../lean/Reconstruct/Numerics/Core.lean#L1228)）也对设备作假设：未指定的结果符合 ISA 给出的误差（`WithinIsa`），并符合 TensorCore 模型（`TensorCoreModel`）。两边都有设备前提，内容不同。

## AMD 的前提

| 前提 | 内容 | 手册依据 | 实测 | 没有覆盖的输入 |
| --- | --- | --- | --- | --- |
| `Approximate` | `V_EXP_F32`、`V_LOG_F32`、`V_RCP_F32` 与精确值相差不超过 1 ULP，非正规数当作零 | 两份手册 12.8 节「1ULP accuracy, denormals are flushed」 | 两个架构各扫描全部 2^32 个操作数，没有意外结果 | 无 |
| `AlignedDot` | bf16 矩阵乘的一个元素：每 8 个乘积按最大指数对齐后截断，再与加数一起舍入一次 | 手册没有说明中间舍入 | 两个架构抽样比较，每例 512 个 lane，全部一致 | 抽样以外的全部组合。加数恰为 ±∞ 的情形没有测过 |
| `BlockTranspose`，仅 gfx950 | `DS_READ_B64_TR_B16` 的每个 lane 读到转置块的哪一项 | 手册只说转置 16 位矩阵，没有给出完整映射 | 256 项映射全部测过 | 无，前提是指令只移动数据 |

三条中证据最弱的是 `AlignedDot`。它是由抽样总结的舍入规则，可能的输入有 2^544 种，不能穷举。证书实际只用到由它推出的误差界：至多 128 个有限乘积的结果与精确和相差不超过 `2e-6 * (abs(加数) + Σ abs(x * y)) + 2^-140`。gfx942 的前向还用到「加数为 `-∞` 时结果仍为 `-∞`」，这一情形没有实测。

三条前提可以同时成立：[DevicePremisesSatisfiable.lean](../../../lean/AMDGPU/Semantics/DevicePremisesSatisfiable.lean) 的 `satisfiable` 给出一个满足全部三条的设备模型，所以误差命题不会因为前提矛盾而落空。该模型把三条近似指令的精确结果截断到 24 位，是数学构造，不代表 gfx942 或 gfx950 的实际取值。

实测记录没有写明设备数量，因此不同个体之间是否一致没有证据。逐条的数据和用例见 [device-facts.md](../evidence/device-facts.md)。

## 官方代码

前提针对硬件指令，与 AITER 源码的某一行无关。用到这些指令的是编译产物中的 `exp`、`log`、矩阵乘和转置载入。

## 各 Goal 的范围

| 范围 | 架构 | Goal | 前提 |
| --- | --- | --- | --- |
| `fa2-forward-gfx950` | gfx950 | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | 三条 |
| `fa2-forward-gfx942` | gfx942 | 同上 | `Approximate`、`AlignedDot` |
| `fa2-backward-gfx950` | gfx950 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | 三条 |
| `fa2-backward-gfx942` | gfx942 | 同上，还没有证书 | `Approximate`、`AlignedDot` |

- `_bwd_preprocess` 和 `dq_convert` 的命题没有设备前提。两者用到的加法、乘加和 BF16 转换直接由指令语义给出，其中非规格化数清零的部分来自实测，见 [flush-mode.md](../evidence/flush-mode.md)。
- 汇编和 CK 路线需要哪些前提尚未确定，保留在 [unwritten.json](unwritten.json)。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-forward-gfx950`、`fa2-forward-gfx942` | `AITER/attn_fwd` |
| `fa2-backward-gfx950`、`fa2-backward-gfx942` | `AITER/bwd_kernel_fused_noncausal` |
