# 反向误差界要求概率不超过 1025/1024

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 8 个 Goal，只针对下表列出的实现的证书。

请你审批的是误差命题的一条前提：由输入算出的每个概率 `P = exp(分数 - LSE)` 不超过 `1025 / 1024`。前提的 Lean 定义是 [ProbabilityServed.lean](../../../specs/AMDGPU/Shared/ProbabilityServed.lean) 的 `ProbabilityServed`。`toleranceSpec` 使用的 `Inputs.ProbabilityInRange` 与它等价，由 `probability_served` 证明。无竞争、无故障、终止和 frame 的命题没有这条前提。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

反向 kernel 把前向算出的 LSE 当作输入。规格只限制 LSE 的大小（[416–417](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L416)），没有要求它与 Q、K 相符，所以规格允许 `P` 大于 1 的输入。

PTX 的 `write_fits` 也用到同一个上限，写在另一处。8 个 Goal 的 `Internal/Numerics/Summary.lean` 都在 `assumedFloatRanges` 中列出 `exp` 的精确值，范围为 0 至 `1025 / 1024`。[AssumedFloatRangesHold](../../../lean/Reconstruct/Numerics/Core.lean#L1034) 经 `DefsRun` 成为 [WriteErrorsFit](../../../lean/Reconstruct/Numerics/Core.lean#L1228) 的前提。

| | PTX | AMD |
| --- | --- | --- |
| 上限 | `1025 / 1024` | `1025 / 1024` |
| 位置 | 数值定理的前提，不在规格的 `Pre` 中 | `toleranceSpec` 的 `Pre` |
| 对象 | 程序中列出的 `exp` 指令 | 全部 `(b, h, i, j)` 的 `P` |

两条前提之间的强弱关系没有在 Lean 中证明。

## AMD 的实际行为

kernel 读入 LSE 后直接计算 `exp(分数 - LSE)`，不检查结果的大小。

去掉这条前提，误差命题不成立。取 `q = k = dO = 6`、`v = 0`、`LSE = 0`、`Delta = 0`、`scale = 1`，长度与头维度均为 128，则每个分数是 4608，`dV` 的精确值大于 `2^128`，bf16 无法表示。定理 `lse_range_alone` 证明该输入同时满足 PTX 和 AMD 规格的 `Pre`，见 [lse-domain.md](../evidence/lse-domain.md)。PTX 的 `write_fits` 在这个输入上前提不成立，没有给出误差界。

LSE 取精确值时，每个 `P` 都不超过 1。LSE 比精确值小不超过约 `9.7e-4` 时，`P` 不超过 `1025 / 1024`。前向规格的 LSE 容差 `.allclose (2/100) (13/10000000)`（[297](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L297)）比这宽，因此仅凭前向规格不能推出这条前提。实测的前向误差远小于 `9.7e-4`，正常的前向加反向流程会满足前提，这一点是推断。

## 官方代码

| 内容 | 位置 |
| --- | --- |
| 读入 LSE | [gfx950 4312](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4312)、[gfx942 4290](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4290) |
| 计算 `P`，用于 dK、dV | [gfx950 2974–2977](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2974-L2977)、[gfx942 2969–2972](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2969-L2972) |
| 计算 `P`，用于 dQ | [gfx950 3189–3192](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L3189-L3192)、[gfx942 3184–3187](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L3184-L3187) |

## 实测

| 内容 | 结果 |
| --- | --- |
| `365b305c`，gfx942，36 次运行中最大的 `P` | 0.63 |
| `attn_fwd` 的 LSE 相对误差，两个架构 | 4.9e-8 至 5.0e-8 |
| `P` 接近或超过上限的输入 | 没有实测 |

数据见 [bwd-noncausal.md](../evidence/bwd-noncausal.md#实测) 和 [capture-paths.md](../evidence/capture-paths.md)。

## 各 Goal 的范围

| 范围 | 架构 | Goal |
| --- | --- | --- |
| `fa2-backward` | 两者，gfx942 还没有证书 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
