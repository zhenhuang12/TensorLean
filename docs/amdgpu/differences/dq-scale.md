# 反向 dQ 的比例与分片

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 12 个 Goal，只针对下表列出的实现的证书。

请你审批两点。

1. 比例因子 `c` 与分片由哪一步处理。PTX 用两个 kernel 完成 dQ，AMD 的两种官方实现都在梯度 kernel 中先乘 `c`。
2. `bwd_kernel_fused_noncausal` 的 dQ 容差换了比较对象，`c < 1` 时绝对项比 PTX 梯度 kernel 的宽，见下文「容差的比较对象」。

分步义务的 Lean 定义是 [DqConvertCompose.lean](../../../specs/AMDGPU/AITER/DqConvertCompose.lean) 和 [BwdNoncausal.lean](../../../specs/AMDGPU/AITER/BwdNoncausal.lean) 的 `spec`。本页绑定的 PTX 梯度规格重述在 [KernelFlash2BwdSpec.lean](../../../specs/AMDGPU/Shared/KernelFlash2BwdSpec.lean)。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

1. `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` 在 fp32 累加区中加上 `dQ / c`，结果为初值加增量。
2. `flash_bwd_convert_dq_kernel` 计算 `dQ = c * Σ dq_accum`，对全部分片求和并转换成 BF16（[656](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L656)）。`c` 可在 0 与 50 之间，分片数为 1 至 132（[651–653](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L651)）。确定性调用可有多个分片（[708](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L708)）。

## AMD 的实际行为

| 实现 | 比例 | 分片 | 官方代码 |
| --- | --- | --- | --- |
| AITER 汇编 `dqdkdv` 加 `dq_convert` | `dqdkdv` 在累加前乘 `c`，`dq_convert` 没有比例参数 | 一份 | 比例传给梯度 kernel [gfx950 608](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L608) |
| AITER Triton `bwd_kernel_fused_noncausal` | 写出 dQ 前乘 `sm_scale` | 一份，没有累加区 | [gfx950 4395–4396](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4395-L4396)、[gfx942 4373–4374](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4373-L4374) |

- **`dq_convert`**：证书证明每个元素只做一次转换。PTX 规格给出任意 `c`，AMD 的转换 kernel 只能表达 `c = 1`。官方路径的完整结果是 `c * accum`，需要梯度 kernel 也满足 `GradientLeaves`，这一步还没有证明。`compose_expected` 证明两步合起来给出 PTX 的 dQ。
- **`bwd_kernel_fused_noncausal`**：一次启动覆盖 PTX 的两个 kernel。命题的 dQ 是转换后的值，没有 fp32 累加区。`BackwardCoversExpected` 按 PTX 在已清零的累加区上启动来对应。

## 容差的比较对象

`S` 表示规格给出的 dQ 量级（各乘积绝对值之和），已乘 `c`。累加区从零开始。

| 命题 | 比较的量 | 允许误差 | 换算到已乘 `c` 的 dQ |
| --- | --- | --- | --- |
| PTX 梯度 kernel（[590](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L590)） | 累加区，即 `dQ / c` | `0.07 * S / c + 1e-5` | `0.07 * S + 1e-5 * c` |
| PTX 转换 kernel（[754](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L754)） | 转换前后的 dQ | `0.016 * c * Σ abs(dq_accum) + 1e-5` | 同左 |
| AMD `bwd_kernel_fused_noncausal` | 已乘 `c` 的 dQ | `0.07 * S + 1e-5` | 同左 |

- 与 PTX 梯度 kernel 相比，相对项相同。AMD 的绝对项换算到累加区是 `1e-5 / c`。规格要求 `c ≤ 1`，所以 `c < 1` 时它更宽，例如 `c = 1/√128` 时约为 11 倍。
- AMD 的一个 kernel 完成了 PTX 两步的工作。把 PTX 两步的允许误差相加，绝对项为 `1e-5 * c + 1e-5`，相对项也大于 0.07，所以 AMD 的界不宽于两步合计（由上表算出，没有在 Lean 中证明）。

dK 和 dV 在两边都是最终结果，容差和比较对象相同。

## 实测

| 内容 | 结果 |
| --- | --- |
| AITER 汇编定长反向，gfx950 与 gfx942，两步合起来的 dQ | 相对误差 2.4e-3 至 2.5e-3，见 [capture-paths.md](../evidence/capture-paths.md) |
| `365b305c`，gfx942，36 次运行 | dQ 相对误差 2.2e-3 至 2.6e-3，见 [bwd-noncausal.md](../evidence/bwd-noncausal.md#实测) |
| 反汇编中乘比例的位置 | 68 次（gfx950）和 40 次（gfx942）原子加的数据来自比例的乘积，见 [dq-convert.md](../evidence/dq-convert.md#比例因子) |
| 多个分片 | 这两个实现没有对应参数，没有实测 |

## 各 Goal 的范围

| 范围 | 架构 | Goal | 排除 |
| --- | --- | --- | --- |
| `fa2-convert-gfx950` | gfx950 | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `c ≠ 1`，分片数大于 1 |
| `fa2-backward` | 两者 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | 分片数大于 1，fp32 累加区的状态。gfx942 还没有证书 |

gfx942 的 `flash_bwd_convert_dq_kernel` 不在本页。AITER 的 gfx942 `dq_convert` 有使用未完成读取的反证，见 [dq-convert.md](../evidence/dq-convert.md#gfx942-缺少-s_waitcnt)，推荐路线是 CK，它的比例差异在 [parameters.md](parameters.md)。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
