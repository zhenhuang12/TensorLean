# 汇编和 CK 反向写入累加区的值

状态由 `python3 scripts/lint/differences.py` 显示。涉及 16 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

请你审批的是：反向主 kernel 的 dQ 命题改为约束「全部分片之和等于 `c * Σ PTX 的分片`」，不再约束每个分片的值。这里的 `c` 是 softmax 的比例。等式两边都是精确值。误差界换算后与 PTX 相同，见下文「容差」。Lean 定义是 [BackwardAccumulator.lean](../../../specs/AMDGPU/Shared/BackwardAccumulator.lean) 的 `AccumulatorServed`、`AccumulatorWithin` 和 `OneSplit`。

改动只影响反向内部传递的中间量。全部步骤合起来的 dQ 与 PTX 相同，因为 PTX 的转换 kernel 会再乘 `c`，AMD 的不会（[parameters.md](parameters.md)）。

首批 Triton 证书和 gfx950 `dq_convert` 的同类差异在 [dq-scale.md](dq-scale.md)，累加区的存放位置在 [layout.md](layout.md)。

## PTX 要求

- FA2：每次启动给累加区加上 `dQ / c`（[421–429](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L421)）。确定性调用有 `gridDim.x` 个分片，第 `j` 个 key 属于分片 `j / kBlockN % gridDim.x`（[513–516](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L513)）。
- FA3：只有一份累加区，加上 `dQ / softmax_scale`（[312](../../../specs/CUDA/flash_attention_3/src/hopper/flash.lean#L312)、[415](../../../specs/CUDA/flash_attention_3/src/hopper/flash.lean#L415)）。

## 容差

PTX 对每个分片的 `dQ / c` 允许误差 `0.07 * 量级 + 1e-5`（FA2 [590](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L590)）。AMD 的累加区已乘 `c`，所以命题允许的误差也乘 `c`：全部分片之和与精确值相差不超过 `c * Σ (0.07 * 量级 + 1e-5)`。换算回 `dQ / c` 后，它等于 PTX 各分片允许误差之和，没有放宽。

若把 `1e-5` 直接用在已乘 `c` 的值上，换算后是 `1e-5 / c`，`c < 1` 时更宽。本页没有请求这样的放宽。官方 kernel 能否满足上面的界，要由证明回答，`a16` 对象的 bf16 累加尤其不确定。

## AMD 的实际行为

| 实现 | 比例 | 分片 | 累加区类型 |
| --- | --- | --- | --- |
| AITER 汇编 `a32` | 累加前乘 `c`，[gfx950 608](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L608)、[gfx942 641](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L641) | 一份，没有分片参数 | fp32，[gfx950 577–579](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L577-L579)、[gfx942 610–612](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L610-L612) |
| AITER 汇编 `a16`，gfx950 | 同上 | 一份 | bf16，[gfx950 577–584](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L577-L584)。定长且 `Lk ≤ 256` 时使用，[gfx950 2794–2801](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2794-L2801)、[gfx950 2866–2867](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2866-L2867) |
| CK `FmhaBwdDQDKDVKernel` | 累加前乘 `c`，[普通载入 749–752](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_bwd_dq_dk_dv_pipeline_kr_ktr_vr.hpp#L749-L752)、[转置载入 762](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_bwd_dq_dk_dv_pipeline_trload_kr_ktr_vr.hpp#L762) | 非确定性时一份。确定性时数目由 CU 数和任务数算出，[定长 476–490](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L476-L490)，key 块按工作组领取的顺序归入分片，[定长 1656–1682](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L1656-L1682) | fp32 |

确定性的 CK kernel 因此有两点与 PTX 不同：分片数随设备的 CU 数变化，没有掩码时，连续的若干 key 块归入一个分片，PTX 则轮流分配。有掩码时，CK 还会先交错 key 块的次序（[1644–1649](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L1644-L1649)）。两边都把每个 key 块恰好计入一个分片（CK 一侧由源码得出，没有证明）。

`a16` 之后使用的转换 kernel 是 `fmha_bwd_hd128_dq_shuffle`，不是 `dq_convert`（[gfx950 336](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L336)）。它的累加区行数取整到 16，每行 128 列，元素顺序见 [accumulator-order.md](accumulator-order.md)。

## 实测

比较的是转换之后的 dQ，误差为相对 Frobenius 误差。累加区本身没有单独比较过。

| 内容 | 结果 |
| --- | --- |
| 汇编 `a32`，定长，gfx950 与 gfx942 | 2.4e-3 至 2.5e-3 |
| 汇编 `a16`，定长，gfx950 | 非因果 2.4e-3，因果 2.5e-3 |
| 汇编 `a32`，变长，两个架构 | 3.2e-3 |
| CK 确定性，定长，gfx942 | 2.4e-3 |
| CK 确定性，变长 | [capture-paths.md](../evidence/capture-paths.md) 的用例两个架构都是 3.2e-3。另一组含空序列的用例，梯度在 gfx942 上为 6.0e-3 至 6.2e-3，见 [routes.md](../evidence/routes.md#边界实测) |
| CK 非确定性 | 没有实测 |

没有注明出处的数据来自 [capture-paths.md](../evidence/capture-paths.md)。

## 各 Goal 的范围

| 范围 | 架构 | Goal | 定义 |
| --- | --- | --- | --- |
| `fa2-asm` | 两者 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `OneSplit`、`AccumulatorServed` |
| `fa2-asm-a16` | gfx950 | 同上 8 个 | 同上，累加区为 bf16 |
| `fa3-asm` | 两者 | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `AccumulatorServed` |
| `fa3-asm-a16` | gfx950 | 同上 4 个 | 同上，累加区为 bf16 |
| `fa2-ck` | 两者 | FA2 的 8 个 | `AccumulatorServed` |
| `fa3-ck` | 两者 | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e`、`e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e` | `AccumulatorServed` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-asm` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group` |
| `fa2-asm-a16` | `AITER/fmha_bwd_hd128_bf16_a16_psskddv` |
| `fa3-asm` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `fa3-asm-a16` | `AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv` |
| `fa2-ck`、`fa3-ck` | `CK/FmhaBwdDQDKDVKernel` |
