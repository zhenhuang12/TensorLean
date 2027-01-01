# 由宿主完成的清零与求和

状态由 `python3 scripts/lint/differences.py` 显示。涉及 10 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

PTX 的一个 kernel 做完的事，AMD 分给了 kernel 和宿主。请你审批两件事：

1. **清零**：dQ 累加区由宿主清零，首个反向 kernel 的命题不再包含「写出全 0 的累加区」。
2. **求和**：一个 KV 头对应多个查询头时，AMD 的 kernel 只证明每个查询头各自的 dK、dV，按 KV 头求和由宿主的 PyTorch 运算完成。

两处的宿主步骤都用 PyTorch 自带的运算。本项目没有这些运算的代码对象，也不打算在这些行里证明它们，只能作为前提写出。Lean 定义是 [HostSteps.lean](../../../specs/AMDGPU/Shared/HostSteps.lean) 的 `ClearedByHost` 和 `headSum`。

## PTX 要求

- FA2 的 `flash_bwd_dot_do_o_kernel` 在 `Clear_dQaccum` 时把累加区写为 0（[82](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L82)），FA3 的 `FlashAttnBwdPreprocess` 相同（[65](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean#L65)）。
- FA3 的 `FlashAttnBwdSm90` 在 `h ≠ h_k` 时，把 dK、dV 按 KV 头累加到 fp32 的 `dk_accum`、`dv_accum`（[416–417](../../../specs/CUDA/flash_attention_3/src/hopper/flash.lean#L416)）。

FA2 的反向主 kernel 本来就按查询头写出 dK、dV，没有第 2 项差异。

## AMD 的实际行为

| 步骤 | AITER 汇编 | CK |
| --- | --- | --- |
| 清零 | 宿主用 `torch::zeros` 分配累加区。请求：[gfx950 594–595](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L594-L595)、[gfx942 627–628](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L627-L628)。分配：定长 [gfx950 134–139](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_bwd.cu#L134-L139)、[gfx942 134–139](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_bwd.cu#L134-L139)，变长 [gfx950 156–158](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L156-L158)、[gfx942 156–158](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L156-L158) | 宿主清零，变长确定性时由另一个 kernel `DqAccPrezeroKernel` 完成（[565–583](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L565-L583)） |
| dK、dV 求和 | `at::sum_out`：定长 [gfx950 335–339](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_bwd.cu#L335-L339)、[gfx942 335–339](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_bwd.cu#L335-L339)，变长 [gfx950 388–389](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L388-L389)、[gfx942 388–389](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L388-L389) | FlashAttention 的宿主，[定长 423–427](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_bwd.cpp#L423-L427) |

- 求和的输入已经舍入为 bf16，PTX 累加的是 fp32。若要把 PTX 的容差用到求和之后，宿主求和的舍入也要计入，这一步没有证明。
- PTX 的 `dk_accum`、`dv_accum` 是 fp32，推断还要经过另一次转换才得到 bf16 的 dK、dV，这次转换不在上述 Goal 中。

## 实测

| 内容 | 结果 |
| --- | --- |
| 汇编，4 个查询头、2 个 KV 头，200 × 330，因果与非因果，gfx942，宿主求和之后 | dK、dV 相对误差 3.0e-3，见 [routes.md](../evidence/routes.md#边界实测) |
| CK 变长确定性，`DqAccPrezeroKernel` 在主 kernel 之前启动 | 两个架构都有记录，见 [capture-paths.md](../evidence/capture-paths.md) |
| gfx950 的求和，CK 的求和 | 没有实测 |

## 各 Goal 的范围

| 范围 | Goal | 定义 |
| --- | --- | --- |
| `fa2-dot-clear` | `sm100_c606f5f821`、`sm100_eb7de73db1`、`sm90_73490b0a0e`、`sm90_82bb0af90f` | `ClearedByHost` |
| `fa3-preprocess` | `e518ceb6a5`、`sm90_86c56b7081` | `ClearedByHost` |
| `fa3-grouped` | `b2656a37e7`、`sm90_56970d1c5e`、`sm90_0b2555204f`、`sm90_4a765dea3e` | `headSum` |

gfx950 与 gfx942 相同。`FlashAttnBwdSm90` 的另外 4 个 Goal 没有分组查询，不受影响。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-dot-clear`、`fa3-preprocess` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group`、`CK/FmhaBwdOGradDotOKernel` |
| `fa3-grouped` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv`、`CK/FmhaBwdDQDKDVKernel` |
