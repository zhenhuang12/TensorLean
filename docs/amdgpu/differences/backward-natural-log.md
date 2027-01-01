# FA3 反向的对数底数、比例与中间量

状态由 `python3 scripts/lint/differences.py` 显示。涉及 10 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

FlashAttention-3 的反向先把前向的 LSE 换成以 2 为底，再交给主 kernel。AMD 的主 kernel 直接读前向写出的自然对数。请你审批由此产生的三处改动：

1. 预处理 kernel 的命题只剩 Delta，并且只覆盖实际的 query 行。PTX 另外写出的三样东西，AMD 没有对应输出。
2. 主 kernel 的输入改为自然对数 LSE 和一个比例，代入 PTX 的公式：`softmax_lse_log2 = lse / ln 2`，`softmax_scale_log2 = softmax_scale / ln 2`。
3. 确定性 kernel 的信号量没有对应对象。

Lean 定义是 [NaturalLog.lean](../../../specs/AMDGPU/Shared/NaturalLog.lean) 的 `NaturalLogServed` 和 `RowWritten`。

## PTX 要求

`FlashAttnBwdPreprocess`（[62–74](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean#L62)）写出：

| 输出 | 实际行 | 取整到 `kBlockM` 后多出的行 |
| --- | --- | --- |
| Delta | `dO · O` | 0 |
| LSE | `lse / ln 2`，`lse = -∞` 时为 0 | `+∞` |
| `dq_semaphore` | 0 | 同左 |

`FlashAttnBwdSm90` 把 `softmax_scale` 和 `softmax_scale_log2` 作为两个独立输入（[123–128](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L123)），规格只给出各自的取值范围（[63–66](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L63)）。PTX 的宿主总是由前者算出后者。确定性 kernel 要求信号量初值为 0，并把它们作为工作区写入（[180–187](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L180)、[411–413](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L411)）。

## AMD 的实际行为

| 事实 | 官方代码 |
| --- | --- |
| AITER 把前向的 LSE 指针、一个比例和常数 `log2 e` 交给主 kernel | [gfx950 606–609](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L606-L609)、[gfx942 639–642](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L639-L642) |
| CK 在主 kernel 内把 LSE 乘 `log2 e` | [593](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_bwd_dq_dk_dv_pipeline_kr_ktr_vr.hpp#L593) |
| CK 的首个 kernel 只写 Delta | [77–107](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_bwd_dot_do_o.hpp#L77-L107) |
| CK 用分片累加保证确定性，没有信号量 | [分片数 476–490](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L476-L490)，见 [backward-accumulator.md](backward-accumulator.md) |

- 在官方 AMD 代码中没有找到写出以 2 为底 LSE 的反向预处理。
- 第 2 项排除的启动是两个比例不满足 `ln 2` 关系的情形。PTX 官方宿主不会这样启动。
- PTX 的 LSE 参数是已舍入的 fp32 数。AMD 读取另一个 fp32 数，再乘 `log2 e`。命题以 AMD 读到的数为准，两边不能逐位对应。
- 没有可见 key 的行，PTX 预处理写 0，AMD 主 kernel 直接读到 `-∞`。因果掩码且 `Lq > Lk` 时会出现这种行。此时 dQ 是否仍为 0，在汇编 kernel 上没有查明。
- 8 个 Goal 都没有 softcap，`softcap_val` 为 0，这一点没有差异。

## 实测

| 内容 | 结果 |
| --- | --- |
| 汇编反向读取前向的自然对数 LSE，定长，因果与非因果，两个架构 | dQ、dK、dV 相对误差 2.3e-3 至 2.5e-3，见 [capture-paths.md](../evidence/capture-paths.md) |
| 某条序列没有 key，变长，gfx942 | dQ 为 0，见 [routes.md](../evidence/routes.md#边界实测) |
| 定长因果且 `Lq > Lk` | 没有实测 |

## 各 Goal 的范围

| 范围 | Goal | 定义 |
| --- | --- | --- |
| `fa3-preprocess` | `e518ceb6a5`、`sm90_86c56b7081` | `RowWritten` |
| `fa3-backward` | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `NaturalLogServed` |
| `fa3-backward-deterministic` | `e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e` | `NaturalLogServed` |

gfx950 与 gfx942 相同。预处理的累加区清零在 [backward-host-steps.md](backward-host-steps.md)。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa3-preprocess` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group`、`CK/FmhaBwdOGradDotOKernel` |
| `fa3-backward` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv`、`CK/FmhaBwdDQDKDVKernel` |
| `fa3-backward-deterministic` | `CK/FmhaBwdDQDKDVKernel` |
