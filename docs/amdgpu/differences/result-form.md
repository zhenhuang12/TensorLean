# 数值结论的陈述方式

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 28 个 Goal，只针对下表列出的实现的证书。

请你审批的是数值命题和结构结论的写法。本页不排除任何输入。O、LSE、dK、dV 的容差与规格相同。dQ 的容差换了比较对象，由 [dq-scale.md](dq-scale.md) 单独请你审批。NaN 的比较由 [Float32Same.lean](../../../lean/AMDGPU/Semantics/Float32Same.lean) 的 `F32.SameNumber` 定义。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

- `write_fits`（[WriteErrorsFit](../../../lean/Reconstruct/Numerics/Core.lean#L1228)）对程序中的每一条写指令陈述误差界，前提是指令近似符合 ISA 与 TensorCore 模型。
- `final_values` 把每次写出的值表示为 PTX 程序自己的求和式，只有 `flash_bwd_dot_do_o_kernel` 和 `flash_bwd_convert_dq_kernel` 有这一条。
- `sgrid_frame_and_footprint` 对每个可达状态陈述内存保护，并约束还在途中的异步操作，例如 [1451–1455](../../../proofs/FA2/flash_fwd_kernel/d2d2148642/Internal/Concrete/Concrete.lean#L1451)。
- `flash_bwd_convert_dq_kernel` 的 `all_structural` 合并七个结论：`view_forms`、`output_places`、`cuts_hold`、`writes_land`、`read_events_land`、`one_writer`、`elements_written`（[3363–3365](../../../proofs/FA2/flash_bwd_convert_dq_kernel/sm90_0a3cf1ea0b/Internal/Structural/Structural.lean#L3363)）。
- Delta 在规格中的容差是 `.intermediate`（[190](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L190)），没有数值要求。误差界来自 PTX 证书。

## AMD 的实际行为

| 差异 | 涉及的范围 | 内容 |
| --- | --- | --- |
| 终态 | 全部 | AMD 命题陈述派发结束后内存中的值，对每个活动的输出元素都成立 |
| 结构结论 | `fa2-convert-gfx950` | `all_structural` 对应的 `WritesLand` 只陈述写入落在 dQ 的行内，相当于七个结论中的 `writes_land` |
| 求和次序 | `fa2-delta` | `Σ dO * O` 按编译器选定的次序求值。登记用的命题对每个登记的版本和配置说存在一种求和次序，它只随行号变化，同一版本和配置的所有启动和两种固件共用，每个乘积恰好出现一次，一条路径上至多 10 次舍入。不同配置的次序可以不同，命题不说它们相同。BF16 输入先精确扩为 binary32，乘加可以合并为一次舍入 |
| 误差界 | `fa2-delta` | 与 PTX 证书相同的界 `33554433 / 2^48 * abs(Σ dO * O) + 415615587582005 / 2^57`，另有 `10.001 / 2^24 * Σ abs(dO * O) + 1 / 2^142`。前提是该行的输入都有限，绝对值不超过 6，与 PTX 规格的输入范围相同 |
| NaN 的位 | `fa2-delta` | 结果为 NaN 时只要求是 NaN，不限制它的位 |
| 非规格化数 | `fa2-convert-gfx950` | 描述符要求 binary32 非规格化数清零，所以绝对误差项为 `2^-126` |
| BF16 舍入 | `fa2-convert-gfx950` | 误差界以累加区的数在 BF16 可表示范围内为前提 |

`fa2-delta` 的 PTX `final_values` 在 `d091f5de45` 和 `sm90_0fe11858d3` 中另有前提 `SafeFromIssue3162`，AMD 命题没有这一前提，代之以存储大小的范围。

- **首批两份 `_bwd_preprocess` 证书**另有一组直接以 kernel 参数为前提的命题，写法不同：求和次序是写定的 `deltaTree`，第二个误差界的系数为 9，并合取一份源规格 `Source.Verified`。登记用的命题没有这三项。
- **写出与写入者**：只看结束时的值，不能推出某个元素确实被写过，因为初值可能恰好等于结果。也不能推出只有一个写入者，或逐条写指令与 PTX 对齐。两份首批证书的内部引理 `Compiled.stores`（[BwdPreprocessCompiled.lean](../../../specs/AMDGPU/AITER/BwdPreprocessCompiled.lean)）证明 wave 0 的写入计划覆盖本组的每个活动元素。它经 `Valid` 的 `global_covered` 用于直接版的正确性证明，没有单独推出每次执行都有对应的写事件。登记的命题不含它。
- **内存保护**：命题 `FrameAndFootprint` 约束每个可达状态和在途的操作。它在主仓提交 `0158dc5f` 和其 `proofs` 提交 `5cce6d45` 中，较早的 `frame` 和 `sound` 只约束派发结束时的内存，不用于登记。与 PTX 的其他不同见 [execution-form.md](execution-form.md)。
- **`dq_convert` 的结构结论**：`view_forms`、`output_places`、`cuts_hold` 描述 PTX 程序自己的符号摘要，AMD 没有对应的命题。读取落点由无故障的结论覆盖。写全和唯一写入者没有单独陈述。这项差异仍在 [unwritten.json](unwritten.json) 的 `dq-convert-structure` 中。

规格写明的容差如下。前向 O 为 `.scaled (5/100) (1/100000)`（[290](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L290)），LSE 为 `.allclose (2/100) (13/10000000)`（[297](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L297)），反向的 dQ 累加区、dK、dV 为 `.scaled (7/100) (1/100000)`（[590](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L590)、[601](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L601)、[608](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L608)）。转换的误差相对规格容差的余量见 [dq-convert.md](../evidence/dq-convert.md#容差余量)。

## 官方代码

| 内容 | 位置 |
| --- | --- |
| Delta 的求和 `tl.sum(o * do)` | [gfx950 2840](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2840)、[gfx942 2835](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2835) |
| `dq_convert` 的清零模式 | 描述符 `compute_pgm_rsrc1 = 0xc030f`，见 [dq-convert.md](../evidence/dq-convert.md#代码对象) |

## 实测

| 内容 | 结果 |
| --- | --- |
| Delta，gfx942 176 次调用，126 个对象 | 最大绝对误差 4.5e-6 |
| Delta，gfx950 176 次调用，116 个对象 | 最大绝对误差 3.9e-6 |
| `bwd_kernel_fused_noncausal`，gfx942 `365b305c`，36 次运行 | 误差至多为规格容差的 0.066 |
| `v_cvt_pk_bf16_f32` 把非规格化数变为零 | gfx950 实测，见 [flush-mode.md](../evidence/flush-mode.md) |
| NaN 输入 | 没有实测 |

Delta 的数据见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md#编译与分派)，反向的数据见 [bwd-noncausal.md](../evidence/bwd-noncausal.md#实测)。

## 各 Goal 的范围

| 范围 | 架构 | 实现 | Goal |
| --- | --- | --- | --- |
| `fa2-delta` | 两者 | AITER `_bwd_preprocess` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` |
| `fa2-convert-gfx950` | gfx950 | AITER `dq_convert` | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` |
| `fa2-forward` | 两者 | AITER `attn_fwd` | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` |
| `fa2-backward` | 两者 | AITER `bwd_kernel_fused_noncausal` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
| `fa2-forward` | `AITER/attn_fwd` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
