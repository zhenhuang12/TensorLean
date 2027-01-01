# 缓冲区地址低于 2^48

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 28 个 Goal，只针对下表列出的实现的证书。

请你审批的是范围：AMD 命题只覆盖缓冲区地址低于 `2^48` 的启动。范围的 Lean 定义是 [AddressServed.lean](../../../specs/AMDGPU/Shared/AddressServed.lean)。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

PTX 规格的地址是 64 位，只要求缓冲区不超出 `2^64`，例如 [前向的序列数组](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L199)、[反向的累加区](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L153)。

## AMD 的实际行为

两个架构的缓冲描述符都只有 48 位基址。`AMD Instinct MI300` ISA 手册表 47 和 CDNA4 手册表 48 的 `Base address` 字段为 `47:0`，紧接着的位是步长（手册文本见 [isa](../isa/README.md)）。

四类 kernel 都经缓冲描述符访问内存。编译出的代码用 `s_and_b32 …, 0xffff` 清掉地址的高 16 位，再填入描述符。

| 对象 | 第一处清除的代码地址 |
| --- | --- |
| `_bwd_preprocess`，gfx950 `9367e91f` | 19C0 |
| `attn_fwd`，gfx950 `89051081` | 1CAC |
| `bwd_kernel_fused_noncausal`，gfx950 `811b8721` | 1F10 |

地址达到 `2^48` 时，访问会落到清掉高位后的地址。这一结论由手册和反汇编得出，没有实测。推断是 PyTorch 在这两种设备上不会分配这样的地址，没有查证驱动的分配范围。

## 各 Goal 的范围

| 范围 | 架构 | 实现 | Goal | 定义 |
| --- | --- | --- | --- | --- |
| `fa2-delta` | 两者 | AITER `_bwd_preprocess` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | `EndsBelow48` |
| `fa2-convert-gfx950` | gfx950 | AITER `dq_convert` | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `EndsBelow48` |
| `fa2-forward` | 两者 | AITER `attn_fwd` | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | `StartsBelow48` |
| `fa2-backward` | 两者 | AITER `bwd_kernel_fused_noncausal` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `StartsBelow48` |

后两个范围另要求每块存储小于 2 GiB，属于别的差异，因此这里只限制起始地址。证书中的对应条件是 `Launch.Pre.addresses`、`DqConvert.Pre` 的三个 `_end` 字段，以及两个 `spec` 布局中的 `2 ^ 48` 条款。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
| `fa2-forward` | `AITER/attn_fwd` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
