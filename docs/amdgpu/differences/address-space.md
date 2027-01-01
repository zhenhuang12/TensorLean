# 缓冲区地址低于 2^48

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 54 个 Goal 和 FlashAttention-3 的 50 个 Goal，只针对下表列出的实现的证书。

请你审批的是范围：AMD 命题只覆盖缓冲区地址低于 `2^48` 的启动。范围的 Lean 定义是 [AddressServed.lean](../../../specs/AMDGPU/Shared/AddressServed.lean)。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

PTX 规格的地址是 64 位，只要求缓冲区不超出 `2^64`，例如 [前向的序列数组](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L199)、[反向的累加区](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L153)。

## AMD 的实际行为

两个架构的缓冲描述符都只有 48 位基址。`AMD Instinct MI300` ISA 手册表 47 和 CDNA4 手册表 48 的 `Base address` 字段为 `47:0`，紧接着的位是步长（手册文本见 [isa](../isa/README.md)）。

Triton 和汇编的 kernel 都经缓冲描述符访问这些缓冲区。代码用 `s_and_b32 …, 0xffff` 清掉地址的高 16 位，再填入描述符。

| 对象 | 第一处清除的代码地址 |
| --- | --- |
| `_bwd_preprocess`，gfx950 `9367e91f` | 19C0 |
| `attn_fwd`，gfx950 `89051081` | 1CAC |
| `bwd_kernel_fused_noncausal`，gfx950 `811b8721` | 1F10 |
| 汇编前向 `fmha_fwd_hd128_bf16`，两个架构 | 3484 |
| 汇编前向 `fmha_fwd_hd128_fp8`，gfx950、gfx942 | 3D44、3CCC |
| 汇编 `fmha_bwd_hd128_odo_bf16`，两个架构 | 24CC |
| 汇编反向 `a32_psskddv`，gfx950、gfx942 | 409C、3F9C |
| 汇编反向 `a16_psskddv`，gfx950 | 409C |

汇编对象取自 AITER `581579ab`（gfx950）和 `e7d2453f`（gfx942）的 `hsa/`。表中是数据缓冲区的第一处，kernarg 指针的清除不计。变长和因果对象也有同样的指令，反汇编中没有 `global` 或 `flat` 访问。汇编 kernel 在清除之后才加上序列、头和行的偏移，所以缓冲区的末尾也不能越过 `2^48`。

CK 把 64 位指针直接写入描述符的前 8 字节，不清除高位（[52–76](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/core/arch/amd_buffer_addressing.hpp#L52-L76)）。高 16 位因此落入步长等字段，地址达到 `2^48` 时访问的位置不可预期（推断）。

地址达到 `2^48` 时，访问会落到清掉高位后的地址。这一结论由手册和反汇编得出，没有实测。推断是 PyTorch 在这两种设备上不会分配这样的地址，没有查证驱动的分配范围。

## 各 Goal 的范围

| 范围 | 架构 | 实现 | Goal | 定义 |
| --- | --- | --- | --- | --- |
| `fa2-delta` | 两者 | AITER `_bwd_preprocess` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | `EndsBelow48` |
| `fa2-convert-gfx950` | gfx950 | AITER `dq_convert` | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `EndsBelow48` |
| `fa2-forward` | 两者 | AITER `attn_fwd` | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | `StartsBelow48` |
| `fa2-backward` | 两者 | AITER `bwd_kernel_fused_noncausal` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `StartsBelow48` |
| `asm-forward` | 两者 | AITER 汇编 | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3` | `EndsBelow48` |
| `asm-forward-fp8-gfx950` | gfx950 | AITER 汇编 | `sm90_8a3789d9a6` | `EndsBelow48` |
| `asm-forward-fp8-gfx942` | gfx942 | AITER 汇编 | `sm90_8a3789d9a6` | `EndsBelow48` |
| `asm-delta` | 两者 | AITER 汇编 | `sm100_c606f5f821`、`sm100_eb7de73db1`、`sm90_73490b0a0e`、`sm90_82bb0af90f`、`d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3`、`e518ceb6a5`、`sm90_86c56b7081` | `EndsBelow48` |
| `asm-backward-fa2` | 两者 | AITER 汇编 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `EndsBelow48` |
| `asm-backward-fa3` | 两者 | AITER 汇编 | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `EndsBelow48` |
| `ck-forward` | 两者 | CK | `d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | `EndsBelow48` |
| `ck-splits` | 两者 | CK | `fd22aafdb1`、`sm100_52e23ef9e4`、`sm100_834ddf47d7`、`sm90_32797a3e78`、`sm100_72990c81bf`、`sm90_48a997bdd5`、`sm100_d50681e4d7`、`sm90_099a264c7d` | `EndsBelow48` |
| `ck-one-split-combine` | 两者 | CK | `sm100_72990c81bf`、`sm90_48a997bdd5`、`sm100_d50681e4d7`、`sm90_099a264c7d` | `EndsBelow48` |
| `ck-delta` | 两者 | CK | `sm100_c606f5f821`、`sm100_eb7de73db1`、`sm90_73490b0a0e`、`sm90_82bb0af90f`、`d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3`、`e518ceb6a5`、`sm90_86c56b7081` | `EndsBelow48` |
| `ck-backward` | 两者 | CK | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69`、`a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e`、`e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e` | `EndsBelow48` |
| `ck-convert` | 两者 | CK | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887`、`f3c61f769c`、`sm90_10e19f702e`、`sm90_62eda604ba` | `EndsBelow48` |
| `ck-combine` | 两者 | CK 合并 kernel | [combine.md](combine.md) 的 50 个 | `EndsBelow48` |

汇编和 CK 的范围还没有证书。`fa2-forward` 和 `fa2-backward` 另要求每块存储小于 2 GiB，属于别的差异，因此这里只限制起始地址。证书中的对应条件是 `Launch.Pre.addresses`、`DqConvert.Pre` 的三个 `_end` 字段，以及两个 `spec` 布局中的 `2 ^ 48` 条款。

`fa2-delta` 登记用的命题约束 O、dO、Delta 的首地址加整块存储的长度，变长时也约束 `cu_seqlens_q`。四者都不超过 `2^48`。参数区的地址没有这个上界。首批两份证书另有一组直接以 kernel 参数为前提的命题，只要求三个首地址低于 `2^48`，不保证末端也低于它：首地址为 `2^48 - 16` 的一行有 256 字节，会越过界限。因此只有登记用的命题符合本页的 `EndsBelow48`。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
| `fa2-forward` | `AITER/attn_fwd` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
| `asm-forward` | `AITER/fmha_fwd_hd128_bf16`、`AITER/fmha_fwd_hd128_bf16_group`、`AITER/fmha_fwd_hd128_bf16_rtna`、`AITER/fmha_fwd_hd128_bf16_rtna_group` |
| `asm-forward-fp8-gfx950` | `AITER/fmha_fwd_hd128_fp8_gfx950`、`AITER/fmha_fwd_hd128_fp8_group_gfx950` |
| `asm-forward-fp8-gfx942` | `AITER/fmha_fwd_hd128_fp8`、`AITER/fmha_fwd_hd128_fp8_group` |
| `asm-delta` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group` |
| `asm-backward-fa2` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group` |
| `asm-backward-fa3` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `ck-forward` | `CK/FmhaFwdKernel` |
| `ck-splits` | `CK/FmhaFwdSplitKVKernel` |
| `ck-one-split-combine`、`ck-combine` | `CK/FmhaFwdSplitKVCombineKernel` |
| `ck-delta` | `CK/FmhaBwdOGradDotOKernel` |
| `ck-backward` | `CK/FmhaBwdDQDKDVKernel` |
| `ck-convert` | `CK/FmhaBwdConvertQGradKernel` |
