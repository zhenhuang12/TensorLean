# 官方入口改走 CK 的启动

状态由 `python3 scripts/lint/differences.py` 显示。涉及 31 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

AITER 的公开入口在一部分输入上不用汇编 kernel，改用 CK。请你审批的是范围：汇编 kernel 的证书只覆盖公开入口会选中它的启动。Lean 定义是 [RouteServed.lean](../../../specs/AMDGPU/Shared/RouteServed.lean) 的 `AsmForwardChosen`、`AsmBackwardChosen`，以及把后者按累加区类型分开的 `AsmBackwardWide` 和 `AsmBackwardHalf`。

你有两个选择。

- **批准**：被排除的启动没有证书。它们由 CK 完成，需要时可另加 CK 的证书。
- **不批准**：命题仍覆盖这些启动。汇编 kernel 自身没有这些长度限制，也可以经绑定函数 `fmha_v3_fwd`、`fmha_v3_bwd` 直接启动（推断，这些长度没有实测）。这样证明的是官方 kernel，但不是公开入口在这些输入上的实际选择。

## PTX 要求

PTX 的每个 Goal 覆盖它的全部 query 长度，同一个 kernel 也接受确定性调用。

## AMD 的实际行为

| 条件 | 改用 | 官方代码 |
| --- | --- | --- |
| 前向，定长，`Lq ≤ 128` | CK | [gfx950 2470](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2470)、[gfx942 2184](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L2184) |
| 反向，定长，`Lq ≤ 16` | CK | [gfx950 2839–2840](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2839-L2840)、[gfx942 2532–2534](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L2532-L2534) |
| 反向，定长，确定性，gfx942 | CK | [gfx942 2404](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L2404) |
| 反向，定长，确定性，gfx950 且 `Lk > 256` | CK | [gfx950 2811](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2811) |
| 反向，变长，确定性 | CK | [gfx950 3676](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L3676)、[gfx942 3295](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L3295) |
| 反向，定长，gfx950 且 `Lk ≤ 256` | 汇编的 `a16` 对象 | [判断 2794–2801](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2794-L2801)、[分派 2866–2867](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2866-L2867) |

- 变长前向没有 `Lq` 的条件（[gfx950 3485](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L3485)、[gfx942 3121](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L3121)）。
- 最后一行把汇编的启动分给两种对象。`a32` 的证书在 gfx950 上不覆盖定长 `Lk ≤ 256`，`a16` 的证书只覆盖这些启动。`asmBackwardChosen_iff` 证明两者合起来等于 `AsmBackwardChosen`，所以没有另外排除输入，但要求两种对象各有证书。
- 入口选择还看头维度、步长等条件，分别写在 [parameters.md](parameters.md) 和 [offsets.md](offsets.md)。
- gfx950 设置环境变量 `AITER_ENABLE_FMHA_OPUS` 为非零时，定长前向可能改走 OPUS，默认不启用，见 [routes.md](../evidence/routes.md)。

## 实测

| 内容 | 结果 |
| --- | --- |
| gfx942，变长且确定性 | 启动的是 CK 的四个 kernel，见 [routes.md](../evidence/routes.md#边界实测) |
| gfx950，256 × 256 | 启动 `a16` 对象和 `dq_shuffle`，见 [capture-paths.md](../evidence/capture-paths.md) |
| 定长 `Lq ≤ 16` | 没有结果。在容器内编译 CK 时超出 64 GB 内存上限 |
| 定长 `Lq ≤ 128` 的前向 | 没有实测 |

## 各 Goal 的范围

| 范围 | 架构 | Goal | 定义 |
| --- | --- | --- | --- |
| `forward` | 两者 | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3` | `AsmForwardChosen` |
| `forward-fp8-gfx950`、`forward-fp8-gfx942` | 各自 | `sm90_8a3789d9a6` | `AsmForwardChosen` |
| `backward-delta` | 两者 | `sm100_c606f5f821`、`sm100_eb7de73db1`、`sm90_73490b0a0e`、`sm90_82bb0af90f`、`d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3`、`e518ceb6a5`、`sm90_86c56b7081` | `AsmBackwardChosen` |
| `backward-fa2-a32` | 两者 | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `AsmBackwardWide` |
| `backward-fa2-a16` | gfx950 | 同上 | `AsmBackwardHalf` |
| `backward-fa3-a32` | 两者 | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `AsmBackwardWide` |
| `backward-fa3-a16` | gfx950 | 同上 | `AsmBackwardHalf` |

`Is_even_MN = 1` 的 4 个前向和 4 个反向 Goal 都是定长，长度条件总是适用。确定性条件对首个反向 kernel 也有影响，因为官方把三个 kernel 作为一组选择。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `forward` | `AITER/fmha_fwd_hd128_bf16`、`AITER/fmha_fwd_hd128_bf16_group`、`AITER/fmha_fwd_hd128_bf16_rtna`、`AITER/fmha_fwd_hd128_bf16_rtna_group` |
| `forward-fp8-gfx950` | `AITER/fmha_fwd_hd128_fp8_gfx950`、`AITER/fmha_fwd_hd128_fp8_group_gfx950` |
| `forward-fp8-gfx942` | `AITER/fmha_fwd_hd128_fp8`、`AITER/fmha_fwd_hd128_fp8_group` |
| `backward-delta` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group` |
| `backward-fa2-a32` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group` |
| `backward-fa2-a16` | `AITER/fmha_bwd_hd128_bf16_a16_psskddv` |
| `backward-fa3-a32` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `backward-fa3-a16` | `AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv` |
