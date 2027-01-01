# `_bwd_preprocess` 由许多代码对象共同承接

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 4 个 Goal，只针对下表列出的实现的证书。

请你审批的是三件事：

1. 一个 PTX Goal 由多份 AMD 证书共同对应，每份只覆盖选中该代码对象的启动。
2. 「哪次启动选中哪份代码」中，编译这一步以实测为依据，没有证明。
3. 证书要求 Delta 的指针被 16 整除（`InDomain` 的 `aligned`）。PTX 只对 O、dO 和累加区的指针有这个要求（[149](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L149)），所以 Delta 指针不被 16 整除的启动被排除。官方宿主自己分配 Delta，推断实际调用都满足。

版本的 Lean 定义是 [BwdPreprocessSelect.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelect.lean) 的 `Variant`、`select`、`served` 和 `configs`。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

存储超过 `2^31 - 1` 字节的启动是另一类差异，见 [bwd-preprocess-storage.md](bwd-preprocess-storage.md)。步长超出 32 位的启动见 [bwd-preprocess-strides.md](bwd-preprocess-strides.md)。

## PTX 要求

每个 Goal 是一份固定的程序，命题对定义域内的全部启动成立。头维度、步长和长度都是启动参数。

## AMD 的实际行为

Triton 按实参的取值编译 `_bwd_preprocess`，AITER 又为每次调用提供多个自动调优配置。

| 决定代码对象的因素 | 官方代码 |
| --- | --- |
| 头维度、是否变长、`PRE_BLOCK` 是编译期常量 | [gfx950 2792–2796](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2792-L2796)、[gfx942 2787–2791](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2787-L2791) |
| 整数是否等于 1、是否被 16 整除，指针是否对齐，存储是否不超过 `2^31 - 1` 字节 | Triton 3.8.0 的实参特化，见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md) |
| 自动调优的候选配置 | gfx942 少于 304 个 CU [228–237](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L228-L237)、304 个 CU [335–341](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L335-L341)，gfx950 [414–423](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L414-L423) |
| 自动调优默认开启，计时后选最快的配置 | [gfx950 2770–2774](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2770-L2774)、[gfx942 2765–2769](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2765-L2769) |

三个存储都不超过 `2^31 - 1` 字节、步长都在 32 位内时，对应关系如下。

| 架构 | 版本 | 配置 | 组合 | 证书 |
| --- | ---: | ---: | ---: | ---: |
| gfx942 | 180 | 4 | 720 | 464 |
| gfx950 | 180 | 3 | 540 | 232 |

## 哪些已证明，哪些是实测

| 步骤 | 依据 |
| --- | --- |
| 定义域内的每次启动选中列表中的一个版本 | Lean 定理 `covers`、`served_exact` |
| 每个版本在每个配置下都有一份已证的代码对象 | 证书仓的 Lean 定理 `served_on` |
| `select` 与 `configs` 符合 AITER 和 Triton 的源码 | 阅读源码 |
| 同一版本和配置总是编译成同一份代码 | 对编译器的实测：gfx942 的 153,600 种、gfx950 的 92,160 种 32 位参数组合全部符合 |
| 自动调优选哪个配置 | 不需要知道，每个配置都有证书 |

官方发布新的 AITER 或 Triton 后，版本表和代码都可能改变，需要重新编译比对。

## 实测

每个架构经 AITER 实际分派了 176 次调用，分派到的代码对象全部在离线编译的表中。Delta 的最大绝对误差为 4.5e-6（gfx942）和 3.9e-6（gfx950）。数据见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md)。

## 登记时要注意的事

清单行的合同逐份列出代码对象，但「合起来覆盖全部启动」由 `served_on` 单独陈述。登记时由合同评审核对它，[清单检查](../../../scripts/lint/coverage.py) 不检查这一点。

六个声明的命题只写该证书 `uses` 中的第一组版本和配置，其余各组由同一证书的 `serves` 陈述。

## 各 Goal 的范围

| 范围 | 架构 | Goal |
| --- | --- | --- |
| `fa2-delta` | 两者 | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
