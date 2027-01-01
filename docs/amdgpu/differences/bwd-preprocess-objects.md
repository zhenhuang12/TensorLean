# `_bwd_preprocess` 由许多代码对象共同承接

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 4 个 Goal，只针对 `_bwd_preprocess` 的证书。

请你审批的是两件事：

1. 一个 PTX Goal 由多份 AMD 证书共同对应，每份只覆盖选中该代码对象的启动。
2. 「哪次启动选中哪份代码」中，编译这一步以实测为依据，没有证明。

版本的 Lean 定义是 [BwdPreprocessSelect.lean](../../../specs/AMDGPU/AITER/BwdPreprocessSelect.lean) 的 `Variant`、`select`、`served` 和 `configs`。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。启动条件见 [bwd-preprocess-launch.md](bwd-preprocess-launch.md)，大存储见 [bwd-preprocess-storage.md](bwd-preprocess-storage.md)，超宽步长见 [bwd-preprocess-strides.md](bwd-preprocess-strides.md)。

## PTX 要求

每个 Goal 是一份固定的程序，六条声明都针对同一个定义域，各自另有前提。其中 `not_writes_land_issue3162` 只说存在一个反例，其余五条对满足前提的启动成立。头维度、步长和长度都是启动参数。

## AMD 的实际行为

| 决定代码对象的因素 | 官方代码 |
| --- | --- |
| 头维度、是否变长、`PRE_BLOCK` 是编译期常量 | [gfx950 2792–2796](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2792-L2796)、[gfx942 2787–2791](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2787-L2791) |
| 整数是否等于 1、是否被 16 整除，指针是否对齐，存储是否不超过 `2^31 - 1` 字节 | Triton 3.8.0 的实参特化，见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md) |
| 自动调优的候选配置，默认开启，计时后选最快的 | gfx942 少于 304 个 CU [228–237](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L228-L237)、304 个 CU [335–341](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L335-L341)，gfx950 [414–423](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L414-L423)，开关 [gfx950 2770–2774](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2770-L2774)、[gfx942 2765–2769](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L2765-L2769) |

三块存储都不超过 `2^31 - 1` 字节、步长都在 32 位内时，gfx942 有 180 个版本、4 个配置，共需 464 份证书。gfx950 有 180 个版本、3 个配置，共需 232 份。

证书数少于 HSACO 数。「代表程序」指代码字、描述符和参数都相同的一组 HSACO 中取出的一份，整组共用一份证书。

| 架构 | 版本与配置的组合 | 不同的 HSACO | 证书 |
| --- | ---: | ---: | ---: |
| gfx950 | 540 | 360 | 232 |
| gfx942 | 720 | 720 | 464 |

差额来自变长程序：`cu_seqlens_q` 的存储是否不超过 `2^31 - 1` 字节会改变 HSACO，不改变程序。对设备归档逐一比对，每个架构各有 128 对 HSACO 的程序相同。gfx942 只比对了实测过的两个配置，另两个配置没有同样的比对。首批两份是定长程序，合同固定了它们完整的 HSACO 和全部位置，不涉及这一点。

## 首批两份证书覆盖什么

| 架构 | 代码对象 | 配置（`PRE_BLOCK`、waves_per_eu、num_stages、num_warps） |
| --- | --- | --- |
| gfx950 | `9367e91f` | (64, 2, 2, 8) 和 (64, 2, 1, 8) |
| gfx942 | `bcc995a5` | (64, 2, 2, 8) |

两份都只服务同一个版本，即同时满足下列条件的启动：

- 定长，头维度为 128。
- O 和 dO 的 6 个步长全部被 16 整除。PTX 只要求被 8 整除。
- 最大行数 `L > 1`。`L` 不必被 16 整除。
- 三块存储都不超过 `2^31 - 1` 字节。

变长、头维度 104、112 或 120、`L = 1`、步长只被 8 整除的启动由其余证书承接。首批两份获批并登记后，这 4 个 Goal 仍缺其余 231 份（gfx950）和 463 份（gfx942）的登记。

同一份代码可以由多组实参编译得到，因此不能从一次捕获的实参推断它只用于那些值。例如 `B = H = 1`、`L = 2`、步长全为 0 的启动也选中这个版本，证书用它证明范围非空。

## 哪些已证明，哪些是实测

| 步骤 | 依据 |
| --- | --- |
| 定义域内的每次启动选中列表中的一个版本 | Lean 定理 `covers`、`served_exact` |
| 每个版本在每个配置下都有一份已证的代码对象 | 证书仓的 Lean 定理 `served_on`。它对参数与该代码对象的参数表一致的启动成立，登记合同尚未绑定它 |
| `select` 与 `configs` 符合 AITER 和 Triton 的源码 | 阅读源码 |
| 同一版本和配置总是编译成同一份代码 | 对编译器的实测：每个配置 30,720 种 32 位参数组合，gfx950 三个配置共 92,160 种，gfx942 四个配置共 122,880 种，全部符合。只保存了结果表，没有逐组合的运行日志 |
| 自动调优选哪个配置 | 不需要知道，每个配置都有证书 |

更换 AITER 或 Triton 版本后，版本表和代码都可能改变，需要重新编译比对。

## 实测

每个架构经 AITER 实际分派了 176 次调用，分派到的代码对象全部在离线编译的表中，见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md)。

## 登记时要注意的事

- 登记的是 `Served.Placed` 一组。它对合同列出的每个位置（版本、配置的序号）成立：gfx950 为 `(1082, 0)` 和 `(1082, 1)`，gfx942 为 `(1082, 1)`。`BwdPreprocessSharedGoal.lean` 的六个命题只说「存在某个版本和配置」，不用于登记。
- 检查器核对证书和采集的启动配置属于上表，`num_ctas` 为 1，并核对 Triton 模块（TTIR）去掉注释和源码位置后的摘要。`PRE_BLOCK` 从该模块读出。实际分派的 grid 在这两份采集里没有单独记录，由官方源码用同一个 `PRE_BLOCK` 计算。
- 直接以 kernel 参数为前提的那组命题（`BwdPreprocessGoal.lean` 的前半部分）没有提到版本和配置。
- 「合起来覆盖全部启动」由 `served_on` 单独陈述，由合同评审核对。

## 各 Goal 的范围

| 范围 | 架构 | Goal |
| --- | --- | --- |
| `fa2-delta` | 两者 | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
