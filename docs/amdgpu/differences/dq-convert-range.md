# `dq_convert` 的启动范围

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 4 个 Goal，只针对下表列出的实现的证书。只涉及 gfx950。

请你审批的是范围：证书对象 `39fec8ed6052` 只处理定长、由 AITER 分派给它、并且偏移不回绕的启动。范围的 Lean 定义是 [DqConvertDomain.lean](../../../specs/AMDGPU/AITER/DqConvertDomain.lean) 的 `Served`，证书的其余前提在 [DqConvertCorrect.lean](../../../specs/AMDGPU/AITER/DqConvertCorrect.lean) 的 `Pre`。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

`flash_bwd_convert_dq_kernel` 接受定长和变长（[675](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L675)），任意长度，以及任意非负、被 8 整除的步长（[729–733](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L729)）。布局条款没有要求 dQ 的各行互不重叠。

## AMD 的实际行为

| 排除的启动 | 原因 | 官方代码 |
| --- | --- | --- |
| 变长 | 由另一个对象 `638272b55e8a` 处理，没有证书 | 见 [dq-convert.md](../evidence/dq-convert.md#代码对象) |
| `Lq ≤ 16` | 改走 CK | [2840](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2840) |
| `Lk ≤ 256` | 改用 `dq_shuffle` | [判断 2794–2801](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2794-L2801)、[参数 2866–2867](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2866-L2867) |
| 确定性调用，`Lk > 256` | 改走 CK | [2811](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2811) |
| `b = 0` | 宿主拒绝 | [asm_mha_bwd.cu 66](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_bwd.cu#L66) |
| 偏移回绕 | 代码用 32 位或 24 位计算一部分偏移，宿主不检查 | 见下表 |
| dQ 的行互相重叠 | 两个 wave 写同一字节，没有确定的结果 | 证书前提 `Pre.apart` |

gfx950 定长对象的充分条件如下，以字节计，由 `bounds_suffice` 证明。

| 量 | 条件 |
| --- | --- |
| dQ 行步长 | 小于 `2^23`，且不小于一行的大小 |
| dQ 头步长 | 小于 `2^32` |
| dQ 序列步长 | 小于 `2^32` |
| 累加区中一条序列、一个头的大小 | 小于 `2^32` |

例如 128 个头、头维度 128 的 dQ，`Lq = 131072` 时序列步长恰为 `2^32` 字节。此时两条序列写到相同的地址，证书仓有对真实程序的反证。

## 实测

| 内容 | 结果 |
| --- | --- |
| gfx950，正常形状的完整反向 | dQ 相对误差 2.4e-3，见 [capture-paths.md](../evidence/capture-paths.md) |
| gfx950，偏移边界 | 没有实测 |
| gfx942 的定长对象，2 × 131072 × 128 | 4294967296 个元素中 3221749760 个错误 |

gfx942 的数据见 [dq-convert.md](../evidence/dq-convert.md#gfx942-实测)。

## 各 Goal 的范围

| 范围 | Goal | 定义 |
| --- | --- | --- |
| `fa2-convert-gfx950` | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `DqConvert.Served .gfx950`，定长，`Pre.apart` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
