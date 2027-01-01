# gfx942 的 FP8 格式

状态由 `python3 scripts/lint/differences.py` 显示。涉及 1 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

PTX 的 FP8 输入是 `e4m3`，gfx942 的硬件按 `e4m3fnuz` 解释同一个字节。请你审批的是输入的对应方式：同一批字节，Q、K、V 的 descale 各乘 2，并排除字节 `0x80`（PTX 的负零）、`0x7f` 和 `0xff`（PTX 的 NaN）。加倍后超出 fp32 的 descale 也被排除。Lean 定义是 [Fp8Served.lean](../../../specs/AMDGPU/Shared/Fp8Served.lean) 的 `Fp8Served` 和 `DescaleServed`，`fp8_served` 已对全部 256 个字节证明两边的数值相同。

gfx950 使用 `e4m3`，没有这项差异。

## PTX 要求

Q、K、V 的值是字节代表的数乘以 descale（[108–115](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L108)），字节按 `e4m3fn` 解码，指数偏移为 7。

## AMD 的实际行为

AITER 在 gfx942 上规定 FP8 张量为 `torch.float8_e4m3fnuz`（[gfx942 12](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/utility/dtypes.py#L12)），gfx950 为 `torch.float8_e4m3fn`（[gfx950 12](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/utility/dtypes.py#L12)）。

| 字节 | `e4m3`（PTX） | `e4m3fnuz`（gfx942） |
| --- | --- | --- |
| `0x80` | 负零 | NaN |
| `0x7f`、`0xff` | NaN | 240、-240 |
| 其余 | `x` | `x / 2` |

- `0x7f` 和 `0xff` 在 PTX 中是 NaN，不代表任何数，推断不在 PTX 规格的输入范围内。
- AITER 不会自动加倍 descale，也不会改写 `0x80`。这一步要由调用方完成。
- descale 只在不小于 `2^127` 时加倍溢出。

P 在 kernel 内也要量化为 FP8，两个架构都是如此。PTX 的容差（O [726](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L726)，LSE [750](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L750)）没有放宽，能否满足要由证明回答，仍记在 [unwritten.json](unwritten.json)。

## 实测

主机为 MI300X（gfx942），输入直接以 `e4m3fnuz` 给出。

| 内容 | 结果 |
| --- | --- |
| 200 × 330 | O 相对误差 2.2e-2 至 2.3e-2，LSE 6e-8 |
| 300 × 4096 | O 2.5e-2，LSE 5e-8 |
| 按本页的方式把 `e4m3` 字节和加倍的 descale 交给 gfx942，以及含 `0x80` 的输入 | 没有实测 |

数据见 [routes.md](../evidence/routes.md#边界实测)。

## 各 Goal 的范围

| 范围 | 架构 | Goal | 定义 |
| --- | --- | --- | --- |
| `fa3-fp8-gfx942` | gfx942 | `sm90_8a3789d9a6` | `Fp8Served`、`DescaleServed` |

头维度、头数比和 descale 的步长见 [parameters.md](parameters.md)。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa3-fp8-gfx942` | `AITER/fmha_fwd_hd128_fp8`、`AITER/fmha_fwd_hd128_fp8_group` |
