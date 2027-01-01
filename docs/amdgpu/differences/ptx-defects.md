# PTX 的已知缺陷在 AMD 上的对应

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 24 个 Goal，只针对下表列出的实现的证书。

PTX 证书除正确性之外，还证明了 CUDA kernel 的已知缺陷。这些声明是 Goal 的一部分，结论是「存在出错的启动」。请你审批用下表的 AMD 结论代替它们。三个范围共用的存储上限由 [StorageServed.lean](../../../specs/AMDGPU/Shared/StorageServed.lean) 的 `StorageServed` 定义，本页的摘要锁定它。「访问在界内」由机器模型 [Machine.lean](../../../lean/AMDGPU/Semantics/Machine.lean) 的 `Access` 陈述，不在摘要内，由合同评审核对。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

| 声明 | 内容 |
| --- | --- |
| `not_writes_land_issue3162`，预处理 | 带填充的 Delta 超过 `2^31` 个元素时，偏移回绕，写到缓冲区之外。实际行数可以很少，见下节 |
| `not_writes_land_issue3162`，前向 | LSE 的 32 位偏移回绕，例如 `B = 2`、`H = 32768`、`Lq = 65536` |
| `not_read_events_land_issue3162`，反向 | 同样的形状下，读取 LSE 的偏移回绕 |
| `not_launch_fits_zero_seqlen_k_bwd`，反向的 `BugDisproof.lean` | `Lk = 0` 时 CUDA 的 grid 为 0，无法启动 |

声明在 `proofs/FA2` 下各 Goal 的 `Internal/Structural/Structural.lean` 中，最后一条只有 `cc284c516e` 有。

## 预处理的 PTX 反例

四个 Goal 用同一次启动（[3252–3259](../../../proofs/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Internal/Structural/Structural.lean#L3252)）：`B = 1`、`H = 2`、头维度 128、`cu_seqlens_q = [0, 1]`、`total_q = 2147483520`。这条序列只有 1 行，但 Delta 按 `H * (total_q + 128 * B) = 2^32` 个元素排列。CTA (0, 0, 1) 的线程 0 因此写到 Delta 首地址之前 8 GiB。

首批两份 AMD 证书的代码对象不会收到这次启动：它是变长，Delta 也超过 `2^31 - 1` 字节，由其他代码对象服务。因此两份证书既不能重现、也不能否定这个缺陷。

## AMD 的结论

| 范围 | AMD 已证明 | 没有对应的部分 |
| --- | --- | --- |
| `fa2-delta` | `WritesLand`：存储都不超过 `2^31 - 1` 字节时，每个可达状态中，每个未完成的全局存储或原子操作，它的每个至多 4 字节的分块都落在某个有效的 Delta 元素内。LDS 写入不在其中 | 结论方向与 PTX 相反，只在受限的启动上成立。AMD 在更大的 Delta 上也会越界写：另外两个代码对象，gfx950 `5fab3cbf` 和 gfx942 `7b28cda8`，各有一份 `not_writes_land` 证明。它的启动是定长，3 个 batch、1024 个头、每行 `2^20`，Delta 为 12 GiB，写到 Delta 之前 `2^33` 字节 |
| `fa2-forward` | 固定头数和长度的启动中，全部访问在界内 | PTX 的反例有 32768 个头，由另一个没有证书的代码对象处理，它是否溢出没有查 |
| `fa2-backward` | 2 个头、每块存储小于 2 GiB 时，全部访问在界内 | 同上。`Lk = 0` 在 AMD 上没有启动错误 |

`Lk = 0` 时 AITER 的 grid 取 `max(Lq, Lk)`（[gfx950 4812–4822](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4812-L4822)、[gfx942 4790–4800](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py#L4790-L4800)）。`Lq > 0` 时 kernel 会启动，dQ 为 0，与数学定义一致。这只适用于本页的 Triton 路线。汇编 `dqdkdv` 在 `Lk = 0` 时启动非法，见 [bug-rows.md](bug-rows.md#推荐路线有同类错误)。

本页不声称 AMD 修复了这些缺陷。两边的证明覆盖不同的启动。

## 实测

| 内容 | 结果 |
| --- | --- |
| `_bwd_preprocess` 的输入超过 `2^31` 个元素 | 两个架构都读错，见 [bwd-preprocess-variants.md](../evidence/bwd-preprocess-variants.md#存储达到-231-字节以上) |
| `_bwd_preprocess` 的 Delta 超过 `2^31` 个元素 | 没有实测，只在 Lean 机器模型上证明 |
| `H = 32768` 的前向和反向 | 没有实测 |
| `Lk = 0` 的反向 | 没有实测，由 gfx950 证书证明 |

## 各 Goal 的范围

| 范围 | 实现 | Goal |
| --- | --- | --- |
| `fa2-delta` | AITER `_bwd_preprocess` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` |
| `fa2-forward` | AITER `attn_fwd` | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` |
| `fa2-backward` | AITER `bwd_kernel_fused_noncausal` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` |

gfx950 与 gfx942 相同。反向在 gfx942 上还没有证书，命题与 gfx950 相同。`flash_bwd_convert_dq_kernel` 没有这类声明。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
| `fa2-forward` | `AITER/attn_fwd` |
| `fa2-backward` | `AITER/bwd_kernel_fused_noncausal` |
