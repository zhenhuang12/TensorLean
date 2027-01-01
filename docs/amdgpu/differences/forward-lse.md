# 前向在没有可见 key 的行上的 LSE

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 前向的 12 个 Goal，gfx950 与 gfx942 相同。

本页只请你审批一件事：没有可见 key 的行，接受 AMD 写出的 LSE 与 PTX 不同。其余命题不受影响，仍须证明，包括无数据竞争、终止、访存范围、内存保护、O，以及有可见 key 的行的 LSE。范围的 Lean 定义是 [AttnFwdServed.lean](../../../specs/AMDGPU/AITER/AttnFwdServed.lean) 的 `RowServed`。

批准本页后，这些 Goal 仍不能登记为「用户已批准的差异」。[offsets.md](offsets.md)、[layout.md](layout.md)、[parameters.md](parameters.md) 另有范围，[forward-splits.md](forward-splits.md)、[official-route.md](official-route.md)、[address-space.md](address-space.md) 也涉及其中一部分。[unwritten.json](unwritten.json) 列出了还没有成文的差异。

## PTX 要求

[flash_fwd_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L64) 和单分片的 `flash_fwd_splitkv_kernel` 在没有可见 key 的行上写 LSE = `+∞`、O = 0。规格允许某条序列没有 key。

## AMD 的实际行为

| 实现 | 承接的 Goal | 无可见 key 的行 | 依据 |
| --- | --- | --- | --- |
| AITER 汇编 `fmha_fwd_hd128_bf16` 及其变长对象 | `d = 128` 的 4 个 | LSE = `-∞`，O = 0 | 实测 |
| CK `FmhaFwdKernel` | `d ≤ 128` 的 4 个 | LSE = `-∞` | 实测，[源码 383](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_pipeline_qr_ks_vs_async.hpp#L383) |
| CK `FmhaFwdSplitKVKernel` 接合并 kernel | 单分片的 4 个 | LSE = `-∞`，O = 0 | 由源码得出，[分片 306–317](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_fwd_splitkv_pipeline_qr_ks_vs.hpp#L306-L317)，合并见 [combine.md](combine.md) |

首批前向证书使用 AITER Triton 的 `attn_fwd`（见 [forward-fixed-shape.md](forward-fixed-shape.md)），它在这些行上的行为如下。已有证书的三组定长形状中每个 query 都有可见的 key，不会出现这种行。

| AITER Triton `attn_fwd` | 结果 | 官方代码 |
| --- | --- | --- |
| 整个 query 块都没有可见 key | LSE = `0`，O = 0 | [gfx950 981–1011](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L981-L1011)、[gfx942 1114–1144](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1114-L1144) |
| 块内部分 query 没有可见 key | LSE = `-∞`，O = 0 | [gfx950 1286–1306](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1286-L1306)、[gfx942 1419–1439](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1419-L1439) |

变长入口只要求 `max_seqlens_k > 0`，会接受其中某条序列没有 key 的批次（[gfx950 1415](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1415)、[gfx942 1548](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1548)）。

## 实测

| 用例 | gfx950 | gfx942 |
| --- | --- | --- |
| 汇编，因果掩码遮住全部 key，`asm-fwd-causal-masked-rows` | `-∞` | `-∞` |
| 汇编变长，`d = 128`，一条序列没有 key | 没有实测 | LSE = `-∞`，O = 0 |
| CK `FmhaFwdKernel` 变长，`d = 104`，一条序列没有 key | 没有实测 | LSE = `-∞` |
| Triton 变长，一条序列没有 key，`fa2-varlen-fwd-empty-keys` | `0.0` | `0.0` |
| Triton，因果掩码遮住全部 key，`fa2-fwd-causal-masked-rows` | `-∞` 与 `0.0` | `-∞` 与 `0.0` |
| CK 单分片加合并，一条序列没有 key | 没有实测 | 没有实测 |

有可见 key 的行，LSE 相对误差不超过 7.9e-8。数据见 [capture-paths.md](../evidence/capture-paths.md) 和 [routes.md](../evidence/routes.md#边界实测)。

对 Triton 的两个变长对象，证书仓有反证：一条序列有 130 个 query 而没有 key 时，LSE 写为 `0`。

## 各 Goal 的范围

这些 Goal 都没有因果掩码和局部窗口，只有某条序列有 query 而没有 key 时才会出现差异。

| 范围 | Goal | 包含 | 排除 |
| --- | --- | --- | --- |
| `fa2-forward` | `e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`、`d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | 有可见 key 的行的 LSE，以及其他命题 | 没有可见 key 的行的 LSE |
| `fa2-one-split` | `sm100_72990c81bf`、`sm90_48a997bdd5`、`sm100_d50681e4d7`、`sm90_099a264c7d` | 同上 | 同上 |

`flash_fwd_kernel` 的另外 4 个 Goal（`b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`）要求定长且 `seqlen_k > 0`，没有本页的差异。多分片的 `flash_fwd_splitkv_kernel` 在空行上本来就要求 `-∞`，也没有差异。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-forward` | `AITER/fmha_fwd_hd128_bf16`、`AITER/fmha_fwd_hd128_bf16_group`、`AITER/fmha_fwd_hd128_bf16_rtna`、`AITER/fmha_fwd_hd128_bf16_rtna_group`、`CK/FmhaFwdKernel`、`AITER/attn_fwd` |
| `fa2-one-split` | `CK/FmhaFwdSplitKVKernel`、`CK/FmhaFwdSplitKVCombineKernel` |
