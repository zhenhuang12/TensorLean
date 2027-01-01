# 前向在没有可见 key 的行上的 LSE

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 12 个 Goal，gfx950 与 gfx942 相同。

本页只请你审批一件事：存在无可见 key 的 query 时，接受 AMD 的 LSE 与 PTX 不同，证书为这部分附反证。范围的 Lean 定义是 [AttnFwdServed.lean](../../../specs/AMDGPU/AITER/AttnFwdServed.lean)。

批准本页后，这些 Goal 仍不能登记为「用户已批准的差异」，因为 `attn_fwd` 还有下列差异，将分别提交。

- **长度固定**：PTX Goal 对所有长度成立。Triton 把最大长度编译成常量，每个程序只对应一组最大长度（[gfx950 848–849](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L848-L849)、[gfx942 981–982](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L981-L982)）。现有证书只覆盖 128×128、201×330 等已采集的长度。
- **设备前提**：`attn_fwd` 的误差证明假设近似指令和矩阵乘的舍入符合实测模型，gfx950 还假设转置载入的映射。PTX 定理没有这些前提。
- **变长参数**：AITER 拒绝 `leftpad_k` 和 `seqused_k`，PTX 规格接受它们（[gfx950 389–400](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L389-L400)、[gfx942 388–399](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L388-L399)）。

## PTX 要求

[flash_fwd_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L79) 与单分片的 [flash_fwd_splitkv_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L471) 在没有可见 key 的行上写 LSE = `+∞`、O = 0。规格允许某条序列没有 key。

## AMD 的实际行为

| 实现 | 无可见 key 的行 | 官方代码 |
| --- | --- | --- |
| AITER Triton `attn_fwd`，整个 query 块都没有可见 key | LSE = `0`，O = 0 | [gfx950 981–1011](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L981-L1011)、[gfx942 1114–1144](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1114-L1144) |
| AITER Triton `attn_fwd`，块内部分 query 没有可见 key | LSE = `-∞`，O = 0 | [gfx950 1286–1306](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1286-L1306)、[gfx942 1419–1439](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1419-L1439) |
| AITER Triton `_splitK_reduce` | LSE = `-∞`，O = 0（由源码得出） | [gfx950 813–816](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L813-L816)、[gfx942 813–816](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L813-L816) |
| CK 分片前向加合并 | LSE = `-∞`，O = 0 | [合并 222–249](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_fwd_splitkv_combine_pipeline.hpp#L222-L249) |

变长入口只要求 `max_seqlens_k > 0`，因此会接受其中某条序列没有 key 的批次。[gfx950 1415](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1415)、[gfx942 1548](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1548)

## 实测

| 用例 | gfx950 | gfx942 |
| --- | --- | --- |
| `fa2-varlen-fwd-empty-keys`，第二条序列没有 key | LSE = `0.0` | LSE = `0.0` |
| `fa2-fwd-causal-masked-rows`，因果掩码遮住全部 key | `-∞` 与 `0.0` | `-∞` 与 `0.0` |
| `ck-splitkv-empty-keys` | `-∞` | `-∞` |

有可见 key 的行，LSE 相对误差不超过 5.3e-8。数据见 [capture-paths.md](../evidence/capture-paths.md)。对 `attn_fwd` 的两个变长代码对象，Lean 已证明存在合法启动写出 `0`，见 [AttnFwdNoKeys.lean](../../../specs/AMDGPU/AITER/AttnFwdNoKeys.lean)。这些证书仍在合并，尚未登记。

## 各 Goal 的范围

这 12 个 Goal 都没有因果掩码和局部窗口，只有序列没有 key 时才会出现差异。

| 范围 | Goal | 包含 | 排除 |
| --- | --- | --- | --- |
| `fa2-forward` | `d2d2148642`、`e222ebdbde`、`sm100_025ad74804`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm100_ed948d0176`、`sm90_420008ed0f`、`sm90_7a73229ae3` | 每条有 query 的序列至少有一个 key | 某条序列有 query，但没有 key |
| `fa2-one-split` | `sm100_72990c81bf`、`sm90_48a997bdd5` | 同上 | 某条序列有 query，但缓存中没有 key |
| `fa2-one-split-even` | `sm100_d50681e4d7`、`sm90_099a264c7d` | `seqlen_k > 0` | `seqlen_k = 0`，整个缓存为空 |

`flash_fwd_kernel` 的另外 4 个 Goal（`b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`）要求定长且 `seqlen_k > 0`，不受影响。
