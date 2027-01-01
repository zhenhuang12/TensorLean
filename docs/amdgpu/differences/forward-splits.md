# 前向的 key 分片

状态由 `python3 scripts/lint/differences.py` 显示。涉及 8 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

`flash_fwd_splitkv_kernel` 把 key 分成若干片，每片各算一份 O 和 LSE，再由合并 kernel 汇总。AMD 的对应实现是 CK 的 `FmhaFwdSplitKVKernel`。请你审批三件事：

1. **边界**：每片包含哪些 key 由 CK 决定，与 PTX 不同。
2. **数目**：只覆盖至多 8 个分片。
3. **单分片**：PTX 由一个 kernel 直接写出结果，AMD 由分片和合并两个 kernel 写出，命题改为约束两个 kernel 之后的结果。

Lean 定义是 [SplitServed.lean](../../../specs/AMDGPU/Shared/SplitServed.lean)。其中的 `officialSplitRows_covers` 已证明：CK 的边界把每个 key 恰好分给一片。所以全部分片看到的 key 与 PTX 相同。合并后的数值还要另行证明。

## PTX 要求

设缓存有 `Cap` 行，共 `n` 片。每片的行数为 `ceil(ceil(Cap / kBlockN) / n) * kBlockN`（[632–635](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L632)），第 `s` 片包含 `[s * 行数, (s + 1) * 行数)`（[466–468](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L466)）。`n` 至多 128（[624](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L624)）。单分片时不使用分片的输出缓冲区（[626](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L626)）。

## AMD 的实际行为

| 差异 | 官方代码 |
| --- | --- |
| 每片的行数为 `max(1, ceil(L / n))`，`L` 是该序列的实际长度，不取整到 key 块 | [441–446](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/block/block_masking.hpp#L441-L446)，`L` 的来源 [变长 706–712](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L706-L712)、[定长 749–751](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L749-L751)、[掩码 1082](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L1082) |
| FlashAttention 的 CK 后端拒绝 8 个以上分片 | [479–481](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L479-L481) |
| 单分片也启动分片 kernel | [526–528](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L526-L528) |

例如 `Cap = 1024`、`kBlockN = 128`、`L = 300`、`n = 2`：PTX 的第 0 片有 512 行，包含全部 300 个 key，第 1 片为空。CK 的两片各有 150 个 key。

9 至 128 个分片可以从 CK 示例程序启动。FlashAttention 的拒绝理由是合并 kernel 会「silently returns wrong results」，我们没有复现，原因也没有查明，见 [combine.md](combine.md)。

## 实测

误差是合并之后的相对误差。各个分片的 O 和 LSE 没有单独比较过。

| 用例 | gfx950 | gfx942 |
| --- | --- | --- |
| 多分片，`ck-splitkv` | O 2.2e-3，LSE 4.0e-8 | O 2.2e-3，LSE 4.0e-8 |
| 单分片，`ck-splitkv-one-split` | O 2.2e-3，LSE 4.3e-8 | O 2.2e-3，LSE 4.3e-8 |
| CK 示例，16 至 128 个分片 | 通过 CK 自带的 CPU 对照 | 通过 CK 自带的 CPU 对照 |

数据见 [capture-paths.md](../evidence/capture-paths.md)。

## 各 Goal 的范围

| 范围 | Goal | 定义 |
| --- | --- | --- |
| `fa2-splits` | `fd22aafdb1`、`sm100_52e23ef9e4`、`sm100_834ddf47d7`、`sm90_32797a3e78` | `SplitsServed`、`officialSplitRows` |
| `fa2-one-split` | `sm100_72990c81bf`、`sm90_48a997bdd5`、`sm100_d50681e4d7`、`sm90_099a264c7d` | 无排除的启动，只改变由几个 kernel 完成 |

gfx950 与 gfx942 相同。单分片时没有可见 key 的行见 [forward-lse.md](forward-lse.md)。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-splits` | `CK/FmhaFwdSplitKVKernel` |
| `fa2-one-split` | `CK/FmhaFwdSplitKVKernel`、`CK/FmhaFwdSplitKVCombineKernel` |
