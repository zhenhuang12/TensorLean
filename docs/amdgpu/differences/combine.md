# 合并 kernel 的启动参数范围

状态由 `python3 scripts/lint/differences.py` 显示。涉及 50 个 Goal，gfx950 与 gfx942 相同，AMD 侧的证明尚未开始。

请你审批的是范围：后续只在下表的「包含」范围内，尝试证明 AMD 合并 kernel 满足 PTX 规格的 O、LSE、误差界、内存和并发性质。批准后仍可能证不出来。「排除」的输入属于 PTX 规格，但 AMD 官方 kernel 无法表达，或结果不同。范围的 Lean 定义是 [CombineServed.lean](../../../specs/AMDGPU/Shared/CombineServed.lean)。

证明还可能需要设备前提，例如 `exp` 和 `log` 指令的误差，PTX 定理没有这类前提。若有，会作为另一类差异提交。一个 Goal 的全部差异都获批后，才能登记为「用户已批准的差异」。

## PTX 要求

- FlashAttention-2 的 [flash_fwd_splitkv_combine_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L921)：2 至 `2^Log_max_splits` 个分片，全部序列等长。`seqlenq_ngroups_swapped = 1` 时 LSE 写到 `(h * seqlen_q + i) * b + b'`，`b'` 为序列号，相邻两行相隔 `b` 个元素。
- FlashAttention-3 的 [FlashAttnFwdCombine](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_combine_kernel.lean#L54)：每条序列有自己的分片数 `numSplits b`，从 1 到 `2^kLogMaxSplits`。分片数为 1 的序列保留 O 和 LSE 的旧值。变长模式可另给 `seqused`，只处理每条序列的前 `seqused` 行。

## AMD 的实际行为

对应实现是 CK 的 `FmhaFwdSplitKVCombineKernel`，提交 `6ea412f8eb7ee27cc0c976d6952a6d4d3e725901`。

| 差异 | 影响 | 官方代码 |
| --- | --- | --- |
| 整次启动只有一个 `num_splits` | 各序列分片数不同的输入无法表达 | [kernel 参数 75–127](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_combine_kernel.hpp#L75-L127) |
| 一个分片时也写 O 和 LSE | PTX 保留旧值，AMD 覆盖 | [kernel 对分片数没有特判 288–400](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_combine_kernel.hpp#L288-L400) |
| 至多 128 个分片，更大的值不启动 kernel | 仅影响 `kLogMaxSplits = 8` 的 8 个 Goal | [分派 245–255](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/example/ck_tile/01_fmha/codegen/ops/fmha_fwd_splitkv.py#L245-L255)、[示例入口拒绝 757–761](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/example/ck_tile/01_fmha/fmha_fwd_runner.hpp#L757-L761) |
| 变长模式的行数取自 `seqstart_q` 的差 | `seqused` 较小时，AMD 会多写剩余的行 | [304–329](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_combine_kernel.hpp#L304-L329) |
| LSE 的行跨距恒为 1 | `seqlenq_ngroups_swapped = 1` 且 `b > 1` 的布局无法表达 | [LSE 视图](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_combine_kernel.hpp#L438-L446) |
| 头维度至多 256 | PTX 规格只要求 `Dv` 是 4 的倍数 | [分派条件](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/example/ck_tile/01_fmha/codegen/ops/fmha_fwd.py#L291)、[编译的维度 836–846](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/example/ck_tile/01_fmha/codegen/ops/fmha_fwd_splitkv.py#L836-L846) |
| 跨距和视图内偏移为 `int32_t` | 分片间偏移达到 2^31 个元素时溢出。PTX 规格没有限制跨距的符号，本范围排除负跨距，PyTorch 也不产生负跨距。例如 b=8、h=32、seqlen_q=8192、d=128、9 个分片 | [index_t](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/core/numeric/integer.hpp#L12)、[偏移类型](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/core/tensor/tensor_view.hpp#L64) |

全部分片为 `-∞` 的行写 O = 0、LSE = `-∞`，与两份 PTX 规格一致。

## 实测

| 内容 | 结果 |
| --- | --- |
| gfx950，BF16，D128，1 至 128 个分片 | 与 CK 的 CPU 参考比较，有结果的运行全部通过 |
| gfx942，同上 | 均匀分布输入全部通过。正态分布输入有未通过的运行，见下表 |
| FP16 | 两架构抽查的分片数全部通过，代码对象尚未保存 |
| 大于 128 个分片 | 示例入口拒绝 |
| 一个分片 | `ck-splitkv-one-split` 在两架构上写出 O 和 LSE |
| `seqused`、`swapped`、`Dv > 256`、2^31 偏移 | 由源码得出，未实测 |

gfx942 正态分布输入未通过 CK 检查的运行数随分片数增加。失败都在 `s = s_k = 256`，每次有 1 至 2 个 O 元素超出 0.01 容差，最大差 0.03125。推断是 BF16 舍入，尚未证实。

| 分片数 | 1 | 2 | 8 | 9 | 16、32、64、65、128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 未通过 / 总数 | 2 / 24 | 2 / 48 | 2 / 48 | 6 / 48 | 各 8 / 48 |

**9 至 128 个分片需要你特别留意。** FlashAttention 官方的 CK 后端[拒绝 8 个以上分片](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L480-L481)，注释写明合并 kernel 会「silently returns wrong results」。我们的测试没有复现错误结果，原因也没有查明。这些分片数能从 CK 示例入口启动。AITER 的变长分页入口也能启动，实测用的是 AITER `bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df` 附带的 CK `43648b36`，与本页固定的 CK 提交不同，数据见 [combine-splits.md](../evidence/combine-splits.md)。涉及 FlashAttention-2 的 `fa2-k4` 至 `fa2-k7`，以及 FlashAttention-3 的全部范围。

命令和数据见 [combine-splits.md](../evidence/combine-splits.md) 与 [capture-paths.md](../evidence/capture-paths.md)。证明若需要放宽 PTX 的误差界，会作为另一类差异提交。

gfx942 的 AITER 原生 D64 BF16 合并 kernel 可运行 256 个分片，实测 O 的相对误差为 5.6e-3。它只支持 D64、定长和 BF16，本范围没有使用它。

## 各 Goal 的范围

FlashAttention-2，共 14 个，均为 BF16、D128。排除 `seqlenq_ngroups_swapped = 1` 且 `b > 1`，跨距为负，以及偏移或跨距达到 2^31 的启动。

| 范围 | Goal | 包含的分片数 |
| --- | --- | --- |
| `fa2-k1` | `d573306e14`、`sm100_d489e9421d` | 2 个分片 |
| `fa2-k2` | `sm100_e2cbadafb2`、`sm90_318582dc9f` | 2 至 4 个分片 |
| `fa2-k3` | `e703fa89db`、`sm100_fe97c4e96a` | 2 至 8 个分片 |
| `fa2-k4` | `ff7232eeea`、`sm100_8658ecb8dc` | 2 至 16 个分片 |
| `fa2-k5` | `a08a5c0632`、`sm100_5917d5459a` | 2 至 32 个分片 |
| `fa2-k6` | `sm100_39d9702f4e`、`sm90_0ce3a304e3` | 2 至 64 个分片 |
| `fa2-k7` | `f85840f010`、`sm100_be367b91fd` | 2 至 128 个分片 |

FlashAttention-3，共 36 个。Goal 后面是 PTX 的 tile 与输出类型。每行都排除各序列分片数不同、分片数为 1、`Dv > 256`、跨距为负、偏移或跨距达到 2^31 的启动。`varlen` 各行还排除 `seqused` 小于 `cu_seqlens` 之差的启动。

| 范围 | Goal | 包含的分片数 | 另外排除 |
| --- | --- | --- | --- |
| `fa3-fixed-k4` | `d8ac482803` (16, 64) BF16、`sm90_4b2b185ce5` (16, 64) FP16 | 2 至 16 | 无 |
| `fa3-fixed-k5` | `b2d6e11d4d` (8, 128) FP16、`d230d26793` (8, 128) BF16、`sm90_373da76ae8` (16, 64) FP16、`sm90_46a49a9973` (16, 64) BF16 | 2 至 32 | 无 |
| `fa3-fixed-k6` | `d503722890` (16, 64) FP16、`sm90_152a522bf8` (16, 64) BF16、`sm90_591839f44e` (8, 128) FP16、`sm90_6266c8be0d` (8, 128) BF16 | 2 至 64 | 无 |
| `fa3-fixed-k7` | `d9f96b04fe` (8, 128) BF16、`sm90_2d94d7261a` (16, 64) BF16、`sm90_621653f9b3` (8, 128) FP16、`sm90_7bff061df4` (16, 64) FP16 | 2 至 128 | 无 |
| `fa3-fixed-k8` | `d8cb8a2227` (8, 128) FP16、`ff82aa48d6` (16, 64) BF16、`sm90_628535f8c5` (8, 128) BF16、`sm90_8fccbc4242` (16, 64) FP16 | 2 至 128 | 129 至 256 个分片 |
| `fa3-varlen-k4` | `sm90_1ccb5ba2e3` (16, 64) FP16、`sm90_880fd34793` (16, 64) BF16 | 2 至 16 | 无 |
| `fa3-varlen-k5` | `da43da0fec` (16, 64) FP16、`ef7d5978bc` (16, 64) BF16、`sm90_244354cbe9` (8, 128) FP16、`sm90_497e6c8744` (8, 128) BF16 | 2 至 32 | 无 |
| `fa3-varlen-k6` | `e02261e118` (8, 128) BF16、`f45c31a177` (16, 64) FP16、`sm90_3e63ee1cdd` (16, 64) BF16、`sm90_8ced5dee2d` (8, 128) FP16 | 2 至 64 | 无 |
| `fa3-varlen-k7` | `c9cda20d0f` (8, 128) BF16、`e2742d61c4` (16, 64) FP16、`sm90_0586ad3ee5` (16, 64) BF16、`sm90_79d0a375cc` (8, 128) FP16 | 2 至 128 | 无 |
| `fa3-varlen-k8` | `e190de16ea` (16, 64) BF16、`sm90_09fc0f6038` (16, 64) FP16、`sm90_52cb2de993` (8, 128) BF16、`sm90_7a73de08a7` (8, 128) FP16 | 2 至 128 | 129 至 256 个分片 |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-k1`、`fa2-k2`、`fa2-k3`、`fa2-k4`、`fa2-k5`、`fa2-k6`、`fa2-k7`、`fa3-fixed-k4`、`fa3-fixed-k5`、`fa3-fixed-k6`、`fa3-fixed-k7`、`fa3-fixed-k8`、`fa3-varlen-k4`、`fa3-varlen-k5`、`fa3-varlen-k6`、`fa3-varlen-k7`、`fa3-varlen-k8` | `CK/FmhaFwdSplitKVCombineKernel` |
