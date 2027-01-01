# AMD kernel 不支持的参数

状态由 `python3 scripts/lint/differences.py` 显示。涉及 26 个 Goal，AMD 侧按本范围的证明尚未开始。

请你审批的是范围：后续只在 AMD 官方 kernel 能表达的参数上，尝试证明它满足 PTX 规格。批准后仍可能证不出来。范围的 Lean 定义是 [ParametersServed.lean](../../../specs/AMDGPU/Shared/ParametersServed.lean)。

合并 kernel 的分片数和 `seqused` 写在 [combine.md](combine.md)。LSE 的存放位置写在 [layout.md](layout.md)。

**gfx950 的 FP8 descale 需要你特别留意。** AITER 的入口接受逐序列、逐头的 descale，但 gfx950 的官方 kernel 只读第一个值，传入不同的值时不会报错，结果会用错缩放。这由反汇编得出，尚未在 gfx950 上实测。

## 变长前向：`leftpad_k`、`seqused_k` 与序列起点

PTX 的 [K、V 布局](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L107)从每条序列的缓存起点跳过 `leftpad_k[b]` 行，[长度](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L124)取 `seqused_k[b] - leftpad_k[b]`。

AMD 没有同名参数。变长模式分别接收物理起点和实际长度，宿主可以用这两组数组表达同一输入，已在 gfx942 上实测。

| 事实 | 官方代码 |
| --- | --- |
| AITER 用 `cu_seqlens_*_padded` 给物理起点，`cu_seqlens_*` 给长度 | [gfx950 109–121](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_varlen_fwd.cu#L109-L121)、[gfx942 109–121](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_varlen_fwd.cu#L109-L121) |
| CK `FmhaFwdKernel` 用 `seqstart_*` 给起点，`seqlen_*` 或 `cu_seqlen_*` 给长度 | [2744–2811](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2744-L2811) |
| CK 定长模式可以只给逐序列长度，所以单独的 `seqused_k` 不需要变长模式 | [2842–2847](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2842-L2847) |
| K 和 V 共用一个起点数组，Q、O 和 LSE 共用另一个，单位是行 | [2746–2767](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2746-L2767)、[AITER 155–175](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_fwd.cu#L155-L175) |
| FlashAttention 的 CK 后端接收这两个参数但不使用 | [332–333](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_varlen_fwd.cpp#L332-L333)、[282](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L282) |

剩下的差异来自起点以行为单位。PTX 在没有 `cu_seqlens_k` 时，第 `b` 条序列从 `b * k_batch_stride` 个元素处开始。只有 `k_batch_stride` 是 `k_row_stride` 的整数倍，并且 V 的倍数相同，才能写成一个起点数组。Q 与 O 同理。从一个连续张量按序列、行、头、维度排列得到的步长都满足条件。

分片前向 `flash_fwd_splitkv_kernel` 没有另外的限制。多条序列用数组给起点时，LSE 的位置已经要求 `cu_seqlens_q` 和 `cu_seqlens_k` 都给出，见 [layout.md](layout.md)。

## 变长反向：只给出一组长度

[FA2 反向](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L437)允许只给 `cu_seqlens_q` 或只给 `cu_seqlens_k`。AITER 的变长反向要求两组都给（[gfx950 117–118](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L117-L118)、[gfx942 117–118](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L117-L118)）。

- 只给 `cu_seqlens_q`：宿主可以补一个 K 的起点数组，条件是 K、V、dK、dV 的序列间隔都是相同的整数行（推断）。
- 只给 `cu_seqlens_k`：PTX 的 LSE 按序列排列，变长的 `dqdkdv` 按头排列，`b > 1` 时不能表达。

## 比例参数

PTX 的转换 kernel 计算 `dQ = c * Σ 累加区`，[FA2](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L656)、[FA3](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_postprocess_kernel.lean#L47)。CK 的 `FmhaBwdConvertQGradKernel` 只求和并转换类型，没有比例参数（[参数 2837–2883](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L2837-L2883)、[计算 38–62](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/pipeline/block_fmha_bwd_convert_dq.hpp#L38-L62)）。

官方的 AMD 反向在写累加区之前已经乘了 `c`，所以整个反向的 dQ 仍然正确。单独看转换 kernel，它只等于 `c = 1` 的 PTX kernel。汇编和 CK 主 kernel 累加值的差异见 [backward-accumulator.md](backward-accumulator.md)。

`seqused`（FA3 转换）不属于差异。CK 变长模式有 `seqlen_q_ptr` 参数，可以直接给出实际行数（[2877–2879](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L2877-L2879)）。FlashAttention 的宿主目前传空指针（[153–156](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_varlen_bwd.cpp#L153-L156)），此用法没有实测。

## FA3 反向的头维度

PTX 的 [预处理](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean#L145)和[主 kernel](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L306)接受任何不超过 128 的头维度，主 kernel 的 `d` 与 `d_v` 可以不同。官方选择汇编 kernel 的条件更窄，其他输入改走 CK。

| 架构 | 条件 | 官方代码 |
| --- | --- | --- |
| gfx950 | `64 < d ≤ 128`，`d = d_v` | [2813–2816](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2813-L2816) |
| gfx942 | `64 ≤ d ≤ 192`，`d = d_v` | [2405–2407](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L2405-L2407) |

预处理 kernel 的参数只有 `d_v`，它的 `d` 条件指同一次反向的 `d`。FA2 的反向规格已把 `d` 限制在 97 至 128（[564](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L564)），没有这项差异。被排除的输入也许可以由 CK 的反向 kernel 承接，这样需要另外的证明。

4 个确定性 Goal（`e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e`）使用 CK，没有头维度的差异。AITER 的 CK 入口 `mha_bwd` 分别检查 `d` 和 `d_v`，只要求被 8 整除且不超过 256（[gfx950 62–101](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_ck/mha_bwd_kernels.cu#L62-L101)、[gfx942 62–101](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_ck/mha_bwd_kernels.cu#L62-L101)），包含 PTX 的全部取值。FlashAttention 的 CK 宿主要求 `d = d_v`（[288–292](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_bwd.cpp#L288-L292)），所以 `d ≠ d_v` 的调用须走 AITER 的入口。

## FP8 前向 `sm90_8a3789d9a6`

| PTX 要求 | AMD 的实际行为 | 官方代码 |
| --- | --- | --- |
| `d`、`d_v` 在 97 至 128 之间，[378](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L378)、[528](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L528)（`d_v` 只有上限） | 只有 `d = d_v = 128` 使用汇编 kernel | [gfx950 2178–2208](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2178-L2208)、[gfx942 1898–1928](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L1898-L1928) |
| KV 可以分页，[202](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L202) | 头维度 128 的 FP8 汇编 kernel 没有页表参数 | [kernel 参数 280–356](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/include/mha_fwd.h#L280-L356) |
| `kv_batch_idx` 为每条序列选择缓存行，[216](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L216) | 定长模式没有该参数。变长模式的起点数组可以表达，但 LSE 的位置不再相同 | 同上 |
| 任何头数比 | 头数比须为 2 的幂。官方注释说明 kernel 只有 1、2、4、8、16 的固定表，但入口没有拒绝更大的值。反汇编中，gfx950 用比较指令求对数，最大到 16，gfx942 用整数除法，没有这个上限 | [gfx950 2219–2223](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2219-L2223)、[gfx942 1933–1937](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L1933-L1937)，gfx950 代码地址 3DC4–3E0C |
| Q、K、V 的 descale 逐序列、逐 KV 头给出，步长任意，[112](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L112) | gfx942 按两个步长读取，任意步长都可以。gfx950 只读每个指针的第一个值，不读步长参数 | 宿主接受 `(1)` 或 `(b, h_k)`：[gfx950 104–130](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_fwd.cu#L104-L130)、[gfx942 104–130](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_fwd.cu#L104-L130)。kernel：gfx942 `7bffc09e0fea` 地址 3E64–3E98，gfx950 `346fa7479ec2` 地址 3D44–3D6C |
| 三个 descale 指针可以分别为空，视为 1 | 入口要求三个都给。宿主可以传 1.0，不缩小范围（推断） | [gfx950 2185–2194](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2185-L2194)、[gfx942 1905–1914](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L1905-L1914) |

`346fa7479ec2` 取自 AITER `581579ab` 的 `hsa/gfx950/fmha_v3_fwd/fwd_hd128_fp8.co`。gfx950 的变长对象 `302243017a55` 同样只读偏移 0。gfx942 的 FP8 格式见 [fp8-format.md](fp8-format.md)。

## 实测

主机为 MI300X（gfx942），参考值用 float64 独立计算，命令与数据见 [routes.md](../evidence/routes.md#偏移布局与参数的实测)。

| 用例 | 结果 |
| --- | --- |
| 3 条序列，缓存 400 行，`leftpad_k` 为 0、37、130，`seqused_k` 为 400、200、131，用起点与长度数组表达。有效区之外填 50 或 NaN | 两种填充的结果相同。汇编 kernel（`d` = 128，含 4 / 2 头）O 不超过 2.2e-3，LSE 不超过 7.9e-8。CK（`d` = 104）O 为 1.4e-3 至 6.0e-3，LSE 不超过 6.3e-8 |
| FP8，4 / 2 头，逐序列、逐头 descale，步长连续或为 `[42, 3]` | 两种步长的结果相同，O 为 2.2e-2 至 2.3e-2，LSE 不超过 5.9e-8 |
| CK 确定性反向，`(d, d_v)` = (128, 96)、(96, 128)、(128, 128)，4 头，200 × 330 | dQ、dK、dV 都在 6.1e-3 至 6.2e-3 |
| gfx950 的 `d ≠ d_v`、descale 与头数比、只给一组长度的反向、`kv_batch_idx`、CK 转换的 `seqlen_q_ptr` | 没有实测 |

## 各 Goal 的范围

定义在 `AMDGPU.Shared` 下。

| 范围 | 架构 | Goal | 定义 | 排除 |
| --- | --- | --- | --- | --- |
| `fa2-forward-asm` | 两者 | `e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3` | `Flash2.StartsServed Flash2.asmArrays` | `b > 1`，给出 `cu_seqlens_q`、`cu_seqlens_k`、`leftpad_k`、`seqused_k` 之一，并且没有数组的一侧序列间隔不是相同的整数行 |
| `fa2-forward-ck` | 两者 | `d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | `Flash2.StartsServed Flash2.ckArrays` | 同上，`seqused_k` 除外 |
| `fa2-backward-varlen` | 两者 | `sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `Flash2.BackwardStartsServed` | `b > 1` 且只给 `cu_seqlens_k`。`b > 1`、只给 `cu_seqlens_q`，并且 K、V、dK、dV 的序列间隔不是相同的整数行 |
| `fa2-convert` | 两者 | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `Flash2.ConvertServed` | `c ≠ 1` |
| `fa3-convert` | 两者 | `f3c61f769c`、`sm90_10e19f702e`、`sm90_62eda604ba` | `Flash3.ConvertServed` | `c ≠ 1` |
| `fa3-heads-delta-gfx950`、`fa3-heads-backward-gfx950` | gfx950 | `e518ceb6a5`、`sm90_86c56b7081`、`a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `Flash3.HeadServed true` | `d ≠ d_v`，`d ≤ 64` |
| `fa3-heads-delta-gfx942`、`fa3-heads-backward-gfx942` | gfx942 | 同上 6 个 | `Flash3.HeadServed false` | `d ≠ d_v`，`d < 64` |
| `fa3-fp8-gfx950` | gfx950 | `sm90_8a3789d9a6` | `Flash3.Fp8Served true` | `d` 或 `d_v` 不为 128，页表，`b > 1` 的 `kv_batch_idx`，头数比不是 1、2、4、8、16，不同的 descale |
| `fa3-fp8-gfx942` | gfx942 | 同上 1 个 | `Flash3.Fp8Served false` | `d` 或 `d_v` 不为 128，页表，`b > 1` 的 `kv_batch_idx`，头数比不是 2 的幂 |

`flash_fwd_kernel` 中 `Is_even_MN = 1` 的 4 个 Goal 和 `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` 中同样的 4 个 Goal 不允许给出任何长度数组，没有本页的差异。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-forward-asm` | `AITER/fmha_fwd_hd128_bf16`、`AITER/fmha_fwd_hd128_bf16_group`、`AITER/fmha_fwd_hd128_bf16_rtna`、`AITER/fmha_fwd_hd128_bf16_rtna_group` |
| `fa2-forward-ck` | `CK/FmhaFwdKernel` |
| `fa2-backward-varlen` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group` |
| `fa2-convert`、`fa3-convert` | `CK/FmhaBwdConvertQGradKernel` |
| `fa3-heads-delta-gfx950`、`fa3-heads-delta-gfx942` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group` |
| `fa3-heads-backward-gfx950` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv` |
| `fa3-heads-backward-gfx942` | `AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `fa3-fp8-gfx950` | `AITER/fmha_fwd_hd128_fp8_gfx950`、`AITER/fmha_fwd_hd128_fp8_group_gfx950` |
| `fa3-fp8-gfx942` | `AITER/fmha_fwd_hd128_fp8`、`AITER/fmha_fwd_hd128_fp8_group` |
