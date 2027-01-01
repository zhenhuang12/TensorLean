# 累加区与 LSE、Delta 的布局

状态由 `python3 scripts/lint/differences.py` 显示。涉及 49 个 Goal，首批 Triton 证书和 gfx950 `dq_convert` 的证书已有范围内的证明，其余尚未开始。

本页有两件事请你审批。

1. **前向 LSE**：kernel 的输出位置与 PTX 不同，无法直接写成 PTX 布局的启动被排除。
2. **反向的中间量**：Delta（`dO · O`）和 dQ 累加区只在反向的几个 kernel 之间传递，AMD 用自己的布局。审批后，Lean 命题只改变它们的存放位置，数值、无竞争、终止、访存范围和内存保护仍须在全部启动上证明。

位置和范围的 Lean 定义是 [LayoutServed.lean](../../../specs/AMDGPU/Shared/LayoutServed.lean)。合并 kernel 的 LSE 布局写在 [combine.md](combine.md)。累加区的比例因子（累加前还是转换时乘 `c`）和分片写在 [dq-scale.md](dq-scale.md)，该页只覆盖首批 Triton 反向和 gfx950 `dq_convert` 的证书。汇编和 CK 反向的比例与分片见 [backward-accumulator.md](backward-accumulator.md)，清零由谁完成见 [backward-host-steps.md](backward-host-steps.md)。

## 前向 LSE

### PTX 要求

[flash_fwd_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L299) 和单分片的 [flash_fwd_splitkv_kernel](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L812) 按两个标志选择布局，`start` 为 `cu_seqlens_q[b]`：

| 标志 | 序列 `b`、头 `h`、行 `i` 的位置 |
| --- | --- |
| `seqlenq_ngroups_swapped = 1` | `(h * seqlen_q + i) * B + b` |
| `unpadded_lse = 1` | `h * total_q + start + i` |
| 两者都为 0 | `(b * H + h) * seqlen_q + i` |

多分片的 `flash_fwd_splitkv_kernel` 的每片 LSE 总是按最后一种排列，O 同理（[812–828](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L812)）。

`unpadded_lse = 0` 时，[FA2 前向规格](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L251)仍允许给出 `cu_seqlens_q`、`cu_seqlens_k`、`leftpad_k` 和 `seqused_k`。分片前向的 `cu_seqlens_q` 只能和 `unpadded_lse = 1` 一起给出（[663](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L663)）。

### AMD 的实际行为

| 差异 | 影响 | 官方代码 |
| --- | --- | --- |
| LSE 相邻两行恒为相邻元素，行步长不是参数 | `seqlenq_ngroups_swapped = 1` 且 `b > 1` 的布局无法表达 | 汇编 [gfx950 153](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_fwd.cu#L153)、[gfx942 153](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_fwd.cu#L153)，CK [前向 2259–2268](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2259-L2268)、[分片 1057–1062](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L1057-L1062)。Triton `attn_fwd` 的证书对象把 `stride_lse_m` 编译为 1，[gfx950 1315](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1315)、[gfx942 1448](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py#L1448) |
| 用数组给出序列起点时（变长模式），LSE 写到 `h * 头步长 + start` | `b > 1` 且两个标志都为 0 时，位置与 PTX 不同 | 汇编宿主 [gfx950 71–79](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_varlen_fwd.cu#L71-L79)、[gfx942 71–79](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_varlen_fwd.cu#L71-L79)，CK [前向 2765–2767](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2765-L2767)、[分片 693–694](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L693-L694) |
| 定长模式不接受逐序列起点。汇编定长模式也不接受逐序列长度，CK 定长模式可以给长度 | 决定上一行影响哪些数组 | 汇编 [gfx950 154–155](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_fwd.cu#L154-L155)、[gfx942 154–155](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_fwd.cu#L154-L155)，CK [前向 2830–2847](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2830-L2847)、[分片 749–752](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L749-L752) |

官方宿主遇到可以交换的输入时，自行转置 Q 和 O，再把连续的 LSE 重新解释形状（AITER [gfx950 312–320](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_fwd.cu#L312-L320)、[gfx942 312–320](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_fwd.cu#L312-L320)，FlashAttention [358–363](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L358-L363)）。这样启动的 kernel 收到的不是 PTX 交换后的布局，因此不缩小被排除的范围。

`b ≤ 1` 的启动没有差异。PTX 的三种位置此时都是一个头内连续的行，宿主可以直接移动指针（推断）。

## 反向的中间量

### PTX 要求

- **FA2 的 Delta**：行数取整到 128 的倍数，变长时相邻序列间另有 128 行间隔，[193–197](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L193)、[499–503](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L499)。
- **FA2 的累加区**：行优先于头，一个块内按 PTX 矩阵乘指令的寄存器顺序排列，[dqAccumRow、dqAccumCol](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L42)、[507–512](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L507)、[668–673](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L668)。
- **FA3**：累加区按行块、warpgroup 和寄存器顺序排列，[主 kernel](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L152)、[转换](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_postprocess_kernel.lean#L60)。预处理清零的累加区是 `b`、`h`、行、列的顺序，行数取整，[预处理](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean#L116)。主 kernel 的 LSE 与 Delta 用参数中的步长，[142](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L142)。

### AMD 的实际行为

行数不取整，序列间没有间隔，列数为 `d` 或取整到 128。下表中 `total_q` 为全部序列的行数，`start` 为序列的首行。

| 中间量 | 定长 | 变长 | 官方代码 |
| --- | --- | --- | --- |
| AITER 的 Delta，与 LSE 相同 | `(b * H + h) * Lq + i` | `h * total_q + start + i` | 布局注释 [gfx950 定长 218–219](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/include/mha_bwd.h#L218-L219)、[变长 243–244](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/include/mha_bwd.h#L243-L244)、[gfx942 定长 214–215](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/include/mha_bwd.h#L214-L215)、[变长 239–240](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/include/mha_bwd.h#L239-L240)，步长 [gfx950 `odo` 489–491](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L489-L491)、[gfx942 `odo` 85–87](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L85-L87) |
| AITER 的累加区 | 上一行乘 `d`，再加列号 | 同左 | 布局注释 [gfx950 508–512](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L508-L512)、[gfx942 599–603](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L599-L603)，分配 [gfx950 577–595](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L577-L595)、[gfx942 610–628](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L610-L628) |
| CK 的累加区 | `((b * H + h) * 分片数 + s) * Lq + i` 行，每行 `d` 或取整到 128 列 | 序列起点由宿主给出，序列内同左 | [转换 3073–3102](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L3073-L3102)、[主 kernel 2000–2024](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L2000-L2024) |

- `dqdkdv` 对 LSE 和 Delta 使用同一个由 `Lq` 和头数算出的偏移，没有另外的步长参数（反汇编，地址见 [offsets.md](offsets.md)）。`odo` 有自己的 Delta 步长参数。因此单独的 `odo` 可以在定长时把 Delta 写到 PTX 的位置，但 `dqdkdv` 读不到（推断）。
- `fa2-dot-keep` 的证书用 AITER Triton 的 `_bwd_preprocess`。宿主默认分配不取整的 Delta，位置与上表相同（定长 [gfx950 284–286](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L284-L286)、[gfx942 283–285](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L283-L285)，变长 [gfx950 628](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L628)、[gfx942 627](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L627)）。
- 首批两份 `_bwd_preprocess` 证书只服务定长，Delta 在 `(b * H + h) * L + i`。PTX 为 `(b * H + h) * roundUp(L, 128) + i`。`L` 是 128 的倍数时两者相同。变长由其他证书承接，AMD 为 `h * total_q + start + i`，PTX 为 `h * (total_q + 128 * B) + start + 128 * b + i`。
- 登记用的命题还要求 Delta 恰好分配并与输入分离，见 [bwd-preprocess-launch.md](bwd-preprocess-launch.md)。首批两份证书另有一组直接以 kernel 参数为前提的命题，Delta 的位置取自两个步长参数，不限于 `rowPlace`。
- **dQ 累加区在 `fa2-dot-keep` 中**：PTX 的 kernel 收到累加区的指针，规格要求它的值保持不变。AMD 的 `_bwd_preprocess` 没有这个参数。「保持不变」由内存保护推出：任何与活动 Delta 元素不相交的区间都保持初值。累加区与 Delta 重叠时没有这一结论。
- Triton `bwd_kernel_fused_noncausal` 没有累加区，LSE 和 Delta 的位置由步长参数给出，不限于 `rowPlace`。证书接受任意非负且被 16 整除的 batch 步长和头步长（`StepsServed`）。定长且 `Lq` 被 16 整除时，PTX 的两个位置（[493–503](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L493)）都满足这个条件，由 `stepsServed_of_rows` 证明，所以这个 kernel 在证书的形状内没有位置上的差异。Triton `attn_fwd` 的证书只覆盖定长，另见 [forward-fixed-shape.md](forward-fixed-shape.md)。
- gfx950 的 `a16` 对象使用 16 位累加区，行数取整到 16，每行 128 列，之后由 `dq_shuffle` 转换。`accumPlace` 没有描述它的元素顺序，见 [accumulator-order.md](accumulator-order.md)。
- FA3 预处理的 Delta 步长是任意参数，`odo` 可以直接表达，所以该范围只涉及累加区。
- 定长且 `Lq` 是 128 的倍数时，FA2 的 Delta 位置与 PTX 相同。累加区的位置在任何长度上都不同。
- F2-8 与 F3-5 的推荐实现是 CK，gfx950 的 F2-8 首批证书用的是 AITER 汇编 `dq_convert`。F2-9 与 F3-6 非确定性行的推荐实现是 AITER 汇编。两者的累加区在变长时不同，AITER 先排头后排序列，CK 先排序列后排头。命题按各 kernel 自己的布局写，不能把这两个证明直接拼成一次反向。

## 实测

| 内容 | 结果 |
| --- | --- |
| gfx942，变长前向用数组给出序列起点 0、300、450，长度 200、100、300 | 汇编和 CK 的 LSE 都在 `h * total_q + start`，相对误差不超过 5.3e-8。按 PTX 两个标志都为 0 的位置读取，除第 1 条序列的首个头外都不是正确值。第 3 条序列的位置没有核对 |
| 同上，3 条等长序列，每条 256 行 | 3 条都在 `h * total_q + start` |
| gfx942，AITER 反向 Delta 与参考比较 | 按 AITER 布局读取，相对误差 6.0e-8 至 6.7e-8 |
| 分片前向的变长 LSE 位置，交换布局，gfx950 的上述用例 | 没有实测，由源码得出 |

命令和数据见 [routes.md](../evidence/routes.md#偏移布局与参数的实测)。

## 各 Goal 的范围

除标明架构的行外，gfx950 与 gfx942 相同。前向的定义在 `AMDGPU.Shared.Flash2` 下，中间量的位置在 `AMDGPU.Shared.Workspace` 下。

| 范围 | Goal | 定义 | 排除 |
| --- | --- | --- | --- |
| `fa2-forward-even` | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44` | `LogSumServed asmArrays` | 交换布局且 `b > 1` |
| `fa2-forward-asm-varlen` | `e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3` | `LogSumServed asmArrays` | 交换布局且 `b > 1`。`b > 1`、`unpadded_lse = 0` 且给出 `cu_seqlens_q`、`cu_seqlens_k`、`leftpad_k`、`seqused_k` 之一 |
| `fa2-forward-ck` | `d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | `LogSumServed ckArrays` | 同上，`seqused_k` 除外 |
| `fa2-splits` | `fd22aafdb1`、`sm100_52e23ef9e4` | `SplitServed (splitArrays env)` | `b > 1` 且给出 `cu_seqlens_q`、`leftpad_k` 或累计形式的 `cu_seqlens_k` |
| `fa2-one-split` | `sm100_72990c81bf`、`sm90_48a997bdd5` | `LogSumServed (splitArrays env)` | 交换布局且 `b > 1`。`b > 1`、`unpadded_lse = 0` 且给出 `leftpad_k` 或累计形式的 `cu_seqlens_k` |
| `fa2-dot-clear` | `sm100_c606f5f821`、`sm100_eb7de73db1`、`sm90_73490b0a0e`、`sm90_82bb0af90f` | `rowPlace`、`accumPlace` | PTX 的存放位置 |
| `fa2-dot-keep` | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | `rowPlace` | PTX 的存放位置 |
| `fa2-backward` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `rowPlace`、`accumPlace` | PTX 的存放位置 |
| `fa2-backward-fused` | 同上 8 个 | `StepsServed` | 步长为负，或不被 16 整除 |
| `fa2-convert`，CK | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `splitAccumPlace` | PTX 的存放位置 |
| `fa2-convert-gfx950`，gfx950 的 `dq_convert` | 同上 4 个 | `accumPlace` | PTX 的存放位置 |
| `fa3-preprocess` | `e518ceb6a5`、`sm90_86c56b7081` | `accumPlace` | PTX 的存放位置 |
| `fa3-backward-asm` | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `rowPlace`、`accumPlace` | PTX 的存放位置 |
| `fa3-backward-ck` | `e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e` | `rowPlace`、`splitAccumPlace` | PTX 的存放位置 |
| `fa3-convert` | `f3c61f769c`、`sm90_10e19f702e`、`sm90_62eda604ba` | `splitAccumPlace` | PTX 的存放位置 |

- `flash_fwd_splitkv_kernel` 的另外 4 个 Goal（`sm100_834ddf47d7`、`sm90_32797a3e78`、`sm100_d50681e4d7`、`sm90_099a264c7d`）要求定长、整块长度，且不能交换，没有本页的差异。
- `FlashAttnFwdSm90` 的 LSE 步长由规格固定为连续排列（[443–445](../../../specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean#L443)），与汇编 kernel 相同，没有本页的差异。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-forward-even`、`fa2-forward-asm-varlen` | `AITER/fmha_fwd_hd128_bf16`、`AITER/fmha_fwd_hd128_bf16_group`、`AITER/fmha_fwd_hd128_bf16_rtna`、`AITER/fmha_fwd_hd128_bf16_rtna_group`、`AITER/attn_fwd` |
| `fa2-forward-ck` | `CK/FmhaFwdKernel`、`AITER/attn_fwd` |
| `fa2-splits`、`fa2-one-split` | `CK/FmhaFwdSplitKVKernel` |
| `fa2-dot-clear`、`fa3-preprocess` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group` |
| `fa2-dot-keep` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group`、`AITER/_bwd_preprocess` |
| `fa2-backward` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group` |
| `fa2-backward-fused` | `AITER/bwd_kernel_fused_noncausal` |
| `fa2-convert`、`fa3-convert` | `CK/FmhaBwdConvertQGradKernel` |
| `fa2-convert-gfx950` | `AITER/fmha_bwd_hd128_dq_convert_bf16` |
| `fa3-backward-asm` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `fa3-backward-ck` | `CK/FmhaBwdDQDKDVKernel` |
