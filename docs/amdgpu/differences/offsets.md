# 32 位偏移

状态由 `python3 scripts/lint/differences.py` 显示。涉及 54 个 Goal，AMD 侧按本范围的证明尚未开始。合并 kernel 的偏移写在 [combine.md](combine.md)，本页不重复。AITER 的 Triton kernel 以每块存储的大小为界，也不在本页。

请你审批的是范围：后续只在偏移不超过下面界限的启动上，尝试证明 AMD kernel 满足 PTX 规格。批准后仍可能证不出来。超出界限的启动属于 PTX 规格，AMD 官方 kernel 会读写错误的地址。范围的 Lean 定义是 [OffsetsServed.lean](../../../specs/AMDGPU/Shared/OffsetsServed.lean)。条件都是充分条件，有些比 kernel 实际需要的略严。

本页只处理偏移。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## PTX 要求

PTX 规格的步长是整数变量，偏移按 64 位地址计算，没有 32 位上限。例如 [前向的 Q、K、V 布局](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L105)、[反向的 LSE 与 Delta 布局](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L491)。规格要求 FA2 前向的步长不为负（[225](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean#L225)）。

## AMD 的实际行为

### AITER 汇编 kernel

宿主把步长截成 32 位字节数传入（[gfx950 前向 131–153](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_fwd.cu#L131-L153)、[gfx942 前向 131–153](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_fwd.cu#L131-L153)、[gfx950 反向 480–496](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L480-L496)、[gfx942 `odo` 79–91](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L79-L91)、[gfx942 `dqdkdv` 655–668](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L655-L668)），没有检查范围。官方对头维度 192 的前向会检查每头的 KV 字节数，达到 2^32 时改走 CK（[gfx950 31–41](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L31-L41)、[gfx942 1938–1939](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/mha.py#L1938-L1939)），对本页的头维度 128 没有这项检查。

下表由反汇编得出。「回绕」指超过 2^32 字节后从 0 重新计数。

| 对象 | 只有 32 位的部分 | 代码地址 |
| --- | --- | --- |
| 前向 bf16 `fmha_fwd_hd128_bf16`，两架构 | Q、K、V、O 的序列偏移有 48 位，头偏移有 32 位，两者低 32 位相加的进位被丢弃。LSE 的序列偏移加头偏移共 32 位 | gfx950 `f82d0f58029a` 3544–35DC，gfx942 `5a82037e8a11` 3588–3620 |
| 同上，变长 | 同上 | gfx950 `c64e27c2a14a` 35C4–3654，gfx942 `f8d7e1dfc530` 3608–3698 |
| 前向 FP8 `fmha_fwd_hd128_fp8`，gfx942 | 同 bf16。descale 的偏移也是 32 位 | `7bffc09e0fea` 3DB0–3E98 |
| 前向 FP8，gfx950 | K、V 的序列偏移和头偏移各 32 位，Q、O、LSE 的两者之和 32 位 | `346fa7479ec2` 3E14–3E88 |
| `odo`，gfx942 | O、dO、Delta 的全部偏移之和 32 位 | `5561f3959987` 2518–25A4，变长 `fdd909ba09f6` 2548–25D4 |
| `odo`，gfx950 | O、dO 为 64 位。Delta 的头偏移加块偏移 32 位 | `9309b9646b05` 2518–260C，变长 `2c38f1ae45af` 2548–263C |
| `dqdkdv`，两架构 | Q、dO 的头偏移 32 位，K、V、dK、dV 的头偏移加块偏移 32 位，序列偏移 48 位并正确进位。LSE 与 Delta 共用一个 32 位偏移，累加区的偏移由它乘 `d` 得出 | gfx950 `272de21c098a` 4218–4534，gfx942 `e51047868e16` 4130–4478 |

每个缓冲区描述符的 `num_records` 也是 32 位，因此一个序列和头内的行偏移同样不能达到 2^32 字节。`dqdkdv` 一行的地址来自两个 `a32` 定长对象。`a16`、变长和因果对象的地址代码没有逐项核对，本页对它们采用同样的条件，这一点是推断。

界限在 gfx942 的 `odo` 上最容易达到。例如 32 个头、`Lq` = 8192、`d` = 128 的 bf16 输出，每条序列占 2^26 字节，第 65 条序列就从 2^32 字节处开始。LSE 在 `b * h * Lq` 达到 2^30 时超出界限。

### Composable Kernel

`index_t` 是 `int32_t`（[integer.hpp 12](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/core/numeric/integer.hpp#L12)），视图内的偏移默认用它计算（[tensor_view.hpp 53–64](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/core/tensor/tensor_view.hpp#L53-L64)）。本页涉及的 kernel 都没有启用 64 位视图。

| kernel | 64 位的部分 | `int32_t` 的部分 |
| --- | --- | --- |
| `FmhaFwdKernel` | 序列偏移和头偏移（[2744–2767](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2744-L2767)、[定长 2815–2822](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L2815-L2822)） | 各步长（[316–324](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_kernel.hpp#L316-L324)），行偏移 |
| `FmhaFwdSplitKVKernel` | 同上（[738–742](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L738-L742)） | 同上，分片序号乘分片步长（[O 774](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L774)、[LSE 1035](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L1035)），页表的序列偏移（[页表 923–925](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L923-L925)） |
| `FmhaBwdConvertQGradKernel` | 序列偏移和头偏移（[3018–3102](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L3018-L3102)） | dQ 的步长，一个头内全部分片的偏移（[3114–3131](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L3114-L3131)） |
| `FmhaBwdDQDKDVKernel` | 序列偏移（[定长 1849–1866](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L1849-L1866)），分片偏移（[累加区 2000–2024](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp#L2000-L2024)） | 各步长，行偏移 |

「视图内偏移会溢出」由源码类型得出，未实测。

## 实测

主机为 MI300X（gfx942），参考值用 float64 独立计算，命令与数据见 [routes.md](../evidence/routes.md#偏移布局与参数的实测)。

| 用例 | 结果 |
| --- | --- |
| 前向，129 条序列、128 头、65536 行，第 129 条的 LSE 从 2^32 字节处开始 | 该条的 8388608 个 LSE 全部没有写出，第 1 条的 LSE 被它的值覆盖。抽查的第 2、128 条正确 |
| 前向，K 的第 5 条序列从 4294966784 字节处开始，头步长 256 字节 | 头 0、1 正确。头 2、3 的 LSE 相对误差为 1.5e-2、1.9e-2，正常为 5e-8 |
| gfx942 `odo`，O 或 dO 的第 5 条序列从 2^32 字节处开始 | Delta 的相对误差为 1.36、1.40。O 的情形中，结果等于用第 1 条序列的 O 算出的值。第 4 条序列从 3221225472 字节处开始，结果正确 |
| `dq_convert`，两条序列相隔 2^32 字节 | 有对真实程序的反例证明，见 [dq-convert.md](../evidence/dq-convert.md#地址上限)。gfx950 的 F2-8 证书使用该 kernel，范围见 [dq-convert-range.md](dq-convert-range.md)。本页只涉及 CK 的转换 kernel |
| gfx950 的任何边界，`dqdkdv` 的边界，CK 的 2^31 溢出 | 没有实测 |

## 各 Goal 的范围

表中「定义」指 [OffsetsServed.lean](../../../specs/AMDGPU/Shared/OffsetsServed.lean) 中 `AMDGPU.Shared` 下的名字。每个范围排除不满足定义的全部启动。

| 范围 | 架构 | 实现 | Goal | 定义 |
| --- | --- | --- | --- | --- |
| `fa2-forward-asm` | 两者 | 汇编前向 | `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`、`e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3` | `Flash2.AsmForwardOffsets` |
| `fa2-forward-ck` | 两者 | `FmhaFwdKernel` | `d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f` | `Flash2.CkForwardOffsets` |
| `fa2-split` | 两者 | `FmhaFwdSplitKVKernel` | `fd22aafdb1`、`sm100_52e23ef9e4`、`sm100_834ddf47d7`、`sm90_32797a3e78`、`sm100_72990c81bf`、`sm90_48a997bdd5`、`sm100_d50681e4d7`、`sm90_099a264c7d` | `Flash2.CkSplitOffsets` |
| `fa2-dot-gfx950` | gfx950 | `odo` | `sm100_c606f5f821`、`sm100_eb7de73db1`、`sm90_73490b0a0e`、`sm90_82bb0af90f`、`d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` | `Flash2.DotOffsetsGfx950` |
| `fa2-dot-gfx942` | gfx942 | `odo` | 同上 8 个 | `Flash2.DotOffsetsGfx942` |
| `fa2-backward` | 两者 | `dqdkdv` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `Flash2.BackwardOffsets` |
| `fa2-convert` | 两者 | `FmhaBwdConvertQGradKernel` | `sm100_34d799a439`、`sm100_92dafa3090`、`sm90_0a3cf1ea0b`、`sm90_8a6783f887` | `Flash2.ConvertOffsets` |
| `fa3-dot-gfx950` | gfx950 | `odo` | `e518ceb6a5`、`sm90_86c56b7081` | `Flash3.DotOffsetsGfx950` |
| `fa3-dot-gfx942` | gfx942 | `odo` | 同上 2 个 | `Flash3.DotOffsetsGfx942` |
| `fa3-backward-asm` | 两者 | `dqdkdv` | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `Flash3.BackwardOffsets` |
| `fa3-backward-ck` | 两者 | `FmhaBwdDQDKDVKernel` | `e671f468a0`、`sm90_0b2555204f`、`sm90_0fb4469546`、`sm90_4a765dea3e` | `Flash3.CkBackwardOffsets` |
| `fa3-convert` | 两者 | `FmhaBwdConvertQGradKernel` | `f3c61f769c`、`sm90_10e19f702e`、`sm90_62eda604ba` | `Flash3.ConvertOffsets` |
| `fa3-fp8-gfx950` | gfx950 | 汇编 FP8 前向 | `sm90_8a3789d9a6` | `Flash3.Fp8OffsetsGfx950` |
| `fa3-fp8-gfx942` | gfx942 | 汇编 FP8 前向 | 同上 1 个 | `Flash3.Fp8OffsetsGfx942` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-forward-asm` | `AITER/fmha_fwd_hd128_bf16`、`AITER/fmha_fwd_hd128_bf16_group`、`AITER/fmha_fwd_hd128_bf16_rtna`、`AITER/fmha_fwd_hd128_bf16_rtna_group` |
| `fa2-forward-ck` | `CK/FmhaFwdKernel` |
| `fa2-split` | `CK/FmhaFwdSplitKVKernel` |
| `fa2-dot-gfx950`、`fa2-dot-gfx942`、`fa3-dot-gfx950`、`fa3-dot-gfx942` | `AITER/fmha_bwd_hd128_odo_bf16`、`AITER/fmha_bwd_hd128_odo_bf16_group` |
| `fa2-backward` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group` |
| `fa2-convert`、`fa3-convert` | `CK/FmhaBwdConvertQGradKernel` |
| `fa3-backward-asm` | `AITER/fmha_bwd_hd128_bf16_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group`、`AITER/fmha_bwd_hd128_bf16_a32_rtna_pssk_group`、`AITER/fmha_bwd_hd128_bf16_causal_br_a32_rtna_psskddv` |
| `fa3-backward-ck` | `CK/FmhaBwdDQDKDVKernel` |
| `fa3-fp8-gfx950` | `AITER/fmha_fwd_hd128_fp8_gfx950`、`AITER/fmha_fwd_hd128_fp8_group_gfx950` |
| `fa3-fp8-gfx942` | `AITER/fmha_fwd_hd128_fp8`、`AITER/fmha_fwd_hd128_fp8_group` |
