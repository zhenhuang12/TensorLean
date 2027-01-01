# FA2、FA3 的 AMD 官方路线对比

本页比较 F2-1、F2-3、F2-5 至 F2-9、F3-1、F3-2、F3-4 至 F3-7 的官方实现，并为每组推荐与 PTX 命题差异最少的一条。组的定义见 [dispatch-map.md](dispatch-map.md#实例归组)。

**每条路线都与 PTX 命题不同，状态均为「差异，待用户决定」。** 本页没有把任何一行改为 `pass`，[coverage.tsv](../coverage.tsv) 未改。标有「推断」的内容没有用实测或证明确认。

## 推荐

| 组 | 推荐路线 | 仍有的差异（编号见「差异清单」） | 每个架构的代码对象 | 全长度通用证明 |
| --- | --- | --- | --- | --- |
| F2-1，`Is_even_MN = 1` 的 4 行 | AITER ASM `fmha_fwd_hd128_bf16` | L2、N3、A1、P | 1 | 可行，缺 S1、S2 |
| F2-1，变长且 `d = 128` 的 4 行 | 同上，加 `_group` 对象 | L1、L2、L3、N3、A1、P | 2 | 同上 |
| F2-1，`d ≤ 128` 的 4 行 | CK `FmhaFwdKernel` | L1、L2、L3、A2、P | gfx942 6，gfx950 18 | 可行，缺 S1、S3 |
| F2-3，`Split = true` 的 4 行 | CK `FmhaFwdSplitKVKernel` | K1、K2、L2、L3、A2、P | 至多 12 | 可行，缺 S3 |
| F2-3，`Split = false` 的 4 行 | 同上，1 个分片，接 combine | K3、L1、L2、L3、A2、P | 至多 12，加 combine | 可行，缺 S3、S4 |
| F2-5、F3-1、F3-2 | CK `FmhaFwdSplitKVCombineKernel` | 见 [combine.md](../differences/combine.md) | 定长 5，变长 5，FP16 另算 | 可行，缺 S3、S4 |
| F2-6 | ASM `odo`，清零用 CK `DqAccPrezeroKernel` | Z1、C3、N2、A1、P | 2，另加清零对象 1 | `odo` 现实，清零缺 S3 |
| F2-7 | ASM `odo` | C3、N2、A1、P | 2 | 现实 |
| F2-8 | CK `FmhaBwdConvertQGradKernel` | C1、C2、A2 | 3 | 可行，缺 S3、S4 |
| F2-9 | ASM `dqdkdv`，32 位原子加 | C1、C2、C3、N1、N2、A1、P | gfx942 4，gfx950 3 | 可行但最难，缺 S1、S2、S5 |
| F3-4 | ASM `odo` | O1、O2、O3、Z1、N2、A1、P | 1 | 现实，差异不因此减少 |
| F3-5 | CK `FmhaBwdConvertQGradKernel` | C1、C2、A2 | 3 | 可行，缺 S3、S4 |
| F3-6，非确定性 4 行 | ASM `dqdkdv`，因果用 `causal_br` | C1、C2、G1、N2、A1、P | gfx942 3（因果 1，非因果 2），gfx950 4（因果与非因果各 `a32`、`a16`） | 同 F2-9 |
| F3-6，确定性 4 行 | CK `FmhaBwdDQDKDVKernel` | C1、C2、D1、G1、A2、P | 至少 2，按填充和转置变体增加 | 目前不现实，缺 S3 至 S6 |
| F3-7 | ASM `fmha_fwd_hd128_fp8` | F1、F2、F3、N3、A1、P | gfx950 1，gfx942 2（MI300、MI308） | 可行，缺 S1、S2、S7 |

Triton 路线没有入选。长度、头数和部分 stride 是编译期常量，每个形状一个代码对象，有限份证书不能覆盖 PTX 的全部长度。

推荐中有三处按差异数选择，但代价较高或结果接近：

- **F2-8、F3-5**：CK 比 ASM `dq_convert` 少几类被排除的输入：定长 `Lq ≤ 16`、`d ≤ 64`（gfx950）和 32 位步长，F2-8 另有 `Nsplit > 1`。ASM 的 gfx950 定长对象已有完整证明，gfx942 固定版本的 ASM 对象有缺等待反例。选 CK 需要重新证明。
- **F2-9**：ASM 和 CK 的差异数接近。CK 接受确定性调用和任意短的定长输入，但它的分片内容与 PTX 不同，宿主按 CU 数分配任务。CK 非确定性对象尚未采集。推荐 ASM，确定性输入若要覆盖，只能另加 CK。
- **F2-1**：三类实例为 `Is_even_MN = 1` 的 `b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44`，变长且 `d = 128` 的 `e222ebdbde`、`sm100_1baba86277`、`sm100_ae8a308958`、`sm90_7a73229ae3`，`d ≤ 128` 的 `d2d2148642`、`sm100_025ad74804`、`sm100_ed948d0176`、`sm90_420008ed0f`。对全部 12 行只用一条路线时，CK `FmhaFwdKernel` 也可以，对象数更多。

## 版本与口径

| 来源 | 版本 |
| --- | --- |
| AITER，gfx950 | `581579ab` |
| AITER，gfx942 | `e7d2453f` |
| FlashAttention CK 后端 | `928cdea0`，CK `6ea412f8` |
| 代码对象 | [captures-gfx950.zip](captures-gfx950.zip)、[captures-gfx942.zip](captures-gfx942.zip)、[captures-gfx942-dq.zip](captures-gfx942-dq.zip) |

- 行号未注明版本时写作 gfx950 / gfx942。`mha.py` 为 `aiter/ops/mha.py`。
- 大小写作「指令数 / 代码字节 / 回跳数」。指令由 LLVM 18 `llvm-objdump` 反汇编后计数。Triton 对象的指令数含约 320 至 420 条尾部填充。
- LDS 和 kernarg 大小取自元数据的 `.group_segment_fixed_size`、`.kernarg_segment_size`。
- FP8 ASM 和未采集变体的二进制取自 AITER `e7d2453f` 的 `hsa/` 目录，gfx950 的 `fwd_hd128_fp8` 与 `581579ab` 相同，其余没有核对。该目录中 gfx950 的前向 BF16 对象与采集件相同，反向 `a32_psskddv` 不同。

## 差异清单

| 编号 | 内容 | 涉及路线 |
| --- | --- | --- |
| L1 | 没有可见 key 的行，PTX 写 LSE `+∞`，ASM 和 CK 写 `-∞`，Triton 写 `0` 或 `-∞`。O 都是 0。只有长度可以为 0 的实例会遇到 | 前向 |
| L2 | `seqlenq_ngroups_swapped = 1` 且 `b > 1` 的 LSE 布局，kernel 的 LSE 行步长恒为 1，无法直接写出 | 前向、splitkv、combine、fp8 |
| L3 | `leftpad_k`、`seqused_k` 没有同名参数。AITER 变长入口用 `cu_seqlens_*` 给实际长度，`cu_seqlens_*_padded` 给物理起点，可以表达这两个参数，已在 gfx942 上实测。起点以行为单位，K 与 V 共用，`b > 1` 且 `unpadded_lse = 0` 时 LSE 的位置与 PTX 不同，范围见 [layout.md](../differences/layout.md) 和 [parameters.md](../differences/parameters.md)。F3-5 的 `seqused` 在 CK 变长模式有 `seqlen_q_ptr` 参数，不是差异 | 前向、splitkv |
| A1 | ASM 用 32 位计算头偏移、块偏移、LSE 与 Delta 的 batch 偏移。对应字节数达到 `2^32` 时回绕。各对象的具体位宽不同，见 [offsets.md](../differences/offsets.md)。指针高 16 位被清除 | 全部 ASM |
| A2 | CK 的步长和视图内偏移为 `int32_t`，达到 `2^31` 个元素时溢出。batch 偏移为 64 位 | 全部 CK |
| K1 | splitkv 的分片边界不同。PTX 以缓存行数 `Cap` 为总长，片宽为 `ceil(ceil(Cap / kBlockN) / n) * kBlockN`。CK 以该序列的实际长度为总长，片宽为 `max(1, ceil(seqlen_k / n))`。逐片的 O 和 LSE 不同，合并后相同 | F2-3 |
| K3 | `Split = false` 时 PTX 的一个 kernel 直接写 bf16 的 O。CK 由 splitkv 写 fp32 的分片结果，再由 combine 写 bf16，命题要改为两个 kernel 的组合 | F2-3 |
| K2 | FlashAttention 入口只接受 1 至 8 个分片，PTX 允许到 128。更多分片只能从 CK 示例入口或 AITER `bd6c17ec` 启动 | F2-3 |
| Z1 | 首个反向 kernel 不清零累加区。AITER 由宿主清零，CK 仅在变长确定性调用启动 `DqAccPrezeroKernel` | F2-6、F3-4 |
| C1 | 累加区的比例不同。PTX 累加 `dQ / c`，由 `convert_dq` 乘 `c`。AMD 在累加前已乘 `c`，转换 kernel 没有比例参数 | F2-8、F2-9、F3-5、F3-6 |
| C2 | 累加区布局不同。PTX 按 WGMMA 顺序排列，长度取整，变长序列间有 128 行填充。ASM 为 `(b, h, Lq, d)` 或 `(h, total_q, d)`，CK 为 `[h, nsplits, Lq, d]` | 同上 |
| C3 | Delta 的布局不同。PTX 的行数按 `seqlen_q_rounded` 取整，变长序列间有 128 行填充。ASM 连续排列 | F2-6、F2-7、F2-9 |
| N1 | `deterministic` 且 `Nsplit > 1` 不由 ASM 执行 | F2-9 |
| N2 | 定长 `Lq ≤ 16` 改走 CK。gfx950 定长 `Lk ≤ 256` 改用 16 位累加区的 `a16` 对象。变长入口没有这两个条件，行连续的等长批次可从变长入口启动（**推断**） | ASM 反向各组 |
| N3 | 定长 `Lq ≤ 128` 时，公开入口 `mha.py` 2470 / 2184 改走 CK。汇编对象本身没有这个限制，也可以从绑定函数 `fmha_v3_fwd` 启动 | F2-1 的汇编路线、F3-7 |
| D1 | CK 的分片数由 CU 数和任务数决定，key 块到分片的映射与 PTX 不同。各分片之和相同 | F2-9、F3-6 |
| G1 | `b2656a37e7`、`sm90_0b2555204f`、`sm90_4a765dea3e`、`sm90_56970d1c5e` 把 fp32 的 `dk_accum`、`dv_accum` 按 KV 头累加。ASM 和 CK 按查询头写 bf16，由宿主求和。另外 4 行不受影响 | F3-6 |
| O1 | PTX 另写 log2 的 LSE：除以 `ln 2`，`-∞` 改为 0。官方 AMD 反向直接使用自然对数 LSE，没有对应输出 | F3-4 |
| O2 | PTX 在取整的末尾行写 Delta 0、LSE `+∞`。AMD 只写实际行 | F3-4 |
| O3 | PTX 清零 `dq_semaphore`。AMD 没有该对象 | F3-4 |
| F1 | P 在 kernel 内量化为 FP8，误差界需要按 FP8 的舍入重新核对。PTX 的 O 容差为 `.scaled 9e-2 1e-5`，LSE 为 `.allclose 3e-2 1.3e-6` | F3-7 |
| F2 | descale：gfx942 按步长读取 `(B, Hk)` 逐头数组，任意步长可用，已实测。gfx950 的定长和变长对象只读每个指针的第一个值，不同的值会用错缩放（反汇编，未实测）。头数比须为 2 的幂，gfx950 至多 16。gfx942 把 FP8 解释为 `e4m3fnuz`，PTX 为 `e4m3` | F3-7 |
| F3 | 只接受 `d = d_v = 128`，没有页表和 `kv_batch_idx` 参数。PTX 允许更小的头维度、分页 KV 和逐序列的缓存行 | F3-7 |
| P | 证明需要设备前提，例如近似 `exp`、`log` 和点积的舍入，见 [device-facts.md](device-facts.md) | 全部含浮点近似的 kernel |

L2 的 `b = 1` 情形没有差异。A1 的例子：`b = 2`、128 个头、`Lq = 131072`、`d = 128` 的 bf16 dQ，batch 步长恰为 `2^32` 字节。该情形对 `dq_convert` 已有反例，见 [dq-convert.md](dq-convert.md#地址上限)。

## AITER ASM 前向

`fmha_fwd_hd128_bf16`，变长为 `_group`。

| 项 | 内容 |
| --- | --- |
| 运行时参数 | `b`、`Hq`、`Hk`、`Lq`、`Lk`、`scale`、Q/K/V/O 的行、头、批步长、`d_qk`、`d_v`、是否写 LSE、`cu_seqlens_*` 及其 padded 版本。kernarg 512 字节 |
| 编译进代码 | bf16、头维度档位 128、无掩码、query 块 256 行、key 块 32（gfx942）或 64（gfx950） |
| 启动条件 | `mha.py` 2197 / 1917，变长 3312 / 2973：无 ALiBi、bias、dropout、局部窗口和 sink，`d_q = d_v = 128`，`Hq % Hk = 0`，bf16 |
| 网格 | 定长 `(ceil(Lq / 256), Hq, b)`，变长 `(Hq, b, ceil(max Lq / 256))`，工作组 512 |
| PTX 允许但不接受的输入 | `d ≠ 128`（改走 CK `FmhaFwdKernel`）、L2、L3 的直接形式、A1 |
| 结果差异 | L1。O、有 key 行的 LSE 没有已知差异 |
| 循环 | 每个工作组一个沿 key 的循环，次数为 `Lk / 块长`，软件流水展开 2 段，有多个出口。`Lk ≤ 0` 时跳过 |
| LDS | gfx950 163840 字节，gfx942 65536 字节 |

| 对象 | gfx950 | gfx942 |
| --- | --- | --- |
| 定长 | `f82d0f58029a`，2597 / 16408 / 2 | `5a82037e8a11`，2683 / 16912 / 2 |
| 变长 | `c64e27c2a14a`，2616 / 16528 / 2 | `f8d7e1dfc530`，2702 / 17032 / 2 |

gfx950 设置 `AITER_ENABLE_FMHA_OPUS` 为非零时，定长调用可能改走 OPUS，默认不启用。

## CK 前向 `FmhaFwdKernel`

| 项 | 内容 |
| --- | --- |
| 运行时参数 | 长度、头数、步长、`scale`、`d`（8 的倍数，按填充变体至多 128）、`cu_seqlens_*` |
| 编译进代码 | 类型、tile、填充、掩码、bias、dropout、是否写 LSE |
| 启动条件 | AITER 中 ASM 条件不满足时的后备，或 FlashAttention CK 后端。变长要求 `max Lk > 0` |
| PTX 允许但不接受的输入 | L2、L3 的直接形式、A2 |
| 结果差异 | L1 |
| 循环 | 沿 key 一个主循环，次数为 `ceil(Lk / 块长)` |
| 变长对象 | gfx950 `19beeda90e8d` 1408 / 7696 / 4，LDS 26112；gfx942 `8fbf0d661ff5` 1927 / 11280 / 4，LDS 27648 |
| 对象数 | bf16、D128 档、写 LSE：gfx942 定长 4、变长 2；gfx950 定长 13、变长 5，`Lq ≤ 16、32、64` 各有小 tile |

对象数由 `fmha/generate.py` 在 CK `6ea412f8` 上的输出清点。其中一部分对给定输入不会被选中，实际需要的数目更少（推断）。

## CK 分片前向 `FmhaFwdSplitKVKernel`

| 项 | 内容 |
| --- | --- |
| 运行时参数 | 长度、头数、步长、`scale`、`num_splits`、`i_split`、逐序列的 `seqlen_k`、页表和页大小、`cache_batch_idx` |
| 编译进代码 | bf16、D128、tile 64x128、填充、是否分页、是否写 LSE |
| 启动条件 | FlashAttention `csrc/flash_attn_ck/mha_fwd_kvcache.cpp`：`1 ≤ num_splits ≤ 8`（480-481），`d ≤ 256`，页大小为 128 的倍数。1 个分片也走这条路径（526） |
| PTX 允许但不接受的输入 | K2、L2、A2。`leftpad_k` 见 L3。PTX 的页大小是 256 的倍数，都满足 128 的倍数 |
| 结果差异 | K1、K3。`Split = false` 时 L1。`Split = true` 时 PTX 的空行就是 `-∞`，与 CK 相同 |
| 循环 | 沿本片 key 的一个主循环，另有按页查找的循环 |
| 对象（FlashAttention） | gfx950 `45efe0cf10c3` 1573 / 8344 / 5，LDS 8704；gfx942 `6ac2b64bcd1a` 1787 / 9800 / 5，LDS 9216 |
| 对象数 | 写 LSE、无掩码：定长和分页各 4 种填充，变长和变长分页各 2 种，共 12 |

这 8 行都没有追加 KV，`appendkv` 不在范围内。

Triton 的 `_fwd_kernel_splitK` 不适合这组：分片数由 `get_split_k` 决定，调用方不能指定，中间结果是未归一化的累加值和 `(max, sum)`，不是 PTX 的归一化 O 和 LSE。对象为 gfx950 `a99fc13ee28f` 1224 / 6784 / 1，gfx942 `0baa41c44a6d` 1697 / 9920 / 1，长度编译进代码。

## CK 合并 `FmhaFwdSplitKVCombineKernel`

差异和逐行范围已写在 [combine.md](../differences/combine.md)，这里补充代码信息。

| 项 | 内容 |
| --- | --- |
| 运行时参数 | `Lq`、头数、`num_splits`、`d_v`、步长、变长的 `seqstart_q` |
| 编译进代码 | 分片数上界 8、16、32、64、128，类型，填充，是否写 LSE，query 块 32 行 |
| 循环 | 外层按 query 行，内层按分片数，另有按分片编号的瀑布循环 |
| FlashAttention 对象，上界 8 | gfx950 `6b267df0c2b3` 567 / 2720 / 9；gfx942 `989bec416f4b` 573 / 2764 / 9 |
| CK 示例对象 | gfx950 `1b17e4d3519d`，gfx942 `8b653c6c773d`。指令数随上界 16、32、64、128 为 634、759、1092、1646，回跳 9、15、23、39 |
| 变长对象，AITER `bd6c17ec` | gfx950 `045134fc8920` 1099 / 5800 / 23；gfx942 `c2156dd1b7ef` 1105 / 5840 / 23 |
| LDS | 4492 至 8320 字节，随上界增加 |

同一上界的内层分片循环次数至多为该上界，次数依赖运行时长度的只有外层。FP16 输出的对象没有保存，F3-1 和 F3-2 的 18 个 FP16 行需要先采集。gfx942 的原生 D64 合并 kernel 可运行 256 个分片，只支持 D64 和定长 bf16，不能替代 CK。

## 反向首个 kernel

三个实现都只计算 `Delta = Σ dO · O`，不写 `dq_accum`、log2 LSE 和信号量。

| 项 | ASM `odo` | CK `FmhaBwdOGradDotOKernel` | Triton `_bwd_preprocess` |
| --- | --- | --- | --- |
| 运行时参数 | 长度、头数、步长、`d`、变长起点 | 同左 | 步长和地址 |
| 编译进代码 | 档位 128、bf16 | 类型、填充 | 长度、头数、维度 |
| 启动条件 | 同 ASM `dqdkdv` | 同 CK `dqdkdv` | `interface_v2.py` 221 / 220，变长 552 / 551 |
| 不接受的输入 | 定长 `Lq ≤ 16`、A1 | A2 | 编译形状以外的长度 |
| 沿长度的循环 | 无 | 未细查，含 `s_getpc` 类跳转 | 无 |
| gfx950 | `9309b9646b05` 719 / 3780 / 0，变长 `2c38f1ae45af` 730 / 3828 / 0 | `73ed0b05944c` 715 / 3648 / 6 | `9367e91f005b` 473 / 2176 / 0 |
| gfx942 | `5561f3959987` 698 / 3676 / 0，变长 `fdd909ba09f6` 709 / 3724 / 0 | `53dd611e1aca` 715 / 3648 / 6 | `bcc995a5579e` 462 / 2112 / 0 |

- F2-7（`Clear = false`）只要求 Delta 正确、`dq_accum` 不变，差异最少。
- F2-6（`Clear = true`）需要清零。`DqAccPrezeroKernel` 为 gfx950 `343c2f4e1340` 238 条、gfx942 `23589d1c64f1` 236 条，回跳 3，循环次数随累加区大小变化。它只从变长确定性入口启动，与 `odo` 不在同一次官方调用中。两者拼成一条命题是否可接受，属于 Z1 的一部分。
- F3-4 在三条路线上都缺 O1、O2、O3 三项输出。官方 AMD 代码中没有找到写 log2 LSE 的反向预处理。

## dQ 转换

| 项 | ASM `dq_convert` | CK `FmhaBwdConvertQGradKernel` |
| --- | --- | --- |
| 运行时参数 | `Lq`、头数、`d`、dQ 步长、变长起点 | 同左，另有 `nsplits` |
| 编译进代码 | 单个累加区、档位、舍入方式 | 类型、填充 |
| 启动条件 | ASM `dqdkdv` 的 32 位累加分支之后 | 确定性的 CK 反向之后 |
| 不接受的输入 | `Nsplit > 1`、定长 `Lq ≤ 16`、`d ≤ 64`（gfx950）、dQ 行步长 `≥ 2^23` 字节、头或批步长 `≥ 2^32` 字节 | A2 |
| 结果差异 | C1、C2 | C1、C2 |
| 循环 | 无 | 按分片求和的循环、瀑布循环 |
| gfx950 | `39fec8ed6052` 288 / 1432 / 0，变长 `638272b55e8a` 298 / 1476 / 0 | `86146a9d7b2c` 806 / 3908 / 12 |
| gfx942 | `89093b168d14` 554 / 3224 / 0，变长 `2aea173b4ca7` 572 / 3308 / 0 | `7f3ed231fdd9` 1016 / 5208 / 12 |
| 现有证明 | gfx950 定长有完整 Goal。gfx942 定长有缺 `s_waitcnt` 的反例 | 无 |

gfx942 固定版本的两个 ASM 对象各有 16 处缺 `s_waitcnt`，AITER `bd6c17ec` 的 `16fcd694d060`、`ff585d2d5d19` 已补上。上表 CK 为变长确定性对象。

CK 的对象数按 D128 计：定长 1，变长 2。`d < 128` 的定长输入另用带 `d` 填充的变体。Triton 直接写 bf16 dQ，没有这一步。

## 反向主 kernel

### ASM `dqdkdv`

| 项 | 内容 |
| --- | --- |
| 运行时参数 | `b`、`Hq`、`Hk`、`Lq`、`Lk`、`scale`、Q/K/V/dO/dK/dV 的行、头、批步长、`d`、LSE、Delta、累加区、变长起点、掩码 `(x, y)`。kernarg 704 字节 |
| 编译进代码 | 类型、档位 128、掩码种类、累加区 16 或 32 位、舍入方式、填充、定长或变长 |
| 启动条件，gfx950 | 定长 `mha.py` 2803，变长 3668：无 ALiBi、bias、dbias、dropout、sink，`64 < d ≤ 128`、`d_q = d_v`、`d % 8 = 0`，`Hq % Hk = 0`。变长要求非确定性，定长在 `Lk ≤ 256` 的 `a16` 分支也接受确定性调用 |
| 启动条件，gfx942 | 定长 2234，变长 3288：同样的排除项，非确定性，`64 ≤ d ≤ 192`，无局部窗口 |
| 网格 | `(ceil(max Lk / 块长), Hq, b)`，块长 gfx942 192、gfx950 256。因果时 x 减半 |
| PTX 允许但不接受的输入 | N1、N2、A1。F3-6 中 `d_q ≠ d_v` 且不是 `192 / 128` 的输入 |
| 结果差异 | C1、C2，F3-6 另有 G1。dK、dV 由 kernel 按查询头写出，与 F2-9 相同，KV 头求和在宿主完成 |
| `Lk = 0` | 全部序列都为 0 时 x 维为 0，与 PTX 的 `BugDisproof` 同形。单条序列为 0 时 dQ 为 0，已实测 |
| 循环 | 每个工作组一个沿 query 的循环，步长 16 行，次数约 `Lq / 16`，展开 2 段（gfx942）或 4 段（gfx950）。因果对象多一个回跳 |
| LDS | gfx950 163840 字节，gfx942 65536 字节 |

| 对象 | gfx950 | gfx942 |
| --- | --- | --- |
| 定长，32 位累加 | `272de21c098a` 5013 / 31680 / 6，72 条原子加 | `e51047868e16` 5331 / 33748 / 4，44 条原子加 |
| 定长，16 位累加 | `56fd78b2380c` 5011 / 31680 / 6 | 默认不选 |
| 变长，`d = 128` | `a221dd425cd7` 5023 / 31724 / 6 | `d41a29cb4fcb` 4826 / 31716 / 4 |
| 因果，右下对齐 | `df0c12ca950b` 5488 / 34872 / 7（`a16`），`a32` 未采集 | `3acb44867ccb` 5722 / 35800 / 5 |
| 定长，长度相等且被 192 整除 | 同第一行 | `bf16_a32_rtna`，`de2c35a1b3ff`，实测启动，未归档 |

gfx942 的 4 个对象为上表非因果三个（第一、三、五行），加变长 `d < 128` 的 `psskddv_group`。F3-6 非确定性行有 2 个因果（`a432c8a67d`、`b2656a37e7`）和 2 个非因果（`sm90_54aefe98c6`、`sm90_56970d1c5e`）。

### CK `FmhaBwdDQDKDVKernel`

| 项 | 内容 |
| --- | --- |
| 运行时参数 | 长度、头数、步长、`d`、`nsplits`、掩码参数 |
| 编译进代码 | 类型、tile、填充、掩码、是否确定性、是否转置载入 |
| 启动条件 | FlashAttention `mha_bwd.cpp`：`b > 0`，`d % 8 = 0`，`d ≤ 256`，`Hq % Hk = 0`，行内连续。AITER 中为 ASM 不接受时的后备 |
| 网格 | `(CU 数, 1, 1)`，每个工作组循环领取多个任务 |
| PTX 允许但不接受的输入 | A2 |
| 结果差异 | C1、C2、D1，F3-6 另有 G1。FlashAttention 忽略 softcap 参数，这些实例的 softcap 为 0 |
| 循环 | 外层任务循环，次数依赖 CU 数、头数、长度；内层沿 query 循环；另有瀑布循环 |
| 对象（变长确定性） | gfx950 `343c2f4e1340` 2963 / 17312 / 13；gfx942 `23589d1c64f1` 3639 / 21252 / 14。LDS 65536，kernarg 304 |
| 对象数 | 每个「模式 × 确定性」组合：gfx942 7 个填充变体，gfx950 另加 6 个转置载入变体 |

定长确定性对象 `f0544d8367b2` 只采集了 gfx942。因果和非确定性对象没有采集。

### Triton `bwd_kernel_fused_*`

长度、头数、`scale`、分块都是编译期常量。没有累加区，dQ 直接写 bf16，dK、dV 按 KV 头求和。逐项差异见 [bwd-noncausal.md](bwd-noncausal.md#与-ptx-命题的差异)，比 ASM 多长度、头数、步长和存储大小四类被排除的输入。

| 对象 | gfx950 | gfx942 |
| --- | --- | --- |
| 非因果，定长 | `628c62471fab` 3582 / 22208 / 3 | `869899245727` 3455 / 21568 / 3 |
| 非因果，变长 | `f9788268f787` 3251 / 20032 / 3 | `65371428e127` 3577 / 22208 / 3 |
| 因果 | `37c4902432c9` 4319 / 26624 / 4 | `49b8fcad6589` 3738 / 22592 / 4 |

Triton 前向 `attn_fwd` 同理：gfx950 定长 `5cb9d681ad92` 1440 / 8384 / 1、变长 `a13f07deaca5` 2157 / 12736 / 3，gfx942 `74faf337e9ff` 2547 / 15680 / 1、变长 `eb2e80872134` 3085 / 18176 / 3。

## FP8 前向 F3-7

| 项 | ASM `fmha_fwd_hd128_fp8` | Triton `attn_fwd`（`interface_v3`） | CK |
| --- | --- | --- | --- |
| 长度、头数、步长 | 运行时 | 编译期 | 运行时 |
| descale | gfx942 单值或逐 KV 头，gfx950 只用第一个值 | 逐 KV 头 | 单值或分块 |
| 启动条件 | 同 ASM 前向，另要求 `Hq / Hk` 为 2 的幂 | `interface_v3.py` `fwd` 24 | ASM 不接受时的后备 |
| 结果差异 | F1、F2、F3 | F1、`e4m3fnuz`（gfx942）、固定长度 | gfx942 D128 实例不写 LSE |
| gfx950 | `346fa7479ec2`，4916 条，3 个回跳，LDS 163840，kernarg 656 | `a42b7045a4e0` 2090 / 12864 / 1，缺等待状态 | 未采集 |
| gfx942 | `7bffc09e0fea`（MI300）2872 条，2 个回跳；`5bf756114109`（MI308） | `30230ca14f43` 2161 / 13312 / 1 | 未采集 |

`346fa7479ec2` 使本机 LLVM 18 反汇编器崩溃，上表的数字来自支持 gfx950 的 LLVM。该对象在 `581579ab` 与 `e7d2453f` 中相同。ASM FP8 对象没有归档，登记前需补采集。

## F3-6 的分类更正

[dispatch-map.md](dispatch-map.md) 称 F3-6 按「局部窗口」分为两类。8 个实例的模板参数中局部窗口都为假，该处的第二个开关是 `deterministic`（**推断**：按参数顺序读出，与规格的 `Deterministic` 字段一致）。

| | 非确定性 | 确定性 |
| --- | --- | --- |
| 因果 | `a432c8a67d`、`b2656a37e7`（GQA） | `e671f468a0`、`sm90_4a765dea3e`（GQA） |
| 非因果 | `sm90_54aefe98c6`、`sm90_56970d1c5e`（GQA） | `sm90_0fb4469546`、`sm90_0b2555204f`（GQA） |

## 现有符号层对全部长度的证明能力

**已有**：任意次数循环的 LDS 无竞争，终止和 frame，softmax、矩阵积、梯度和输出误差引理，整数除法，缓冲区越界语义，浮点原子加的设备语义。解码结果见 [isa-kernels.tsv](isa-kernels.tsv)，上文 BF16 的 ASM 对象和 CK 的 splitkv、combine、`FmhaFwd`、`DQDKDV`、`ConvertQGrad` 都可解码。

| 编号 | 缺口 | 受影响的路线 |
| --- | --- | --- |
| S1 | 直接载入 LDS 的 `buffer_load … lds`。指令语义 `ldsLoad` 和单例已有，符号执行返回 `unsupported`（`lean/AMDGPU/Symbolic/SymRegs.lean`） | 处数写作 gfx950 / gfx942：ASM 前向 34 / 60、ASM `dqdkdv` 65 / 7、CK `FmhaFwd` 10 / 40、CK `DQDKDV` 28 / 0 |
| S2 | 多出口、软件流水循环对任意次数的不变量 | ASM 前向、ASM `dqdkdv` |
| S3 | CK 的 `v_readfirstlane` 瀑布循环和步长参数的符号化处理 | 全部 CK |
| S4 | 对运行时分片数求和的循环误差界 | combine、`ConvertQGrad` |
| S5 | 多个工作组对同一单元执行 `buffer_atomic_add_f32`，结果与顺序无关的误差界。PTX 的同类证明在 PTX 侧，AMD 侧没有 | ASM `dqdkdv`、CK 非确定性 `DQDKDV` |
| S6 | 工作组内领取任务的嵌套循环，次数和任务映射依赖 CU 数。含 `s_getpc` 跳转 | CK `DQDKDV` |
| S7 | FP8 矩阵乘和量化的误差引理，`e4m3fnuz` 的取值 | F3-7 |

「现实」表示没有沿长度的循环，现有引理直接适用。「可行」表示缺口明确、循环结构不随长度改变。「目前不现实」表示需要先建立新的程序结构层。三者都是推断，没有用试证确认。

ASM 前向和 `dqdkdv` 的 LDS 大小固定，随长度变化的是主循环次数和地址，现有的任意次数循环回放可以作为起点（推断）。

全部 ASM、CK 和 Triton 采集件按直线顺序检查 `s_waitcnt`，只有上述 gfx942 `dq_convert` 两个对象有缺失。检查不跟随分支，不能代替证明。另一类缺失是指令间的等待状态，由解码器报告：gfx950 FP8 Triton `a42b7045a4e0`、带 ALiBi 的 `01a13ddece9a`，以及 gfx942 CK 示例的 `3d3fd3bc7f8e`。推荐路线中已采集的对象没有这类报告。

## 边界实测

主机 smc300x-ccs-aus-a16-40，MI300X（gfx942）GPU 7，镜像 `9ff1dae50b3f`，断网，AITER `e7d2453f`。输入为正态分布，参考为独立的 float64 计算，误差为相对 Frobenius 误差。gfx950 没有做这些边界实测。

| 输入 | 启动的路线 | 结果 |
| --- | --- | --- |
| 变长 `(Lq, Lk)` = (200, 0)、(0, 150)、(100, 130)、(5, 300)、(1, 1)，4 头，`d = 128` | ASM 的四个 group kernel | `Lk = 0`：O 为 0，LSE 为 `-inf`，dQ 为 0。`Lq = 0`：dK、dV 为 0。其余 O 2.1e-3，LSE 5e-8，dQ、dK、dV 2.3e-3 至 2.4e-3 |
| 同上，因果 | ASM 因果对象 | O 2.1e-3，梯度 2.4e-3 |
| 同上，`deterministic=True` | CK `OGradDotO`、`DqAccPrezero`、`DQDKDV`、`ConvertQGrad` | 空序列同上，其余梯度 6.0e-3 至 6.2e-3 |
| 变长，`d = 104` | 前向 CK `FmhaFwdKernel`，反向 ASM `psskddv_group` | 空行 LSE 为 `-inf` |
| 定长 200 × 330，GQA 4 / 2 头，非因果与因果 | ASM `psskddv`、`causal_br` | O 2.2e-3，dQ 2.4e-3，dK、dV 3.0e-3（宿主求和后） |
| 定长 384 × 384 | ASM `bf16_a32_rtna` | O 2.2e-3，梯度 2.3e-3 至 2.4e-3 |
| FP8，200 × 330，含 GQA | ASM `fmha_fwd_hd128_fp8` | O 2.2e-2 至 2.3e-2，LSE 6e-8 |
| FP8，300 × 4096 | 同上 | O 2.5e-2，LSE 5e-8 |

定长 `d = 104` 和定长 `Lq ≤ 16` 两例在容器内编译 CK 时被 64 GB 内存上限终止（返回码 -9），没有结果。

## 偏移、布局与参数的实测

环境同上。脚本和全部结果在 [offsets-gfx942.zip](offsets-gfx942.zip)，在容器内运行 `python3 probe.py <用例>`。

| 用例 | 输入 | 结果 |
| --- | --- | --- |
| `keypad-asm`、`-nan`、`-gqa` | 3 条序列，缓存 400 行，`leftpad_k` 0、37、130，`seqused_k` 400、200、131，有效区外填 50 或 NaN，用起点与长度数组表达 | 两种填充结果相同。O 不超过 2.2e-3，LSE 不超过 7.9e-8 |
| `keypad-ck-d104`、`-nan` | 同上，`d = 104`，启动 CK | O 1.4e-3 至 6.0e-3，LSE 不超过 6.3e-8 |
| `queries-asm-*`、`queries-ck-*` | Q 的起点 0、300、450，长度 200、100、300，以及 3 条 256 行 | LSE 在 `h * total_q + start`，相对误差不超过 5.3e-8。不等长用例的第 3 条序列没有核对位置 |
| `descale` | FP8，4 / 2 头，逐头 descale，步长 `[2, 1]` 与 `[42, 3]` | 两种步长结果相同，O 2.2e-2 至 2.3e-2，LSE 不超过 5.9e-8 |
| `overflow` | 129 条序列、128 头、65536 行 | 第 129 条的 8388608 个 LSE 没有写出，第 1 条的 LSE 被它的值覆盖，抽查的第 2、128 条正确 |
| `carry` | K 的第 5 条序列从 4294966784 字节处开始，头步长 256 字节 | 头 0、1 正确，头 2、3 的 LSE 误差为 1.5e-2、1.9e-2 |
| `delta` | O 或 dO 的第 5 条序列从 `2^32` 字节处开始 | Delta 误差为 1.36、1.40。第 4 条序列从 3221225472 字节处开始，结果正确 |

## 空行、头维度与反例启动的实测

环境同上，容器内存上限改为 160 GB。脚本和全部结果在 [edge-launches-gfx942.zip](edge-launches-gfx942.zip)。`probe7.py` 测没有可见 key 的行和 `d ≠ d_v`，`probe8.py`、`probe9.py` 测 PTX 反例行的启动。用环境变量 `ONLY` 选择用例，不设时运行全部。

| 内容 | 结果文件 | 说明 |
| --- | --- | --- |
| 空行 | `report7a.jsonl`、`report7b.jsonl` | 见 [keyless-rows.md](../differences/keyless-rows.md)。`report7b` 的三个 `ck-d*` 用例因脚本参数错误没有结果 |
| CK 确定性反向，`(d, d_v)` = (128, 128)、(128, 96)、(96, 128)，200 × 330 | `report7c.jsonl` | dQ、dK、dV 相对误差都在 6.1e-3 至 6.2e-3 |
| 反例行的启动，含 CK 和 Triton 的 ALiBi 与局部窗口 | `report8.jsonl`、`report9.jsonl` | `report8` 的 `asm-no-keys` 因脚本参数错误没有启动，以 `report9` 为准 |

## 未查明

- gfx950 的边界行为只由源码得出，实测限于 [capture-paths.md](capture-paths.md) 的用例。
- A2 的 `2^31` 溢出、交换布局的 LSE、`dqdkdv` 的 `2^32` 边界和 gfx950 的全部 A1 边界没有实测。gfx950 FP8 只读第一个 descale 也没有实测。
- CK `OGradDotO` 的循环性质，以及 CK 各填充变体在 `d = 128` 时实际选中哪一个。
- FP16 合并对象、CK 非确定性和因果反向对象、gfx950 `causal_br_a32`、ASM FP8 对象没有归档。`causal_br_a32` 直接从 AITER 仓库的文件反汇编，见 [keyless-rows.md](../differences/keyless-rows.md#amd-的实际行为)。
