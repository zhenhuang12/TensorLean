# PTX 反例行在 AMD 上的结论方向

本页涉及 11 个 `BugDisproof.lean` 行，两个架构相同。它供你决定每行要证明什么，不是范围审批页，所以没有 JSON，也不能登记批准。在你决定之前，这些行保留在 [unwritten.json](unwritten.json) 的 `bug-rows`。

PTX 的反例行证明「在某次启动上，程序或宿主有错误」。AMD 的官方实现有的有同样的错误，有的没有。

## 请你决定

1. **选哪条官方路线**：下面 3 行有没有错误取决于路线，请先选定。

   | 行 | 有同类错误的路线 | 没有错误的路线 |
   | --- | --- | --- |
   | `sm90_27a4c5e5e2`，ALiBi | CK | AITER Triton `attn_fwd`，实测正确 |
   | `sm90_418e105578`，局部窗口 | CK | AITER Triton `attn_fwd`，实测正确 |
   | `cc284c516e`，`Lk = 0` | 汇编 `dqdkdv` | AITER Triton `bwd_kernel_fused_noncausal`，由 gfx950 证书证明 |

2. **选定的路线有同类错误时**：是否同意在 AMD 上也证明反例？按推荐路线共 6 行。
3. **反例的方向相同时，是否仍算差异**：`sm90_27a4c5e5e2`、`cc284c516e`、`sm90_48a997bdd5`、`sm90_9d01eddd77` 可以使用相同含义的输入和相同方向的结论。但 PTX 定理针对具体 PTX 程序的寄存器或访存位置，AMD 命题换了程序、位置和输入表示。你没有另作决定时，这 4 行按差异处理。`sm90_418e105578` 和 `sm90_420008ed0f` 的错误表现与 PTX 不同，总是差异。
4. **选定的路线没有同类错误时**：是否同意改证正确性，即在 PTX 的出错输入上，AMD 的访问在界内或结果正确？按推荐路线共 5 行，第 1 项若选 Triton 则另加相应的行。结论方向与 PTX 相反，每行都是差异，需要你批准。不同意时这些行只能保持未完成，因为找不到要证明的错误。

## 逐行情况

「实测」都在 MI300X（gfx942）上完成，数据见 [routes.md](../evidence/routes.md#空行头维度与反例启动的实测)。gfx950 都没有实测。

### 推荐路线有同类错误

| 行 | PTX 的错误 | AMD 推荐路线 | AMD 的情况 | 建议证明 |
| --- | --- | --- | --- | --- |
| `cc284c516e` | [`not_launch_fits_zero_seqlen_k_bwd`](../../../proofs/FA2/flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel/cc284c516e/Internal/Disproof/Disproof.lean#L37)：`Lq > 0`、`Lk = 0` 时 grid 的 x 维为 0，启动非法 | 汇编 `dqdkdv` | 相同。定长或所有序列的 `Lk` 都为 0 时 x 维为 0（[gfx950 701–705](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L701-L705)、[gfx942 721–725](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/cpp_itfs/mha_bwd.cu#L721-L725)）。实测 `hipModuleLaunchKernel` 报告参数无效，进程中止。Triton 路线的 grid 取 `max(Lq, Lk)`，启动合法，见 [ptx-defects.md](ptx-defects.md#amd-的结论) | 汇编路线：同方向，grid 为 0 |
| `sm90_27a4c5e5e2` | [`t_119927_positive_col_bias_issue3001`](../../../proofs/FA2/flash_fwd_kernel/sm90_27a4c5e5e2/Internal/Disproof/Disproof.lean#L339)：因果加 ALiBi 时偏置写成 `+slope * 列号`，LSE 整体偏移 | CK `FmhaFwdKernel`，汇编不接受 ALiBi | 相同。因果掩码选用 `VERTICAL`，偏置为 `slope * 列号`（[CK 155–161](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/block/block_position_encoding.hpp#L155-L161)、[60](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/block/block_position_encoding.hpp#L60)）。实测 33 × 64、`slope = 0.25` 时，首行和末行的 LSE 偏移 7.75、15.75，等于 PTX 错误给出的值。O 正确。Triton 路线在同一输入上的 LSE 最大误差为 4.6e-7，没有偏移，O 的相对误差为 2.0e-3 | CK 路线：同方向 |
| `sm90_418e105578` | [`disproof_sliding_window_right_seqlen_q`](../../../proofs/FA2/flash_fwd_kernel/sm90_418e105578/Internal/Disproof/Disproof.lean#L182)：宿主把不小于 `Lk` 的右窗口改成 `-1`。`Lq > Lk` 时，kernel 跳过本应计算的行 | CK `FmhaFwdKernel`，汇编不接受局部窗口 | 原因相同，表现相反。AITER 和 FlashAttention 的宿主有同样的改写（[gfx950 253–254](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_ck/mha_fwd_kernels.cu#L253-L254)、[gfx942 253–254](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_ck/mha_fwd_kernels.cu#L253-L254)、[FlashAttention 213–214](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd.cpp#L213-L214)），CK 把 `-1` 当作不限，本应屏蔽的行变为可见。实测用 PTX 反例的 `Lq = 256`、`Lk = 16`、窗口 (16, 200)，应为 `-∞` 的 160 个 LSE 全部写成有限值，O 的相对误差为 0.52。Triton 路线在同一长度和窗口上（`d = 128`，CK 用例为 `d = 120`）160 个 LSE 都是 `-∞`，O 的相对误差为 2.0e-3 | CK 路线：反例，陈述本应屏蔽的行被计算 |
| `sm90_420008ed0f` | [`masked_flips_posInf_neg_scale_issue3191`](../../../proofs/FA2/flash_fwd_kernel/sm90_420008ed0f/Internal/Disproof/Disproof.lean#L77)：比例为负时，被屏蔽的 `-∞` 变成 `+∞`。注释另说明比例为 0 时得到 NaN | CK `FmhaFwdKernel` | 有同类错误。实测比例为 -1 或 0、`Lk` 为 130 和因果 330 时，O 全部为 NaN，LSE 为 NaN 或 `+∞`。汇编和 Triton 也有出错的输入，见下文。PTX 的正确性规格要求比例不小于 `2^-126`，这些输入在它的定义域外 | 反例，中间值与 PTX 不同，须按 CK 代码陈述 |
| `sm90_48a997bdd5` | [`not_bounds_checked_issue3097`](../../../proofs/FA2/flash_fwd_splitkv_kernel/sm90_48a997bdd5/Internal/Disproof/Disproof.lean#L1585)：`cache_batch_idx` 的元素数小于 batch 时越界读 | CK `FmhaFwdSplitKVKernel` | 按源码相同。kernel 直接读 `cache_batch_idx[i_batch]`（[CK 733–734](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_kernel.hpp#L733-L734)），宿主只检查设备、连续性和类型（[FlashAttention 470–475](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L470-L475)）。没有实测 | 同方向 |
| `sm90_9d01eddd77` | [`disproof_kvcache_gqa_swap_out_and_knew`](../../../proofs/FA2/flash_fwd_splitkv_kernel/sm90_9d01eddd77/Internal/Disproof/Disproof.lean#L286)：追加的行数超过缓存容量时越界写 | CK `FmhaFwdAppendKVKernel` | 按源码相同。kernel 的写入上界是 `seqlen_k + seqlen_knew`（[CK 349](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_appendkv_kernel.hpp#L349)、[411](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_appendkv_kernel.hpp#L411)），宿主没有把 `seqlen_knew` 与容量比较（[FlashAttention 416–442](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_fwd_kvcache.cpp#L416-L442)）。没有实测 | 同方向 |

### 推荐路线没有同类错误

| 行 | PTX 的错误 | AMD 推荐路线 | AMD 的情况 | 建议证明 |
| --- | --- | --- | --- | --- |
| `sm90_82bb0af90f` | [`not_null_safe_zero_headdim_bwd_crash`](../../../proofs/FA2/flash_bwd_dot_do_o_kernel/sm90_82bb0af90f/Internal/Disproof/Disproof.lean#L220)：头维度为 0 时向空地址写累加区 | 汇编 `odo` | `odo` 不写累加区。AITER 只在 `d` 不小于 64 时选用它（见 [parameters.md](parameters.md#fa3-反向的头维度)）。FlashAttention 的 CK 宿主不拒绝 `d = 0`（[265–266](https://github.com/Dao-AILab/flash-attention/blob/928cdea0aaa96ea99a366109cc64d4207a69b84d/csrc/flash_attn_ck/mha_bwd.cpp#L265-L266)），它的结果没有实测 | `d = 0` 时没有写入 |
| `b211300add` | [`not_reads_land_issue3075`](../../../proofs/FA2/flash_fwd_kernel/b211300add/Internal/Disproof/Disproof.lean#L114)：给出 `leftpad_k` 且长度为整块时，读到序列之外 | 汇编前向 | 没有 `leftpad_k` 参数。用序列起点表达同一输入时，O 和 LSE 正确，越界位置填 50 或 NaN 时结果不变（[实测](parameters.md#实测)） | 读取在界内 |
| `d573306e14` | [`not_writes_land_issue3190`](../../../proofs/FA2/flash_fwd_splitkv_combine_kernel/d573306e14/Internal/Disproof/Disproof.lean#L466)：行数不是 4 的倍数时，末块写到数组之外 | CK `FmhaFwdSplitKVCombineKernel` | 推断没有。带行填充的变体限制写入范围（[CK 445–446](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_combine_kernel.hpp#L445-L446)、[489–492](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/include/ck_tile/ops/fmha/kernel/fmha_fwd_splitkv_combine_kernel.hpp#L489-L492)），不带填充的变体只在 `Lq` 整除块大小时选用（[CK 362–378](https://github.com/ROCm/composable_kernel/blob/6ea412f8eb7ee27cc0c976d6952a6d4d3e725901/example/ck_tile/01_fmha/codegen/ops/fmha_fwd_splitkv.py#L362-L378)）。没有实测 | 写入在界内 |
| `e518ceb6a5` | [`not_seqused_ignored_flash_bwd_seqused_varlen`](../../../proofs/FA3/FlashAttnBwdPreprocess/e518ceb6a5/Internal/Disproof/Disproof.lean#L416)：给出 `seqused_q` 时仍选用定长 kernel，读入无效行 | 汇编变长 `odo` 和 `dqdkdv` | AITER 分别接收实际长度和填充后的起点（[gfx950 19–39](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L19-L39)、[gfx942 19–39](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/csrc/py_itfs_cu/asm_mha_varlen_bwd.cu#L19-L39)）。实测 3 条填充到 320 行的序列，无效行填 50 或 NaN 时结果相同，dQ、dK、dV 误差为 2.3e-3 至 2.5e-3 | 只读有效行 |
| `sm90_05d097d619` | [`not_reads_land_paged_kv_seqlen_k_int32_overflow`](../../../proofs/FA3/FlashAttnFwdSm90/sm90_05d097d619/Internal/Disproof/Disproof.lean#L219)、[`not_terminates_issue3193`](../../../proofs/FA3/FlashAttnFwdSm90/sm90_05d097d619/Internal/Disproof/DlfDisproof.lean#L373)：分页 KV 的 32 位长度溢出后越界读，另一例不终止 | 没有推荐路线。候选是 AITER Triton `fwd_decode.py` 的 `_fwd_kernel_splitK` | 溢出的表现不同。块数由 32 位加法求出（[gfx950 514](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L514)、[gfx942 514](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_decode.py#L514)），推断溢出后循环 0 次，漏掉全部 key，不越界。源码中没有 barrier 和原子操作，没有同类的不终止。入口拒绝变长（[gfx950 214–218](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L214-L218)、[gfx942 214–218](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v3.py#L214-L218)）。没有实测 | 访问在界内并终止。另写出漏掉 key 的反例 |

## 比例不为正时各路线的结果

| 路线 | 比例 | O 或 LSE 出错的输入 | 结果正确的输入 |
| --- | --- | --- | --- |
| 汇编 | 负 | `Lk` 为 130、256，因果 330，变长 | 没有测到 |
| 汇编 | 0 | `Lk` 为 130，因果 330，变长 | `Lk` 为 256 |
| Triton | 负或 0 | `Lk` 为 130 | `Lk` 为 256，因果 330 |
| CK，`d = 120` | 负或 0 | `Lk` 为 130，因果 330 | 没有测到 |

## 未查明

- gfx950 的全部 11 行。
- `sm90_48a997bdd5`、`sm90_9d01eddd77`、`d573306e14`、`sm90_05d097d619` 在 gfx942 上的实测。
- `Lk = 0` 时 CK 反向的行为。
