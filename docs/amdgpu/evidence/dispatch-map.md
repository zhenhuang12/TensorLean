# 剩余生产行的官方分派对照

范围是 [coverage.tsv](../coverage.tsv) 中仍为 `todo` 的 132 个 Goal 和 26 个 BugDisproof，共 149 个实例。每个实例的 PTX 入口取自其 Lean 文件中的 `stmt_of%` 与 `open _Z…`，再与配套的 Lowered 模块核对。`kernel.ptx` 的首个 `.entry` 经常属于同一编译单元里的另一个 kernel。

| 目标 | AITER | CK 子模块 |
| --- | --- | --- |
| gfx950 | [581579ab](https://github.com/ROCm/aiter/tree/581579ab51ca26ddd4a08a6aa6aa983a78aaf276) | `96afae1d54fc79c26857de7e1683b0dde1ff3c6f` |
| gfx942 | [e7d2453f](https://github.com/ROCm/aiter/tree/e7d2453f25e5aaeea72a3a40b284ba453e026624) | `af9e1d1f1ae347c22feeb08fd2d42645075e0c5d` |

行号按 `gfx950 / gfx942` 两个提交给出，只有一个数字时两边相同。CK 源码从两个镜像读取，`splitkv` 与 `combine` 的 kernel、pipeline 文件在两个 CK 提交中逐字节相同，生成脚本 `fmha_fwd_splitkv.py`、`fmha_bwd.py` 不同，下文的 CK 行号取自 gfx942 的提交。路径缩写如下。

- `amd/` 为 `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/`
- `mha.py` 为 `aiter/ops/mha.py`，`tmha.py` 为 `aiter/ops/triton/attention/mha.py`
- `ck/` 为 `3rdparty/composable_kernel/`，`fmha/` 为 `ck/example/ck_tile/01_fmha/`

采集结果和命令见 [capture-paths.md](capture-paths.md)。结论用语：**候选** 表示官方路径存在且从公开入口可达，合同仍需证明。**有差异** 表示路径存在，但已知与原规格不一致，需要负责人决定命题写法。**建议跳过** 仅为提案，[coverage.tsv](../coverage.tsv) 未改。

## 影响证明的结论

1. **FA2 前向在没有可见 key 的行上与原规格不同，两种架构均已实测。** 原规格要求这些行的 LSE 为 `+∞`（`⊤`）。AITER 在整个 query 块都没有可见 key 时提前退出并写 `0`（`amd/fwd_prefill.py` 981/1114），在部分可见的块内写 `-inf`。规格允许 `seqlen_k b = 0`，因此无掩码的 Goal 也会遇到。变长样例的第二条序列取 0 个 key，观测值为 `0.0`。O 在这些行上为 0，与规格一致。手写 ASM 前向 `fmha_fwd_hd128_bf16_causal` 在同类行上写 `-inf`，两种架构均已实测。
2. **`flash_bwd_dot_do_o_kernel` 的 8 个 Goal 中有 4 个是 `Clear_dQaccum=false`。** 旧记录称全部为 `true`，已在 [fa2-delta.md](fa2-delta.md) 更正。
3. **合并 kernel 在 CK 中有直接对应，公开入口是 FlashAttention 的 CK 后端，且只支持不超过 8 个分片。** `flash_attn_with_kvcache(num_splits=…)` 依次启动 `fmha_fwd_splitkv` 与独立的 combine，读取 FP32 局部结果和自然对数 LSE。两个固定提交（Dao-AILab `928cdea0`、ROCm `002acd59`）的 `csrc/flash_attn_ck/mha_fwd_kvcache.cpp` 480-481 写明 `"Above 8 the combine kernel silently returns wrong results."` 并拒绝更大的值：`"num_splits greater than 8 is not supported"`。
4. **AITER 自带的 CK 分片路径在两个提交中都无法调用。** `mha_varlen_fwd(block_table=…)` 每次调用都会先运行 `cmdGenFunc_mha_varlen_fwd`，该函数在 `block_table` 分支对尚未赋值的 `filter_fwd` 做 `+=`（`mha.py` 1195/919）。两种架构实测均抛出 `UnboundLocalError: cannot access local variable 'filter_fwd'`。
5. **mHC kernel 会写到最后一列之后。** `mhc_pre_gemm_sqrsum` 按整块写出，`hc_mult3=24` 时第 24 至 31 列也被写。官方调用方 `mhc_pre` 把 `out` 的末维补齐到 32 的倍数再传切片。用紧凑缓冲区调用时，这些写入覆盖下一行的前 8 列和相邻缓冲区，gfx950 实测结果错误且两次运行不同。命题需要写明行跨距条件，并把补齐列列入允许写入的范围。
6. **library-support.md 引用的两个 OPUS grouped 文件在两个镜像的提交中都不存在。** `gemm_op_a16w16_grouped.py` 和 `gemm_op_a8w8_blockscale_grouped.py` 只见于该文档采用的 `bd6c17ec`。连续分组的 BF16 路径在这两个提交中是 Triton `gmm`。

## FA2

全部为 BF16，除注明外 D=128、无因果掩码、无 ALiBi。

| 组 | 实例性质 | 官方路径 | gfx950 | gfx942 |
| --- | --- | --- | --- | --- |
| F2-1 | `flash_fwd_kernel`，12 G + 2 D | `tmha.py` `flash_attn_func`、`flash_attn_varlen_func`，先 `mha_set_impl("dao_ai")`，到 `amd/interface_v2.py` `fwd` 30/29、`varlen_fwd` 355/354，kernel `attn_fwd` | 有差异，见结论 1 | 有差异，见结论 1 |
| F2-2 | 同上，仅反证，因果加 ALiBi 与局部窗口 | 同 F2-1，窗口和 `alibi_slopes` 直接传入 | 候选 | 候选 |
| F2-3 | `flash_fwd_splitkv_kernel`，8 G + 1 D | FlashAttention CK 后端的 `fmha_fwd_splitkv`，或 Triton `flash_attn_with_kvcache` | 见下节 | 见下节 |
| F2-4 | 局部窗口加追加 KV，仅反证 | 同 F2-3，AITER 的 KV 追加由 PyTorch 索引完成 | 候选 | 候选 |
| F2-5 | `flash_fwd_splitkv_combine_kernel`，14 G + 1 D | FlashAttention CK 后端的 `fmha_fwd_splitkv_combine` | n ≤ 3 候选，n ≥ 4 有差异，已采集 | 同左 |
| F2-6 | `dot_do_o`，`Clear=true`，4 G + 1 D | `mha.py` ASM 反向的首个 kernel，清零由宿主 `workspace_alloc(…, zero_init=true)` 完成 | 候选，需组合证明 | 候选，需组合证明 |
| F2-7 | `dot_do_o`，`Clear=false`，4 G | 同一 ASM kernel，或 Triton `_bwd_preprocess`，两者都不接收累加区 | 候选 | 候选 |
| F2-8 | `convert_dq`，4 G | ASM `dq_convert` | 候选 | 候选 |
| F2-9 | `dq_dk_dv_loop_seqk_parallel`，8 G + 1 D | ASM `dqdkdv`，或 Triton `bwd_kernel_fused_noncausal` | 候选 | 候选 |

### 前向 F2-1、F2-2

12 个 Goal 的差别是 `kBlockN`（32 或 64）、`Is_even_MN`、`Is_even_K` 和 sm90/sm100 编译版本。前三项是长度和维度的特化，AMD 侧的 `attn_fwd` 在运行时处理任意长度。对全部 `seqlen_q`、`seqlen_k`、`d ≤ 128` 成立的一条定理可覆盖 12 个 Goal。Triton 自动调优可能按形状选出不同配置，每个被选中的代码对象各需一份证明。

拒绝条件如下，均不影响这 12 个 Goal。

- FP8 `amd/interface_v2.py` 49/48：`"FP8 tensors are not supported in the AMD Triton FA2 interface. Use the FA3 path instead."`
- softcap 55/54：`"softcap is not supported in the AMD Triton FA2 interface (expected 0.0)."`
- `varlen_fwd` 的 `leftpad_k` 391/390、`block_table` 395/394、`seqused_k` 399/398。原规格的 Layout 带有 `seqused_k` 和 `leftpad_k`，AMD 的绑定只能取它们缺省的情形，需写入命题说明。

默认实现 `tmha.py` 82/79 为 `"default"`，会走 AITER 自己的 `_attn_fwd`。上游 flash-attention 的 AMD 后端直接导入 `interface_v2`。`aiter.ops.mha.flash_attn_func` 是另一条官方路径，D128 BF16 且 `seqlen_q > 128` 时在两个目标上都选手写 ASM `fmha_v3_fwd`（`can_impl_fmha_v3_fwd` 2197/1917），否则选 CK `mha_fwd`。选定一条路径即可，不必两条都证。

### 分片前向 F2-3、F2-4

8 个 Goal 分为 `Split=true` 与 `Split=false` 各 4 个，每类再按 `Is_even_MN` 和编译版本区分，后两项是输入特化。每类一条定理。

| 路径 | 对应情况 |
| --- | --- |
| Triton `tmha.py` `flash_attn_with_kvcache` 1675/1474 → `fwd_kvcache` 698/697 → `_fwd_kernel_splitK`、`_splitK_reduce`（`amd/fwd_decode.py` 273、709） | 公开入口直接可达，两架构已采集。分片数由 `get_split_k` 922 决定，调用方不能指定，`num_splits > 1` 被 727/726 拒绝：`"num_splits > 1 not supported in AMD Triton FA2 fwd_kvcache."`。中间结果是未归一化的累加值和 (max, sum)，原规格的 `oaccum`、`softmax_lseaccum` 是归一化结果和对数。一个分片时仍运行 reduce |
| FlashAttention CK 后端 `flash_attn_with_kvcache` → `csrc/flash_attn_ck/mha_fwd_kvcache.cpp` → `fmha_fwd_splitkv`（555） | 中间结果为 FP32 的归一化 O 和自然对数 LSE，与原规格一致，两架构已采集。分片数由调用方给出，1 到 8。一个分片时也走这条路径（526）。KV 追加由独立的 `fmha_fwd_appendkv` kernel 完成（516） |
| AITER `mha_varlen_fwd(block_table=…)`，调用点 `csrc/py_itfs_ck/mha_varlen_fwd_kernels.cu` 582-628 | 不可调用，见结论 4 |

`aiter.ops.mha.flash_attn_varlen_func(block_table=…)` 在 D128 BF16 且无局部窗口时先满足 ASM 门槛（3312/2973），该门槛没有检查 `block_table`。ASM 绑定 `asm_mha_varlen_fwd.cu` 只检查这张表的形状，之后没有再使用。**推断**：此时分页信息被忽略，未用实测确认。

`Split=false` 时原规格写 O 和 LSE，没有可见 key 的行同样要求 `+∞`，与结论 1 的问题相同。KV 追加在 AITER 中由 PyTorch 索引赋值完成，kernel 以 `NEW_KV=False` 启动，状态更新的证明需要包含宿主步骤。

### 合并 F2-5

模板 `<4, n, true>` 的 n 取 1 到 7，各有 sm90、sm100 两个版本，n 对应 `Log_max_splits`，由规格 `num_splits ≤ 2 ^ Log_max_splits` 推断。n 只限制分片数上界。

- n 取 1 到 3 的 6 个 Goal 要求至多 8 个分片，在官方入口的支持范围内，一条定理可覆盖。
- n 取 4 到 7 的 8 个 Goal 要求 16 到 128 个分片。CK 为这些上界各生成一个实例（`fmha_fwd_splitkv.py` 233-241），但 FlashAttention 入口拒绝 8 以上的值，并称结果错误。可选做法是建议跳过，或对 CK kernel 本身给出反证，由负责人决定。

CK combine 的类型在 `fmha/fmha_fwd.hpp` 97-110：局部结果和 LSE 为 FP32，输出 BF16。全部分片为 `-inf` 的行写 `O=0`、`LSE=-inf`（`ck/include/ck_tile/ops/fmha/pipeline/block_fmha_fwd_splitkv_combine_pipeline.hpp` 181-222），与原规格一致。FlashAttention 生成定长模式的实例，与原规格的定长输入一致。Triton `_splitK_reduce` 读取 (max, sum)，输入表示不同，不能直接承担这组命题。gfx942 的原生 `mha_fwd_native_splitkv` 只接受 D64（`mha.py` 2302/2016：`hdim_q == 64 and hdim_v == 64`）。

### 反向 F2-6 至 F2-9

`aiter.ops.mha.flash_attn_func` 的反向在 D128 BF16、无 dropout、无 bias、`deterministic=False` 时启动三个独立的 ASM kernel，划分与 PTX 相同。gfx942 门槛 `can_impl_fmha_v3_bwd` 2520/2234，gfx950 门槛 2803/2516。

- 首个 kernel 计算 `rowsum(dO * O)`，不接收 `dq_accum`。`Clear=false` 的保留性质是它的框架条件。`Clear=true` 的清零由 `csrc/cpp_itfs/mha_bwd.cu` 595/628 的 `workspace_alloc(dq_acc_bytes, /*zero_init=*/true)` 完成，没有官方 kernel 在这一步清零。
- `dqdkdv` 以 FP32 或 16 位原子加写入累加区，直接写 dK、dV。FP32 原子加的变体与原规格 `dq_accum += dQ / c` 最接近，比例因子的位置需核对。
- `cfg_fmha_bwd_dq_convert`（`mha_bwd.cu` 332-350/450-468）把 FP32 累加区转换为 BF16。gfx950 在 16 位原子加时改用 `dq_shuffle`。

已采集的实际分派如下。F2-8 需要 FP32 累加区，gfx950 上应选长度不等或变长的调用。

| 调用 | gfx950 | gfx942 |
| --- | --- | --- |
| 定长，长度相等且为 64 的倍数 | `bf16_a16_psskddv`、`dq_shuffle` | `bf16_a32_rtna_psskddv`、`dq_convert_bf16_rtna` |
| 定长，长度不等 | `bf16_a32_psskddv`、`dq_convert_bf16` | 同上 |
| 变长 | `bf16_a32_psskddv_group`、`dq_convert_bf16_group` | `bf16_a32_rtna_pssk_group`、`dq_convert_bf16_rtna_group` |

Triton 路径 `interface_v2.bwd` 221/220、`varlen_bwd` 552/551 启动 `_bwd_preprocess` 和融合 kernel，dQ 直接以 BF16 写出，没有累加区，适合合并表述的 F2-7 与 F2-9，不能对应 F2-8。CK 另有 `fmha_bwd_dot_do_o`、`fmha_bwd_convert_dq`（`fmha/fmha_bwd.hpp` 505-540）。

F2-6 与 F2-7 的差别是是否清零，需要两条命题。组内差别只有 `kBlockN` 和编译版本。F2-9 的 8 个 Goal 差别为 `kBlockN`、`Is_even_M` 和编译版本，一条定理可覆盖。

## FA3

| 组 | 实例性质 | 官方路径 | gfx950 | gfx942 |
| --- | --- | --- | --- | --- |
| F3-1 | combine，变长，BF16、FP16 输出 | CK combine 的变长模式，FlashAttention 入口只用定长模式，AITER 的变长入口不可调用 | 有差异，无可用入口 | 有差异，无可用入口 |
| F3-2 | combine，定长，BF16、FP16 输出 | CK combine，定长模式，同 F2-5 | 有差异，至多 8 个分片 | 有差异，至多 8 个分片，D64 BF16 另有原生 combine |
| F3-3 | combine，FP32 输出，18 G + 反证 | 未找到 | 建议跳过 | 建议跳过 |
| F3-4 | `FlashAttnBwdPreprocess`，2 G + 1 D，`Clear=true`，定长 | 同 F2-6 | 候选，需组合证明 | 候选，需组合证明 |
| F3-5 | `ConvertdQ`，3 G | 同 F2-8 | 候选 | 候选 |
| F3-6 | `FlashAttnBwdSm90`，8 G | `amd/interface_v3.py` `bwd` 412，或 ASM `dqdkdv` | 候选 | 候选 |
| F3-7 | `FlashAttnFwdSm90`，FP8 输入，BF16 输出，1 G | `interface_v3.fwd` 24 | 候选，已采集 | 候选，已采集 |
| F3-8 | 同上，变长加追加 KV，仅反证 | 被拒绝 | 建议跳过 | 建议跳过 |
| F3-9 | 同上，分页 KV，仅反证 | `interface_v3.fwd` 的 decode 分支接收 `page_table` | 候选 | 候选 |

### 合并 F3-1 至 F3-3

54 个 Goal 的参数是 `kLogMaxSplits`（tile `(16,64)` 取 4 到 8，`(8,128)` 取 5 到 8）、输出类型和是否变长。tile 与 `kLogMaxSplits` 是特化，输出类型需要各一条定理。

CK 路径与原规格有三处差异。

- 原规格的 `numSplits b` 逐序列取值，CK 整次启动只有一个 `num_splits`。
- `numSplits b ≤ 1` 时原规格保留 O 和 LSE 的旧值。CK 对任何分片数都写输出。
- FlashAttention 入口限制分片数不超过 8（结论 3），54 个 Goal 的 `kLogMaxSplits` 都不小于 4，允许 16 到 256 个分片。每个 Goal 的输入域都超出官方支持范围。

gfx942 的原生 combine 在一个分片时复制第 0 片，同样会写 O。gfx950 的 FlyDSL combine（`aiter/ops/flydsl/kernels/fmha_gfx950/op_combine.py`）读取 BF16 局部结果、行最大值和归一化因子，只接受 FP8 输入，局部结果类型与原规格的 FP32 不符。`interface_v3.fwd_combine` 595 直接抛出 `NotImplementedError`（615），`fwd` 142 拒绝 `num_splits != 1`。

### 前向与反向 F3-4 至 F3-9

- F3-6 的 8 个 Goal 按因果、局部窗口、是否 GQA 写回各分两类。因果与非因果在 Triton 中是两个 kernel，至少两条定理。局部窗口在 kernel 内是编译期开关。
- F3-7 原实例使用 e4m3。gfx950 用 `float8_e4m3fn`，gfx942 的 MFMA 按 `float8_e4m3fnuz` 解释，两者数值范围不同，gfx942 的规格要换成 FNUZ 的取值。P 在 kernel 内再次量化为 FP8，实测 O 的相对误差约 2.3%，原容差需要重新推导。
- F3-8 被 `amd/interface_v3.py` 216-217 拒绝：`"Varlen is not yet supported with the decode kernel in the AMD Triton backend"`。CK 的 `appendkv` 只支持定长（`fmha/fmha_fwd_runner.hpp` 378）。
- F3-9 的反证来自 int32 溢出和 #3193，AMD 侧应检查同一性质在 decode kernel 上是否成立。

## DeepGEMM

| 组 | 实例性质 | 官方路径 | gfx950 | gfx942 |
| --- | --- | --- | --- | --- |
| DG-1 | BF16 普通，2 G | Triton `gemm_a16w16` | 候选，已采集 | 候选，已采集 |
| DG-2 | BF16 普通，累加到 FP32，2 G | Triton `gemm_a16w16_atomic(accumulate=True)` | 候选，已采集 | 建议跳过，或改用含此参数的提交 |
| DG-3 | BF16 连续分组，2 G | Triton `gmm` | 有差异，已采集 | 有差异，已采集 |
| DG-4 | BF16 掩码分组，仅反证 | CK `aiter.ops.deepgemm.deepgemm` | 候选，官方测试未启用 | 候选 |
| DG-5 | FP8 普通，累加到 FP32，1 G + 1 D | 未找到带累加的路径 | 建议跳过 | 建议跳过 |
| DG-6 | FP8 连续分组，BF16 输出，1 G | `aiter.ops.sonicmoe.grouped_gemm` | 有差异，已采集 | 仅 CK 示例 |
| DG-7 | FP8 批量，累加到 FP32，1 G | OPUS `bmm_a8w8_mxscale_opus` 支持 FP32 输出，不累加 | 建议跳过 | 建议跳过 |
| DG-8 | FP8 批量，累加被丢弃，仅反证 | 同 DG-7 | 建议跳过 | 建议跳过 |
| DG-9 | FP8 掩码分组，仅反证 | CK `deepgemm`，FP8 输入、BF16 输出 | 候选，官方测试未启用 | 候选 |
| DG-10 | FP8 1D2D 普通，仅反证 | Triton `gemm_a8w8_blockscale` | 候选 | 候选 |
| DG-11 | FP8 MQA logits，仅反证 | Triton `fp8_mqa_logits` | 候选，已采集 | 候选，已采集 |
| DG-12 | 分页 MQA logits，仅反证 | Triton `deepgemm_fp8_paged_mqa_logits` | 候选 | 候选 |
| DG-13 | `tf32_hc_prenorm`，1 G + 1 D | HIP `aiter.ops.mhc.mhc_pre_gemm_sqrsum` | 有差异，已采集 | 有差异，已采集 |

- **DG-1**。`aiter/ops/triton/gemm/basic/gemm_a16w16.py`，输入 `(M,K)`、`(N,K)`，输出 BF16 或 FP16。OPUS `gemm_a16w16_opus` 是第二候选。
- **DG-2**。gfx950 的 `gemm_a16w16_atomic` 119/108 带 `accumulate` 参数，注释写明 `"Compute Y += X @ W^T into the given y instead of overwriting it."`，kernel 分支在 `_triton_kernels/gemm/basic/gemm_a16w16_atomic.py` 143。gfx942 的提交没有该参数。文档要求多分片时先清零 `y`，但设置 `accumulate` 时除外，因此非零 `y` 在其合同内。实测以非零 FP32 `y` 调用，相对误差 8e-8。
- **DG-3**。gfx950 为 `aiter/ops/triton/gemm/grouped/gmm.py` 111，gfx942 为 `aiter/ops/triton/gmm.py` 102。分组以 `group_sizes` 给出，行连续排列。原规格按行块标注分组，标为 `-1` 的填充块按第 0 组计算并写出，`gmm` 没有填充行概念。
- **DG-4、DG-9**。`csrc/ck_deepgemm/deepgemm.cu` 89-134，`group_layout` 为每组有效行数，权重须先做 `shuffle_weight(16,16)`。代码内没有架构拒绝，`op_tests/test_deepgemm.py` 46 写有 `# TODO: add support for gfx950`。
- **DG-5、DG-7、DG-8**。检索了 `aiter/ops/triton/gemm`、`aiter/ops/opus`、`csrc/opus_gemm`、`ck/include/ck_tile/ops/gemm` 中的 `accumulate`、`beta`、`existing_out`。FP8 路径都覆盖写输出。`gemm_a8w8_blockscale` 的输出为 BF16 或 FP16，OPUS 的 `a8w8` 接受 FP32 输出（`csrc/opus_gemm/opus_gemm.cu` 477、486）。在调用外再加一次 `y` 会引入 PyTorch 运算，按现有规则不能算作该 kernel 的对应实现，请负责人裁定。
- **DG-6**。`aiter/ops/sonicmoe.py` 87，激活按 1×128、权重按 128×128 给 FP32 缩放。原规格的权重缩放逐行给出，并采用 UE8M0。gfx942 的提交没有 `sonicmoe`，CK 的 `17_grouped_gemm` 有 `quant_grouped_gemm_fp8_*` 示例，AITER 未调用。
- **DG-11**。`aiter/ops/triton/attention/fp8_mqa_logits.py` 97。gfx950 使用 Gluon kernel，gfx942 使用 Triton kernel，并在宿主把 FN 编码减半转成 FNUZ、把缩放乘回。范围外的位置写 `-inf`，原规格保留旧值，返回张量由函数自己分配。FlyDSL `flydsl_fp8_mqa_logits` 是第二候选。
- **DG-12**。`aiter/ops/triton/attention/pa_mqa_logits.py` 645/465，输出由调用方提供，KV 页大小和分片数为运行时参数。
- **DG-13**。`csrc/kernels/mhc_kernels.cu`，kernel 205，宿主入口 940。输出 `(split_k, m, hc_mult3)` 与 `sqrsum (split_k, m)` 和原规格的 `d[s]`、`sqr_sum[s]` 同形。AITER 把 `hc_hidden_size / split_k` 等分，原规格按 `BLOCK_K` 的块分配，余数给前面的分片。K 可被 `split_k * BLOCK_K` 整除时两者相同，一般情形的分片边界不同。AITER 要求 K 可被 `tile_k * split_k` 整除，且不小于它的两倍（893-894）。越列写入见结论 5。

`#476`、`#492`、`#514`、`#528`、`#547` 是原 BugDisproof 引用的 DeepGEMM 问题编号。其中 `#528`、`#547` 涉及 NVIDIA 的 tcgen05 与代理线程内存序。**推断**：AMD 侧没有同名机制，对应行应改为检查 AMD kernel 自身的同步性质，成立时给出正证。

## 跳过提案

| 组 | 目标 | 依据 | 重查条件 |
| --- | --- | --- | --- |
| F3-3 | 两者 | CK 生成脚本只为 BF16、FP16、FP8 生成 combine（`fmha_fwd_splitkv.py` 791-829），原生路径只写 BF16，v3 `fwd_combine` 未实现，FlyDSL 只写 BF16 | CK 增加 `fp32` combine |
| F3-8 | 两者 | v3 拒绝变长 decode，CK `appendkv` 限定定长 | v3 217 行的拒绝取消 |
| DG-5、DG-7、DG-8 | 两者 | 未找到 FP8 且累加的官方入口 | AITER 或 CK 增加累加参数 |
| F2-5 的 n ≥ 4（8 G）、F3-1、F3-2 | 两者 | 官方入口拒绝 8 个以上分片（结论 3）。请负责人在跳过、反证和缩小规格之间裁定，缩小规格需改动原命题 | FlashAttention 或 CK 修复 8 个以上分片的合并 |
| DG-2 | gfx942 | 本提交没有 `accumulate` | gfx942 改用 581579ab 或更新的提交，此时应改为候选 |

DG-2 的缺口来自镜像版本。gfx942 若换用较新的 AITER，两个目标可以共用同一条命题。

## 检索范围

- 两份 AITER 导出中的 `aiter/ops/mha.py`、`aiter/ops/triton/{attention,gemm,moe}`、`aiter/ops/opus`、`aiter/ops/flydsl`、`aiter/ops/{sonicmoe,deepgemm,mhc}.py`、`csrc/{cpp_itfs,py_itfs_ck,py_itfs_cu,kernels,opus_gemm,ck_deepgemm}` 与 `op_tests`。
- CK `example/ck_tile/01_fmha` 的生成脚本、运行器和类型表，`include/ck_tile/ops/fmha` 的 splitkv、combine、appendkv kernel，`example/ck_tile/{16_batched_gemm,17_grouped_gemm}`，以及 `library/include/…/tensor_operation_instance/gpu` 的 grouped GEMM 实例目录。
- FlashAttention `928cdea0` 与 ROCm fork `002acd59` 的 `csrc/flash_attn_ck`，两者的 `mha_fwd_kvcache.cpp` 逐字节相同，CK 子模块均为 `6ea412f8`。两个镜像都没有预装 `flash_attn`。

## 实例归组

G 为 Goal，D 为 BugDisproof，GD 表示同一实例两者都有。

| 组 | Goal / 反证 | 实例 |
| --- | ---: | --- |
| F2-1 | 12 / 2 | `b211300add` GD、`d2d2148642` G、`e222ebdbde` G、`sm100_025ad74804` G、`sm100_1baba86277` G、`sm100_7e0b7a03f1` G、`sm100_ae8a308958` G、`sm100_ed948d0176` G、`sm100_ee82cff400` G、`sm90_420008ed0f` GD、`sm90_7a73229ae3` G、`sm90_865a5c6c44` G |
| F2-2 | 0 / 2 | `sm90_27a4c5e5e2` D、`sm90_418e105578` D |
| F2-3 | 8 / 1 | `fd22aafdb1` G、`sm100_52e23ef9e4` G、`sm100_72990c81bf` G、`sm100_834ddf47d7` G、`sm100_d50681e4d7` G、`sm90_099a264c7d` G、`sm90_32797a3e78` G、`sm90_48a997bdd5` GD |
| F2-4 | 0 / 1 | `sm90_9d01eddd77` D |
| F2-5 | 14 / 1 | `a08a5c0632` G、`d573306e14` GD、`e703fa89db` G、`f85840f010` G、`ff7232eeea` G、`sm100_39d9702f4e` G、`sm100_5917d5459a` G、`sm100_8658ecb8dc` G、`sm100_be367b91fd` G、`sm100_d489e9421d` G、`sm100_e2cbadafb2` G、`sm100_fe97c4e96a` G、`sm90_0ce3a304e3` G、`sm90_318582dc9f` G |
| F2-6 | 4 / 1 | `sm100_c606f5f821` G、`sm100_eb7de73db1` G、`sm90_73490b0a0e` G、`sm90_82bb0af90f` GD |
| F2-7 | 4 / 0 | `d091f5de45` G、`sm100_2f93d3fb32` G、`sm100_f64cc1f00b` G、`sm90_0fe11858d3` G |
| F2-8 | 4 / 0 | `sm100_34d799a439` G、`sm100_92dafa3090` G、`sm90_0a3cf1ea0b` G、`sm90_8a6783f887` G |
| F2-9 | 8 / 1 | `cc284c516e` GD、`sm100_007c00fefd` G、`sm100_5be3ae0a6d` G、`sm100_c537daee20` G、`sm100_f1c1de48c8` G、`sm90_1eb1a555e6` G、`sm90_2547bedbce` G、`sm90_4c8bf76e69` G |
| F3-1 | 18 / 0 | `c9cda20d0f` G、`da43da0fec` G、`e02261e118` G、`e190de16ea` G、`e2742d61c4` G、`ef7d5978bc` G、`f45c31a177` G、`sm90_0586ad3ee5` G、`sm90_09fc0f6038` G、`sm90_1ccb5ba2e3` G、`sm90_244354cbe9` G、`sm90_3e63ee1cdd` G、`sm90_497e6c8744` G、`sm90_52cb2de993` G、`sm90_79d0a375cc` G、`sm90_7a73de08a7` G、`sm90_880fd34793` G、`sm90_8ced5dee2d` G |
| F3-2 | 18 / 0 | `b2d6e11d4d` G、`d230d26793` G、`d503722890` G、`d8ac482803` G、`d8cb8a2227` G、`d9f96b04fe` G、`ff82aa48d6` G、`sm90_152a522bf8` G、`sm90_2d94d7261a` G、`sm90_373da76ae8` G、`sm90_46a49a9973` G、`sm90_4b2b185ce5` G、`sm90_591839f44e` G、`sm90_621653f9b3` G、`sm90_6266c8be0d` G、`sm90_628535f8c5` G、`sm90_7bff061df4` G、`sm90_8fccbc4242` G |
| F3-3 | 18 / 2 | `e749ff1123` G、`f366104e8e` G、`fc377616d1` G、`sm90_011099e26e` G、`sm90_03b18c70c8` G、`sm90_1041ea30e2` G、`sm90_1a15ad5bf8` G、`sm90_21b8042c24` G、`sm90_2bf9be86c6` G、`sm90_36bef9c8df` G、`sm90_4497d078d3` G、`sm90_4d13556109` G、`sm90_53f260899f` G、`sm90_6f43da42e4` GD、`sm90_89022c9e69` G、`sm90_89328f2f51` G、`sm90_8ab1b525c7` G、`sm90_9eb69f6733` GD |
| F3-4 | 2 / 1 | `e518ceb6a5` GD、`sm90_86c56b7081` G |
| F3-5 | 3 / 0 | `f3c61f769c` G、`sm90_10e19f702e` G、`sm90_62eda604ba` G |
| F3-6 | 8 / 0 | `a432c8a67d` G、`b2656a37e7` G、`e671f468a0` G、`sm90_0b2555204f` G、`sm90_0fb4469546` G、`sm90_4a765dea3e` G、`sm90_54aefe98c6` G、`sm90_56970d1c5e` G |
| F3-7 | 1 / 0 | `sm90_8a3789d9a6` G |
| F3-8 | 0 / 1 | `b1c44e7c77` D |
| F3-9 | 0 / 1 | `sm90_05d097d619` D |
| DG-1 | 2 / 0 | `sm100_22ff7dab24` G、`a3e3a5db20` G |
| DG-2 | 2 / 0 | `sm100_92e8a39f55` G、`d8119acd79` G |
| DG-3 | 2 / 0 | `sm100_6ffe46a79e` G、`sm90_527e958456` G |
| DG-4 | 0 / 2 | `sm100_bcf75f8493` D、`sm90_7b7d46b250` D |
| DG-5 | 1 / 1 | `sm100_91663a94fc` G、`sm90_58105840a4` D |
| DG-6 | 1 / 0 | `sm100_acd59b00c3` G |
| DG-7 | 1 / 0 | `sm100_d72bd7383c` G |
| DG-8 | 0 / 1 | `badc1a3c53` D |
| DG-9 | 0 / 2 | `sm100_fa29f25f61` D、`sm90_8ae5748611` D |
| DG-10 | 0 / 1 | `a66a19d11f` D |
| DG-11 | 0 / 2 | `sm100_9c944685cd` D、`eaf9e9d8fe` D |
| DG-12 | 0 / 2 | `sm100_b4030d98f3` D、`sm90_0fe5864333` D |
| DG-13 | 1 / 1 | `sm100_45d9ef0842` G、`sm90_8712158c17` D |

合计 132 个 Goal、26 个 BugDisproof。
