# `_bwd_preprocess` 的启动条件比 PTX 多

状态由 `python3 scripts/lint/differences.py` 显示。涉及 FlashAttention-2 的 4 个 Goal，只针对 `_bwd_preprocess` 的证书。

请你审批的是范围：AMD 证书只覆盖满足下表条件的启动，PTX 没有这些条件，或只在部分声明中有。Lean 定义是 [BwdPreprocessLaunchRange.lean](../../../specs/AMDGPU/AITER/BwdPreprocessLaunchRange.lean) 的 `Call.LaunchServed`。

本页只处理这一个原因。同一个 Goal 的其他差异另行提交，全部获批后才能登记为「用户已批准的差异」。

## 排除的启动

| AMD 的条件 | 被排除的启动 | PTX 的对应要求 | 条件的来源 |
| --- | --- | --- | --- |
| batch、头数、最大行数都为正 | 任一为 0 | [LaunchFits](../../../lean/Reconstruct/DlfDrf/Summary.lean#L6756) 只给 grid 的上界 | Triton 3.8.0 `third_party/amd/backend/driver.c` 645–646：grid 的乘积为 0 时直接返回，不启动 |
| Delta 的指针被 16 整除 | 只被 4 或 8 整除的指针 | [规格 258](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L258) 只要求 O、dO、dq_accum 被 16 整除 | 官方宿主自己分配 Delta。分配器按 16 字节以上对齐，这是推断 |
| 变长时 `cu_seqlens_q` 被 4 整除，参数区被 8 整除 | 其他地址 | 没有写明 | 前者是 32 位整数张量，后者是代码对象元数据的对齐要求 |
| Delta 的存储恰好是 `4·B·H·L` 字节，变长时为 `4·H·总行数` | 更大的存储，例如 `"rounded"` 设置 | 规格的分配更大，含 128 行取整和间隔 | 宿主默认分配恰好大小：[gfx950 284–286](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L284-L286)、[628](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L628)，[gfx942 283–285](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L283-L285)、[627](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/interface_v2.py#L627)。开关 `SHAPE_EXPECTATIONS` 默认为 `"exact"`，[gfx950 180](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/utils.py#L180)、[gfx942 163](https://github.com/ROCm/aiter/blob/e7d2453f25e5aaeea72a3a40b284ba453e026624/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/utils.py#L163) |
| O、dO、`cu_seqlens_q` 的存储装得下各自的视图 | 视图超出存储 | 输入数据必须在内存中，没有「存储」这个量 | PyTorch 张量的性质（推断） |
| Delta 与 O、dO、`cu_seqlens_q` 的整块存储及参数区不相交 | 与其中任一块重叠 | 见下节 | Delta 是宿主新分配的张量（推断） |

两个输入可以互相重叠。

## 内存分离在 PTX 中的位置

- `sgrid_frame_and_footprint` 以 [OutputBuffersPlaced](../../../lean/Spec/Lowering/MemSpec.lean#L209) 为前提，含 Delta 与输入分离。
- `drf_holds` 的单写者部分以 `WritesPlaced` 为前提。
- 两个 sm90 的 `final_values` 以 [HostBuffersApart](../../../proofs/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Internal/Structural/Structural.lean#L415) 为前提：Delta 的分配不超出 64 位地址空间（首地址加 `4·allocDpsum` 不超过 `2^64`），变长时还要求 Delta 与 `cu_seqlens_q` 分离。
- `dlf_all_ctas`、`write_fits` 和两个 sm100 的 `final_values` 没有分离前提。这三项上，它是 AMD 额外的排除。

## 你需要知道的影响

- **空的启动**没有 Delta 元素，也没有 workgroup，PTX 的各项结论在这里没有实际内容。
- **带偏移的视图**：Triton 判断大小时用整块存储（`python/triton/backends/amd/compiler.py` 224–225，`untyped_storage().size()`），Lean 也沿用它，并从视图的首地址起算。视图有偏移时，Lean 的区间会超出真实存储的末端，所以个别实际合法的启动也被排除。
- **AMD 前提的分解**：[BwdPreprocessLaunchRangeProof.lean](../../../specs/AMDGPU/AITER/BwdPreprocessLaunchRangeProof.lean) 的 `Launch.pre_iff` 证明，登记用命题的前提 `Launch.Pre` 恰好由五部分组成：PTX 已有的条件、本页的条件、[地址上界](address-space.md)、[步长宽度](bwd-preprocess-strides.md)，以及参数按代码对象的参数表存放（`Passed`）。其中「PTX 已有的条件」是手写的 `PtxConditions`，对照 PTX 规格由人工核对，没有证明它与 PTX 规格等价。存储上限见 [bwd-preprocess-storage.md](bwd-preprocess-storage.md)，代码对象的选择见 [bwd-preprocess-objects.md](bwd-preprocess-objects.md)。

首批两份证书另有一组命题（`BwdPreprocessGoal.lean` 的前半部分），直接以 kernel 参数为前提，条件与本页不同：指针被 4 整除，只要求活动的 Delta 字节与可读字节不相交。本页针对登记用的命题。

## 实测

没有运行过被排除的启动。

## 各 Goal 的范围

| 范围 | 架构 | Goal |
| --- | --- | --- |
| `fa2-delta` | 两者 | `d091f5de45`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`、`sm90_0fe11858d3` |

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`。

| 范围 | kernel |
| --- | --- |
| `fa2-delta` | `AITER/_bwd_preprocess` |
