# 23 个 `specs` 行的映射与登记建议

本文列出每个 PTX 声明对应的 AMD 命题，以及 `scripts/lint/contracts.py` 可用的登记项。命题 `X` 指 `XExpected`，带点的名称以所在行开头。「依据」一列的含义：

- 引用：命题直接提到该声明
- 使用者：该类型由同一文件中使用它的声明引入命题
- 错误改动：拒绝该声明错误改动的命题，取自 [specs-coverage.tsv](specs-coverage.tsv)
- 核对：人工对照命题与声明

## 登记建议

gfx950 和 gfx942 使用相同的登记项。23 个规格文件的传递 import 不含 PTX 语义，关于它们的命题也不含目标参数。AITER 命题中与目标有关的部分对两个目标一并陈述。

- 登记模块为 `specs/AMDGPU/Shared/KernelRegistered.lean`，构建目标为 `lake -d specs build AMDGPU.Shared.KernelRegistered`。
- 每行有自己的命名空间 `AMDGPU.Shared.Rows.<Row>`。模块共声明 215 条定理，全名互不重复。
- 布局命题对每个张量、标量、描述符和工作区各自取它自己的索引。某一维为 0 时，其余张量仍须出现在布局中。
- 布局命题还规定全部输入和输出的形状及顺序（[KernelLayout.lean](../../../specs/AMDGPU/Shared/KernelLayout.lean) 的 `Shaped`），多一个张量或多一行都使命题为假。
- [KernelLayoutRejects.lean](../../../specs/AMDGPU/Shared/KernelLayoutRejects.lean) 有两类负测。28 条在某一维为 0 的启动里把一个 view 换成另一个，覆盖评审给出反例的 17 行。28 条让一个输出多出一行，覆盖全部 26 个布局谓词，批量 GEMM 和 prenorm 的 sm90、sm100 两版各一条。
- 每条登记为 `Check(命题模块, 命题全名, 定理全名)`，三项取自下文「登记项」。
- `flash_fwd_launch_template` 和 `flash_bwd_launch_template` 两行另含 AITER `attn_fwd` 与 `bwd_kernel_fused_noncausal` 的规格命题。这两组同时陈述 gfx950 和 gfx942 的描述符。
- gfx942 `attn_fwd` 的描述符要求每个 work-item 180 字节私有段。它的规格是 `AttnFwd.targetMemSpec .gfx942`，与 `memSpec` 只差这一项 ABI，由 `AttnFwd.TargetDescriptorExpected` 和 `AttnFwd.TargetSatisfiableExpected` 陈述。

登记证明的是规格符合独立命题。机器码证书在证书仓，gfx950 `bwd_kernel_fused_noncausal` 的说明见 [bwd-noncausal.md](bwd-noncausal.md)。

### AITER 注意力的分派

[AttentionSelect.lean](../../../specs/AMDGPU/AITER/AttentionSelect.lean) 按 AITER 和 Triton 的源码写出 `fwd`、`varlen_fwd`、`bwd`、`varlen_bwd` 选择代码对象的规则，把每个 PTX 启动分为三类。

| 类别 | 条件 |
| --- | --- |
| `Served` | 选中已采集的代码对象 |
| `Uncaptured` | AITER 有对应变体，尚未采集和证明 |
| `Rejected` | AITER 抛出异常。条件是 softcap 不为 0，或前向变长批次中最长的 Q 或 K 为 0 |

下表列出已采集变体的定义域。左列任一条件不满足时，Triton 编译另一个变体。`ForwardServedExpected` 和 `BackwardServedExpected` 以充要条件陈述这些规则。

| 条件 | `attn_fwd` | `bwd_kernel_fused_noncausal` |
| --- | --- | --- |
| dtype、批次 | bf16，等长 | bf16，等长，非因果 |
| HQ、HK、D | 每个采集一组常量 | 2、2、128 |
| Lq、Lk | 每个采集一组常量 | 参数，均为 16 的倍数 |
| `SM_SCALE` | 每个采集一个常量 | 参数 |
| 指针 | 16 字节对齐，每块存储不超过 `2^31 - 1` 字节 | 同左 |
| stride | 行内为 1，其余被 16 整除 | 同左 |
| 窗口、ALiBi、dropout、bias、FP8 | 无 | 无 |
| `rng_state` | 有，seed 和 offset 不被 16 整除 | 无 |
| `NUM_XCD` | 8 | 8 |

`forwardConfigs` 和 `backwardConfigs` 列出自动调优可选的配置，由主机计时后选用。`Variant` 不含配置，每个配置另有一份代码对象。

`ForwardContractExpected` 和 `BackwardContractExpected` 陈述，选中已采集变体的启动满足 `memSpec` 的布局、`vars` 和 `divisibleBy`，且 PTX 的 `Pre` 与 AMD 的 `Pre` 等价。两条命题都包含没有 Q 或 K 的批次。长度上限按批次量化，因此 `B = 0` 时两侧同样不约束长度。

登记生产行时，按 `contracts.py` 的多分派结构为每个变体各写一条 `Contract`，用 `capture_sha256` 区分。`Rejected` 的子义务用 `Skip`，依据是 AITER 的断言位置。`served` 还需要 `<name>/exceeded` 和 `<name>/domain` 两项，仅用于官方程序在部分定义域上出错的情形。`Uncaptured` 的变体补齐之前，对应生产行保持 `todo`。命题与 PTX 有任何差异（包括 `served` 结果、排除的输入和额外前提）时不记 `pass`，由用户决定。

## 逐声明映射

### `types`（`GemmTypes`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/common/types.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `GemmType` | 归纳类型 | `GemmType`、`Gemm`、`Written`、`Stored`、`Within`、`Magnitudes` | 引用 |
| `GemmType.code` | 定义 | `GemmType` | 引用 |
| `GemmType.dGroups` | 缩写 | `GemmType` | 引用 |
| `NormalIn` | 结构 | `Valid` | 引用 |
| `MGroupedContiguousIn` | 结构 | `Valid` | 引用 |
| `MGroupedMaskedIn` | 结构 | `Valid` | 引用 |
| `KGroupedContiguousIn` | 结构 | `Valid` | 引用 |
| `BatchedIn` | 结构 | `Valid` | 引用 |
| `GemmIn` | 缩写 | `Gemm`、`Written`、`Stored`、`Valid`、`Within`、`Magnitudes` | 引用 |
| `kStart` | 定义 | `GroupStart` | 引用 |
| `MGroupedContiguousIn.blockGroup` | 定义 | `Gemm` | 错误改动 |
| `gemm` | 定义 | `Gemm` | 引用 |
| `GemmIn.abs` | 定义 | `Magnitudes` | 引用 |
| `written` | 定义 | `Written` | 引用 |
| `stored` | 定义 | `Stored` | 引用 |
| `GemmIn.Valid` | 定义 | `Valid` | 引用 |
| `GemmIn.Within` | 定义 | `Within` | 引用 |
| `IfAccum` | 缩写 | `IfAccum` | 核对 |

### `operators`（`Epilogue`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/epilogue/operators.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `Epilogue` | 归纳类型 | `Epilogue` | 引用 |
| `Epilogue.className` | 定义 | `Epilogue` | 引用 |
| `Epilogue.alpha` | 定义 | `Epilogue` | 引用 |
| `Sm100GemmIn` | 结构 | `Sm100Operands` | 引用 |

### `sm100_bf16_gemm`（`Sm100Bf16Gemm`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bf16_gemm.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `mGroupedWithPadding` | 定义 | `Sm100Bf16` | 错误改动 |
| `sm100_bf16_gemm_impl_spec` | 定义 | `Sm100Bf16`、`Sm100Bf16Pre`、`Sm100Bf16Launch`、`Sm100Bf16Layout`、`GemmBuffers` | 引用 |
| `alignUp` | 定义 | `MGroupedPsum` | 错误改动 |
| `MGroupedPsumIn` | 结构 | `MGroupedPsum`、`PsumPre`、`PsumLaunch`、`PsumLayout`、`GemmBuffers` | 使用者 |
| `mPsumStart` | 定义 | `MGroupedPsum` | 错误改动 |
| `mPsumOutput` | 定义 | `MGroupedPsum` | 错误改动 |
| `sm100_bf16_gemm_mgrouped_psum_spec` | 定义 | `MGroupedPsum`、`PsumPre`、`PsumLaunch`、`PsumLayout`、`GemmBuffers` | 引用 |
| `KGroupedPsumIn` | 结构 | `KGroupedPsum`、`PsumPre`、`PsumLaunch`、`PsumLayout`、`GemmBuffers` | 使用者 |
| `kPsumStart` | 定义 | `KGroupedPsum` | 错误改动 |
| `kPsumGemm` | 定义 | `KGroupedPsum` | 错误改动 |
| `sm100_bf16_gemm_kgrouped_psum_spec` | 定义 | `KGroupedPsum`、`PsumPre`、`PsumLaunch`、`PsumLayout`、`GemmBuffers` | 引用 |

### `sm100_fp8_fp4_gemm_1d1d`（`Sm100Fp8Fp4Gemm1d1d`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_fp8_fp4_gemm_1d1d.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `mGroupedWithPadding` | 定义 | `Sm100Fp8` | 错误改动 |
| `sfaGroups` | 缩写 | `Sm100Fp8Scales` | 使用者 |
| `sfbGroups` | 缩写 | `Sm100Fp8Scales` | 使用者 |
| `sfWords` | 缩写 | `Sm100Fp8Scales`、`Sm100Fp8`、`Sm100Fp8Pre`、`Sm100Fp8Launch`、`Sm100Fp8Layout`、`GemmBuffers` | 使用者 |
| `sfStart` | 定义 | `Sm100Fp8` | 错误改动 |
| `sfScale` | 定义 | `Sm100Fp8` | 错误改动 |
| `Fp8Fp4In` | 结构 | `Sm100Fp8Scales` | 引用 |
| `Fp8Fp4In.dequant` | 定义 | `Sm100Fp8`、`Sm100Fp8Pre`、`Sm100Fp8Layout` | 错误改动 |
| `sm100_fp8_fp4_gemm_1d1d_impl_spec` | 定义 | `Sm100Fp8`、`Sm100Fp8Pre`、`Sm100Fp8Launch`、`Sm100Fp8Layout`、`GemmBuffers` | 引用 |

### `sm100_mqa_logits`（`Sm100MqaLogits`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_mqa_logits.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `Sm100MqaLogitsIn` | 结构 | `Sm100Logits`、`Sm100LogitsPre`、`Sm100LogitsLaunch`、`Sm100LogitsLayout`、`LogitsBuffers` | 使用者 |
| `Sm100MqaLogitsIn.ScheduleValid` | 定义 | `Sm100LogitsPre` | 错误改动 |
| `sm100_mqa_logits_spec` | 定义 | `Sm100Logits`、`Sm100LogitsPre`、`Sm100LogitsLaunch`、`Sm100LogitsLayout`、`LogitsBuffers` | 引用 |
| `sm100_paged_mqa_logits_In` | 结构 | `Sm100PagedLogits`、`Sm100PagedLogitsPre`、`Sm100PagedLogitsLaunch`、`Sm100PagedLogitsLayout`、`LogitsBuffers` | 使用者 |
| `sm100_paged_mqa_logits_In.ScheduleValid` | 定义 | `Sm100PagedLogitsPre` | 错误改动 |
| `sm100_paged_mqa_logits_spec` | 定义 | `Sm100PagedLogits`、`Sm100PagedLogitsPre`、`Sm100PagedLogitsLaunch`、`Sm100PagedLogitsLayout`、`LogitsBuffers` | 引用 |

### `sm100_tf32_hc_prenorm_gemm`（`Sm100Tf32HcPrenormGemm`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_tf32_hc_prenorm_gemm.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `sm100_tf32_hc_prenorm_gemm_impl_spec` | 定义 | `Prenorm`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 引用 |

### `sm90_bf16_gemm`（`Sm90Bf16Gemm`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_bf16_gemm.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `mGroupedWithPadding` | 定义 | `Sm90Bf16` | 错误改动 |
| `sm90_bf16_gemm_impl_spec` | 定义 | `Sm90Bf16`、`Sm90Bf16Pre`、`Sm90Bf16Launch`、`Sm90Bf16Layout`、`GemmBuffers` | 引用 |

### `sm90_fp8_gemm_1d1d`（`Sm90Fp8Gemm1d1d`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d1d.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `Fp8In` | 结构 | `Sm90Fp81d1dScales` | 引用 |
| `Fp8In.dequant` | 定义 | `Sm90Fp81d1d`、`Sm90Fp81d1dPre`、`Sm90Fp81d1dLayout` | 错误改动 |
| `sm90_fp8_gemm_1d1d_impl_spec` | 定义 | `Sm90Fp81d1d`、`Sm90Fp81d1dPre`、`Sm90Fp81d1dLaunch`、`Sm90Fp81d1dLayout`、`GemmBuffers` | 引用 |

### `sm90_fp8_gemm_1d2d`（`Sm90Fp8Gemm1d2d`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d2d.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `sfbGroups` | 缩写 | `Sm90Fp81d2dScales` | 使用者 |
| `Fp8In` | 结构 | `Sm90Fp81d2dScales` | 引用 |
| `Fp8In.dequant` | 定义 | `Sm90Fp81d2d`、`Sm90Fp81d2dPre`、`Sm90Fp81d2dLayout` | 错误改动 |
| `sm90_fp8_gemm_1d2d_impl_spec` | 定义 | `Sm90Fp81d2d`、`Sm90Fp81d2dPre`、`Sm90Fp81d2dLaunch`、`Sm90Fp81d2dLayout`、`GemmBuffers` | 引用 |

### `sm90_fp8_mqa_logits`（`Sm90Fp8MqaLogits`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_mqa_logits.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `MqaLogitsIn` | 结构 | `Logits`、`LogitsPre`、`LogitsLaunch`、`LogitsLayout`、`LogitsBuffers` | 使用者 |
| `MqaLogitsIn.Valid` | 定义 | `LogitsPre` | 错误改动 |
| `MqaLogitsIn.abs` | 定义 | `LogitsLayout` | 错误改动 |
| `mqaLogits` | 定义 | `Logits` | 错误改动 |
| `sm90_fp8_mqa_logits_spec` | 定义 | `Logits`、`LogitsPre`、`LogitsLaunch`、`LogitsLayout`、`LogitsBuffers` | 引用 |

### `sm90_fp8_paged_mqa_logits`（`Sm90Fp8PagedMqaLogits`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_paged_mqa_logits.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `PagedMqaLogitsIn` | 结构 | `PagedLogits`、`PagedLogitsPre`、`PagedLogitsLaunch`、`PagedLogitsLayout`、`LogitsBuffers` | 使用者 |
| `PagedMqaLogitsIn.Valid` | 定义 | `PagedLogitsPre` | 错误改动 |
| `PagedMqaLogitsIn.abs` | 定义 | `PagedLogitsLayout` | 错误改动 |
| `pagedMqaLogits` | 定义 | `PagedLogits` | 错误改动 |
| `pageZeroLogits` | 定义 | `PagedLogits` | 错误改动 |
| `PagedMqaLogitsIn.splits` | 定义 | `PagedLogits` | 错误改动 |
| `PagedMqaLogitsIn.ScheduleValid` | 定义 | `PagedLogitsPre` | 错误改动 |
| `Sm90PagedMqaLogitsIn` | 结构 | `PagedLogitsLayout` | 错误改动 |
| `sm90_fp8_paged_mqa_logits_spec` | 定义 | `PagedLogits`、`PagedLogitsPre`、`PagedLogitsLaunch`、`PagedLogitsLayout`、`LogitsBuffers` | 引用 |

### `sm90_tf32_hc_prenorm_gemm`（`Sm90Tf32HcPrenormGemm`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_tf32_hc_prenorm_gemm.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `HcPrenormIn` | 结构 | `PrenormCover`、`PrenormInput` | 引用 |
| `HcPrenormOut` | 结构 | `Prenorm`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 使用者 |
| `HcPrenormIn.Valid` | 定义 | `PrenormInput`、`PrenormCover` | 错误改动 |
| `HcPrenormIn.abs` | 定义 | `PrenormLayout` | 错误改动 |
| `hcPrenormGemm` | 定义 | `Prenorm` | 错误改动 |
| `sm90_tf32_hc_prenorm_gemm_impl_spec` | 定义 | `Prenorm`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 引用 |

### `sm100_bmk_bnk_mn`（`Sm100BmkBnkMn`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bmk_bnk_mn.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `sm100_bmn_bnk_mn_gemm_impl_In` | 结构 | `Batched`、`BatchedPre`、`BatchedLayout` | 引用 |
| `sm100_bmn_bnk_mn_gemm_impl_spec` | 定义 | `Batched`、`BatchedPre`、`BatchedLaunch`、`BatchedLayout`、`BatchedBuffers` | 引用 |

### `sm90_bmk_bnk_mn`（`Sm90BmkBnkMn`）

源文件 `specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_bmk_bnk_mn.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `sm90_bmn_bnk_mn_gemm_impl_In` | 结构 | `Batched`、`BatchedPre`、`BatchedLayout` | 引用 |
| `sm90_bmn_bnk_mn_gemm_impl_spec` | 定义 | `Batched`、`BatchedPre`、`BatchedLaunch`、`BatchedLayout`、`BatchedBuffers` | 引用 |

### `flash`（`Flash2Problem`）

源文件 `specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `Attn` | 结构 | `Scores`、`Dscores`、`Visible` | 引用 |
| `scores` | 定义 | `Scores`、`ScoresFormula` | 引用 |
| `dscores` | 定义 | `Dscores`、`DscoresFormula` | 引用 |
| `visible` | 定义 | `Visible` | 引用 |
| `BatchAttn` | 结构 | `BatchProblem` | 引用 |
| `BatchAttn.problem` | 定义 | `BatchProblem` | 错误改动 |

### `flash_bwd_launch_template`（`Flash2Backward`）

源文件 `specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `dqAccumRow` | 缩写 | `DotDoOLayout`、`DqDkDvLayout`、`ConvertDqLayout` | 错误改动 |
| `dqAccumCol` | 缩写 | `DotDoOLayout`、`DqDkDvLayout`、`ConvertDqLayout` | 错误改动 |
| `flash_bwd_dot_do_o_kernel_In` | 结构 | `DotDoO`、`DotDoOState`、`DotDoOPre`、`DotDoOLaunch`、`DotDoOLayout`、`Flash2Buffers` | 使用者 |
| `flash_bwd_dot_do_o_kernel_Out` | 结构 | `DotDoO`、`DotDoOState`、`DotDoOPre`、`DotDoOLaunch`、`DotDoOLayout`、`Flash2Buffers` | 使用者 |
| `flash_bwd_dot_do_o_kernel_spec` | 定义 | `DotDoO`、`DotDoOState`、`DotDoOPre`、`DotDoOLaunch`、`DotDoOLayout`、`Flash2Buffers` | 引用 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In` | 结构 | `DqAccum`、`DkDv`、`DqDkDvPre`、`DqDkDvLaunch`、`DqDkDvLayout`、`Flash2Buffers` | 使用者 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_Out` | 结构 | `DqAccum`、`DkDv`、`DqDkDvPre`、`DqDkDvLaunch`、`DqDkDvLayout`、`Flash2Buffers` | 使用者 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.PdS` | 定义 | `DqAccum` | 错误改动 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.PdSScale` | 定义 | `DqDkDvLayout` | 错误改动 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.dqScale` | 定义 | `DqDkDvLayout` | 错误改动 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.scale` | 定义 | `DqDkDvLayout` | 错误改动 |
| `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec` | 定义 | `DqAccum`、`DkDv`、`DqDkDvPre`、`DqDkDvLaunch`、`DqDkDvLayout`、`Flash2Buffers` | 引用 |
| `flash_bwd_convert_dq_kernel_In` | 结构 | `ConvertDq`、`ConvertDqPre`、`ConvertDqLaunch`、`ConvertDqLayout`、`Flash2Buffers` | 使用者 |
| `flash_bwd_convert_dq_kernel_Out` | 结构 | `ConvertDq`、`ConvertDqPre`、`ConvertDqLaunch`、`ConvertDqLayout`、`Flash2Buffers` | 使用者 |
| `flash_bwd_convert_dq_kernel_In.scale` | 定义 | `ConvertDqLayout` | 错误改动 |
| `flash_bwd_convert_dq_kernel_spec` | 定义 | `ConvertDq`、`ConvertDqPre`、`ConvertDqLaunch`、`ConvertDqLayout`、`Flash2Buffers` | 引用 |

### `flash_fwd_launch_template`（`Flash2Forward`）

源文件 `specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `AttnOut` | 结构 | `Forward`、`SplitForward` | 核对 |
| `attention` | 定义 | `Forward` | 错误改动 |
| `attentionScale` | 定义 | `ForwardLayout` | 错误改动 |
| `flash_fwd_kernel_Out` | 结构 | `Forward`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`Flash2Buffers` | 使用者 |
| `_root_.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash.BatchAttn.scale` | 定义 | `ForwardLayout` | 错误改动 |
| `flash_fwd_kernel_spec` | 定义 | `Forward`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`Flash2Buffers` | 引用 |
| `KVCache` | 结构 | `CacheAppend`、`CacheKeep`、`SplitForward`、`SplitForwardPre`、`SplitForwardLaunch`、`SplitForwardLayout`、`Flash2Buffers` | 使用者 |
| `flash_fwd_splitkv_kernel_In` | 结构 | `CacheAppend`、`CacheKeep`、`SplitForward`、`SplitForwardPre`、`SplitForwardLaunch`、`SplitForwardLayout`、`Flash2Buffers` | 使用者 |
| `flash_fwd_splitkv_kernel_Out` | 结构 | `CacheAppend`、`CacheKeep`、`SplitForward`、`SplitForwardPre`、`SplitForwardLaunch`、`SplitForwardLayout`、`Flash2Buffers` | 使用者 |
| `flash_fwd_splitkv_kernel_scale` | 定义 | `SplitForwardLayout` | 核对 |
| `flash_fwd_splitkv_kernel_spec` | 定义 | `CacheAppend`、`CacheKeep`、`SplitForward`、`SplitForwardPre`、`SplitForwardLaunch`、`SplitForwardLayout`、`Flash2Buffers` | 引用 |
| `f_machine_of_Ln_zero` | 定理 | `CacheKeep`、`CacheAppend` | 核对 |
| `flash_fwd_splitkv_combine_kernel_In` | 结构 | `Combine`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash2Buffers` | 使用者 |
| `flash_fwd_splitkv_combine_kernel_Out` | 结构 | `Combine`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash2Buffers` | 使用者 |
| `flash_fwd_splitkv_combine_kernel_In.scale` | 定义 | `CombineLayout` | 核对 |
| `flash_fwd_splitkv_combine_kernel_spec` | 定义 | `Combine`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash2Buffers` | 引用 |

### `flash`（`Flash3Problem`）

源文件 `specs/CUDA/flash_attention_3/src/hopper/flash.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `Attn` | 结构 | `Scores`、`Dscores`、`Visible` | 引用 |
| `scores` | 定义 | `Scores` | 引用 |
| `dscores` | 定义 | `Dscores`、`DscoresValue` | 引用 |
| `visible` | 定义 | `Visible` | 引用 |
| `Rotary` | 结构 | `Forward`、`ForwardMagnitude`、`ForwardValid` | 使用者 |
| `FwdIn` | 结构 | `Forward`、`ForwardMagnitude`、`ForwardValid` | 引用 |
| `FwdOut` | 结构 | `Forward` | 使用者 |
| `FwdIn.Valid` | 定义 | `ForwardValid` | 错误改动 |
| `forward` | 定义 | `Forward` | 引用 |
| `forwardScale` | 定义 | `ForwardMagnitude` | 引用 |
| `BatchRotary` | 结构 | `BatchForward`、`BatchForwardMagnitude`、`RotaryFields` | 使用者 |
| `BatchFwdIn` | 结构 | `BatchForward`、`BatchForwardMagnitude`、`RotaryFields` | 引用 |
| `FwdState` | 结构 | `BatchForward`、`BatchForwardMagnitude` | 引用 |
| `BatchFwdIn.problem` | 定义 | `BatchForward` | 错误改动 |
| `BatchFwdIn.rotary_cos` | 定义 | `RotaryFields` | 错误改动 |
| `BatchFwdIn.rotary_sin` | 定义 | `RotaryFields` | 错误改动 |
| `BatchFwdIn.rotary_interleaved` | 定义 | `RotaryFields` | 错误改动 |
| `BatchFwdIn.rotary_pos` | 定义 | `RotaryFields` | 错误改动 |
| `batchForward` | 定义 | `BatchForward` | 引用 |
| `FwdState.scale` | 定义 | `BatchForwardMagnitude` | 错误改动 |
| `BwdIn` | 结构 | `Grads`、`GradsMagnitude` | 引用 |
| `Grads` | 结构 | `Grads`、`GradsMagnitude` | 使用者 |
| `grads` | 定义 | `Grads` | 引用 |
| `gradsScale` | 定义 | `GradsMagnitude` | 引用 |
| `BatchBwdIn` | 结构 | `Backward`、`BackwardMagnitude`、`BackwardValid` | 引用 |
| `BatchBwdIn.problem` | 定义 | `Backward` | 错误改动 |
| `BwdState` | 结构 | `Backward`、`BackwardMagnitude`、`BackwardValid` | 引用 |
| `BwdState.Valid` | 定义 | `BackwardValid` | 错误改动 |
| `BwdState.scale` | 定义 | `BackwardMagnitude` | 错误改动 |
| `backward` | 定义 | `Backward`、`BackwardValid` | 引用 |

### `flash_bwd_kernel_sm90`（`Flash3Backward`）

源文件 `specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `FlashAttnBwdSm90_spec` | 定义 | `GradientsState`、`GradientsPre`、`GradientsLaunch`、`GradientsLayout`、`Flash3Buffers` | 引用 |

### `flash_bwd_postprocess_kernel`（`Flash3Postprocess`）

源文件 `specs/CUDA/flash_attention_3/src/hopper/flash_bwd_postprocess_kernel.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `FlashAttnBwdPostprocessConvertdQ_In` | 结构 | `Postprocess`、`PostprocessPre`、`PostprocessLaunch`、`PostprocessLayout`、`Flash3Buffers` | 使用者 |
| `FlashAttnBwdPostprocessConvertdQ_State` | 结构 | `Postprocess`、`PostprocessPre`、`PostprocessLaunch`、`PostprocessLayout`、`Flash3Buffers` | 使用者 |
| `FlashAttnBwdPostprocessConvertdQ_spec` | 定义 | `Postprocess`、`PostprocessPre`、`PostprocessLaunch`、`PostprocessLayout`、`Flash3Buffers` | 引用 |

### `flash_bwd_preprocess_kernel`（`Flash3Preprocess`）

源文件 `specs/CUDA/flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `FlashAttnBwdPreprocess_In` | 结构 | `PreprocessRows`、`PreprocessPadding`、`PreprocessState`、`PreprocessPre`、`PreprocessLaunch`、`PreprocessLayout`、`Flash3Buffers` | 使用者 |
| `FlashAttnBwdPreprocess_State` | 结构 | `PreprocessRows`、`PreprocessPadding`、`PreprocessState`、`PreprocessPre`、`PreprocessLaunch`、`PreprocessLayout`、`Flash3Buffers` | 使用者 |
| `FlashAttnBwdPreprocess_spec` | 定义 | `PreprocessRows`、`PreprocessPadding`、`PreprocessState`、`PreprocessPre`、`PreprocessLaunch`、`PreprocessLayout`、`Flash3Buffers` | 引用 |

### `flash_fwd_combine_kernel`（`Flash3Combine`）

源文件 `specs/CUDA/flash_attention_3/src/hopper/flash_fwd_combine_kernel.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `FlashAttnFwdCombine_In` | 结构 | `Combine`、`CombineKeep`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash3Buffers` | 使用者 |
| `FlashAttnFwdCombine_State` | 结构 | `Combine`、`CombineKeep`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash3Buffers` | 使用者 |
| `FlashAttnFwdCombine_In.scale` | 定义 | `CombineMagnitude` | 错误改动 |
| `FlashAttnFwdCombine_spec` | 定义 | `Combine`、`CombineKeep`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash3Buffers` | 引用 |

### `flash_fwd_kernel_sm90`（`Flash3Forward`）

源文件 `specs/CUDA/flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean`

| PTX 声明 | 种类 | AMD 命题 | 依据 |
| --- | --- | --- | --- |
| `keySplitOf` | 定义 | `ForwardLayout` | 核对 |
| `varlenBlocksOf` | 定义 | `ForwardLaunch` | 核对 |
| `FlashAttnFwdSm90_spec` | 定义 | `ForwardState`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`Flash3Buffers` | 引用 |

## 登记项

### `GemmTypes`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.GemmTypeExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.gemm_type_expected` |
| `AMDGPU.Shared.Gemm.GemmExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.gemm_expected` |
| `AMDGPU.Shared.Gemm.WrittenExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.written_expected` |
| `AMDGPU.Shared.Gemm.StoredExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.stored_expected` |
| `AMDGPU.Shared.Gemm.GroupStartExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.group_start_expected` |
| `AMDGPU.Shared.Gemm.ValidExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.valid_expected` |
| `AMDGPU.Shared.Gemm.WithinExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.within_expected` |
| `AMDGPU.Shared.Gemm.MagnitudesExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.magnitudes_expected` |
| `AMDGPU.Shared.Gemm.IfAccumExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.GemmTypes.if_accum_expected` |

### `Epilogue`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.EpilogueExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.Epilogue.epilogue_expected` |
| `AMDGPU.Shared.Gemm.Sm100OperandsExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.Epilogue.sm100_operands_expected` |

### `Sm100Bf16Gemm`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.Sm100Bf16Expected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.sm100_bf16_expected` |
| `AMDGPU.Shared.Gemm.Sm100Bf16PreExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.sm100_bf16_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm100Bf16LaunchExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.sm100_bf16_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm100Bf16LayoutExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.sm100_bf16_layout_expected` |
| `AMDGPU.Shared.Gemm.MGroupedPsumExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.mgrouped_psum_expected` |
| `AMDGPU.Shared.Gemm.KGroupedPsumExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.kgrouped_psum_expected` |
| `AMDGPU.Shared.Gemm.PsumPreExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.psum_pre_expected` |
| `AMDGPU.Shared.Gemm.PsumLaunchExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.psum_launch_expected` |
| `AMDGPU.Shared.Gemm.PsumLayoutExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.psum_layout_expected` |
| `AMDGPU.Shared.GemmBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm100Bf16Gemm.gemm_buffers_expected` |

### `Sm100Fp8Fp4Gemm1d1d`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.Sm100Fp8Expected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.sm100_fp8_expected` |
| `AMDGPU.Shared.Gemm.Sm100Fp8ScalesExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.sm100_fp8_scales_expected` |
| `AMDGPU.Shared.Gemm.Sm100Fp8PreExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.sm100_fp8_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm100Fp8LaunchExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.sm100_fp8_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm100Fp8LayoutExpected` | `AMDGPU/Shared/KernelGemmSm100Spec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.sm100_fp8_layout_expected` |
| `AMDGPU.Shared.Gemm.Sm100OperandsExpected` | `AMDGPU/Shared/KernelGemmSpec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.sm100_operands_expected` |
| `AMDGPU.Shared.GemmBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm100Fp8Fp4Gemm1d1d.gemm_buffers_expected` |

### `Sm100MqaLogits`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.Sm100LogitsExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_logits_expected` |
| `AMDGPU.Shared.Gemm.Sm100PagedLogitsExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_paged_logits_expected` |
| `AMDGPU.Shared.Gemm.Sm100LogitsPreExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_logits_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm100PagedLogitsPreExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_paged_logits_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm100LogitsLaunchExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_logits_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm100PagedLogitsLaunchExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_paged_logits_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm100LogitsLayoutExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_logits_layout_expected` |
| `AMDGPU.Shared.Gemm.Sm100PagedLogitsLayoutExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.sm100_paged_logits_layout_expected` |
| `AMDGPU.Shared.LogitsBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm100MqaLogits.logits_buffers_expected` |

### `Sm100Tf32HcPrenormGemm`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.PrenormExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm100Tf32HcPrenormGemm.prenorm_expected` |
| `AMDGPU.Shared.Gemm.PrenormCoverExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm100Tf32HcPrenormGemm.prenorm_cover_expected` |
| `AMDGPU.Shared.Gemm.PrenormInputExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm100Tf32HcPrenormGemm.prenorm_input_expected` |
| `AMDGPU.Shared.Gemm.PrenormLayoutExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm100Tf32HcPrenormGemm.prenorm_layout_expected` |
| `AMDGPU.Shared.Gemm.PrenormLaunchExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm100Tf32HcPrenormGemm.prenorm_launch_expected` |
| `AMDGPU.Shared.LogitsBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm100Tf32HcPrenormGemm.logits_buffers_expected` |

### `Sm90Bf16Gemm`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.Sm90Bf16Expected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Bf16Gemm.sm90_bf16_expected` |
| `AMDGPU.Shared.Gemm.Sm90Bf16PreExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Bf16Gemm.sm90_bf16_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm90Bf16LaunchExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Bf16Gemm.sm90_bf16_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm90Bf16LayoutExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Bf16Gemm.sm90_bf16_layout_expected` |
| `AMDGPU.Shared.GemmBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm90Bf16Gemm.gemm_buffers_expected` |

### `Sm90Fp8Gemm1d1d`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.Sm90Fp81d1dExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d1d.sm90_fp8_1d1d_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d1dScalesExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d1d.sm90_fp8_1d1d_scales_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d1dPreExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d1d.sm90_fp8_1d1d_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d1dLaunchExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d1d.sm90_fp8_1d1d_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d1dLayoutExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d1d.sm90_fp8_1d1d_layout_expected` |
| `AMDGPU.Shared.GemmBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d1d.gemm_buffers_expected` |

### `Sm90Fp8Gemm1d2d`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.Sm90Fp81d2dExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d2d.sm90_fp8_1d2d_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d2dScalesExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d2d.sm90_fp8_1d2d_scales_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d2dPreExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d2d.sm90_fp8_1d2d_pre_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d2dLaunchExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d2d.sm90_fp8_1d2d_launch_expected` |
| `AMDGPU.Shared.Gemm.Sm90Fp81d2dLayoutExpected` | `AMDGPU/Shared/KernelGemmSm90Spec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d2d.sm90_fp8_1d2d_layout_expected` |
| `AMDGPU.Shared.GemmBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8Gemm1d2d.gemm_buffers_expected` |

### `Sm90Fp8MqaLogits`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.LogitsExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8MqaLogits.logits_expected` |
| `AMDGPU.Shared.Gemm.LogitsPreExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8MqaLogits.logits_pre_expected` |
| `AMDGPU.Shared.Gemm.LogitsLaunchExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8MqaLogits.logits_launch_expected` |
| `AMDGPU.Shared.Gemm.LogitsLayoutExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8MqaLogits.logits_layout_expected` |
| `AMDGPU.Shared.LogitsBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8MqaLogits.logits_buffers_expected` |

### `Sm90Fp8PagedMqaLogits`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.PagedLogitsExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8PagedMqaLogits.paged_logits_expected` |
| `AMDGPU.Shared.Gemm.PagedLogitsPreExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8PagedMqaLogits.paged_logits_pre_expected` |
| `AMDGPU.Shared.Gemm.PagedLogitsLaunchExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8PagedMqaLogits.paged_logits_launch_expected` |
| `AMDGPU.Shared.Gemm.PagedLogitsLayoutExpected` | `AMDGPU/Shared/KernelGemmLogitsSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8PagedMqaLogits.paged_logits_layout_expected` |
| `AMDGPU.Shared.LogitsBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm90Fp8PagedMqaLogits.logits_buffers_expected` |

### `Sm90Tf32HcPrenormGemm`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.PrenormExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm90Tf32HcPrenormGemm.prenorm_expected` |
| `AMDGPU.Shared.Gemm.PrenormCoverExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm90Tf32HcPrenormGemm.prenorm_cover_expected` |
| `AMDGPU.Shared.Gemm.PrenormInputExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm90Tf32HcPrenormGemm.prenorm_input_expected` |
| `AMDGPU.Shared.Gemm.PrenormLayoutExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm90Tf32HcPrenormGemm.prenorm_layout_expected` |
| `AMDGPU.Shared.Gemm.PrenormLaunchExpected` | `AMDGPU/Shared/KernelGemmPrenormSpec.lean` | `AMDGPU.Shared.Rows.Sm90Tf32HcPrenormGemm.prenorm_launch_expected` |
| `AMDGPU.Shared.LogitsBuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Sm90Tf32HcPrenormGemm.logits_buffers_expected` |

### `Sm100BmkBnkMn`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.BatchedExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm100BmkBnkMn.batched_expected` |
| `AMDGPU.Shared.Gemm.BatchedPreExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm100BmkBnkMn.batched_pre_expected` |
| `AMDGPU.Shared.Gemm.BatchedLaunchExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm100BmkBnkMn.batched_launch_expected` |
| `AMDGPU.Shared.Gemm.BatchedLayoutExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm100BmkBnkMn.batched_layout_expected` |
| `AMDGPU.Shared.Gemm.BatchedBuffersExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm100BmkBnkMn.batched_buffers_expected` |

### `Sm90BmkBnkMn`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Gemm.BatchedExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm90BmkBnkMn.batched_expected` |
| `AMDGPU.Shared.Gemm.BatchedPreExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm90BmkBnkMn.batched_pre_expected` |
| `AMDGPU.Shared.Gemm.BatchedLaunchExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm90BmkBnkMn.batched_launch_expected` |
| `AMDGPU.Shared.Gemm.BatchedLayoutExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm90BmkBnkMn.batched_layout_expected` |
| `AMDGPU.Shared.Gemm.BatchedBuffersExpected` | `AMDGPU/Shared/KernelGemmBatchedSpec.lean` | `AMDGPU.Shared.Rows.Sm90BmkBnkMn.batched_buffers_expected` |

### `Flash2Problem`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash2.ScoresExpected` | `AMDGPU/Shared/KernelFlash2Spec.lean` | `AMDGPU.Shared.Rows.Flash2Problem.scores_expected` |
| `AMDGPU.Shared.Flash2.ScoresFormulaExpected` | `AMDGPU/Shared/KernelFlash2Spec.lean` | `AMDGPU.Shared.Rows.Flash2Problem.scores_formula_expected` |
| `AMDGPU.Shared.Flash2.DscoresExpected` | `AMDGPU/Shared/KernelFlash2Spec.lean` | `AMDGPU.Shared.Rows.Flash2Problem.dscores_expected` |
| `AMDGPU.Shared.Flash2.DscoresFormulaExpected` | `AMDGPU/Shared/KernelFlash2Spec.lean` | `AMDGPU.Shared.Rows.Flash2Problem.dscores_formula_expected` |
| `AMDGPU.Shared.Flash2.VisibleExpected` | `AMDGPU/Shared/KernelFlash2Spec.lean` | `AMDGPU.Shared.Rows.Flash2Problem.visible_expected` |
| `AMDGPU.Shared.Flash2.BatchProblemExpected` | `AMDGPU/Shared/KernelFlash2Spec.lean` | `AMDGPU.Shared.Rows.Flash2Problem.batch_problem_expected` |

### `Flash2Backward`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash2.AccumPlaceExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.accum_place_expected` |
| `AMDGPU.Shared.Flash2.DotDoOExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dot_do_o_expected` |
| `AMDGPU.Shared.Flash2.DotDoOStateExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dot_do_o_state_expected` |
| `AMDGPU.Shared.Flash2.DotDoOPreExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dot_do_o_pre_expected` |
| `AMDGPU.Shared.Flash2.DotDoOLaunchExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dot_do_o_launch_expected` |
| `AMDGPU.Shared.Flash2.DotDoOLayoutExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dot_do_o_layout_expected` |
| `AMDGPU.Shared.Flash2.DqAccumExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dq_accum_expected` |
| `AMDGPU.Shared.Flash2.DkDvExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dk_dv_expected` |
| `AMDGPU.Shared.Flash2.DqDkDvPreExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dq_dk_dv_pre_expected` |
| `AMDGPU.Shared.Flash2.DqDkDvLaunchExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dq_dk_dv_launch_expected` |
| `AMDGPU.Shared.Flash2.DqDkDvLayoutExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.dq_dk_dv_layout_expected` |
| `AMDGPU.Shared.Flash2.ConvertDqExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.convert_dq_expected` |
| `AMDGPU.Shared.Flash2.ConvertDqPreExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.convert_dq_pre_expected` |
| `AMDGPU.Shared.Flash2.ConvertDqLaunchExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.convert_dq_launch_expected` |
| `AMDGPU.Shared.Flash2.ConvertDqLayoutExpected` | `AMDGPU/Shared/KernelFlash2BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.convert_dq_layout_expected` |
| `AMDGPU.Shared.Flash2BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash2Backward.flash2_buffers_expected` |
| `AMDGPU.AITER.BwdNoncausal.DescriptorExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.descriptor_expected` |
| `AMDGPU.AITER.BwdNoncausal.VarsFit` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.vars_fit` |
| `AMDGPU.AITER.BwdNoncausal.BindingExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.binding_expected` |
| `AMDGPU.AITER.BwdNoncausal.DivisibilityExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.divisibility_expected` |
| `AMDGPU.AITER.BwdNoncausal.BuildExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.build_expected` |
| `AMDGPU.AITER.BwdNoncausal.SupportedExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.supported_expected` |
| `AMDGPU.AITER.BwdNoncausal.ResultExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.result_expected` |
| `AMDGPU.AITER.BwdNoncausal.PreExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.pre_expected` |
| `AMDGPU.AITER.BwdNoncausal.DomainExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.domain_expected` |
| `AMDGPU.AITER.BwdNoncausal.ToleranceDomainExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.tolerance_domain_expected` |
| `AMDGPU.AITER.BwdNoncausal.LseRangeAlone` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.lse_range_alone` |
| `AMDGPU.AITER.BwdNoncausal.LaunchExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.launch_expected` |
| `AMDGPU.AITER.BwdNoncausal.LaunchExists` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.launch_exists` |
| `AMDGPU.AITER.BwdNoncausal.LayoutExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.layout_expected` |
| `AMDGPU.AITER.BwdNoncausal.BuffersExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.buffers_expected` |
| `AMDGPU.AITER.BwdNoncausal.SatisfiableExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.satisfiable_expected` |
| `AMDGPU.AITER.BwdNoncausal.ToleranceSatisfiableExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.tolerance_satisfiable_expected` |
| `AMDGPU.AITER.BwdNoncausal.MemSpecExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.mem_spec_expected` |
| `AMDGPU.AITER.BwdNoncausal.SizesExpected` | `AMDGPU/AITER/BwdNoncausal.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.sizes_expected` |
| `AMDGPU.AITER.AttentionSelect.BackwardCoversExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.backward_covers_expected` |
| `AMDGPU.AITER.AttentionSelect.BackwardServedExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.backward_served_expected` |
| `AMDGPU.AITER.AttentionSelect.BackwardContractExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.backward_contract_expected` |
| `AMDGPU.AITER.AttentionSelect.BackwardBoundaryExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Backward.BwdNoncausal.backward_boundary_expected` |

### `Flash2Forward`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash2.ForwardExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.forward_expected` |
| `AMDGPU.Shared.Flash2.ForwardPreExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.forward_pre_expected` |
| `AMDGPU.Shared.Flash2.ForwardLaunchExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.forward_launch_expected` |
| `AMDGPU.Shared.Flash2.ForwardLayoutExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.forward_layout_expected` |
| `AMDGPU.Shared.Flash2.CacheAppendExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.cache_append_expected` |
| `AMDGPU.Shared.Flash2.CacheKeepExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.cache_keep_expected` |
| `AMDGPU.Shared.Flash2.SplitForwardExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.split_forward_expected` |
| `AMDGPU.Shared.Flash2.SplitForwardPreExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.split_forward_pre_expected` |
| `AMDGPU.Shared.Flash2.SplitForwardLaunchExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.split_forward_launch_expected` |
| `AMDGPU.Shared.Flash2.SplitForwardLayoutExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.split_forward_layout_expected` |
| `AMDGPU.Shared.Flash2.CombineExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.combine_expected` |
| `AMDGPU.Shared.Flash2.CombinePreExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.combine_pre_expected` |
| `AMDGPU.Shared.Flash2.CombineLaunchExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.combine_launch_expected` |
| `AMDGPU.Shared.Flash2.CombineLayoutExpected` | `AMDGPU/Shared/KernelFlash2FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.combine_layout_expected` |
| `AMDGPU.Shared.Flash2BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash2Forward.flash2_buffers_expected` |
| `AMDGPU.AITER.AttnFwd.DescriptorExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.descriptor_expected` |
| `AMDGPU.AITER.AttnFwd.TargetDescriptorExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.target_descriptor_expected` |
| `AMDGPU.AITER.AttnFwd.VarsFit` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.vars_fit` |
| `AMDGPU.AITER.AttnFwd.BindingExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.binding_expected` |
| `AMDGPU.AITER.AttnFwd.DivisibilityExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.divisibility_expected` |
| `AMDGPU.AITER.AttnFwd.BuildExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.build_expected` |
| `AMDGPU.AITER.AttnFwd.SupportedExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.supported_expected` |
| `AMDGPU.AITER.AttnFwd.ResultExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.result_expected` |
| `AMDGPU.AITER.AttnFwd.PreExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.pre_expected` |
| `AMDGPU.AITER.AttnFwd.LaunchExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.launch_expected` |
| `AMDGPU.AITER.AttnFwd.LaunchExists` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.launch_exists` |
| `AMDGPU.AITER.AttnFwd.LayoutExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.layout_expected` |
| `AMDGPU.AITER.AttnFwd.BuffersExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.buffers_expected` |
| `AMDGPU.AITER.AttnFwd.SatisfiableExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.satisfiable_expected` |
| `AMDGPU.AITER.AttnFwd.TargetSatisfiableExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.target_satisfiable_expected` |
| `AMDGPU.AITER.AttnFwd.MemSpecExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.mem_spec_expected` |
| `AMDGPU.AITER.AttnFwd.SizesExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.sizes_expected` |
| `AMDGPU.AITER.AttnFwd.DomainExpected` | `AMDGPU/AITER/AttnFwd.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.domain_expected` |
| `AMDGPU.AITER.AttentionSelect.ForwardCoversExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.forward_covers_expected` |
| `AMDGPU.AITER.AttentionSelect.ForwardServedExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.forward_served_expected` |
| `AMDGPU.AITER.AttentionSelect.ForwardContractExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.forward_contract_expected` |
| `AMDGPU.AITER.AttentionSelect.ForwardBoundaryExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.forward_boundary_expected` |
| `AMDGPU.AITER.AttentionSelect.ConfigsExpected` | `AMDGPU/AITER/AttentionSelect.lean` | `AMDGPU.Shared.Rows.Flash2Forward.AttnFwd.configs_expected` |

### `Flash3Problem`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash3.ScoresExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.scores_expected` |
| `AMDGPU.Shared.Flash3.HostScaleExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.host_scale_expected` |
| `AMDGPU.Shared.Flash3.DscoresExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.dscores_expected` |
| `AMDGPU.Shared.Flash3.DscoresValueExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.dscores_value_expected` |
| `AMDGPU.Shared.Flash3.VisibleExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.visible_expected` |
| `AMDGPU.Shared.Flash3.ForwardExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.forward_expected` |
| `AMDGPU.Shared.Flash3.BatchForwardExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.batch_forward_expected` |
| `AMDGPU.Shared.Flash3.ForwardMagnitudeExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.forward_magnitude_expected` |
| `AMDGPU.Shared.Flash3.BatchForwardMagnitudeExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.batch_forward_magnitude_expected` |
| `AMDGPU.Shared.Flash3.ForwardValidExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.forward_valid_expected` |
| `AMDGPU.Shared.Flash3.RotaryFieldsExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.rotary_fields_expected` |
| `AMDGPU.Shared.Flash3.GradsExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.grads_expected` |
| `AMDGPU.Shared.Flash3.GradsMagnitudeExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.grads_magnitude_expected` |
| `AMDGPU.Shared.Flash3.BackwardExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.backward_expected` |
| `AMDGPU.Shared.Flash3.BackwardMagnitudeExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.backward_magnitude_expected` |
| `AMDGPU.Shared.Flash3.BackwardValidExpected` | `AMDGPU/Shared/KernelFlash3Spec.lean` | `AMDGPU.Shared.Rows.Flash3Problem.backward_valid_expected` |

### `Flash3Backward`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash3.GradientsStateExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Backward.gradients_state_expected` |
| `AMDGPU.Shared.Flash3.GradientsPreExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Backward.gradients_pre_expected` |
| `AMDGPU.Shared.Flash3.GradientsLaunchExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Backward.gradients_launch_expected` |
| `AMDGPU.Shared.Flash3.GradientsLayoutExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Backward.gradients_layout_expected` |
| `AMDGPU.Shared.Flash3BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash3Backward.flash3_buffers_expected` |

### `Flash3Postprocess`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash3.PostprocessExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Postprocess.postprocess_expected` |
| `AMDGPU.Shared.Flash3.PostprocessPreExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Postprocess.postprocess_pre_expected` |
| `AMDGPU.Shared.Flash3.PostprocessLaunchExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Postprocess.postprocess_launch_expected` |
| `AMDGPU.Shared.Flash3.PostprocessLayoutExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Postprocess.postprocess_layout_expected` |
| `AMDGPU.Shared.Flash3BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash3Postprocess.flash3_buffers_expected` |

### `Flash3Preprocess`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash3.WarpgroupPlaceExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.warpgroup_place_expected` |
| `AMDGPU.Shared.Flash3.PreprocessRowsExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.preprocess_rows_expected` |
| `AMDGPU.Shared.Flash3.PreprocessPaddingExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.preprocess_padding_expected` |
| `AMDGPU.Shared.Flash3.PreprocessStateExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.preprocess_state_expected` |
| `AMDGPU.Shared.Flash3.PreprocessPreExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.preprocess_pre_expected` |
| `AMDGPU.Shared.Flash3.PreprocessLaunchExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.preprocess_launch_expected` |
| `AMDGPU.Shared.Flash3.PreprocessLayoutExpected` | `AMDGPU/Shared/KernelFlash3BwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.preprocess_layout_expected` |
| `AMDGPU.Shared.Flash3BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash3Preprocess.flash3_buffers_expected` |

### `Flash3Combine`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash3.CombineExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.combine_expected` |
| `AMDGPU.Shared.Flash3.CombineKeepExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.combine_keep_expected` |
| `AMDGPU.Shared.Flash3.CombineMagnitudeExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.combine_magnitude_expected` |
| `AMDGPU.Shared.Flash3.CombinePreExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.combine_pre_expected` |
| `AMDGPU.Shared.Flash3.CombineLaunchExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.combine_launch_expected` |
| `AMDGPU.Shared.Flash3.CombineLayoutExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.combine_layout_expected` |
| `AMDGPU.Shared.Flash3BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash3Combine.flash3_buffers_expected` |

### `Flash3Forward`

| 命题 | 命题模块 | 定理 |
| --- | --- | --- |
| `AMDGPU.Shared.Flash3.ForwardStateExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Forward.forward_state_expected` |
| `AMDGPU.Shared.Flash3.ForwardPreExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Forward.forward_pre_expected` |
| `AMDGPU.Shared.Flash3.ForwardLaunchExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Forward.forward_launch_expected` |
| `AMDGPU.Shared.Flash3.ForwardLayoutExpected` | `AMDGPU/Shared/KernelFlash3FwdSpec.lean` | `AMDGPU.Shared.Rows.Flash3Forward.forward_layout_expected` |
| `AMDGPU.Shared.Flash3BuffersExpected` | `AMDGPU/Shared/KernelBuffersSpec.lean` | `AMDGPU.Shared.Rows.Flash3Forward.flash3_buffers_expected` |
