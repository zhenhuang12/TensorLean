# `specs` 行的规格与独立命题

[specs-coverage.tsv](specs-coverage.tsv) 逐条列出 23 个规格文件和两个 AITER 规格中的定义、布局条目与结构字段，以及约束它的定理和被拒绝的错误改动数。两个架构共用这些命题，因为 23 个文件的传递 import 不含 PTX 语义、前端或重建模块。**23 行均保持 `todo`。** 这里只证明规格本身符合预期，未证明任何 AMD 机器码。

## 方法

脚本对每个定义、条件、容差、量级、布局条目和值做一处错误改动，再检查 [specs/AMDGPU/Shared](../../../specs/AMDGPU/Shared) 的证明能否通过。证明失败记为拒绝。为节省时间，会先略去不涉及该改动的证明。每种略去方式都另跑未改动的对照，对照必须通过。因证明超过心跳上限而失败的改动也计为拒绝。

| 结果 | 含义 |
| --- | --- |
| 拒绝 | 改动使某条命题的证明失败 |
| 不成立 | 改动后的规格自身无法通过类型检查或解析，未检验命题 |
| 接受 | 证明仍通过，见下文 |
| 未跑 | 尚未检验 |

## 结果

命题 `X` 指 `XExpected`，定理名为其蛇形写法加 `_expected`。命题在 `<模块>Spec`，证明在 `<模块>`，均位于命名空间 `AMDGPU.Shared` 之下。

| 规格文件 | 模块与命题 | 拒绝 | 不成立 | 接受 | 未跑 |
| --- | --- | ---: | ---: | ---: | ---: |
| `types` | `KernelGemm`：`GemmType`、`Gemm`、`Written`、`Stored`、`GroupStart`、`Valid`、`Within`、`Magnitudes`、`IfAccum` | 73 | 19 | 1 | 0 |
| `operators` | `KernelGemm`：`Epilogue`、`Sm100Operands` | 6 | 0 | 0 | 0 |
| `sm100_bf16_gemm` | `KernelGemmSm100`：`Sm100Bf16`、`Sm100Bf16Pre`、`Sm100Bf16Launch`、`Sm100Bf16Layout`、`MGroupedPsum`、`KGroupedPsum`、`PsumPre`、`PsumLaunch`、`PsumLayout`、`GemmBuffers` | 846 | 22 | 4 | 0 |
| `sm100_fp8_fp4_gemm_1d1d` | `KernelGemmSm100`：`Sm100Fp8`、`Sm100Fp8Scales`、`Sm100Fp8Pre`、`Sm100Fp8Launch`、`Sm100Fp8Layout`、`Sm100Operands`、`GemmBuffers` | 917 | 13 | 27 | 0 |
| `sm90_bf16_gemm` | `KernelGemmSm90`：`Sm90Bf16`、`Sm90Bf16Pre`、`Sm90Bf16Launch`、`Sm90Bf16Layout`、`GemmBuffers` | 410 | 7 | 0 | 0 |
| `sm90_fp8_gemm_1d1d` | `KernelGemmSm90`：`Sm90Fp81d1d`、`Sm90Fp81d1dScales`、`Sm90Fp81d1dPre`、`Sm90Fp81d1dLaunch`、`Sm90Fp81d1dLayout`、`GemmBuffers` | 188 | 7 | 0 | 0 |
| `sm90_fp8_gemm_1d2d` | `KernelGemmSm90`：`Sm90Fp81d2d`、`Sm90Fp81d2dScales`、`Sm90Fp81d2dPre`、`Sm90Fp81d2dLaunch`、`Sm90Fp81d2dLayout`、`GemmBuffers` | 373 | 4 | 6 | 0 |
| `sm90_fp8_mqa_logits` | `KernelGemmLogits`：`Logits`、`LogitsPre`、`LogitsLaunch`、`LogitsLayout`、`LogitsBuffers` | 99 | 5 | 0 | 0 |
| `sm90_fp8_paged_mqa_logits` | `KernelGemmLogits`：`PagedLogits`、`PagedLogitsPre`、`PagedLogitsLaunch`、`PagedLogitsLayout`、`LogitsBuffers` | 177 | 9 | 1 | 0 |
| `sm100_mqa_logits` | `KernelGemmLogits`：`Sm100Logits`、`Sm100PagedLogits`、`Sm100LogitsPre`、`Sm100PagedLogitsPre`、`Sm100LogitsLaunch`、`Sm100PagedLogitsLaunch`、`Sm100LogitsLayout`、`Sm100PagedLogitsLayout`、`LogitsBuffers` | 329 | 18 | 1 | 0 |
| `sm90_tf32_hc_prenorm_gemm` | `KernelGemmPrenorm`：`Prenorm`、`PrenormCover`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 75 | 5 | 0 | 0 |
| `sm100_tf32_hc_prenorm_gemm` | `KernelGemmPrenorm`：`Prenorm`、`PrenormCover`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 65 | 1 | 0 | 0 |
| `FA2 flash` | `KernelFlash2`：`Scores`、`ScoresFormula`、`Dscores`、`DscoresFormula`、`Visible`、`BatchProblem` | 44 | 12 | 0 | 0 |
| `flash_bwd_launch_template` | `KernelFlash2Bwd`：`AccumPlace`、`DotDoO`、`DotDoOState`、`DotDoOPre`、`DotDoOLaunch`、`DotDoOLayout`、`DqAccum`、`DkDv`、`DqDkDvPre`、`DqDkDvLaunch`、`DqDkDvLayout`、`ConvertDq`、`ConvertDqPre`、`ConvertDqLaunch`、`ConvertDqLayout`、`Flash2Buffers` | 547 | 26 | 0 | 0 |
| `flash_fwd_launch_template` | `KernelFlash2Fwd`：`Forward`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`CacheAppend`、`CacheKeep`、`SplitForward`、`SplitForwardPre`、`SplitForwardLaunch`、`SplitForwardLayout`、`Combine`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash2Buffers` | 716 | 55 | 0 | 0 |
| `FA3 flash` | `KernelFlash3`：`Scores`、`HostScale`、`Dscores`、`DscoresValue`、`Visible`、`Forward`、`BatchForward`、`ForwardMagnitude`、`BatchForwardMagnitude`、`ForwardValid`、`RotaryFields`、`Grads`、`GradsMagnitude`、`Backward`、`BackwardMagnitude`、`BackwardValid` | 187 | 64 | 3 | 0 |
| `flash_bwd_preprocess_kernel` | `KernelFlash3Bwd`：`WarpgroupPlace`、`PreprocessRows`、`PreprocessPadding`、`PreprocessState`、`PreprocessPre`、`PreprocessLaunch`、`PreprocessLayout`、`Flash3Buffers` | 125 | 6 | 0 | 0 |
| `flash_bwd_kernel_sm90` | `KernelFlash3Bwd`：`GradientsState`、`GradientsPre`、`GradientsLaunch`、`GradientsLayout`、`Flash3Buffers` | 374 | 4 | 0 | 0 |
| `flash_bwd_postprocess_kernel` | `KernelFlash3Bwd`：`Postprocess`、`PostprocessPre`、`PostprocessLaunch`、`PostprocessLayout`、`Flash3Buffers` | 91 | 0 | 0 | 0 |
| `AttnFwd` | `AMDGPU.AITER.AttnFwd` 的 18 条命题 | 248 | 8 | 1 | 0 |
| `BwdNoncausal` | `AMDGPU.AITER.BwdNoncausal` 的 19 条命题 | 359 | 17 | 2 | 0 |
| `flash_fwd_combine_kernel` | `KernelFlash3Fwd`：`Combine`、`CombineKeep`、`CombineMagnitude`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash3Buffers` | 146 | 3 | 1 | 0 |
| `flash_fwd_kernel_sm90` | `KernelFlash3Fwd`：`ForwardState`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`Flash3Buffers` | 457 | 4 | 1 | 0 |
| `sm90_bmk_bnk_mn` | `KernelGemmBatched`：`Batched`、`BatchedPre`、`BatchedLaunch`、`BatchedLayout`、`BatchedBuffers` | 107 | 18 | 4 | 0 |
| `sm100_bmk_bnk_mn` | `KernelGemmBatched`：同上 | 111 | 16 | 6 | 0 |
| 合计 | | 7070 | 343 | 58 | 0 |

## 仍被接受的改动

两个 `bmk` 文件的 10 处等价改动按算术判定，其余等价的改动由 [KernelEquivalent.lean](../../../specs/AMDGPU/Shared/KernelEquivalent.lean) 证明：改动前后的定义相等，或条件等价。此外有 20 条改动在略去部分证明时被接受（FA3 forward 12 条、FA3 backward 6 条、FA2 split-KV 2 条），按完整证明重跑后全部被拒绝。

| 位置 | 定义 | 改动 | 原文 | 判定 |
| --- | --- | --- | --- | --- |
| `types.lean` 103 | `blockGroup` | token 1 | `1` | 等价，`block_group_default` |
| `sm100_bf16_gemm.lean` 29 | `mGroupedWithPadding` | token 1600000 | `1600000` | `maxHeartbeats` 数值，只影响编译时限 |
| `sm100_bf16_gemm.lean` 727 | `mPsumOutput` | token 0 | `0` | 等价，`psum_output_group` |
| `sm100_bf16_gemm.lean` 729 | `mPsumOutput` | token 800000 | `800000` | `maxHeartbeats` 数值，只影响编译时限 |
| `sm100_bf16_gemm.lean` 841 | `kPsumGemm` | token 800000 | `800000` | `maxHeartbeats` 数值，只影响编译时限 |
| `sm100_fp8_fp4_gemm_1d1d.lean` 76 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_group` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 76 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_group` `first_of_one` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 77 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_group` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 77 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_group` `first_of_one` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 80 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_group` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 80 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_group` `first_of_one` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 88 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_group` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 88 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_group` `first_of_one` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 90 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_group` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 90 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_group` `first_of_one` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 103 | `dequant` | token 1600000 | `1600000` | `maxHeartbeats` 数值，只影响编译时限 |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` | 等价，`scale_lower_bound` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` | 等价，`scale_lower_bound` |
| `sm90_fp8_gemm_1d2d.lean` 41 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_1d2d_group` |
| `sm90_fp8_gemm_1d2d.lean` 41 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_1d2d_group` `first_of_one` |
| `sm90_fp8_gemm_1d2d.lean` 42 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_1d2d_group` |
| `sm90_fp8_gemm_1d2d.lean` 42 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_1d2d_group` `first_of_one` |
| `sm90_fp8_gemm_1d2d.lean` 45 | `dequant` | token 0 | `0` | 等价，`fp8_dequant_1d2d_group` |
| `sm90_fp8_gemm_1d2d.lean` 45 | `dequant` | token 1 | `1` | 等价，`fp8_dequant_1d2d_group` `first_of_one` |
| `sm90_fp8_paged_mqa_logits.lean` 80 | `splits` | string | `"Empty SMs … land on atom_idx == 0"` | 注释中的文字 |
| `sm100_mqa_logits.lean` 202 | `ScheduleValid` | token 0 | `0` | 等价，`schedule_default` |
| `flash.lean` 134 | `forward` | token 0 | `0` | 等价，`forward_start` |
| `flash.lean` 164 | `forwardScale` | token 0 | `0` | 等价，`forward_scale_start` |
| `flash.lean` 362 | `problem` | value | `none` | 等价，`no_qv` |
| `sm90_bmk_bnk_mn.lean` 38 | `sm90_bmn_bnk_mn_gemm_impl_spec` | token = | `=` | 等价，自然数上 `x = 0` 与 `x ≤ 0` 相同 |
| `sm90_bmk_bnk_mn.lean` 38 | `sm90_bmn_bnk_mn_gemm_impl_spec` | token = | `=` | 等价，自然数上 `x = 0` 与 `x ≤ 0` 相同 |
| `sm90_bmk_bnk_mn.lean` 60 | `sm90_bmn_bnk_mn_gemm_impl_spec` | token 128 | `128` | 等价，改为 129 后整数商不变 |
| `sm90_bmk_bnk_mn.lean` 66 | `sm90_bmn_bnk_mn_gemm_impl_spec` | token 128 | `128` | 等价，改为 129 后整数商不变 |
| `sm100_bmk_bnk_mn.lean` 36 | `sm100_bmn_bnk_mn_gemm_impl_spec` | token = | `=` | 等价，自然数上 `x = 0` 与 `x ≤ 0` 相同 |
| `sm100_bmk_bnk_mn.lean` 36 | `sm100_bmn_bnk_mn_gemm_impl_spec` | token = | `=` | 等价，自然数上 `x = 0` 与 `x ≤ 0` 相同 |
| `sm100_bmk_bnk_mn.lean` 58 | `sm100_bmn_bnk_mn_gemm_impl_spec` | token 128 | `128` | 等价，改为 129 后整数商不变 |
| `sm100_bmk_bnk_mn.lean` 64 | `sm100_bmn_bnk_mn_gemm_impl_spec` | token 128 | `128` | 等价，改为 129 后整数商不变 |
| `sm100_bmk_bnk_mn.lean` 73 | `sm100_bmn_bnk_mn_gemm_impl_spec` | token 128 | `128` | 等价，改为 129 后整数商不变 |
| `sm100_bmk_bnk_mn.lean` 100 | `sm100_bmn_bnk_mn_gemm_impl_spec` | token 128 | `128` | 等价，改为 129 后整数商不变 |
| `AttnFwd.lean` 60 | `Outputs` | token 1600000 | `1600000` | `maxHeartbeats` 数值，只影响编译时限 |
| `BwdNoncausal.lean` 61 | `flash` | token 0 | `0` | 等价，`one_split` |
| `BwdNoncausal.lean` 94 | `ProbabilityInRange` | token 1600000 | `1600000` | `maxHeartbeats` 数值，只影响编译时限 |
| `flash_fwd_combine_kernel.lean` 52 | `scale` | token 1600000 | `1600000` | `maxHeartbeats` 数值，只影响编译时限 |
| `flash_fwd_kernel_sm90.lean` 72 | `varlenBlocksOf` | token 12800000 | `12800000` | `maxHeartbeats` 数值，只影响编译时限 |

## 评审后重跑的改动

两个 `bmk` 文件的 252 处改动于 2027-01-01 在 a16-31 上检验，未改动的对照通过。其余文件的统计取自增加输入数、独立操作数和 `MemSpec` 命题之前。补充命题后在 a16-31 上重跑了下列改动。「否定」指在改动后的规格上由 Lean 内核检查了命题的否定。「剩余目标」指证明留下的目标是假的等式或等价。

| 改动 | 结果 | 依据 |
| --- | --- | --- |
| GEMM、logits、prenorm 的 36 个布局各多一条输入 | 命题为假 | 否定，逐布局证明，共 37 个情形，psum 按列布局的两种累加各计一个 |
| 三个 `dequant` 的 normal 分支改为 `2a`、`b / 2`，乘积不变 | `Sm100Fp8Pre`、`Sm90Fp81d1dPre`、`Sm90Fp81d2dPre` 为假 | 否定，反例的操作数为 6 |
| 两个 AITER `memSpec` 的 `divisibleBy` 改为 `[]` | 两个 `MemSpec` 为假 | 否定，覆盖两目标和 `toleranceMemSpec` |
| 两个 AITER `memSpec` 的 `binding` 去掉第一个变量 | 两个 `MemSpec` 为假 | 否定，覆盖同上 |
| 两个 AITER `memSpec` 的 `abi` 改为 LDS 0 字节 | `BwdNoncausal.MemSpec` 与 `AttnFwd.Sizes` 为假 | 否定 |
| `dqAccumRow` 交换 `8` 与 `16` 两项 | `DotDoOLayout`、`DqDkDvLayout`、`ConvertDqLayout` 被拒绝 | 剩余目标 |
| `dqAccumCol` 改变列内顺序 | 同上三个布局命题被拒绝 | 剩余目标 |
| 放宽 FA2、FA3、logits 的 `Pre` 上界，共 11 处 | 对应 `Pre` 命题被拒绝 | 剩余目标，如 `Nn ≤ 3 ↔ Nn ≤ 2` |
| `types`、`operators`、FA2 `flash` 的其他反向改动 | 对应证明失败 | 部分剩余目标为假，其余为证明步骤不再匹配 |

## 只有不成立改动的条目

以下 26 个条目的改动都无法通过类型检查或解析。类型声明的字段类型一旦改变，使用它的规格就不能通过类型检查，这些字段由 [specs-coverage.tsv](specs-coverage.tsv) 中 `field` 行列出的命题约束。`IfAccum` 另在 a16-40 上单独检查了两处改动，均被拒绝。`f_machine_of_Ln_zero` 是定理，由 `CacheKeep` 重述。combine 第 225 行的条件另有同一条件的其他改动被拒绝。

| 组 | 定义 | 条目 | 行 |
| --- | --- | --- | ---: |
| `types` | `IfAccum` | `definition` | 165 |
| `types` | `GemmIn` | `definition` | 89 |
| `logits` | `Sm90PagedMqaLogitsIn` | `definition` | 96 |
| `fa2` | `Attn` | `definition` | 30 |
| `fa2` | `BatchAttn` | `definition` | 78 |
| `fa2b` | `flash_bwd_dot_do_o_kernel_Out` | `definition` | 70 |
| `fa2b` | `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In` | `definition` | 318 |
| `fa2b` | `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_Out` | `definition` | 334 |
| `fa2f` | `flash_fwd_splitkv_kernel_In` | `definition` | 334 |
| `fa2f` | `f_machine_of_Ln_zero` | `definition` | 883 |
| `fa3` | `Attn` | `definition` | 41 |
| `fa3` | `FwdIn` | `definition` | 104 |
| `fa3` | `FwdOut` | `definition` | 108 |
| `fa3` | `BatchFwdIn` | `definition` | 188 |
| `fa3` | `FwdState` | `definition` | 212 |
| `fa3` | `BwdIn` | `definition` | 285 |
| `fa3` | `Grads` | `definition` | 293 |
| `fa3` | `BatchBwdIn` | `definition` | 336 |
| `fa3` | `BwdState` | `definition` | 376 |
| `aiterf` | `Inputs` | `definition` | 50 |
| `aiterf` | `tensorAt` | `definition` | 150 |
| `aiterb` | `Inputs` | `definition` | 40 |
| `aiterb` | `Outputs` | `definition` | 47 |
| `aiterb` | `tensorAt` | `definition` | 213 |
| `aiterb` | `toleranceMemSpec` | `definition` | 271 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `holds strengthened` | 225 |

## 构建与公理

在 a16-31（smc300x-ccs-aus-a16-31）上构建本页所在提交的 Lean 源码：

| 目标 | 结果 |
| --- | --- |
| `lake -d lean build AMDGPUCore` | 通过，3284 jobs |
| `lake -d specs build AMDGPUSpecs` | 通过，3020 jobs |
| `lake -d specs build Specs` | 通过，2690 jobs |

`KernelRegistered` 传递导入的 `AMDGPU.Shared.Kernel*` 和 `AMDGPU.AITER.*` 模块共 43 个。其中 1081 条具名定理（375 条 `_expected`，含按行重述的 202 条）只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。它们的传递 import 不含 `PtxSem`、`Frontend`、`Reconstruct` 和 `ProofCore`。

两个 `bmk` 文件的 `KernelGemmBatched` 在此之后加入。2027-01-01 在 a16-31 上重新核对了 `KernelRegistered`，共 215 条按行登记的定理，逐条与所登记的命题类型一致，公理同上。`KernelGemmBatched`、`KernelRegistered` 和 `KernelLayoutRejects` 另通过 `leanchecker`。上表的改动试验在布局命题改为各自量化之前完成，尚未重跑。

## 缺口

- README 对 `specs` 行还要求绑定到等价的 AMD 任务并核验输入域。只有 FA2 的 `flash_fwd_launch_template` 和 `flash_bwd_launch_template` 两行含 AITER 规格的绑定命题，且只对应 Triton 的已采集变体。其余 21 行只有关于 PTX 规格本身的命题。
- 两个 `bmk` 规格在一次启动中对全部批次求和。官方 `gemm_a16w16_atomic` 每次启动处理一个批次，跨批求和的组合尚未陈述。
- `sm100_fp8_fp4_gemm_1d1d` 的布局没有绑定 `epilogue.alpha`，也没有 cluster 条件。这是 PTX 规格原文的写法，见 [fp8-alpha-cluster.md](fp8-alpha-cluster.md)。
- AITER backward 的结果误差界只在每个概率不超过 `1025/1024` 的启动上陈述，与 PTX 证书的假设相同，见 [lse-domain.md](lse-domain.md)。
- 两个 AITER 规格是布局与命题。机器码证书在证书仓，不在本表范围内。

逐声明映射和登记项见 [specs-registration.md](specs-registration.md)。
