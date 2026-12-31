# `specs` 行的规格与独立命题

[specs-coverage.tsv](specs-coverage.tsv) 逐条列出 21 个规格文件和两个 AITER 规格中的定义、布局条目与结构字段，以及约束它的定理和被拒绝的错误改动数。两个架构共用这些命题，因为 21 个文件的传递 import 不含 PTX 语义、前端或重建模块。**21 行均保持 `todo`。** 这里只证明规格本身符合预期，未证明任何 AMD 机器码。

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
| `types` | `KernelGemm`：`GemmType`、`Gemm`、`Written`、`Stored`、`GroupStart`、`Valid`、`Within`、`Magnitudes` | 73 | 19 | 1 | 0 |
| `operators` | `KernelGemm`：`Epilogue` | 6 | 0 | 0 | 0 |
| `sm100_bf16_gemm` | `KernelGemmSm100`：`Sm100Bf16`、`Sm100Bf16Pre`、`Sm100Bf16Launch`、`Sm100Bf16Layout`、`MGroupedPsum`、`KGroupedPsum`、`PsumPre`、`PsumLaunch`、`PsumLayout`、`GemmBuffers` | 846 | 22 | 4 | 0 |
| `sm100_fp8_fp4_gemm_1d1d` | `KernelGemmSm100`：`Sm100Fp8`、`Sm100Fp8Scales`、`Sm100Fp8Pre`、`Sm100Fp8Launch`、`Sm100Fp8Layout`、`Sm100Operands`、`GemmBuffers` | 906 | 24 | 27 | 0 |
| `sm90_bf16_gemm` | `KernelGemmSm90`：`Sm90Bf16`、`Sm90Bf16Pre`、`Sm90Bf16Launch`、`Sm90Bf16Layout`、`GemmBuffers` | 410 | 7 | 0 | 0 |
| `sm90_fp8_gemm_1d1d` | `KernelGemmSm90`：`Sm90Fp81d1d`、`Sm90Fp81d1dScales`、`Sm90Fp81d1dPre`、`Sm90Fp81d1dLaunch`、`Sm90Fp81d1dLayout`、`GemmBuffers` | 188 | 7 | 0 | 0 |
| `sm90_fp8_gemm_1d2d` | `KernelGemmSm90`：`Sm90Fp81d2d`、`Sm90Fp81d2dScales`、`Sm90Fp81d2dPre`、`Sm90Fp81d2dLaunch`、`Sm90Fp81d2dLayout`、`GemmBuffers` | 373 | 4 | 6 | 0 |
| `sm90_fp8_mqa_logits` | `KernelGemmLogits`：`Logits`、`LogitsPre`、`LogitsLaunch`、`LogitsLayout`、`LogitsBuffers` | 99 | 5 | 0 | 0 |
| `sm90_fp8_paged_mqa_logits` | `KernelGemmLogits`：`PagedLogits`、`PagedLogitsPre`、`PagedLogitsLaunch`、`PagedLogitsLayout`、`LogitsBuffers` | 177 | 9 | 1 | 0 |
| `sm100_mqa_logits` | `KernelGemmLogits`：`Sm100Logits`、`Sm100PagedLogits`、`Sm100LogitsPre`、`Sm100PagedLogitsPre`、`Sm100LogitsLaunch`、`Sm100PagedLogitsLaunch`、`Sm100LogitsLayout`、`Sm100PagedLogitsLayout`、`LogitsBuffers` | 329 | 18 | 1 | 0 |
| `sm90_tf32_hc_prenorm_gemm` | `KernelGemmPrenorm`：`Prenorm`、`PrenormCover`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 75 | 5 | 0 | 0 |
| `sm100_tf32_hc_prenorm_gemm` | `KernelGemmPrenorm`：`Prenorm`、`PrenormCover`、`PrenormInput`、`PrenormLayout`、`PrenormLaunch`、`LogitsBuffers` | 65 | 1 | 0 | 0 |
| `FA2 flash` | `KernelFlash2`：`Scores`、`Dscores`、`Visible`、`BatchProblem` | 44 | 12 | 0 | 0 |
| `flash_bwd_launch_template` | `KernelFlash2Bwd`：`AccumPlace`、`DotDoO`、`DotDoOState`、`DotDoOPre`、`DotDoOLaunch`、`DotDoOLayout`、`DqAccum`、`DkDv`、`DqDkDvPre`、`DqDkDvLaunch`、`DqDkDvLayout`、`ConvertDq`、`ConvertDqPre`、`ConvertDqLaunch`、`ConvertDqLayout`、`Flash2Buffers` | 547 | 26 | 0 | 0 |
| `flash_fwd_launch_template` | `KernelFlash2Fwd`：`Forward`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`CacheAppend`、`SplitForward`、`SplitForwardPre`、`SplitForwardLaunch`、`SplitForwardLayout`、`Combine`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash2Buffers` | 511 | 100 | 2 | 158 |
| `FA3 flash` | `KernelFlash3`：`Scores`、`HostScale`、`Dscores`、`Visible`、`Forward`、`BatchForward`、`ForwardMagnitude`、`BatchForwardMagnitude`、`ForwardValid`、`RotaryFields`、`Grads`、`GradsMagnitude`、`Backward`、`BackwardMagnitude`、`BackwardValid` | 187 | 64 | 3 | 0 |
| `flash_bwd_preprocess_kernel` | `KernelFlash3Bwd`：`WarpgroupPlace`、`PreprocessRows`、`PreprocessPadding`、`PreprocessState`、`PreprocessPre`、`PreprocessLaunch`、`PreprocessLayout`、`Flash3Buffers` | 122 | 9 | 0 | 0 |
| `flash_bwd_kernel_sm90` | `KernelFlash3Bwd`：`GradientsState`、`GradientsPre`、`GradientsLaunch`、`GradientsLayout`、`Flash3Buffers` | 8 | 3 | 6 | 361 |
| `flash_bwd_postprocess_kernel` | `KernelFlash3Bwd`：`Postprocess`、`PostprocessPre`、`PostprocessLaunch`、`PostprocessLayout`、`Flash3Buffers` | 0 | 0 | 0 | 91 |
| `AttnFwd` | `AMDGPU.AITER.AttnFwdLayout` 的 10 条 `_expected` 定理 | 248 | 8 | 1 | 0 |
| `BwdNoncausal` | `AMDGPU.AITER.BwdNoncausalLayout` 的 10 条 `_expected` 定理 | 349 | 15 | 2 | 0 |
| `flash_fwd_combine_kernel` | `KernelFlash3Fwd`：`Combine`、`CombineKeep`、`CombineMagnitude`、`CombinePre`、`CombineLaunch`、`CombineLayout`、`Flash3Buffers` | 126 | 23 | 1 | 0 |
| `flash_fwd_kernel_sm90` | `KernelFlash3Fwd`：`ForwardState`、`ForwardPre`、`ForwardLaunch`、`ForwardLayout`、`Flash3Buffers` | 95 | 5 | 12 | 350 |
| 合计 | | 5784 | 386 | 67 | 960 |

## 仍被接受的改动

| 位置 | 定义 | 改动 | 原文 |
| --- | --- | --- | --- |
| `types.lean` 103 | `blockGroup` | token 1 | `1` |
| `sm100_bf16_gemm.lean` 29 | `mGroupedWithPadding` | token 1600000 | `1600000` |
| `sm100_bf16_gemm.lean` 727 | `mPsumOutput` | token 0 | `0` |
| `sm100_bf16_gemm.lean` 729 | `mPsumOutput` | token 800000 | `800000` |
| `sm100_bf16_gemm.lean` 841 | `kPsumGemm` | token 800000 | `800000` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 76 | `dequant` | token 0 | `0` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 76 | `dequant` | token 1 | `1` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 77 | `dequant` | token 0 | `0` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 77 | `dequant` | token 1 | `1` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 80 | `dequant` | token 0 | `0` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 80 | `dequant` | token 1 | `1` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 88 | `dequant` | token 0 | `0` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 88 | `dequant` | token 1 | `1` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 90 | `dequant` | token 0 | `0` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 90 | `dequant` | token 1 | `1` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 103 | `dequant` | token 1600000 | `1600000` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 124 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 125 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 430 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token / | `/` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token % | `%` |
| `sm100_fp8_fp4_gemm_1d1d.lean` 431 | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | token 256 | `256` |
| `sm90_fp8_gemm_1d2d.lean` 41 | `dequant` | token 0 | `0` |
| `sm90_fp8_gemm_1d2d.lean` 41 | `dequant` | token 1 | `1` |
| `sm90_fp8_gemm_1d2d.lean` 42 | `dequant` | token 0 | `0` |
| `sm90_fp8_gemm_1d2d.lean` 42 | `dequant` | token 1 | `1` |
| `sm90_fp8_gemm_1d2d.lean` 45 | `dequant` | token 0 | `0` |
| `sm90_fp8_gemm_1d2d.lean` 45 | `dequant` | token 1 | `1` |
| `sm90_fp8_paged_mqa_logits.lean` 80 | `splits` | string | `"Empty SMs … land on atom_idx == 0"` |
| `sm100_mqa_logits.lean` 202 | `ScheduleValid` | token 0 | `0` |
| `flash_fwd_launch_template.lean` 527 | `flash_fwd_splitkv_kernel_spec` | tensor [input.softcap] | `input.softcap` |
| `flash_fwd_launch_template.lean` 528 | `flash_fwd_splitkv_kernel_spec` | var [input.softcap] | `params.softcap` |
| `flash.lean` 134 | `forward` | token 0 | `0` |
| `flash.lean` 164 | `forwardScale` | token 0 | `0` |
| `flash.lean` 362 | `problem` | value | `none` |
| `flash_bwd_kernel_sm90.lean` 123 | `FlashAttnBwdSm90_spec` | tensor [input.softmax_scale] | `input.softmax_scale` |
| `flash_bwd_kernel_sm90.lean` 124 | `FlashAttnBwdSm90_spec` | var [input.softmax_scale] | `mainloop.softmax_scale` |
| `flash_bwd_kernel_sm90.lean` 125 | `FlashAttnBwdSm90_spec` | tensor [input.softmax_scale_log2] | `input.softmax_scale_log2` |
| `flash_bwd_kernel_sm90.lean` 126 | `FlashAttnBwdSm90_spec` | var [input.softmax_scale_log2] | `mainloop.softmax_scale_log2` |
| `flash_bwd_kernel_sm90.lean` 127 | `FlashAttnBwdSm90_spec` | tensor [input.softcap_val] | `input.softcap_val` |
| `flash_bwd_kernel_sm90.lean` 128 | `FlashAttnBwdSm90_spec` | var [input.softcap_val] | `mainloop.softcap_val` |
| `AttnFwd.lean` 60 | `Outputs` | token 1600000 | `1600000` |
| `BwdNoncausal.lean` 61 | `flash` | token 0 | `0` |
| `BwdNoncausal.lean` 94 | `LseStored` | token 1600000 | `1600000` |
| `flash_fwd_combine_kernel.lean` 52 | `scale` | token 1600000 | `1600000` |
| `flash_fwd_kernel_sm90.lean` 108 | `FlashAttnFwdSm90_spec` | tensor [input.q[b, i, h, d]] | `input.q[b, i, h, d]` |
| `flash_fwd_kernel_sm90.lean` 109 | `FlashAttnFwdSm90_spec` | var [input.q[b, i, h, d]] | `(mainloop.ptr_Q[((if mainloop.cu_seqlens` |
| `flash_fwd_kernel_sm90.lean` 148 | `FlashAttnFwdSm90_spec` | tensor [input.softmax_scale_log2] | `input.softmax_scale_log2` |
| `flash_fwd_kernel_sm90.lean` 149 | `FlashAttnFwdSm90_spec` | var [input.softmax_scale_log2] | `mainloop.softmax_scale_log2` |
| `flash_fwd_kernel_sm90.lean` 150 | `FlashAttnFwdSm90_spec` | tensor [input.softcap_val] | `input.softcap_val` |
| `flash_fwd_kernel_sm90.lean` 151 | `FlashAttnFwdSm90_spec` | var [input.softcap_val] | `mainloop.softcap_val` |
| `flash_fwd_kernel_sm90.lean` 188 | `FlashAttnFwdSm90_spec` | var [input.rotary_interleaved] | `mainloop.is_rotary_interleaved` |
| `flash_fwd_kernel_sm90.lean` 190 | `FlashAttnFwdSm90_spec` | var [input.rotary_pos.entries[b]] | `(if mainloop.seqlens_rotary then        ` |
| `flash_fwd_kernel_sm90.lean` 201 | `FlashAttnFwdSm90_spec` | tensor [state.k[b, j, g, d]] | `state.k[b, j, g, d]` |
| `flash_fwd_kernel_sm90.lean` 202 | `FlashAttnFwdSm90_spec` | var [state.k[b, j, g, d]] | `(mainloop.ptr_K[(if mainloop.ptr_pagetab` |
| `flash_fwd_kernel_sm90.lean` 225 | `FlashAttnFwdSm90_spec` | tensor [state.v[b, j, g, e]] | `state.v[b, j, g, e]` |
| `flash_fwd_kernel_sm90.lean` 226 | `FlashAttnFwdSm90_spec` | var [state.v[b, j, g, e]] | `(mainloop.ptr_V[(if mainloop.ptr_pagetab` |

以下改动按定义推断不改变含义：

- `maxHeartbeats` 的数值
- `types.lean` 103 行越界时的默认组号
- `sm90_fp8_gemm_1d2d.lean`、`sm100_fp8_fp4_gemm_1d1d.lean` 和 `sm100_bf16_gemm.lean` 中 `Fin 1` 的下标
- `sm100_fp8_fp4_gemm_1d1d.lean` 124、125、430、431 行自然数的 `0 ≤` 条件，对任何值都成立。同一行的上界 121 另有改动，均被拒绝
- `flash.lean` 134、164 行无 rotary 时未用到的起点，以及 362 行对 `none` 的 `map`
- `sm100_mqa_logits.lean` 202 行不会越界的下标默认值
- `BwdNoncausal.lean` 61 行 `Fin 1` 中的 `keySplit`

`sm90_fp8_paged_mqa_logits.lean` 80 行的字符串是注释。其余被接受的条目在略去布局定理时得到，需要完整重跑才能判断。

## 只有不成立改动的条目

以下 66 个条目的改动都无法通过类型检查或解析，因此没有错误改动检验过对应命题。多数是结构体声明，或布局中的 `holds` 和 `tolerance` 分支。

| 组 | 定义 | 条目 | 行 |
| --- | --- | --- | ---: |
| `types` | `IfAccum` | `definition` | 165 |
| `types` | `GemmIn` | `definition` | 89 |
| `sm100fp8` | `sm100_fp8_fp4_gemm_1d1d_impl_spec` | `tensor [input.codes.epilogue.className]` | 216 |
| `logits` | `Sm90PagedMqaLogitsIn` | `definition` | 96 |
| `fa2` | `Attn` | `definition` | 30 |
| `fa2` | `BatchAttn` | `definition` | 78 |
| `fa2b` | `flash_bwd_dot_do_o_kernel_Out` | `definition` | 70 |
| `fa2b` | `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In` | `definition` | 318 |
| `fa2b` | `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_Out` | `definition` | 334 |
| `fa2f` | `flash_fwd_kernel_spec` | `holds.0 dropped` | 264 |
| `fa2f` | `flash_fwd_kernel_spec` | `holds.1 dropped` | 265 |
| `fa2f` | `flash_fwd_kernel_spec` | `holds.5 dropped` | 268 |
| `fa2f` | `flash_fwd_kernel_spec` | `tensor [input.alibi_slopes.entries[b, h]]` | 273 |
| `fa2f` | `flash_fwd_kernel_spec` | `tolerance.0 [output.o[b, i, h, d]]` | 290 |
| `fa2f` | `flash_fwd_kernel_spec` | `tolerance.1 [output.o[b, i, h, d]]` | 290 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tensor [input.alibi_slopes.entries[b, h]]` | 529 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tensor [(input.rotary.map Tensor.RotaryTable.cos]` | 540 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tensor [(input.rotary.map Tensor.RotaryTable.sin]` | 543 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tensor [(input.rotary.map Tensor.RotaryTable.int]` | 546 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `holds.0 dropped` | 616 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `holds.1 dropped` | 618 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `holds.2 dropped` | 618 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `holds.3 dropped` | 619 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `holds.5 dropped` | 740 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tensor [(fun (b : Fin B) (q : Fin Cap) => decide]` | 755 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tolerance.0 [output.oaccum[s, b, h, i, d]]` | 813 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tolerance.1 [output.oaccum[s, b, h, i, d]]` | 813 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tolerance.2 [output.oaccum[s, b, h, i, d]]` | 814 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tolerance.0 [state.k[b, p, g, d]]` | 845 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `tolerance.1 [state.k[b, p, g, d]]` | 845 |
| `fa2f` | `flash_fwd_splitkv_combine_kernel_spec` | `tolerance.0 [output.o[b, i, h, d]]` | 981 |
| `fa2f` | `flash_fwd_splitkv_combine_kernel_spec` | `tolerance.1 [output.o[b, i, h, d]]` | 981 |
| `fa2f` | `flash_fwd_splitkv_kernel_In` | `definition` | 334 |
| `fa2f` | `flash_fwd_splitkv_kernel_scale` | `definition` | 380 |
| `fa2f` | `flash_fwd_splitkv_kernel_spec` | `definition` | 453 |
| `fa2f` | `f_machine_of_Ln_zero` | `definition` | 883 |
| `fa2f` | `flash_fwd_splitkv_combine_kernel_In.scale` | `definition` | 911 |
| `fa3` | `Attn` | `definition` | 41 |
| `fa3` | `FwdIn` | `definition` | 104 |
| `fa3` | `FwdOut` | `definition` | 108 |
| `fa3` | `BatchFwdIn` | `definition` | 188 |
| `fa3` | `FwdState` | `definition` | 212 |
| `fa3` | `BwdIn` | `definition` | 285 |
| `fa3` | `Grads` | `definition` | 293 |
| `fa3` | `BatchBwdIn` | `definition` | 336 |
| `fa3` | `BwdState` | `definition` | 376 |
| `fa3b` | `FlashAttnBwdPreprocess_spec` | `tensor [state.dq_semaphore.entries[m, b, h]]` | 118 |
| `fa3b` | `FlashAttnBwdSm90_spec` | `holds.0 dropped` | 203 |
| `fa3b` | `FlashAttnBwdSm90_spec` | `holds.1 dropped` | 203 |
| `fa3b` | `FlashAttnBwdSm90_spec` | `holds.2 dropped` | 205 |
| `aiterf` | `Inputs` | `definition` | 50 |
| `aiterf` | `tensorAt` | `definition` | 150 |
| `aiterb` | `Inputs` | `definition` | 40 |
| `aiterb` | `Outputs` | `definition` | 47 |
| `aiterb` | `tensorAt` | `definition` | 209 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `holds.0 dropped` | 182 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `holds.1 dropped` | 182 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `holds strengthened` | 225 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `holds.10 dropped` | 246 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `tolerance.0 [state.o[b, i, h, e]]` | 309 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `tolerance.1 [state.o[b, i, h, e]]` | 309 |
| `fa3f` | `FlashAttnFwdCombine_spec` | `tolerance.2 [state.o[b, i, h, e]]` | 310 |
| `fa3f` | `FlashAttnFwdSm90_spec` | `holds.0 dropped` | 333 |
| `fa3f` | `FlashAttnFwdSm90_spec` | `holds.1 dropped` | 334 |
| `fa3f` | `FlashAttnFwdSm90_spec` | `holds.2 dropped` | 335 |
| `fa3f` | `FlashAttnFwdSm90_spec` | `holds.16 dropped` | 419 |

## 缺口

- `flash_fwd_kernel_sm90`、`flash_bwd_kernel_sm90`、`flash_bwd_postprocess_kernel` 和 `flash_fwd_launch_template` 的检查未跑完，数目见上表。`FlashAttnBwdPostprocessConvertdQ_In.dQaccum` 因此还没有被拒绝的改动对应。
- `sm100_fp8_fp4_gemm_1d1d` 的 `epilogue.alpha` 参与 `f_machine`，布局中却没有对应参数（`AlphaUnbound`）。bf16 规格绑定了 `epilogue_operator.alpha`。fp8 布局也没有 cluster 条件。
- 两个 AITER 规格是布局与命题，尚无机器码证书。
