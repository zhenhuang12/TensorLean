import AMDGPU.Shared.KernelFlash3FwdSpec

/-!
The launches of the PTX combine kernels that the official `FmhaFwdSplitKVCombineKernel` of Composable Kernel can
express (`docs/amdgpu/differences/combine.md`). Its launch has one split count, its lengths come from the
offsets of the sequences, its log-sum-exp has contiguous rows, and it computes offsets in `int32_t`.
-/

namespace AMDGPU.Shared

/-- No offset up to `last` is negative, and all fit `ck_tile::index_t`, which is `int32_t`. -/
def FitsIndex (last : ℤ) : Prop := 0 ≤ last ∧ last < 2 ^ 31

/-- `flash_fwd_splitkv_combine_kernel`: the log-sum-exp has contiguous rows, and the offsets from the first split of a
problem and head to its last one fit. -/
def Flash2.CombineServed (Nsplit B H Lq : ℕ) (env : SourceEnv) : Prop :=
  let row := env.value "params.d_rounded"
  (env.value "params.seqlenq_ngroups_swapped" = 0 ∨ B ≤ 1) ∧
  FitsIndex (((Nsplit - 1) * B * H * Lq + Lq) * row) ∧
  FitsIndex (Lq * env.value "params.o_row_stride") ∧
  FitsIndex (env.value "params.o_head_stride") ∧ FitsIndex (env.value "params.o_batch_stride")

/-- `FlashAttnFwdCombine`: all problems have the same number of splits, from 2 to 128, at most 256 columns, and
`seqused` shortens no sequence. -/
def Flash3.CombineServed {B : ℕ} (Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) (env : SourceEnv) : Prop :=
  let starts := env.array "params.cu_seqlens"
  let used := env.array "params.seqused"
  let stride (tensor : String) := env.array ("params.stride_" ++ tensor)
  ∃ splits : ℕ, 2 ≤ splits ∧ splits ≤ 128 ∧ (∀ b, numSplits b = splits) ∧ Dv ≤ 256 ∧
    (env.value "params.seqused" ≠ 0 → ∀ b : Fin B, used b = starts (b + 1) - starts b) ∧
    (∀ b, FitsIndex ((splits - 1) * stride "O_partial" 2 + seqlen_q b * stride "O_partial" 0) ∧
      FitsIndex ((splits - 1) * stride "LSE_partial" 1 + seqlen_q b) ∧
      FitsIndex (seqlen_q b * stride "O" 0)) ∧
    (∀ k ∈ [(0 : ℤ), 2, 3, 4], FitsIndex (stride "O_partial" k)) ∧
    (∀ k ∈ [(1 : ℤ), 2, 3], FitsIndex (stride "LSE_partial" k)) ∧
    (∀ k ∈ [(0 : ℤ), 2, 3], FitsIndex (stride "O" k)) ∧
    ∀ k ∈ [(1 : ℤ), 2], FitsIndex (stride "LSE" k)

end AMDGPU.Shared
