import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The backward pass of FlashAttention-3 reads the log-sum-exp and the scale in base 2. The official AMD kernels read the
log-sum-exp of the forward pass and one scale (`docs/amdgpu/differences/backward-natural-log.md`).
-/

namespace AMDGPU.Shared.Flash3

/-- The inputs of `FlashAttnBwdSm90` that stand for a launch of an AMD kernel with the scale `scale` and the natural
log-sum-exp `lse` of each row, both exact. The AMD kernels have no softcapping. -/
structure NaturalLogServed {Row : Type} (scale : ℝ) (lse : Row → ℝ) (scaleLog2 softcap : ℝ) (lseLog2 : Row → ℝ) :
    Prop where
  scale_log2 : scaleLog2 = scale / Real.log 2
  lse_log2 : ∀ row, lseLog2 row = lse row / Real.log 2
  softcap : softcap = 0

/-- The rows of Delta the first AMD kernel of the backward writes: those of the queries. `FlashAttnBwdPreprocess`
writes to the end of the last block too. -/
def RowWritten (length row : ℕ) : Prop := row < length

end AMDGPU.Shared.Flash3
