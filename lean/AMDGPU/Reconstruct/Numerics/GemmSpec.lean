import AMDGPU.Reconstruct.Numerics.TensorCoreSpec
import AMDGPU.Semantics.FloatOpsSpec

/-!
Error of an output element of a matrix product computed by a chain of BF16 matrix instructions and
stored as binary32 or converted to bf16. As in `ErrorBound.gemm_error` of the PTX side, the error is
relative to the magnitudes of the inputs and of the element's old value, plus a constant.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-- Relative and absolute error of the conversion to bf16. -/
def bf16Unit : ℚ := 2 ^ (-8 : ℤ)
def bf16Eta : ℚ := 2 ^ (-134 : ℤ)

/-- Tolerance and floor of a binary32 output element after `count` products. -/
def gemmFp32Bound (count : ℕ) : ℚ × ℚ := (roundings count - 1, count * roundings count * eta32)

/-- Tolerance and floor of a bf16 output element after `count` products. -/
def gemmBf16Bound (count : ℕ) : ℚ × ℚ :=
  (bf16Unit + (1 + bf16Unit) * (roundings count - 1),
    (1 + bf16Unit) * (count * roundings count * eta32) + bf16Eta)

/-- A binary32 output, accumulated from the element's old value or from zero. -/
def GemmFp32Expected : Prop :=
  ∀ device, FusedDot device → ∀ (steps : ℕ → List (Half × Half)) (init : Word) (old : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    F32.number? init = some old → FiniteHalves pairs →
    F32.NoOverflow (accumulationSize pairs.length (|old| + magnitudeSum pairs)) →
    ∃ r, F32.number? (chain device steps init count) = some r ∧
      |r - (old + exactSum pairs)| ≤
        (gemmFp32Bound pairs.length).1 * (|old| + magnitudeSum pairs) + (gemmFp32Bound pairs.length).2

/-- A bf16 output: the accumulation converted by `v_cvt_pk_bf16_f32`. -/
def GemmBf16Expected : Prop :=
  ∀ device, FusedDot device → ∀ (steps : ℕ → List (Half × Half)) (init : Word) (old : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    F32.number? init = some old → FiniteHalves pairs →
    accumulationSize pairs.length (|old| + magnitudeSum pairs) <
      FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ) →
    ∃ r, F32.number? (F32.ofBf16 (F32.toBf16 (chain device steps init count))) = some r ∧
      |r - (old + exactSum pairs)| ≤
        (gemmBf16Bound pairs.length).1 * (|old| + magnitudeSum pairs) + (gemmBf16Bound pairs.length).2

end AMDGPU.Reconstruct.Numerics
