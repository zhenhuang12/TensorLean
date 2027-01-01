import AMDGPU.Reconstruct.Numerics.TensorCoreSpec
import AMDGPU.Semantics.FloatOpsSpec

/-!
Error of an output element of a matrix product computed by a chain of matrix instructions and
stored as binary32 or converted to bf16. As in `ErrorBound.gemm_error` of the PTX side, the error is
relative to the magnitudes of the inputs and of the element's old value, plus a constant.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-- Relative and absolute error of the conversion to bf16. -/
def bf16Unit : ℚ := 2 ^ (-8 : ℤ)
def bf16Eta : ℚ := 2 ^ (-134 : ℤ)

/-- Tolerance and floor of a binary32 output element after `count` products. -/
def gemmFp32Bound (grouping : Option Grouping) (count : ℕ) : ℚ × ℚ :=
  match grouping with
  | none => (roundings count - 1, count * roundings count * eta32)
  | some grouping =>
    let groups := count / grouping.size
    (productGrowth grouping * addendGrowth ^ groups - 1, groups * addendGrowth ^ groups * eta32)

/-- Tolerance and floor of a bf16 output element after `count` products. -/
def gemmBf16Bound (grouping : Option Grouping) (count : ℕ) : ℚ × ℚ :=
  let (tolerance, floor) := gemmFp32Bound grouping count
  (bf16Unit + (1 + bf16Unit) * tolerance, (1 + bf16Unit) * floor + bf16Eta)

/-- A binary32 output of BF16 factors, accumulated from the element's old value or from zero. -/
def GemmFp32Expected : Prop :=
  ∀ device, AlignedDot device → ∀ (steps : ℕ → List (Half × Half)) (init : Word) (old : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    let size := |old| + sizeSum pairs
    let bound := gemmFp32Bound (some .whole) pairs.length
    (∀ k < count, (steps k).length ∈ [8, 16]) → F32.number? init = some old → FiniteHalves pairs →
    F32.NoOverflow ((1 + bound.1) * size + bound.2) →
    ∃ r, F32.number? (chain (fun k => device.dot (steps k)) init count) = some r ∧
      |r - (old + exactSum pairs)| ≤ bound.1 * size + bound.2

/-- A bf16 output of BF16 factors: the accumulation converted by `v_cvt_pk_bf16_f32`. -/
def GemmBf16Expected : Prop :=
  ∀ target, AlignedDot (device target) →
    ∀ (steps : ℕ → List (Half × Half)) (init : Word) (old : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    let size := |old| + sizeSum pairs
    let bound := gemmFp32Bound (some .whole) pairs.length
    let result := chain (fun k => (device target).dot (steps k)) init count
    (∀ k < count, (steps k).length ∈ [8, 16]) → F32.number? init = some old → FiniteHalves pairs →
    (1 + bound.1) * size + bound.2 < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ) →
    ∃ r, F32.number? (F32.ofBf16 (F32.toBf16 target result)) = some r ∧
      |r - (old + exactSum pairs)| ≤
        (gemmBf16Bound (some .whole) pairs.length).1 * size + (gemmBf16Bound (some .whole) pairs.length).2

/-- A binary32 output of factors in any format of `Instr.matrix`, with denormal binary32 factors kept. Products of
integers are exact (`Device.matrixBytes`). -/
def GemmFormatFp32Expected : Prop :=
  ∀ target, AlignedMatrix target target.small →
    ∀ form : MatrixForm, form.format ≠ .f32Flush → form.format ≠ .i8 →
      ∀ (steps : ℕ → List (Word × Word)) (init : Word) (old : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    let size := |old| + Factors.sizeSum target form.format pairs
    let bound := gemmFp32Bound (Factors.grouping target form.format) pairs.length
    (∀ k < count, (steps k).length = form.depth) → F32.number? init = some old →
    Factors.Finite target form.format pairs → F32.NoOverflow ((1 + bound.1) * size + bound.2) →
    ∃ r, F32.number? (chain (fun k => (device target).matrix form.format (steps k)) init count) = some r ∧
      |r - (old + Factors.exactSum target form.format pairs)| ≤ bound.1 * size + bound.2

/-- The same converted to bf16. -/
def GemmFormatBf16Expected : Prop :=
  ∀ target, AlignedMatrix target target.small →
    ∀ form : MatrixForm, form.format ≠ .f32Flush → form.format ≠ .i8 →
      ∀ (steps : ℕ → List (Word × Word)) (init : Word) (old : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    let size := |old| + Factors.sizeSum target form.format pairs
    let grouping := Factors.grouping target form.format
    let bound := gemmFp32Bound grouping pairs.length
    let result := chain (fun k => (device target).matrix form.format (steps k)) init count
    (∀ k < count, (steps k).length = form.depth) → F32.number? init = some old →
    Factors.Finite target form.format pairs →
    (1 + bound.1) * size + bound.2 < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ) →
    ∃ r, F32.number? (F32.ofBf16 (F32.toBf16 target result)) = some r ∧
      |r - (old + Factors.exactSum target form.format pairs)| ≤
        (gemmBf16Bound grouping pairs.length).1 * size + (gemmBf16Bound grouping pairs.length).2

end AMDGPU.Reconstruct.Numerics
