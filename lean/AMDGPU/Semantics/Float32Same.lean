import AMDGPU.Semantics.Float32Value

/-!
Equality of binary32 results up to the bits of a NaN (`docs/amdgpu/differences/result-form.md`).
-/

namespace AMDGPU.F32

/-- `actual` is `computed`, except that a NaN may have other bits. -/
def SameNumber (actual computed : Word) : Prop :=
  decode actual = decode computed ∧ (decode computed ≠ .nan → actual = computed)

end AMDGPU.F32
