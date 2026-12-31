import AMDGPU.Semantics.FloatFormat
import AMDGPU.Semantics.FloatCodeSpec

/-! What one byte means in the FP8 and BF8 formats of each target. -/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics FloatCode

/-- The same byte differs between gfx950's and gfx942's FP8 and BF8. -/
def TargetsDifferExpected : Prop :=
  decode (Target.fp8 .gfx950) (0x80 : BitVec 8) = .finite true 0 ∧
  decode (Target.fp8 .gfx942) (0x80 : BitVec 8) = .nan ∧
  decode (Target.bf8 .gfx950) (0x7c : BitVec 8) = .inf false ∧
  decode (Target.bf8 .gfx942) (0x7c : BitVec 8) = .finite false 32768 ∧
  decode (Target.fp8 .gfx950) (0x38 : BitVec 8) = .finite false 1 ∧
  decode (Target.fp8 .gfx942) (0x38 : BitVec 8) = .finite false (1 / 2)

/-- gfx942's BF8 has negative zero's code as its only code without a number. -/
def Bf8NonFiniteExpected : Prop :=
  ∀ code : BitVec 8, (∀ s m, decode (Target.bf8 .gfx942) code ≠ .finite s m) ↔ code = 0x80

end AMDGPU.Reconstruct.Numerics
