import AMDGPU.Semantics.FloatCodeSpec

/-!
The FP8 inputs of `FlashAttnFwdSm90` on gfx942 (`docs/amdgpu/differences/fp8-format.md`). PTX reads a byte as E4M3, and
gfx942 reads it as E4M3FNUZ, whose exponent bias is larger by one.
-/

namespace AMDGPU.Shared

open AMDGPU.FloatCode

/-- The magnitude and sign of a value, doubled. -/
def doubled : Value → Value
  | .finite negative magnitude => .finite negative (2 * magnitude)
  | other => other

/-- The bytes gfx942 reads as half the E4M3 number: all but negative zero and the two codes of NaN. -/
def Fp8Served (byte : BitVec 8) : Prop := byte ≠ 0x80 ∧ byte ≠ 0x7f ∧ byte ≠ 0xff

instance (byte : BitVec 8) : Decidable (Fp8Served byte) := by unfold Fp8Served; infer_instance

/-- A scale whose double is still a finite FP32 number. -/
def DescaleServed (scale : ℚ) : Prop := |scale| < 2 ^ 127

/-- With these bytes and twice each scale, gfx942 computes with the numbers PTX computes with. -/
theorem fp8_served (byte : BitVec 8) (h : Fp8Served byte) :
    decode .e4m3fn byte = doubled (decode .e4m3fnuz byte) := by
  have all : ∀ n : Fin 256, Fp8Served (.ofFin n) →
      decode .e4m3fn (.ofFin n) = doubled (decode .e4m3fnuz (.ofFin n)) := by
    decide +kernel
  exact all byte.toFin h

end AMDGPU.Shared
