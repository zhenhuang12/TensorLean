import AMDGPU.Semantics.FloatCodeSpec
import AMDGPU.Semantics.Wave

/-!
Expected values of a register that holds two bf16 codes, after the integer instruction that widens
one of them to binary32. The statements hold for every code, infinities and NaN included.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics F32

/-- A register whose low half is zero has the value of its high half read as bf16. -/
def HighHalfExpected : Prop :=
  (∀ word : Word, word.extractLsb' 0 16 = 0 → decode word = decodeBf16 (word.extractLsb' 16 16)) ∧
  (∀ code : BitVec 16, decode (code ++ (0 : BitVec 16)) = decodeBf16 code)

/-- `v_and_b32 0xffff0000` widens the high code and `v_lshlrev_b32 16` the low one. -/
def WidenInstructionsExpected : Prop :=
  ∀ word : Word,
    decode (VOp2.and.eval 0xffff0000 word) = decodeBf16 (word.extractLsb' 16 16) ∧
    decode (VOp2.lshlrev.eval 16 word) = decodeBf16 (word.extractLsb' 0 16)

/-- The same for two codes that were packed into the register. -/
def WidenPairExpected : Prop :=
  ∀ low high : BitVec 16,
    decode (VOp2.and.eval 0xffff0000 (high ++ low)) = decodeBf16 high ∧
    decode (VOp2.lshlrev.eval 16 (high ++ low)) = decodeBf16 low

/-- The bf16 code of a number, with the sign `negative`. -/
def bf16Code (negative : Bool) (x : ℚ) : BitVec 16 :=
  FloatCode.encode .bf16 negative |FloatFormat.bf16.round x|

/-- Numbers rounded to bf16 and packed come back from the widening unchanged. -/
def WidenRoundedExpected : Prop :=
  ∀ (x y : ℚ) (s t : Bool),
    |FloatFormat.bf16.round x| ≤ FloatFormat.bf16.maxFinite →
    |FloatFormat.bf16.round y| ≤ FloatFormat.bf16.maxFinite →
    decode (VOp2.and.eval 0xffff0000 (bf16Code t y ++ bf16Code s x)) =
      .finite t |FloatFormat.bf16.round y| ∧
    decode (VOp2.lshlrev.eval 16 (bf16Code t y ++ bf16Code s x)) =
      .finite s |FloatFormat.bf16.round x|

end AMDGPU.Reconstruct.Numerics
