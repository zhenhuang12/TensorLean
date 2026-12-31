import AMDGPU.Symbolic.Meaning.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Equal bits have the same values, also where one reading packs a pair of integers and the other keeps it
apart.
-/

namespace AMDGPU.Symbolic

open Spec.Numerics (FloatFormat)

namespace Cell

theorem halves_toNat {h : Nat} (bits : BitVec (2 * h)) : bits.toNat =
    (bits.extractLsb' 0 h).toNat + (bits.extractLsb' h h).toNat * 2 ^ h := by
  have bound := bits.isLt
  replace bound : bits.toNat < 2 ^ h * 2 ^ h := by rwa [← pow_add, ← two_mul]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul bound)]
  exact (Nat.mod_add_div' _ _).symm

/-- The integer of the bits packs every reading that has no floating-point number. -/
theorem agree_of_reads : ∀ {cell : Cell} {width : Nat} {bits : BitVec width},
    cell.Reads width bits → cell.Integral → Agree width (.int bits.toNat) cell := by
  intro cell
  induction cell with
  | int value => intro width bits reads _; cases reads; exact .refl _ _
  | num => intro _ _ _ integral; cases integral
  | pair low high lower upper =>
    rintro width bits ⟨h, rfl, low, high⟩ ⟨integral, integral'⟩
    have both := Agree.packed rfl (lower low integral) (upper high integral')
      ⟨Int.natCast_nonneg _, by exact_mod_cast (bits.extractLsb' 0 h).isLt⟩
      ⟨Int.natCast_nonneg _, by exact_mod_cast (bits.extractLsb' h h).isLt⟩
    rw [halves_toNat bits]
    push_cast
    exact both

theorem fits_of_reads : ∀ {cell : Cell} {width : Nat} {bits : BitVec width},
    cell.Reads width bits → cell.Fits width := by
  intro cell
  induction cell with
  | int value =>
    intro width bits reads
    cases reads
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast bits.isLt⟩
  | num => intros; trivial
  | pair low high lower upper =>
    rintro width bits ⟨h, same, low, high⟩
    exact ⟨h, same, lower low, upper high⟩

end Cell

/-- The value of the fields of a code with infinities and NaN. -/
def fieldsValue (F : FloatFormat) (negative : Bool) (exponent mantissa : ℕ) : Value :=
  if exponent = 2 ^ F.ebits - 1 then if mantissa = 0 then .inf negative else .nan
  else .finite negative (((if exponent = 0 then mantissa else mantissa + 2 ^ F.mbits : ℕ) : ℚ) *
    2 ^ ((max exponent 1 : ℕ) - F.bias - F.mbits : ℤ))

theorem codeValue_eq {F : FloatFormat} (ieee : F.nonFinite = .ieee) (code : ℕ) :
    codeValue F code = fieldsValue F (decide (code / 2 ^ (F.ebits + F.mbits) % 2 = 1))
      (code / 2 ^ F.mbits % 2 ^ F.ebits) (code % 2 ^ F.mbits) := by
  unfold codeValue fieldsValue
  simp only [ieee]
  by_cases special : code / 2 ^ F.mbits % 2 ^ F.ebits = 2 ^ F.ebits - 1
  · by_cases whole : code % 2 ^ F.mbits = 0 <;> simp [special, whole]
  · simp [special]

theorem fieldsValue_fp32 (negative : Bool) (exponent mantissa : ℕ) :
    fieldsValue .fp32 negative exponent mantissa =
      if exponent = 255 then if mantissa = 0 then .inf negative else .nan
      else if exponent = 0 then .finite negative (mantissa * (2 : ℚ) ^ (-149 : ℤ))
      else .finite negative ((mantissa + 2 ^ 23) * (2 : ℚ) ^ ((exponent : ℤ) - 150)) := by
  unfold fieldsValue
  by_cases special : exponent = 255
  · rw [if_pos special, if_pos (show exponent = 2 ^ FloatFormat.fp32.ebits - 1 from special)]
  · rw [if_neg special, if_neg (show ¬exponent = 2 ^ FloatFormat.fp32.ebits - 1 from special)]
    by_cases least : exponent = 0
    · subst least
      simp [FloatFormat.fp32]
    · have one : max exponent 1 = exponent := by omega
      rw [if_neg least, if_neg least, one]
      simp only [FloatFormat.fp32]
      congr 2
      · push_cast; ring
      · congr 1; push_cast; ring

/-- A bf16 code is a binary32 code without its low 16 bits. -/
theorem fieldsValue_bf16 (negative : Bool) (exponent mantissa : ℕ) :
    fieldsValue .fp32 negative exponent (mantissa * 2 ^ 16) =
      fieldsValue .bf16 negative exponent mantissa := by
  unfold fieldsValue
  by_cases special : exponent = 2 ^ 8 - 1
  · rw [if_pos (show exponent = 2 ^ FloatFormat.fp32.ebits - 1 from special),
      if_pos (show exponent = 2 ^ FloatFormat.bf16.ebits - 1 from special)]
    by_cases whole : mantissa = 0 <;> simp [whole]
  · rw [if_neg (show ¬exponent = 2 ^ FloatFormat.fp32.ebits - 1 from special),
      if_neg (show ¬exponent = 2 ^ FloatFormat.bf16.ebits - 1 from special)]
    congr 1
    simp only [FloatFormat.fp32, FloatFormat.bf16]
    have power : (2 : ℚ) ^ (((max exponent 1 : ℕ) : ℤ) - (127 : ℕ) - (7 : ℕ)) =
        2 ^ 16 * 2 ^ (((max exponent 1 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    rw [power]
    split <;> push_cast <;> ring

/-- The value of a binary32 register is that of its code. -/
theorem decode_fp32 (bits : Word) : F32.decode bits = codeValue .fp32 bits.toNat := by
  have negative : bits.getLsbD 31 = decide (bits.toNat / 2 ^ (8 + 23) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [codeValue_eq rfl, fieldsValue_fp32]
  simp only [F32.decode, FloatFormat.fp32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one, negative]
  rfl

/-- The value of a bf16 code widened to binary32 is that of the code. -/
theorem decode_bf16 (code : Half) : F32.decode (F32.ofBf16 code) = codeValue .bf16 code.toNat := by
  have number : (F32.ofBf16 code).toNat = code.toNat * 2 ^ 16 := by
    have : (F32.ofBf16 code).toNat = code.toNat <<< 16 ||| (0 : BitVec 16).toNat :=
      BitVec.toNat_append ..
    rw [this]; simp [Nat.shiftLeft_eq]
  rw [decode_fp32, codeValue_eq rfl, codeValue_eq rfl, number, ← fieldsValue_bf16]
  have sign : code.toNat * 2 ^ 16 / 2 ^ (8 + 23) % 2 = code.toNat / 2 ^ (8 + 7) % 2 := by omega
  have exponent : code.toNat * 2 ^ 16 / 2 ^ 23 % 2 ^ 8 = code.toNat / 2 ^ 7 % 2 ^ 8 := by omega
  have mantissa : code.toNat * 2 ^ 16 % 2 ^ 23 = code.toNat % 2 ^ 7 * 2 ^ 16 := by omega
  simp only [FloatFormat.fp32, FloatFormat.bf16, sign, exponent, mantissa]
  rfl

/-- The exact readings of a register are those of its codes. -/
theorem ofBits_eq (bits : Word) : ExactWord.ofBits bits =
    { word := .ofCode .fp32 bits.toNat
      low := .ofCode .bf16 (bits.extractLsb' 0 16).toNat
      high := .ofCode .bf16 (bits.extractLsb' 16 16).toNat
      half := .ofCode .fp16 (bits.extractLsb' 0 16).toNat } := by
  simp only [ExactWord.ofBits, Exact.ofBits, Exact.ofCode, decode_bf16, ← decode_fp32]

end AMDGPU.Symbolic
