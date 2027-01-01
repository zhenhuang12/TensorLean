import AMDGPU.Lowering.Instr.FieldRowsSpec
import PtxSem.Semantics.ThreadStep

/-!
Integer instructions of PTX on registers with exact floats. An AMDGPU register has a code of the float, and the instruction computes
with the bits of that code. Each theorem compares the whole PTX step with the integer operation of the AMDGPU row on the codes.

`ReadsAs` relates a number to a code. The code has the sign and the exponent field that PTX reads off the number. Its fraction is 0
only for a number that the code has exactly. A number that is rounded to another binade, to a power of two or to 0 has a code outside
of this relation, and so has the code of -0 as an operand. There the two results can differ (`zero_differs`, `binade_differs`).
-/

open PtxSem.Semantics
open Spec.Numerics (FloatFormat)

set_option linter.unusedSectionVars false

namespace AMDGPU.Lowering.Rows.PtxBits

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-! ### The code of a number -/

def exponentField (f : FloatFormat) (y : 𝕜) : ℕ := if |y| < 2 ^ f.emin then 0 else (Int.log 2 |y| + f.bias).toNat

/-- The fraction field that the encoder of PTX computes. -/
def fraction (f : FloatFormat) (y : 𝕜) : ℕ :=
  if |y| < 2 ^ f.emin then ⌊|y| / 2 ^ (f.emin - f.mbits)⌋.toNat
  else ⌊|y| / 2 ^ (Int.log 2 |y| - f.mbits)⌋.toNat - 2 ^ f.mbits

def signBit (f : FloatFormat) (y : 𝕜) : ℕ := if y < 0 then 2 ^ (f.ebits + f.mbits) else 0

theorem fields_split (f : FloatFormat) (y : 𝕜) : signExpBits f y = signBit f y + exponentField f y * 2 ^ f.mbits := rfl

theorem fraction_small (f : FloatFormat) (y : 𝕜) : fraction f y < 2 ^ f.mbits := by
  have two : (0 : 𝕜) < 2 := by norm_num
  have floor_small {q : 𝕜} {n : ℕ} (below : q < n) (positive : 0 < n) : ⌊q⌋.toNat < n := by
    have : ⌊q⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast below)
    omega
  unfold fraction
  split_ifs with small
  · refine floor_small ?_ (by positivity)
    rw [div_lt_iff₀ (zpow_pos two _)]
    push_cast
    rwa [← zpow_natCast, ← zpow_add₀ two.ne', add_sub_cancel]
  · have positive : 0 < |y| := lt_of_lt_of_le (zpow_pos two _) (not_lt.mp small)
    have below : ⌊|y| / 2 ^ (Int.log 2 |y| - (f.mbits : ℤ))⌋.toNat < 2 ^ (f.mbits + 1) := by
      refine floor_small ?_ (by positivity)
      rw [div_lt_iff₀ (zpow_pos two _)]
      push_cast
      have top := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |y|
      rw [← zpow_natCast, ← zpow_add₀ two.ne']
      convert top using 2
      push_cast
      ring
    rw [pow_succ] at below
    have : 0 < 2 ^ f.mbits := by positivity
    omega

theorem code_small (f : FloatFormat) (y : 𝕜) (fits : exponentField f y < 2 ^ f.ebits) {low : ℕ} (small : low < 2 ^ f.mbits) :
    exponentField f y * 2 ^ f.mbits + low < 2 ^ (f.ebits + f.mbits) := by
  rw [pow_add]
  calc exponentField f y * 2 ^ f.mbits + low < (exponentField f y + 1) * 2 ^ f.mbits := by rw [add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ fits

theorem encode_fields (f : FloatFormat) (y : 𝕜) (fits : exponentField f y < 2 ^ f.ebits) :
    (FloatBits.encode f y).toNat = signExpBits f y + fraction f y := by
  have small := code_small f y fits (fraction_small f y)
  have whole : signExpBits f y + fraction f y < 2 ^ FloatBits.width f := by
    rw [fields_split, signBit, FloatBits.width, show 1 + f.ebits + f.mbits = (f.ebits + f.mbits) + 1 by ring, pow_succ]
    split_ifs <;> omega
  rw [← Nat.mod_eq_of_lt whole, ← BitVec.toNat_ofNat]
  congr 2
  rw [fields_split, signBit, exponentField, fraction]
  simp only [FloatBits.encode]
  split_ifs <;> ring

/-- The number of the fields without the sign, if they are those of a number. -/
def fieldsNumber (f : FloatFormat) (exponent low : ℕ) : Option 𝕜 :=
  if exponent = 2 ^ f.ebits - 1 ∧ (f.nonFinite = .ieee ∨ low = 2 ^ f.mbits - 1) then none
  else if exponent = 0 then some (low * 2 ^ (f.emin - f.mbits))
  else some ((2 ^ f.mbits + low) * 2 ^ ((exponent : ℤ) - f.bias - f.mbits))

/-- The formats of the PTX floats: an exponent field, and NaN codes at its largest value. -/
def Known (f : FloatFormat) : Prop := 0 < f.ebits ∧ (f.nonFinite = .ieee ∨ f.nonFinite = .fn)

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem decode_fields (f : FloatFormat) (known : Known f) (negative : Bool) {exponent low : ℕ}
    (fits : exponent < 2 ^ f.ebits) (small : low < 2 ^ f.mbits) (code : BitVec (FloatBits.width f))
    (is : code.toNat = (if negative then 2 ^ (f.ebits + f.mbits) else 0) + exponent * 2 ^ f.mbits + low) :
    (FloatBits.decode f code : Option 𝕜) = (fieldsNumber f exponent low).map fun number => if negative then -number else number := by
  have positive : 0 < 2 ^ f.mbits := by positivity
  have sign : (if negative then 2 ^ (f.ebits + f.mbits) else 0) = negative.toNat * 2 ^ f.ebits * 2 ^ f.mbits := by
    cases negative <;> simp [pow_add]
  have split : code.toNat = 2 ^ f.mbits * (2 ^ f.ebits * negative.toNat + exponent) + low := by rw [is, sign]; ring
  have lowField : code.toNat % 2 ^ f.mbits = low := by rw [split, Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  have above : code.toNat / 2 ^ f.mbits = 2 ^ f.ebits * negative.toNat + exponent := by
    rw [split, Nat.mul_add_div positive, Nat.div_eq_of_lt small, add_zero]
  have middle : code.toNat / 2 ^ f.mbits % 2 ^ f.ebits = exponent := by rw [above, Nat.mul_add_mod, Nat.mod_eq_of_lt fits]
  have top : code.toNat / 2 ^ (f.mbits + f.ebits) = negative.toNat := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, above, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt fits, add_zero]
  simp only [FloatBits.decode, lowField, middle, top, fieldsNumber]
  have signed : (if decide (negative.toNat = 1) = true then (-1 : 𝕜) else 1) = if negative then -1 else 1 := by cases negative <;> rfl
  rw [signed]
  have moved (a b : 𝕜) : (if negative then -1 else 1) * a * b = if negative then -(a * b) else a * b := by cases negative <;> simp
  simp only [moved]
  rcases known.2 with kind | kind <;> simp only [kind, decide_eq_true_eq, reduceCtorEq, true_or, false_or, and_true] <;> split_ifs <;> rfl

/-- PTX finds the code of a number from its magnitude, then adds the sign. -/
theorem number_code (f : FloatFormat) (known : Known f) (y : 𝕜) (fits : exponentField f y < 2 ^ f.ebits) :
    FP.toBits f ((y : 𝕜) : ExtReal 𝕜) = if (fieldsNumber f (exponentField f y) (fraction f y) : Option 𝕜) = some |y|
      then some ((signExpBits f y + fraction f y : ℕ) : ℤ) else none := by
  have decoded := decode_fields (𝕜 := 𝕜) f known (decide (y < 0)) fits (fraction_small f y) (FloatBits.encode f y)
    (by rw [encode_fields f y fits, fields_split, signBit]; simp)
  change (if FloatBits.decode f (FloatBits.encode f y) = some y then some ((FloatBits.encode f y).toNat : ℤ) else none) = _
  rw [decoded, encode_fields f y fits]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  cases (fieldsNumber f (exponentField f y) (fraction f y) : Option 𝕜) with
  | none => simp
  | some number =>
    by_cases negative : y < 0
    · simp only [negative, decide_true, ite_true, Option.map_some, Option.some.injEq, abs_of_neg negative]
      exact ⟨fun h => by rw [← h, neg_neg], fun h => by rw [h, neg_neg]⟩
    · simp [negative, abs_of_nonneg (not_lt.mp negative)]

theorem exponent_zero (f : FloatFormat) : exponentField f (0 : 𝕜) = 0 :=
  ite_eq_left (by rw [abs_zero]; positivity)

theorem zero_code (f : FloatFormat) (known : Known f) : FP.toBits f ((0 : 𝕜) : ExtReal 𝕜) = some 0 := by
  have fraction_zero : fraction f (0 : 𝕜) = 0 := by
    rw [fraction, ite_eq_left (by rw [abs_zero]; positivity)]
    simp
  have large : 1 < 2 ^ f.ebits := Nat.one_lt_two_pow known.1.ne'
  have zero := exponent_zero (𝕜 := 𝕜) f
  rw [number_code f known 0 (by omega), zero, fraction_zero, fields_split, signBit, zero]
  have : ¬ 0 = 2 ^ f.ebits - 1 := by omega
  simp [fieldsNumber, this]

/-- The code that AMDGPU holds for the PTX number `x` of the format. `signless` also allows the code of -0 for 0, which is the same
number. -/
def ReadsAs (signless : Bool) (f : FloatFormat) (x : ExtReal 𝕜) (code : ℕ) : Prop :=
  Known f ∧ match (x : Option (Option 𝕜)) with
  | some (some y) => (signless = true ∧ y = 0 ∧ code = 2 ^ (f.ebits + f.mbits)) ∨
      exponentField f y < 2 ^ f.ebits ∧ ∃ low < 2 ^ f.mbits, code = signExpBits f y + low ∧
        (∀ z, FP.toBits f ((y : 𝕜) : ExtReal 𝕜) = some z → z = code) ∧ (FP.toBits f ((y : 𝕜) : ExtReal 𝕜) = none → low ≠ 0)
  | some none => f.nonFinite = .ieee ∧ code = FP.posInf f
  | none => f.nonFinite = .ieee ∧ code = FP.negInf f

/-- The `w` bits that AMDGPU holds for the PTX value. The integers are unsigned representatives, as `Val.int` says. -/
def Holds (signless : Bool) : Width → Val 𝕜 → ℕ → Prop
  | w, .int z, code => z = code ∧ code < 2 ^ w.bits
  | w, .num f x, code => f.regWidth? = some w ∧ ReadsAs signless f x code
  | w, .pair lo hi, code => ∃ h, w.half? = some h ∧ ∃ low high, Holds signless h lo low ∧ Holds signless h hi high ∧
      code = 2 ^ h.bits * high + low

theorem number_or_infinity (x : ExtReal 𝕜) : (∃ y : 𝕜, x = ((y : 𝕜) : ExtReal 𝕜)) ∨ x = ⊤ ∨ x = ⊥ :=
  match x with
  | some (some y) => .inl ⟨y, rfl⟩
  | some none => .inr (.inl rfl)
  | none => .inr (.inr rfl)

/-- What a code of a number is, without the other code of 0. -/
def NumberCode (f : FloatFormat) (y : 𝕜) (code : ℕ) : Prop :=
  exponentField f y < 2 ^ f.ebits ∧ ∃ low < 2 ^ f.mbits, code = signExpBits f y + low ∧
    (∀ z, FP.toBits f ((y : 𝕜) : ExtReal 𝕜) = some z → z = code) ∧ (FP.toBits f ((y : 𝕜) : ExtReal 𝕜) = none → low ≠ 0)

theorem reads_number {signless : Bool} {f : FloatFormat} {y : 𝕜} {code : ℕ} :
    ReadsAs signless f ((y : 𝕜) : ExtReal 𝕜) code ↔
      Known f ∧ ((signless = true ∧ y = 0 ∧ code = 2 ^ (f.ebits + f.mbits)) ∨ NumberCode f y code) := Iff.rfl

theorem reads_top {signless : Bool} {f : FloatFormat} {code : ℕ} :
    ReadsAs signless f (⊤ : ExtReal 𝕜) code ↔ Known f ∧ f.nonFinite = .ieee ∧ code = FP.posInf f := Iff.rfl

theorem reads_bottom {signless : Bool} {f : FloatFormat} {code : ℕ} :
    ReadsAs signless f (⊥ : ExtReal 𝕜) code ↔ Known f ∧ f.nonFinite = .ieee ∧ code = FP.negInf f := Iff.rfl

theorem exact_top (f : FloatFormat) (ieee : f.nonFinite = .ieee) : FP.toBits f (⊤ : ExtReal 𝕜) = some (FP.posInf f : ℤ) := by
  change (if f.nonFinite = .ieee then some (FP.posInf f : ℤ) else none) = _
  rw [ite_eq_left ieee]

theorem exact_bottom (f : FloatFormat) (ieee : f.nonFinite = .ieee) : FP.toBits f (⊥ : ExtReal 𝕜) = some (FP.negInf f : ℤ) := by
  change (if f.nonFinite = .ieee then some (FP.negInf f : ℤ) else none) = _
  rw [ite_eq_left ieee]

theorem negative_number (y : 𝕜) : ((y : 𝕜) : ExtReal 𝕜) < 0 ↔ y < 0 := by
  change ((y : WithTop 𝕜) : WithBot (WithTop 𝕜)) < ((0 : WithTop 𝕜) : WithBot (WithTop 𝕜)) ↔ _
  rw [WithBot.coe_lt_coe]
  exact WithTop.coe_lt_coe

theorem ReadsAs.strict {f : FloatFormat} {y : 𝕜} {code : ℕ} (reads : ReadsAs false f ((y : 𝕜) : ExtReal 𝕜) code) : NumberCode f y code :=
  (reads_number.mp reads).2.resolve_left (by simp)

theorem ReadsAs.weaken {f : FloatFormat} {x : ExtReal 𝕜} {code : ℕ} (reads : ReadsAs false f x code) : ReadsAs true f x code := by
  rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
  · exact reads_number.mpr ⟨reads.1, .inr reads.strict⟩
  · exact reads
  · exact reads

theorem Holds.weaken {v : Val 𝕜} {w : Width} {code : ℕ} (holds : Holds false w v code) : Holds true w v code := by
  induction v generalizing w code with
  | int z => exact holds
  | num f x => exact ⟨holds.1, holds.2.weaken⟩
  | pair lo hi first second =>
    obtain ⟨h, half, low, high, isLow, isHigh, is⟩ := holds
    exact ⟨h, half, low, high, first isLow, second isHigh, is⟩

theorem width_bits {f : FloatFormat} {w : Width} (is : f.regWidth? = some w) : w.bits = f.ebits + f.mbits + 1 := by
  unfold FloatFormat.regWidth? at is
  split at is <;> simp only [Option.some.injEq, reduceCtorEq] at is <;> subst is <;> simp only [Width.bits] <;> omega

theorem half_bits {w h : Width} (is : w.half? = some h) : w.bits = h.bits + h.bits := by
  cases w <;> simp only [Width.half?, Option.some.injEq, reduceCtorEq] at is <;> subst is <;> rfl

theorem infinity_small (f : FloatFormat) : FP.posInf f < 2 ^ (f.ebits + f.mbits) := by
  have : 0 < 2 ^ f.ebits := by positivity
  rw [FP.posInf, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- The sign bit of the code and the bits below it. -/
theorem ReadsAs.sign {f : FloatFormat} {x : ExtReal 𝕜} {code : ℕ} (reads : ReadsAs false f x code) :
    ∃ rest < 2 ^ (f.ebits + f.mbits), code = 2 ^ (f.ebits + f.mbits) * (if x < 0 then 1 else 0) + rest := by
  rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
  · obtain ⟨fits, low, small, rfl, _, _⟩ := reads.strict
    refine ⟨_, code_small f y fits small, ?_⟩
    simp only [negative_number, fields_split, signBit]
    split_ifs <;> ring_nf
  · refine ⟨_, infinity_small f, ?_⟩
    have : ¬ (⊤ : ExtReal 𝕜) < 0 := by
      change ¬ ((⊤ : WithTop 𝕜) : WithBot (WithTop 𝕜)) < ((0 : WithTop 𝕜) : WithBot (WithTop 𝕜))
      rw [WithBot.coe_lt_coe]; exact not_top_lt
    rw [(reads_top.mp reads).2.2, ite_eq_right this, mul_zero, zero_add]
  · refine ⟨_, infinity_small f, ?_⟩
    have : (⊥ : ExtReal 𝕜) < 0 := WithBot.bot_lt_coe (0 : WithTop 𝕜)
    rw [(reads_bottom.mp reads).2.2, ite_eq_left this, mul_one, FP.negInf, FP.posInf]

theorem ReadsAs.small {f : FloatFormat} {x : ExtReal 𝕜} {code : ℕ} (reads : ReadsAs false f x code) :
    code < 2 ^ (f.ebits + f.mbits + 1) := by
  obtain ⟨rest, small, rfl⟩ := reads.sign
  rw [pow_succ]
  split_ifs <;> omega

theorem Holds.small {v : Val 𝕜} {w : Width} {code : ℕ} (holds : Holds false w v code) : code < 2 ^ w.bits := by
  induction v generalizing w code with
  | int z => exact holds.2
  | num f x => rw [width_bits holds.1]; exact holds.2.small
  | pair lo hi first second =>
    obtain ⟨h, half, low, high, isLow, isHigh, rfl⟩ := holds
    have lowSmall := first isLow
    have highSmall := second isHigh
    rw [half_bits half, pow_add]
    calc 2 ^ h.bits * high + low < 2 ^ h.bits * (high + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ highSmall

/-- The bits that PTX takes from a value are those of the register. -/
theorem Holds.bits {v : Val 𝕜} {w : Width} {code : ℕ} (holds : Holds false w v code) {z : ℤ} (is : v.bits? w = some z) : z = code := by
  induction v generalizing w code z with
  | int y => rw [Val.bits?] at is; cases is; exact holds.1
  | num f x =>
    obtain ⟨width, reads⟩ := holds
    rw [Val.bits?, ite_eq_left width] at is
    rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
    · obtain ⟨_, _, _, _, same, _⟩ := reads.strict
      exact same z is
    · obtain ⟨_, ieee, rfl⟩ := reads_top.mp reads
      rw [exact_top f ieee] at is
      exact (Option.some.inj is).symm
    · obtain ⟨_, ieee, rfl⟩ := reads_bottom.mp reads
      rw [exact_bottom f ieee] at is
      exact (Option.some.inj is).symm
  | pair lo hi first second =>
    obtain ⟨h, half, low, high, isLow, isHigh, rfl⟩ := holds
    rw [Val.bits?, half] at is
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at is
    obtain ⟨a, ha, b, hb, rfl⟩ := is
    rw [first isLow ha, second isHigh hb, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast isLow.small),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast isHigh.small)]
    push_cast
    ring

/-- A register without exact bits in PTX that is no pair: a finite number, and a code with a fraction that is not 0. -/
theorem Holds.uncoded {f : FloatFormat} {x : ExtReal 𝕜} {w : Width} {code : ℕ} (holds : Holds false w (.num f x) code)
    (without : (Val.num f x).bits? w = none) :
    ∃ y : 𝕜, x = ((y : 𝕜) : ExtReal 𝕜) ∧ y ≠ 0 ∧ exponentField f y < 2 ^ f.ebits ∧
      ∃ low < 2 ^ f.mbits, low ≠ 0 ∧ code = signExpBits f y + low := by
  obtain ⟨width, reads⟩ := holds
  rw [Val.bits?, ite_eq_left width] at without
  rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
  · obtain ⟨fits, low, small, is, _, other⟩ := reads.strict
    refine ⟨y, rfl, ?_, fits, low, small, other without, is⟩
    rintro rfl
    rw [zero_code f reads.1] at without
    cases without
  · rw [exact_top f (reads_top.mp reads).2.1] at without
    cases without
  · rw [exact_bottom f (reads_bottom.mp reads).2.1] at without
    cases without

/-! ### Bits above and below a power of two -/

theorem fields_above (f : FloatFormat) (y : 𝕜) : ∃ fields, signExpBits f y = 2 ^ f.mbits * fields := by
  refine ⟨(if y < 0 then 2 ^ f.ebits else 0) + exponentField f y, ?_⟩
  rw [fields_split, signBit]
  split_ifs <;> ring

theorem shifted {m k a low : ℕ} (small : low < 2 ^ m) (above : m ≤ k) : (2 ^ m * a + low) / 2 ^ k = 2 ^ m * a / 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le above
  have positive : 0 < 2 ^ m := by positivity
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div positive, Nat.div_eq_of_lt small, add_zero,
    Nat.mul_div_cancel_left _ positive]

theorem kept_bit {m k a low : ℕ} (small : low < 2 ^ m) (above : m ≤ k) : (2 ^ m * a + low).testBit k = (2 ^ m * a).testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, shifted small above]

theorem split_and {n a b c d : ℕ} (small : c < 2 ^ n) (other : d < 2 ^ n) :
    (2 ^ n * a + c) &&& (2 ^ n * b + d) = 2 ^ n * (a &&& b) + (c &&& d) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul_add _ other,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left small)]
  split_ifs <;> rw [Nat.testBit_and]

theorem split_or {n a b c d : ℕ} (small : c < 2 ^ n) (other : d < 2 ^ n) :
    (2 ^ n * a + c) ||| (2 ^ n * b + d) = 2 ^ n * (a ||| b) + (c ||| d) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul_add _ other,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow small other)]
  split_ifs <;> rw [Nat.testBit_or]

theorem split_xor {n a b c d : ℕ} (small : c < 2 ^ n) (other : d < 2 ^ n) :
    (2 ^ n * a + c) ^^^ (2 ^ n * b + d) = 2 ^ n * (a ^^^ b) + (c ^^^ d) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul_add _ other,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow small other)]
  split_ifs <;> rw [Nat.testBit_xor]

/-! ### Integer types -/

/-- The integer type of the AMDGPU row for a PTX type. -/
structure SameType (t : ITy) (type : IntType) : Prop where
  width : t.width.bits = type.width.bits
  signed : type.signed = decide (t.basic = .s)

theorem SameType.read {t : ITy} {type : IntType} (same : SameType t type) (n : ℕ) : t.read n = type.read n := by
  unfold PtxSem.Semantics.ITy.read IntType.read PtxSem.Semantics.toSigned RegWidth.toSigned
  rw [same.signed, same.width]
  simp only [decide_eq_true_eq]
  norm_cast

theorem SameType.wrap {t : ITy} {type : IntType} (same : SameType t type) (z : ℤ) : (type.width.wrap z : ℤ) = z % 2 ^ t.width.bits := by
  rw [RegWidth.wrap, same.width]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem bits_of_code {w : Width} {n : ℕ} (small : n < 2 ^ w.bits) : bitsOf w n = n := by
  rw [bitsOf, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast small), Int.toNat_natCast]

/-- A fraction only adds to what the type reads. -/
theorem read_fraction (t : ITy) {m e fields low : ℕ} (width : t.width.bits = e + m + 1) (small : low < 2 ^ m) :
    t.read ((2 ^ m * fields + low : ℕ) : ℤ) = t.read ((2 ^ m * fields : ℕ) : ℤ) + low := by
  have same : 2 ^ (e + m) ≤ 2 ^ m * fields + low ↔ 2 ^ (e + m) ≤ 2 ^ m * fields := by
    rw [pow_add, mul_comm (2 ^ e)]
    refine ⟨fun h => Nat.mul_le_mul_left _ ?_, fun h => by omega⟩
    by_contra less
    have : 2 ^ m * (fields + 1) ≤ 2 ^ m * 2 ^ e := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega
  have same' : (2 : ℤ) ^ (e + m) ≤ ((2 ^ m * fields + low : ℕ) : ℤ) ↔ (2 : ℤ) ^ (e + m) ≤ ((2 ^ m * fields : ℕ) : ℤ) := by exact_mod_cast same
  unfold PtxSem.Semantics.ITy.read toSigned
  rw [width, Nat.add_sub_cancel]
  simp only [same']
  split_ifs <;> push_cast <;> ring

theorem read_fields (t : ITy) {m e : ℕ} (width : t.width.bits = e + m + 1) (fields : ℕ) :
    ∃ above : ℤ, t.read ((2 ^ m * fields : ℕ) : ℤ) = 2 ^ m * above := by
  unfold PtxSem.Semantics.ITy.read toSigned
  rw [width]
  split_ifs
  · exact ⟨fields - 2 ^ (e + 1), by push_cast; ring⟩
  · exact ⟨fields, by push_cast; ring⟩
  · exact ⟨fields, by push_cast; ring⟩

/-! ### `setp` -/

/-- The comparison of the row `setp`. The PTX parser takes `num` and `nan` only with a float type. -/
def integerCompare : PtxSem.Semantics.Cmp → Option Ops.Compare
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge | .num | .nan => none

theorem compare_value {c : PtxSem.Semantics.Cmp} {compare : Ops.Compare} (is : integerCompare c = some compare) (x y : ℤ) :
    c.eval x y = compareValue compare x y := by
  cases c <;> cases is <;> rfl

theorem code_compare {c : PtxSem.Semantics.Cmp} (t : ITy)
    {f : FloatFormat} {x : ExtReal 𝕜} {m : ℤ} {code other : ℕ}
    (left : Holds false t.width (.num f x) code) (without : (Val.num f x).bits? t.width = none)
    (right : Holds false t.width (.int m : Val 𝕜) other) {result : Bool} (found : floatCodeCmp c t (.num f x) (.int m) = some result) :
    result = c.eval (t.read code) (t.read other) := by
  obtain ⟨y, rfl, nonzero, fits, low, small, lowNonzero, rfl⟩ := left.uncoded without
  obtain ⟨rfl, otherSmall⟩ := right
  have width := width_bits left.1
  have below := code_small f y fits small
  have reduced : (other : ℤ) % 2 ^ t.width.bits = other := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast otherSmall)
  obtain ⟨fields, isFields⟩ := fields_above f y
  obtain ⟨above, isAbove⟩ := read_fields t width fields
  have whole := read_fraction t (fields := fields) width small
  simp only [floatCodeCmp, left.1, ne_eq, not_true_eq_false, ite_false, reduced] at found
  by_cases zero : (other : ℤ) = 0
  · have isZero : other = 0 := by exact_mod_cast zero
    subst isZero
    have readZero : t.read ((0 : ℕ) : ℤ) = 0 := by
      unfold PtxSem.Semantics.ITy.read toSigned
      have : ¬ (2 : ℤ) ^ (t.width.bits - 1) ≤ ((0 : ℕ) : ℤ) := by push_cast; exact not_le.mpr (by positivity)
      rw [ite_eq_right this, ite_self, Nat.cast_zero]
    have notZero : ¬ ((y : 𝕜) : ExtReal 𝕜) = ((0 : 𝕜) : ExtReal 𝕜) := fun h => nonzero (WithTop.coe_injective (WithBot.coe_injective h))
    simp only [Nat.cast_zero, ite_true, notZero, ite_false, Option.some.injEq, negative_number] at found
    rw [readZero, ← found]
    have sign : (t.basic = .s ∧ y < 0 → t.read ((signExpBits f y + low : ℕ) : ℤ) < 0) ∧
        (¬ (t.basic = .s ∧ y < 0) → 0 < t.read ((signExpBits f y + low : ℕ) : ℤ)) := by
      have top : ((signExpBits f y + low : ℕ) : ℤ) < 2 ^ t.width.bits := by exact_mod_cast left.small
      have positive : 0 < ((signExpBits f y + low : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < signExpBits f y + low)
      unfold PtxSem.Semantics.ITy.read toSigned
      refine ⟨fun ⟨signed, negative⟩ => ?_, fun other => ?_⟩
      · have : (2 : ℤ) ^ (t.width.bits - 1) ≤ ((signExpBits f y + low : ℕ) : ℤ) := by
          rw [width, Nat.add_sub_cancel, fields_split, signBit, ite_eq_left negative]
          push_cast
          have : (0 : ℤ) ≤ exponentField f y * 2 ^ f.mbits + low := by positivity
          linarith
        rw [ite_eq_left signed, ite_eq_left this]
        linarith
      · split_ifs with signed big
        · have notNegative : ¬ y < 0 := fun h => other ⟨signed, h⟩
          rw [width, Nat.add_sub_cancel, fields_split, signBit, ite_eq_right notNegative, zero_add] at big
          have : ((exponentField f y * 2 ^ f.mbits + low : ℕ) : ℤ) < 2 ^ (f.ebits + f.mbits) := by exact_mod_cast below
          exact absurd big (not_le.mpr this)
        · exact positive
        · exact positive
    generalize t.read ((signExpBits f y + low : ℕ) : ℤ) = value at sign
    by_cases negative : t.basic = .s ∧ y < 0
    · have := sign.1 negative
      simp only [negative, and_self, ite_true]
      cases c <;> simp [PtxSem.Semantics.Cmp.eval] <;> omega
    · have := sign.2 negative
      rw [ite_eq_right negative]
      cases c <;> simp [PtxSem.Semantics.Cmp.eval] <;> omega
  · rw [ite_eq_right zero] at found
    rw [isFields, whole, isAbove]
    have lowPositive : (0 : ℤ) < low := by exact_mod_cast Nat.pos_of_ne_zero lowNonzero
    have lowBelow : (low : ℤ) < 2 ^ f.mbits := by exact_mod_cast small
    -- with a constant of no mantissa bits, both sides are multiples of `2 ^ mbits` but for the fraction
    have order (multiple : 2 ^ f.mbits ∣ other) : ∃ constant : ℤ, t.read (other : ℤ) = 2 ^ f.mbits * constant ∧
        (2 ^ f.mbits * above + low < 2 ^ f.mbits * constant ↔ 2 ^ f.mbits * above < 2 ^ f.mbits * constant) := by
      obtain ⟨fields, rfl⟩ := multiple
      obtain ⟨constant, is⟩ := read_fields t width fields
      refine ⟨constant, is, ?_⟩
      have positive : (0 : ℤ) < 2 ^ f.mbits := by positivity
      refine ⟨fun h => by linarith, fun h => ?_⟩
      have : above + 1 ≤ constant := lt_of_mul_lt_mul_left h positive.le
      nlinarith
    have differ (multiple : 2 ^ f.mbits ∣ other) : 2 ^ f.mbits * above + (low : ℤ) ≠ t.read (other : ℤ) := by
      obtain ⟨constant, is, less⟩ := order multiple
      rw [is]
      intro equal
      by_cases h : (2 : ℤ) ^ f.mbits * above < 2 ^ f.mbits * constant
      · have := less.mpr h; omega
      · omega
    by_cases infinity : (other : ℤ) = FP.negInf f ∧ (c = .eq ∨ c = .ne)
    · have notInfinity : ¬ ((y : 𝕜) : ExtReal 𝕜) = ⊥ := WithBot.coe_ne_bot
      rw [ite_eq_left infinity, ite_eq_right notInfinity] at found
      have isInfinity : other = FP.negInf f := by exact_mod_cast infinity.1
      have := differ (by rw [isInfinity, FP.negInf, pow_add]; exact Dvd.intro_left (2 ^ f.ebits + (2 ^ f.ebits - 1)) (by ring))
      obtain rfl | rfl := infinity.2 <;> simp [PtxSem.Semantics.Cmp.eval] at found ⊢ <;> simp [← found, this]
    · rw [ite_eq_right infinity] at found
      by_cases multiple : (other : ℤ) % 2 ^ f.mbits = 0
      · have divides : 2 ^ f.mbits ∣ other := by exact_mod_cast Int.dvd_of_emod_eq_zero multiple
        obtain ⟨constant, isConstant, less⟩ := order divides
        have unequal := differ divides
        have number : ExtReal.toReal? ((y : 𝕜) : ExtReal 𝕜) = some y := rfl
        rw [ite_eq_left multiple, number] at found
        have readCode : (if t.basic = .s then toSigned t.width (signExpBits f y : ℤ) else (signExpBits f y : ℤ)) = 2 ^ f.mbits * above := by
          rw [← isAbove, ← isFields]; rfl
        have readOther : (if t.basic = .s then toSigned t.width (other : ℤ) else (other : ℤ)) = 2 ^ f.mbits * constant := isConstant
        simp only [Option.map_some, Option.some.injEq, readCode, readOther] at found
        rw [isConstant] at unequal ⊢
        rw [← found]
        generalize (2 : ℤ) ^ f.mbits * above = codeFields at less unequal ⊢
        generalize (2 : ℤ) ^ f.mbits * constant = constantFields at less unequal ⊢
        cases c <;> simp [PtxSem.Semantics.Cmp.eval] <;> omega
      · rw [ite_eq_right multiple] at found
        cases found

theorem code_compare_shape {c : PtxSem.Semantics.Cmp} {t : ITy} {u v : Val 𝕜} {result : Bool} (found : floatCodeCmp c t u v = some result) :
    (∃ f x, u = .num f x) ∧ ∃ m, v = .int m := by
  unfold floatCodeCmp at found
  split at found
  · exact ⟨⟨_, _, rfl⟩, ⟨_, rfl⟩⟩
  · cases found

variable [Spec.Transcendental 𝕜]

/-- Each `setp` step of PTX on integers or floats, for every integer type, writes the comparison of the codes as the type reads them. -/
theorem setp_codes (L : Launch 𝕜) (tid : Nat) (c : PtxSem.Semantics.Cmp) (t : ITy) (dst : Reg .pred) (a b : Operand (.bits t.width))
    (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x y : ℕ} (left : Holds false t.width (th.eval a) x)
    (right : Holds false t.width (th.eval b) y) (step : exec L tid (.setp c t dst a b) th sh = .next th' sh') :
    th' = (th.set dst (c.eval (t.read x) (t.read y))).next ∧ sh' = sh := by
  simp only [exec] at step
  by_cases float : t.basic = .f
  · rw [ite_eq_left float] at step; cases step
  rw [ite_eq_right float] at step
  have fallback (step : withSome (floatCodeCmp c t (th.eval a) (th.eval b)) "integer operand holds a float without exact bits"
        (fun r => Outcome.next (th.set dst r).next sh) = .next th' sh')
      (without : (th.eval a).bits? t.width = none ∨ (th.eval b).bits? t.width = none) :
      th' = (th.set dst (c.eval (t.read x) (t.read y))).next ∧ sh' = sh := by
    cases found : floatCodeCmp c t (th.eval a) (th.eval b) with
    | none => rw [found] at step; cases step
    | some result =>
      rw [found] at step
      obtain ⟨⟨f, number, isNumber⟩, m, isInteger⟩ := code_compare_shape found
      change (th.eval a : Val 𝕜) = _ at isNumber
      change (th.eval b : Val 𝕜) = _ at isInteger
      rw [isNumber] at left without found
      rw [isInteger] at right without found
      have := code_compare t left (without.resolve_right (by simp [Val.bits?])) right found
      cases step
      exact ⟨by rw [this], rfl⟩
  unfold withIntOr at step
  cases bitsA : (th.eval a).bits? t.width with
  | none => rw [bitsA] at step; exact fallback step (.inl bitsA)
  | some p =>
    rw [bitsA] at step
    cases bitsB : (th.eval b).bits? t.width with
    | none => rw [bitsB] at step; exact fallback step (.inr bitsB)
    | some q =>
      rw [bitsB] at step
      obtain rfl := left.bits bitsA
      obtain rfl := right.bits bitsB
      unfold PtxSem.Semantics.ITy.read
      by_cases signed : t.basic = .s
      · simp only [signed, ite_true] at step ⊢
        cases step; exact ⟨rfl, rfl⟩
      · simp only [signed, ite_false] at step ⊢
        cases step; exact ⟨rfl, rfl⟩

/-- For the types of `SetPredicateExpected`, this is the predicate that it gives. -/
theorem setp_agrees (L : Launch 𝕜) (tid : Nat) {c : PtxSem.Semantics.Cmp} {compare : Ops.Compare} (is : integerCompare c = some compare)
    {t : ITy} {type : IntType} (same : SameType t type) (dst : Reg .pred) (a b : Operand (.bits t.width)) (th th' : Thread 𝕜)
    (sh sh' : CTAShared 𝕜) {x y : ℕ} (left : Holds false t.width (th.eval a) x) (right : Holds false t.width (th.eval b) y)
    (step : exec L tid (.setp c t dst a b) th sh = .next th' sh') :
    th' = (th.set dst (compareValue compare (type.read x) (type.read y))).next ∧ sh' = sh := by
  rw [← compare_value is, ← same.read, ← same.read]
  exact setp_codes L tid c t dst a b th th' sh sh' left right step

/-! ### `shr` and `bfe` of one number -/

theorem quotient_twice {a b c : ℤ} (positive : 0 < b) : a / (b * c) = a / b / c := by
  rw [Int.ediv_ediv, ite_eq_right (fun h => absurd h.1 (not_lt.mpr positive.le)), sub_zero]

theorem shift_number {t : ITy} {u r : Val 𝕜} {code : ℕ} (holds : Holds false t.width u code) (without : u.bits? t.width = none) {k : ℕ}
    (found : floatShr (t.basic = .s) t.width u k = some r) : r = .int (t.read code / 2 ^ min k t.width.bits % 2 ^ t.width.bits) := by
  cases u with
  | int z => cases found
  | pair lo hi => cases found
  | num f x =>
    obtain ⟨y, rfl, _, _, low, small, _, rfl⟩ := holds.uncoded without
    have width := width_bits holds.1
    obtain ⟨fields, is⟩ := fields_above f y
    obtain ⟨above, isAbove⟩ := read_fields t width fields
    have number : ExtReal.toReal? ((y : 𝕜) : ExtReal 𝕜) = some y := rfl
    simp only [floatShr, holds.1, ne_eq, not_true_eq_false, false_or, number, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at found
    by_cases short : k < f.mbits
    · rw [ite_eq_left short] at found; cases found
    rw [ite_eq_right short] at found
    have readCode : (if decide (t.basic = .s) = true then toSigned t.width (signExpBits f y : ℤ) else (signExpBits f y : ℤ)) =
        2 ^ f.mbits * above := by
      rw [← isAbove, ← is]; simp only [decide_eq_true_eq]; rfl
    simp only [readCode, Option.some.injEq] at found
    rw [← found, is, read_fraction t width small, isAbove]
    obtain ⟨d, isD⟩ := Nat.exists_eq_add_of_le (show f.mbits ≤ min k t.width.bits by omega)
    have positive : (0 : ℤ) < 2 ^ f.mbits := by positivity
    have without : (2 ^ f.mbits * above + (low : ℤ)) / 2 ^ f.mbits = above := by
      rw [Int.add_comm, Int.add_mul_ediv_left _ _ positive.ne', Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast small), zero_add]
    rw [isD, pow_add, quotient_twice positive, quotient_twice positive, without, Int.mul_ediv_cancel_left _ positive.ne']

theorem field_number {t : ITy} {u r : Val 𝕜} {code : ℕ} (holds : Holds false t.width u code) (without : u.bits? t.width = none)
    {position length : ℕ} (found : floatBfe t u position length = some r) :
    r = .int (PtxSem.Semantics.bfe t code position length % 2 ^ t.width.bits) := by
  cases u with
  | int z => cases found
  | pair lo hi => cases found
  | num f x =>
    obtain ⟨y, rfl, _, _, low, small, _, rfl⟩ := holds.uncoded without
    have width := width_bits holds.1
    obtain ⟨fields, is⟩ := fields_above f y
    have number : ExtReal.toReal? ((y : 𝕜) : ExtReal 𝕜) = some y := rfl
    simp only [floatBfe, holds.1, ne_eq, not_true_eq_false, false_or, number, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at found
    by_cases inside : position < f.mbits
    · rw [ite_eq_left inside] at found; cases found
    rw [ite_eq_right inside] at found
    rw [← Option.some.inj found, is]
    unfold PtxSem.Semantics.bfe
    by_cases empty : length = 0
    · subst empty; simp
    · simp only [shifted small (not_lt.mp inside),
        kept_bit small (show f.mbits ≤ min (position + length - 1) (t.width.bits - 1) by omega)]

theorem bfe_value {t : ITy} {type : IntType} (same : SameType t type) (code position length : ℕ) :
    PtxSem.Semantics.bfe t code position length = fieldValue type code position length := by
  simp only [PtxSem.Semantics.bfe, fieldValue, same.width, same.signed, decide_eq_true_eq]

theorem low_byte {k : ℤ} {n : ℕ} (is : k = n) : k.toNat % 256 = n % 256 := by rw [is, Int.toNat_natCast]

/-- Each `bfe` step of PTX on integers or floats, for every integer type, writes the integer field of the code. -/
theorem bfe_codes (L : Launch 𝕜) (tid : Nat) (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width))
    (position length : Operand B32) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x p l : ℕ} (left : Holds false t.width (th.eval a) x)
    (middle : Holds false .w32 (th.eval position) p) (right : Holds false .w32 (th.eval length) l)
    (step : exec L tid (.bfe t dst a position length) th sh = .next th' sh') :
    th' = (th.setInt dst (PtxSem.Semantics.bfe t x (p % 256) (l % 256))).next ∧ sh' = sh := by
  simp only [exec, withInt, withIntOr] at step
  cases bitsA : (th.eval a).bits? t.width with
  | none =>
    rw [bitsA] at step
    dsimp only at step
    split at step
    · rename_i i isI
      split at step
      · rename_i j isJ
        rw [low_byte (middle.bits isI), low_byte (right.bits isJ)] at step
        cases found : floatBfe t (th.eval a) (p % 256) (l % 256) with
        | none => rw [found] at step; cases step
        | some r => rw [found] at step; cases step; exact ⟨by rw [field_number left bitsA found]; rfl, rfl⟩
      · cases step
    · cases step
  | some z =>
    rw [bitsA] at step
    dsimp only at step
    split at step
    · rename_i i isI
      split at step
      · rename_i j isJ
        rw [low_byte (middle.bits isI), low_byte (right.bits isJ), left.bits bitsA, bits_of_code left.small] at step
        cases step; exact ⟨rfl, rfl⟩
      · cases step
    · cases step

/-- For the types of `FieldExtractExpected`, this is the integer that it gives. -/
theorem bfe_agrees (L : Launch 𝕜) (tid : Nat) {t : ITy} {type : IntType} (same : SameType t type) (dst : Reg (.bits t.width))
    (a : Operand (.bits t.width)) (position length : Operand B32) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x p l : ℕ}
    (left : Holds false t.width (th.eval a) x) (middle : Holds false .w32 (th.eval position) p) (right : Holds false .w32 (th.eval length) l)
    (step : exec L tid (.bfe t dst a position length) th sh = .next th' sh') :
    th' = (th.set dst (.int (type.width.wrap (fieldValue type x (p % 256) (l % 256))))).next ∧ sh' = sh := by
  rw [same.wrap, ← bfe_value same]
  exact bfe_codes L tid t dst a position length th th' sh sh' left middle right step

/-! ### Lanes -/

theorem digits_of (base code : ℕ) : ∀ n, Nat.ofDigits base ((List.range n).map fun i => code / base ^ i % base) = code % base ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, digits_of base code n, List.length_map, List.length_range, List.map_singleton,
      Nat.ofDigits_singleton, Nat.mod_pow_succ]

theorem lanes_hold (g : Width) (v : Val 𝕜) : ∀ {w : Width} {code : ℕ} {ls : List (Val 𝕜)}, Holds false w v code → v.lanes g w = some ls →
    ∃ cs, List.Forall₂ (Holds false g) ls cs ∧ code = Nat.ofDigits (2 ^ g.bits) cs ∧ ls.length * g.bits = w.bits := by
  have single {w : Width} {v : Val 𝕜} {code : ℕ} {ls : List (Val 𝕜)} (holds : Holds false w v code) (is : w = g) (found : some [v] = some ls) :
      ∃ cs, List.Forall₂ (Holds false g) ls cs ∧ code = Nat.ofDigits (2 ^ g.bits) cs ∧ ls.length * g.bits = w.bits := by
    subst is; cases found
    exact ⟨[code], .cons holds .nil, by simp, by simp⟩
  induction v with
  | int z =>
    intro w code ls holds found
    unfold Val.lanes at found
    dsimp only at found
    split_ifs at found with is narrow
    · exact single holds is found
    · cases found
      obtain ⟨rfl, small⟩ := holds
      have whole : w.bits / g.bits * g.bits = w.bits := by cases w <;> cases g <;> first | rfl | (simp [Width.bits] at narrow)
      refine ⟨(List.range (w.bits / g.bits)).map fun i => code / (2 ^ g.bits) ^ i % 2 ^ g.bits, ?_, ?_, by simpa using whole⟩
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro i _
        refine ⟨?_, Nat.mod_lt _ (by positivity)⟩
        push_cast
        rw [mul_comm, pow_mul]
      · rw [digits_of, ← pow_mul, mul_comm, whole, Nat.mod_eq_of_lt small]
  | num f x =>
    intro w code ls holds found
    unfold Val.lanes at found
    dsimp only at found
    split_ifs at found with is
    exact single holds is found
  | pair lo hi first second =>
    intro w code ls holds found
    unfold Val.lanes at found
    dsimp only at found
    split_ifs at found with is
    · exact single holds is found
    obtain ⟨h, half, low, high, isLow, isHigh, rfl⟩ := holds
    simp only [half, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
    obtain ⟨lows, foundLow, highs, foundHigh, rfl⟩ := found
    obtain ⟨cs, holdLow, rfl, lengthLow⟩ := first isLow foundLow
    obtain ⟨ds, holdHigh, rfl, lengthHigh⟩ := second isHigh foundHigh
    refine ⟨cs ++ ds, List.rel_append holdLow holdHigh, ?_, ?_⟩
    · rw [Nat.ofDigits_append, ← pow_mul, ← holdLow.length_eq, mul_comm g.bits, lengthLow, add_comm]
    · rw [List.length_append, add_mul, lengthLow, lengthHigh, half_bits half]

theorem join_hold (g : Width) : ∀ (fuel : ℕ) {w : Width} {ls : List (Val 𝕜)} {cs : List ℕ} {r : Val 𝕜},
    List.Forall₂ (Holds true g) ls cs → Val.ofLanes g fuel w ls = some r →
      ls.length * g.bits = w.bits ∧ Holds true w r (Nat.ofDigits (2 ^ g.bits) cs) := by
  have single {w : Width} {v r : Val 𝕜} {cs : List ℕ} (holds : List.Forall₂ (Holds true g) [v] cs) (found : (if w = g then some v else none) = some r) :
      [v].length * g.bits = w.bits ∧ Holds true w r (Nat.ofDigits (2 ^ g.bits) cs) := by
    split_ifs at found with is
    cases found; subst is
    obtain ⟨c, rest, holds, none, rfl⟩ := List.forall₂_cons_left_iff.mp holds
    cases none
    simpa using holds
  intro fuel
  induction fuel with
  | zero =>
    intro w ls cs r holds found
    match ls, holds, found with
    | [v], holds, found => exact single holds (by simpa only [Val.ofLanes] using found)
    | [], _, found => simp [Val.ofLanes] at found
    | _ :: _ :: _, _, found => simp [Val.ofLanes] at found
  | succ fuel next =>
    intro w ls cs r holds found
    by_cases one : ∃ v, ls = [v]
    · obtain ⟨v, rfl⟩ := one
      exact single holds (by simpa only [Val.ofLanes] using found)
    rw [Val.ofLanes.eq_2 _ _ _ _ (fun v is => one ⟨v, is⟩)] at found
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨h, half, lo, foundLow, hi, foundHigh, found⟩ := found
    obtain ⟨lengthLow, holdLow⟩ := next (List.forall₂_take (ls.length / 2) holds) foundLow
    obtain ⟨lengthHigh, holdHigh⟩ := next (List.forall₂_drop (ls.length / 2) holds) foundHigh
    have whole : ls.length * g.bits = w.bits := by
      have parts : ls.length = (ls.take (ls.length / 2)).length + (ls.drop (ls.length / 2)).length := by
        rw [← List.length_append, List.take_append_drop]
      rw [half_bits half, parts, add_mul, lengthLow, lengthHigh]
    have code : Nat.ofDigits (2 ^ g.bits) cs = 2 ^ h.bits * Nat.ofDigits (2 ^ g.bits) (cs.drop (ls.length / 2)) +
        Nat.ofDigits (2 ^ g.bits) (cs.take (ls.length / 2)) := by
      conv_lhs => rw [← List.take_append_drop (ls.length / 2) cs]
      rw [Nat.ofDigits_append, ← pow_mul, ← lengthLow, mul_comm g.bits, List.length_take, List.length_take, holds.length_eq, add_comm]
    refine ⟨whole, ?_⟩
    rw [code]
    have pair : Holds true w (.pair lo hi) (2 ^ h.bits * Nat.ofDigits (2 ^ g.bits) (cs.drop (ls.length / 2)) +
        Nat.ofDigits (2 ^ g.bits) (cs.take (ls.length / 2))) := ⟨h, half, _, _, holdLow, holdHigh, rfl⟩
    split at found
    · cases found
      obtain ⟨rfl, lowSmall⟩ := holdLow
      obtain ⟨rfl, highSmall⟩ := holdHigh
      refine ⟨?_, ?_⟩
      · rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lowSmall), Int.emod_eq_of_lt (by positivity) (by exact_mod_cast highSmall)]
        push_cast; ring
      · rw [half_bits half, pow_add]
        calc _ < 2 ^ h.bits * (Nat.ofDigits (2 ^ g.bits) (cs.drop (ls.length / 2)) + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ _ := Nat.mul_le_mul_left _ highSmall
    · cases found; exact pair

theorem lanes_integers (g : Width) (v : Val 𝕜) : ∀ {w : Width} {ls : List (Val 𝕜)}, v.lanes g w = some ls → (∀ l ∈ ls, ∃ z, l = .int z) →
    v.floatWidth? = none := by
  induction v with
  | int z => intros; rfl
  | num f x =>
    intro w ls found integers
    unfold Val.lanes at found
    dsimp only at found
    split_ifs at found
    cases found
    obtain ⟨z, is⟩ := integers _ (List.mem_singleton_self _)
    cases is
  | pair lo hi first second =>
    intro w ls found integers
    unfold Val.lanes at found
    dsimp only at found
    split_ifs at found
    · cases found
      obtain ⟨z, is⟩ := integers _ (List.mem_singleton_self _)
      cases is
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨h, _, lows, foundLow, highs, foundHigh, rfl⟩ := found
      rw [Val.floatWidth?, first foundLow fun l mem => integers l (List.mem_append_left _ mem),
        second foundHigh fun l mem => integers l (List.mem_append_right _ mem)]
      rfl

/-! ### `and`, `or`, `xor` of a number and a mask -/

/-- The three operations that PTX also takes on floats. -/
def bitwise : IBin → Option (ℕ → ℕ → ℕ)
  | .and => some (· &&& ·) | .or => some (· ||| ·) | .xor => some (· ^^^ ·) | _ => none

/-- A number of the same magnitude has the other sign bit and the same bits below. -/
theorem NumberCode.signed {f : FloatFormat} (known : Known f) {y y' : 𝕜} {code : ℕ} (is : NumberCode f y code) (magnitude : |y'| = |y|) :
    ∃ rest < 2 ^ (f.ebits + f.mbits), code = signBit f y + rest ∧ NumberCode f y' (signBit f y' + rest) := by
  obtain ⟨fits, low, small, rfl, same, other⟩ := is
  have exponents : exponentField f y' = exponentField f y := by unfold exponentField; rw [magnitude]
  have fractions : fraction f y' = fraction f y := by unfold fraction; rw [magnitude]
  have fits' : exponentField f y' < 2 ^ f.ebits := by rw [exponents]; exact fits
  rw [number_code f known y fits] at same other
  refine ⟨_, code_small f y fits small, by rw [fields_split, add_assoc], fits', low, small, by rw [fields_split, exponents, add_assoc], ?_, ?_⟩
  all_goals rw [number_code f known y' fits', exponents, fractions, magnitude]
  · split_ifs at same ⊢ with exact
    · intro z isZ
      have equal := same _ rfl
      have : fraction f y = low := by omega
      rw [← Option.some.inj isZ, this, fields_split, exponents, add_assoc]
    · intro z isZ; cases isZ
  · split_ifs at other ⊢ with exact
    · intro isNone; cases isNone
    · exact other

theorem sign_bit (f : FloatFormat) (y : 𝕜) : signBit f y = 2 ^ (f.ebits + f.mbits) * if y < 0 then 1 else 0 := by
  rw [signBit]; split_ifs <;> simp

theorem zero_held {f : FloatFormat} {code : ℕ} (reads : ReadsAs false f ((0 : 𝕜) : ExtReal 𝕜) code) : code = 0 := by
  obtain ⟨_, _, _, _, same, _⟩ := reads.strict
  have := same 0 (zero_code f reads.1)
  exact_mod_cast this.symm

/-- The results of `floatMask` that flip, set or clear the sign of a number. -/
theorem changed_sign {f : FloatFormat} {y y' : 𝕜} {code : ℕ} (reads : ReadsAs false f ((y : 𝕜) : ExtReal 𝕜) code) (magnitude : |y'| = |y|)
    {sign : ℕ → ℕ} (zero : sign 0 = 0 ∨ sign 0 = 1)
    (is : y ≠ 0 → (if y' < 0 then 1 else 0) = sign (if y < 0 then 1 else 0)) {rest : ℕ} (small : rest < 2 ^ (f.ebits + f.mbits))
    (split : code = 2 ^ (f.ebits + f.mbits) * (if y < 0 then 1 else 0) + rest) :
    ReadsAs true f ((y' : 𝕜) : ExtReal 𝕜) (2 ^ (f.ebits + f.mbits) * sign (if y < 0 then 1 else 0) + rest) := by
  refine reads_number.mpr ⟨reads.1, ?_⟩
  by_cases isZero : y = 0
  · subst isZero
    obtain rfl : y' = 0 := by simpa using magnitude
    have := zero_held reads
    subst this
    simp only [lt_irrefl, ite_false, mul_zero, zero_add] at split ⊢
    subst split
    obtain is | is := zero
    · refine .inr ?_; simpa [is] using reads.strict
    · exact .inl ⟨trivial, trivial, by simp [is]⟩
  · obtain ⟨rest', small', split', result⟩ := reads.strict.signed reads.1 magnitude
    rw [sign_bit] at split' result
    obtain rfl : rest' = rest := by omega
    rw [← is isZero]
    exact .inr result

theorem mask_hold {op : IBin} {bitOp : ℕ → ℕ → ℕ} (isBitwise : bitwise op = some bitOp) {g : Width} {f : FloatFormat} {x : ExtReal 𝕜}
    {code mask : ℕ} (holds : Holds false g (.num f x) code) (small : mask < 2 ^ g.bits) {r : Val 𝕜} (found : floatMask op g f x mask = some r) :
    Holds true g r (bitOp code mask) := by
  obtain ⟨width, reads⟩ := holds
  have bits := width_bits width
  obtain ⟨rest, restSmall, split⟩ := reads.sign
  have codeSmall : code < 2 ^ g.bits := by rw [bits]; exact reads.small
  have reduced : (mask : ℤ) % 2 ^ g.bits = mask := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast small)
  have positive : 0 < 2 ^ (f.ebits + f.mbits) := by positivity
  have isSign : (signMask g : ℤ) = ((2 ^ (f.ebits + f.mbits) : ℕ) : ℤ) := by rw [signMask, bits, Nat.add_sub_cancel]; push_cast; rfl
  have keep : Holds true g (.num f x) code := ⟨width, reads.weaken⟩
  simp only [floatMask, reduced, isSign] at found
  cases op <;> cases isBitwise
  case and =>
    simp only at found
    by_cases all : (mask : ℤ) = 2 ^ g.bits - 1
    · rw [ite_eq_left all] at found
      cases found
      have whole : 0 < 2 ^ g.bits := by positivity
      have : mask = 2 ^ g.bits - 1 := by zify [whole]; exact_mod_cast all
      change Holds true g _ (code &&& mask)
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt codeSmall]
      exact keep
    rw [ite_eq_right all] at found
    by_cases none : (mask : ℤ) = 0
    · rw [ite_eq_left none] at found
      cases found
      have : mask = 0 := by exact_mod_cast none
      subst this
      exact ⟨by simp, by simp⟩
    rw [ite_eq_right none] at found
    by_cases sign : (mask : ℤ) = ((2 ^ (f.ebits + f.mbits) : ℕ) : ℤ)
    · rw [ite_eq_left sign] at found
      cases found
      have : mask = 2 ^ (f.ebits + f.mbits) := by exact_mod_cast sign
      subst this
      change Holds true g _ (code &&& _)
      have value : code &&& 2 ^ (f.ebits + f.mbits) = if x < 0 then 2 ^ (f.ebits + f.mbits) else 0 := by
        have := split_and (a := if x < 0 then 1 else 0) (b := 1) restSmall positive
        rw [mul_one, add_zero, Nat.and_zero, add_zero] at this
        rw [split, this]
        split_ifs <;> simp
      rw [value]
      split_ifs
      · exact ⟨rfl, small⟩
      · exact ⟨rfl, by positivity⟩
    rw [ite_eq_right sign] at found
    by_cases rests : (mask : ℤ) = ((2 ^ (f.ebits + f.mbits) : ℕ) : ℤ) - 1
    · rw [ite_eq_left rests] at found
      have isMask : mask = 2 ^ (f.ebits + f.mbits) - 1 := by omega
      change Holds true g _ (code &&& mask)
      rw [isMask, Nat.and_two_pow_sub_one_eq_mod, split, Nat.mul_add_mod, Nat.mod_eq_of_lt restSmall]
      rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
      · cases found
        simp only [negative_number] at split
        refine ⟨width, ?_⟩
        have := changed_sign (y' := |y|) reads (abs_abs y) (sign := fun _ => 0) (.inl rfl)
          (fun _ => by simp [not_lt.mpr (abs_nonneg y)]) restSmall split
        simpa using this
      · cases found
        obtain ⟨known, ieee, is⟩ := reads_top.mp reads
        refine ⟨width, reads_top.mpr ⟨known, ieee, ?_⟩⟩
        have := infinity_small f
        split_ifs at split <;> omega
      · cases found
        obtain ⟨known, ieee, is⟩ := reads_bottom.mp reads
        refine ⟨width, reads_top.mpr ⟨known, ieee, ?_⟩⟩
        have := infinity_small f
        rw [FP.negInf, ← FP.posInf] at is
        split_ifs at split <;> omega
    rw [ite_eq_right rests] at found
    by_cases fields : (mask : ℤ) % 2 ^ f.mbits = 0
    · rw [ite_eq_left fields] at found
      rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
      · have number : ExtReal.toReal? ((y : 𝕜) : ExtReal 𝕜) = some y := rfl
        rw [number] at found
        cases found
        obtain ⟨_, low, lowSmall, rfl, _, _⟩ := reads.strict
        obtain ⟨fieldsOf, is⟩ := fields_above f y
        obtain ⟨masks, rfl⟩ : 2 ^ f.mbits ∣ mask := by exact_mod_cast Int.dvd_of_emod_eq_zero fields
        have value : (signExpBits f y + low) &&& (2 ^ f.mbits * masks) = signExpBits f y &&& (2 ^ f.mbits * masks) := by
          have zero : 0 < 2 ^ f.mbits := by positivity
          have left := split_and (a := fieldsOf) (b := masks) lowSmall zero
          have right := split_and (a := fieldsOf) (b := masks) zero zero
          simp only [add_zero, Nat.and_zero] at left right
          rw [is, left, right]
        refine ⟨?_, lt_of_le_of_lt Nat.and_le_right small⟩
        change _ = ((_ &&& _ : ℕ) : ℤ)
        rw [value, Int.toNat_natCast]
      · cases found
      · cases found
    · rw [ite_eq_right fields] at found; cases found
  case or =>
    simp only at found
    split_ifs at found with none sign
    · cases found
      have : mask = 0 := by exact_mod_cast none
      subst this
      simpa using keep
    · have : mask = 2 ^ (f.ebits + f.mbits) := by exact_mod_cast sign
      subst this
      have value : code ||| 2 ^ (f.ebits + f.mbits) = 2 ^ (f.ebits + f.mbits) * 1 + rest := by
        have := split_or (a := if x < 0 then 1 else 0) (b := 1) restSmall positive
        rw [mul_one, add_zero, Nat.or_zero] at this
        rw [split, this]
        split_ifs <;> simp
      change Holds true g r (code ||| _)
      rw [value]
      rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
      · have number : ExtReal.toReal? ((y : 𝕜) : ExtReal 𝕜) = some y := rfl
        rw [number] at found
        cases found
        simp only [negative_number] at split
        exact ⟨width, changed_sign (y' := -|y|) reads (by rw [abs_neg, abs_abs]) (sign := fun _ => 1) (.inr rfl)
          (fun nonzero => by simp [nonzero]) restSmall split⟩
      · cases found
        obtain ⟨known, ieee, is⟩ := reads_top.mp reads
        refine ⟨width, reads_bottom.mpr ⟨known, ieee, ?_⟩⟩
        have := infinity_small f
        rw [FP.negInf, ← FP.posInf]
        split_ifs at split <;> omega
      · cases found
        obtain ⟨known, ieee, is⟩ := reads_bottom.mp reads
        refine ⟨width, reads_bottom.mpr ⟨known, ieee, ?_⟩⟩
        have := infinity_small f
        rw [FP.negInf, ← FP.posInf] at is ⊢
        split_ifs at split <;> omega
  case xor =>
    simp only at found
    split_ifs at found with none sign
    · cases found
      have : mask = 0 := by exact_mod_cast none
      subst this
      simpa using keep
    · have : mask = 2 ^ (f.ebits + f.mbits) := by exact_mod_cast sign
      subst this
      have value : code ^^^ 2 ^ (f.ebits + f.mbits) = 2 ^ (f.ebits + f.mbits) * ((if x < 0 then 1 else 0) ^^^ 1) + rest := by
        have := split_xor (a := if x < 0 then 1 else 0) (b := 1) restSmall positive
        rw [mul_one, add_zero, Nat.xor_zero] at this
        rw [split, this]
      change Holds true g r (code ^^^ _)
      rw [value]
      cases found
      rcases number_or_infinity x with ⟨y, rfl⟩ | rfl | rfl
      · simp only [negative_number] at split ⊢
        refine ⟨width, changed_sign (y' := -y) reads (abs_neg y) (sign := fun s => s ^^^ 1) (.inr rfl) (fun nonzero => ?_) restSmall split⟩
        rcases lt_or_gt_of_ne nonzero with h | h
        · simp [h, h.le]
        · simp [h, not_lt.mpr h.le]
      · obtain ⟨known, ieee, is⟩ := reads_top.mp reads
        refine ⟨width, reads_bottom.mpr ⟨known, ieee, ?_⟩⟩
        have := infinity_small f
        rw [FP.negInf, ← FP.posInf]
        split_ifs at split ⊢ <;> simp <;> omega
      · obtain ⟨known, ieee, is⟩ := reads_bottom.mp reads
        refine ⟨width, reads_top.mpr ⟨known, ieee, ?_⟩⟩
        have := infinity_small f
        rw [FP.negInf, ← FP.posInf] at is
        split_ifs at split ⊢ <;> simp <;> omega

/-! ### `and`, `or`, `xor` by lanes -/

theorem lane_hold {op : IBin} {bitOp : ℕ → ℕ → ℕ} (isBitwise : bitwise op = some bitOp) {g : Width} {a b r : Val 𝕜} {x y : ℕ}
    (left : Holds false g a x) (right : Holds false g b y) (found : laneLogic op g a b = some r) : Holds true g r (bitOp x y) := by
  have swap (x y : ℕ) : bitOp x y = bitOp y x := by
    cases op <;> cases isBitwise
    · exact Nat.and_comm x y
    · exact Nat.or_comm x y
    · exact Nat.xor_comm x y
  have smallLeft := left.small
  have smallRight := right.small
  cases a with
  | pair => cases b <;> cases found
  | int z =>
    cases b with
    | pair => cases found
    | int z' =>
      obtain ⟨rfl, _⟩ := left
      obtain ⟨rfl, _⟩ := right
      have below : bitOp x y < 2 ^ g.bits := by
        cases op <;> cases isBitwise
        · exact lt_of_le_of_lt Nat.and_le_left smallLeft
        · exact Nat.or_lt_two_pow smallLeft smallRight
        · exact Nat.xor_lt_two_pow smallLeft smallRight
      have value : IBin.eval op ⟨.b, g⟩ x y = some (bitOp x y : ℤ) := by
        cases op <;> cases isBitwise <;> simp only [IBin.eval, bits_of_code smallLeft, bits_of_code smallRight]
      simp only [laneLogic, value, Option.map_some, Option.some.injEq] at found
      rw [← found, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast below)]
      exact ⟨rfl, below⟩
    | num f number =>
      obtain ⟨rfl, _⟩ := left
      rw [swap]
      exact mask_hold isBitwise right smallLeft found
  | num f number =>
    cases b with
    | pair => cases found
    | int z =>
      obtain ⟨rfl, _⟩ := right
      exact mask_hold isBitwise left smallRight found
    | num f' number' =>
      simp only [laneLogic] at found
      split_ifs at found with first second
      · cases found
        obtain ⟨rfl, rfl⟩ := first
        cases isBitwise
        change Holds true g _ (x ||| y)
        rw [zero_held left.2, Nat.zero_or]
        exact right.weaken
      · cases found
        obtain ⟨rfl, rfl⟩ := second
        cases isBitwise
        change Holds true g _ (x ||| y)
        rw [zero_held right.2, Nat.or_zero]
        exact left.weaken

theorem map_lanes {op : IBin} {bitOp : ℕ → ℕ → ℕ} (isBitwise : bitwise op = some bitOp) {g : Width} :
    ∀ {ls ms rs : List (Val 𝕜)} {cs ds : List ℕ}, ls.length = ms.length → List.Forall₂ (Holds false g) ls cs →
      List.Forall₂ (Holds false g) ms ds → (ls.zip ms).mapM (fun (a, b) => laneLogic op g a b) = some rs →
      rs.length = ls.length ∧ ∃ es, List.Forall₂ (Holds true g) rs es ∧
        Nat.ofDigits (2 ^ g.bits) es = bitOp (Nat.ofDigits (2 ^ g.bits) cs) (Nat.ofDigits (2 ^ g.bits) ds)
  | [], [], rs, _, _, _, .nil, .nil, found => by
    simp only [List.zip_nil_left, List.mapM_nil, Option.pure_def, Option.some.injEq] at found
    subst found
    refine ⟨rfl, [], .nil, ?_⟩
    cases op <;> cases isBitwise <;> simp
  | l :: ls, m :: ms, rs, _, _, lengths, .cons (b := c) (l₂ := cs) left lefts, .cons (b := d) (l₂ := ds) right rights, found => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
    obtain ⟨r, foundFirst, rest, foundRest, rfl⟩ := found
    obtain ⟨length, es, holds, is⟩ := map_lanes isBitwise (by simpa using lengths) lefts rights foundRest
    refine ⟨by simp [length], bitOp c d :: es, .cons (lane_hold isBitwise left right foundFirst) holds, ?_⟩
    rw [Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_cons, is, add_comm, add_comm c, add_comm d]
    cases op <;> cases isBitwise
    · exact (split_and left.small right.small).symm
    · exact (split_or left.small right.small).symm
    · exact (split_xor left.small right.small).symm

theorem bitwise_hold {op : IBin} {bitOp : ℕ → ℕ → ℕ} (isBitwise : bitwise op = some bitOp) {w : Width} {u v r : Val 𝕜} {x y : ℕ}
    (left : Holds false w u x) (right : Holds false w v y) (found : laneBin op w u v = some r) : Holds true w r (bitOp x y) := by
  simp only [laneBin, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨g, _, ls, lanesLeft, ms, lanesRight, rs, mapped, joined⟩ := found
  obtain ⟨cs, lefts, rfl, lengthLeft⟩ := lanes_hold g u left lanesLeft
  obtain ⟨ds, rights, rfl, lengthRight⟩ := lanes_hold g v right lanesRight
  have lengths : ls.length = ms.length :=
    Nat.eq_of_mul_eq_mul_right (by cases g <;> decide : 0 < g.bits) (lengthLeft.trans lengthRight.symm)
  obtain ⟨_, es, holds, is⟩ := map_lanes isBitwise lengths lefts rights mapped
  rw [← is]
  exact (join_hold g 4 holds joined).2

/-- PTX takes no other binary operation on a float. -/
theorem other_lanes {op : IBin} (other : bitwise op = none) (w : Width) (u v : Val 𝕜) : laneBin op w u v = none := by
  by_contra present
  obtain ⟨r, found⟩ := Option.ne_none_iff_exists'.mp present
  simp only [laneBin, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨g, width, ls, lanesLeft, ms, lanesRight, rs, mapped, _⟩ := found
  have integers {a b r : Val 𝕜} (found : laneLogic op g a b = some r) : (∃ z, a = .int z) ∧ ∃ z, b = .int z := by
    have mask (f : FloatFormat) (x : ExtReal 𝕜) (m : ℤ) : floatMask op g f x m = none := by cases op <;> first | rfl | cases other
    have notOr : op ≠ .or := by rintro rfl; cases other
    cases a <;> cases b <;> simp [laneLogic, mask, notOr] at found ⊢
  have all : ∀ {ls ms rs : List (Val 𝕜)}, ls.length = ms.length → (ls.zip ms).mapM (fun (a, b) => laneLogic op g a b) = some rs →
      (∀ l ∈ ls, ∃ z, l = .int z) ∧ ∀ m ∈ ms, ∃ z, m = .int z := by
    intro ls
    induction ls with
    | nil => intro ms rs lengths _; cases ms with | nil => simp | cons => cases lengths
    | cons l ls next =>
      intro ms rs lengths found
      cases ms with
      | nil => cases lengths
      | cons m ms =>
        simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
        obtain ⟨r, first, rest, foundRest, _⟩ := found
        obtain ⟨left, right⟩ := next (by simpa using lengths) foundRest
        exact ⟨List.forall_mem_cons.mpr ⟨(integers first).1, left⟩, List.forall_mem_cons.mpr ⟨(integers first).2, right⟩⟩
  have length : ∀ (v : Val 𝕜) {w : Width} {ls : List (Val 𝕜)}, v.lanes g w = some ls → ls.length * g.bits = w.bits := by
    intro v
    induction v with
    | int z =>
      intro w ls found
      unfold Val.lanes at found
      dsimp only at found
      split_ifs at found with is narrow
      · cases found; subst is; simp
      · cases found
        rw [List.length_map, List.length_range]
        cases w <;> cases g <;> first | rfl | (simp [Width.bits] at narrow)
    | num f x =>
      intro w ls found
      unfold Val.lanes at found
      dsimp only at found
      split_ifs at found with is
      cases found; subst is; simp
    | pair lo hi first second =>
      intro w ls found
      unfold Val.lanes at found
      dsimp only at found
      split_ifs at found with is
      · cases found; subst is; simp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
      obtain ⟨h, half, lows, foundLow, highs, foundHigh, rfl⟩ := found
      rw [List.length_append, add_mul, first foundLow, second foundHigh, half_bits half]
  have lengths : ls.length = ms.length :=
    Nat.eq_of_mul_eq_mul_right (by cases g <;> decide : 0 < g.bits) ((length u lanesLeft).trans (length v lanesRight).symm)
  obtain ⟨left, right⟩ := all lengths mapped
  rw [laneWidth?, lanes_integers g u lanesLeft left, lanes_integers g v lanesRight right] at width
  cases width

/-! ### `or` by halves -/

theorem half_hold {w h : Width} (half : w.half? = some h) {v p : Val 𝕜} {code : ℕ} (holds : Holds false w v code) (upper : Bool)
    (found : v.half h upper = some p) : Holds false h p (if upper then code / 2 ^ h.bits else code % 2 ^ h.bits) := by
  have positive : 0 < 2 ^ h.bits := by positivity
  cases v with
  | num => cases found
  | int z =>
    obtain ⟨rfl, small⟩ := holds
    rw [half_bits half, pow_add] at small
    have high : code / 2 ^ h.bits < 2 ^ h.bits := Nat.div_lt_of_lt_mul small
    cases found
    cases upper
    · exact ⟨by push_cast; rfl, Nat.mod_lt _ positive⟩
    · refine ⟨?_, high⟩
      simp only [ite_true]
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast high)]
      push_cast; rfl
  | pair lo hi =>
    obtain ⟨h', half', low, high, isLow, isHigh, rfl⟩ := holds
    obtain rfl : h' = h := Option.some.inj (half'.symm.trans half)
    have small := isLow.small
    cases found
    cases upper
    · simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt small] using isLow
    · simpa [Nat.mul_add_div positive, Nat.div_eq_of_lt small] using isHigh

theorem or_half {h : Width} {a b r : Val 𝕜} {x y : ℕ} (left : Holds false h a x) (right : Holds false h b y)
    (found : (if b = .int 0 then some a else if a = .int 0 then some b
      else (a.bits? h).bind fun p => (b.bits? h).bind fun q => some (.int (bitsOf h p ||| bitsOf h q : ℕ))) = some r) :
    Holds true h r (x ||| y) := by
  have integer {v : Val 𝕜} {code : ℕ} (holds : Holds false h v code) (zero : v = .int 0) : code = 0 := by
    subst zero; exact_mod_cast holds.1.symm
  split_ifs at found with second first
  · cases found; rw [integer right second, Nat.or_zero]; exact left.weaken
  · cases found; rw [integer left first, Nat.zero_or]; exact right.weaken
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨p, isP, q, isQ, rfl⟩ := found
    rw [left.bits isP, right.bits isQ, bits_of_code left.small, bits_of_code right.small]
    exact ⟨rfl, Nat.or_lt_two_pow left.small right.small⟩

theorem halves_hold {w : Width} {u v r : Val 𝕜} {x y : ℕ} (left : Holds false w u x) (right : Holds false w v y)
    (found : orHalves w u v = some r) : Holds true w r (x ||| y) := by
  simp only [orHalves, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨h, half, lo, ⟨a, isA, b, isB, low⟩, hi, ⟨a', isA', b', isB', high⟩, found⟩ := found
  have isLow := or_half (half_hold half left false isA) (half_hold half right false isB) low
  have isHigh := or_half (half_hold half left true isA') (half_hold half right true isB') high
  simp only [ite_true, Bool.false_eq_true, ite_false] at isLow isHigh
  have positive : 0 < 2 ^ h.bits := by positivity
  have code : x ||| y = 2 ^ h.bits * (x / 2 ^ h.bits ||| y / 2 ^ h.bits) + (x % 2 ^ h.bits ||| y % 2 ^ h.bits) := by
    rw [← split_or (Nat.mod_lt _ positive) (Nat.mod_lt _ positive), Nat.div_add_mod, Nat.div_add_mod]
  rw [code]
  split at found
  · cases found
    obtain ⟨rfl, lowSmall⟩ := isLow
    obtain ⟨rfl, highSmall⟩ := isHigh
    refine ⟨by push_cast; ring, ?_⟩
    rw [← code]
    exact Nat.or_lt_two_pow left.small right.small
  · cases found
    exact ⟨h, half, _, _, isLow, isHigh, rfl⟩

/-! ### The steps of `ibin` and `shr` -/

def binaryOf : IBin → Option Binary
  | .add => some .add | .sub => some .sub | .mulLo => some .mulLo | .mulHi => some .mulHi | .min => some .min | .max => some .max
  | .maxRelu => some .maxRelu | .and => some .and | .or => some .or | .xor => some .xor | .div | .rem => none

/-- The bits of an operand read by type are the operand. -/
theorem bits_read {t : ITy} {n : ℕ} (small : n < 2 ^ t.width.bits) : bitsOf t.width (t.read n) = n := by
  unfold PtxSem.Semantics.ITy.read toSigned
  split_ifs
  · rw [bitsOf, Int.sub_emod_right]; exact bits_of_code small
  · exact bits_of_code small
  · exact bits_of_code small

theorem same_bits {t : ITy} {type : IntType} (same : SameType t type) (z : ℤ) : type.width.wrap z = bitsOf t.width z := by
  rw [bitsOf, RegWidth.wrap, same.width]

theorem integer_result (w : Width) (z : ℤ) : Holds true w (.int (z % 2 ^ w.bits) : Val 𝕜) (bitsOf w z) := by
  have whole : ((bitsOf w z : ℕ) : ℤ) = z % 2 ^ w.bits := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  refine ⟨whole.symm, ?_⟩
  have below := Int.emod_lt_of_pos z (by positivity : (0 : ℤ) < 2 ^ w.bits)
  rw [← whole] at below
  exact_mod_cast below

theorem binary_value {op : IBin} {binary : Binary} (is : binaryOf op = some binary) {t : ITy} {type : IntType} (same : SameType t type)
    (x y : ℕ) : op.eval t (t.read x) (t.read y) = some (binary.eval type (type.read x) (type.read y)) := by
  have bits (z : ℤ) : bitsOf t.width z = type.width.wrap z := by rw [bitsOf, RegWidth.wrap, same.width]
  cases op <;> cases is <;> simp only [IBin.eval, Binary.eval, same.read, same.width, bits]

/-- Each `ibin` step of PTX on integers or floats, for every integer type: the register then holds the code of the integer operation on the
codes. `Holds true` allows the code of -0 for a result 0. -/
theorem ibin_codes (L : Launch 𝕜) (tid : Nat) (op : IBin) (t : ITy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width))
    (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x y : ℕ} (left : Holds false t.width (th.eval a) x)
    (right : Holds false t.width (th.eval b) y) (step : exec L tid (.ibin op t dst a b) th sh = .next th' sh') :
    ∃ z r, op.eval t (t.read x) (t.read y) = some z ∧ Holds true t.width r (bitsOf t.width z) ∧ th' = (th.set dst r).next ∧ sh' = sh := by
  have smallLeft := left.small
  have smallRight := right.small
  have logic {bitOp : ℕ → ℕ → ℕ} (isBitwise : bitwise op = some bitOp) :
      op.eval t (t.read x) (t.read y) = some (bitOp x y : ℤ) ∧ bitsOf t.width (bitOp x y : ℤ) = bitOp x y := by
    cases op <;> cases isBitwise <;> refine ⟨by simp only [IBin.eval, bits_read smallLeft, bits_read smallRight], bits_of_code ?_⟩
    · exact lt_of_le_of_lt Nat.and_le_left smallLeft
    · exact Nat.or_lt_two_pow smallLeft smallRight
    · exact Nat.xor_lt_two_pow smallLeft smallRight
  have fallback (step : withSome (laneBin op t.width (th.eval a) (th.eval b)) "integer operand holds a float without exact bits"
        (fun r => Outcome.next (th.set dst r).next sh) = .next th' sh') :
      ∃ z r, op.eval t (t.read x) (t.read y) = some z ∧ Holds true t.width r (bitsOf t.width z) ∧ th' = (th.set dst r).next ∧ sh' = sh := by
    cases isBitwise : bitwise op with
    | none => rw [other_lanes isBitwise] at step; cases step
    | some bitOp =>
      cases found : laneBin op t.width (th.eval a) (th.eval b) with
      | none => rw [found] at step; cases step
      | some r =>
        rw [found] at step
        cases step
        exact ⟨_, r, (logic isBitwise).1, by rw [(logic isBitwise).2]; exact bitwise_hold isBitwise left right found, rfl, rfl⟩
  have whole (step : (withIntOr th a (withSome (laneBin op t.width (th.eval a) (th.eval b)) "integer operand holds a float without exact bits"
        (fun r => Outcome.next (th.set dst r).next sh)) fun p => withIntOr th b
        (withSome (laneBin op t.width (th.eval a) (th.eval b)) "integer operand holds a float without exact bits"
        (fun r => Outcome.next (th.set dst r).next sh)) fun q => withSome (op.eval t (t.read p) (t.read q)) "integer division by zero or overflow"
        fun r => .next (th.setInt dst r).next sh) = .next th' sh') :
      ∃ z r, op.eval t (t.read x) (t.read y) = some z ∧ Holds true t.width r (bitsOf t.width z) ∧ th' = (th.set dst r).next ∧ sh' = sh := by
    unfold withIntOr at step
    cases bitsA : (th.eval a).bits? t.width with
    | none => rw [bitsA] at step; exact fallback step
    | some p =>
      rw [bitsA] at step
      cases bitsB : (th.eval b).bits? t.width with
      | none => rw [bitsB] at step; exact fallback step
      | some q =>
        rw [bitsB, left.bits bitsA, right.bits bitsB] at step
        dsimp only at step
        cases value : op.eval t (t.read x) (t.read y) with
        | none => rw [value] at step; cases step
        | some z =>
          rw [value] at step
          cases step
          exact ⟨z, _, rfl, integer_result t.width z, rfl, rfl⟩
  simp only [exec] at step
  split at step
  · rename_i r halves
    cases step
    split at halves
    · cases halves
    · split_ifs at halves with isOr
      subst isOr
      exact ⟨_, r, (logic rfl).1, by rw [(logic rfl).2]; exact halves_hold left right halves, rfl, rfl⟩
  · exact whole step

/-- For the operations and types of `BinaryExpected`, this is the code that it gives. -/
theorem ibin_agrees (L : Launch 𝕜) (tid : Nat) {op : IBin} {binary : Binary} (is : binaryOf op = some binary) {t : ITy} {type : IntType}
    (same : SameType t type) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width)) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x y : ℕ}
    (left : Holds false t.width (th.eval a) x) (right : Holds false t.width (th.eval b) y)
    (step : exec L tid (.ibin op t dst a b) th sh = .next th' sh') :
    ∃ r, Holds true t.width r (type.width.wrap (binary.eval type (type.read x) (type.read y))) ∧ th' = (th.set dst r).next ∧ sh' = sh := by
  obtain ⟨z, r, value, holds, rest⟩ := ibin_codes L tid op t dst a b th th' sh sh' left right step
  rw [binary_value is same] at value
  cases value
  exact ⟨r, by rw [same_bits same]; exact holds, rest⟩

theorem shift_lanes {w : Width} {u r : Val 𝕜} {code k : ℕ} (holds : Holds false w u code) (found : laneShift false w u k = some r) :
    k ≤ w.bits ∧ Holds true w r (code / 2 ^ k) := by
  simp only [laneShift, Option.bind_eq_bind, Option.bind_eq_some_iff, Bool.false_eq_true, ite_false] at found
  obtain ⟨g, _, found⟩ := found
  split_ifs at found with partly
  · simp at found
  simp only [Option.bind_eq_some_iff] at found
  obtain ⟨ls, lanes, joined⟩ := found
  push Not at partly
  obtain ⟨cs, held, rfl, length⟩ := lanes_hold g u holds lanes
  have positive : 0 < g.bits := by cases g <;> decide
  have isK : k = g.bits * (k / g.bits) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero partly.1)).symm
  have count : k / g.bits ≤ cs.length := by
    rw [← held.length_eq]
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm, length]; exact partly.2
  have zeros : List.Forall₂ (Holds true g) (List.replicate (k / g.bits) (Val.int 0 : Val 𝕜)) (List.replicate (k / g.bits) 0) := by
    generalize k / g.bits = n
    induction n with
    | zero => exact .nil
    | succ n next => exact .cons ⟨rfl, by positivity⟩ next
  have weak : List.Forall₂ (Holds true g) ls cs := held.imp fun _ _ h => h.weaken
  refine ⟨partly.2, ?_⟩
  have := (join_hold g 4 (List.rel_append (List.forall₂_drop (k / g.bits) weak) zeros) joined).2
  rw [Nat.ofDigits_append_replicate_zero] at this
  have value : Nat.ofDigits (2 ^ g.bits) cs / 2 ^ k = Nat.ofDigits (2 ^ g.bits) (cs.drop (k / g.bits)) := by
    conv_lhs => rw [← List.take_append_drop (k / g.bits) cs]
    have below : Nat.ofDigits (2 ^ g.bits) (cs.take (k / g.bits)) < 2 ^ k := by
      have digits := Nat.ofDigits_lt_base_pow_length (b := 2 ^ g.bits) (l := cs.take (k / g.bits)) (Nat.one_lt_two_pow positive.ne') (by
        intro c mem
        obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take mem)
        have inside' : i < ls.length := by rw [held.length_eq]; exact inside
        exact (List.Forall₂.get held inside' inside).small)
      rwa [List.length_take, Nat.min_eq_left count, ← pow_mul, ← isK] at digits
    rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left count, ← pow_mul, ← isK, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt below, zero_add]
  rw [value]
  exact this

/-- Each `shr` step of PTX on integers or floats, for every integer type: the register then holds the code of the shifted code. -/
theorem shr_codes (L : Launch 𝕜) (tid : Nat) (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width)) (amount : Operand B32)
    (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x k : ℕ} (left : Holds false t.width (th.eval a) x)
    (right : Holds false .w32 (th.eval amount) k) (step : exec L tid (.shr t dst a amount) th sh = .next th' sh') :
    ∃ r, Holds true t.width r (bitsOf t.width (t.read x / 2 ^ Min.min k t.width.bits)) ∧ th' = (th.set dst r).next ∧ sh' = sh := by
  have integer := integer_result (𝕜 := 𝕜) t.width (t.read x / 2 ^ Min.min k t.width.bits)
  simp only [exec, withInt, withIntOr] at step
  cases bitsA : (th.eval a).bits? t.width with
  | some z =>
    rw [bitsA] at step
    dsimp only at step
    split at step
    · rename_i j isJ
      rw [right.bits isJ, left.bits bitsA, Int.toNat_natCast] at step
      cases step
      exact ⟨_, integer, rfl, rfl⟩
    · cases step
  | none =>
    rw [bitsA] at step
    dsimp only at step
    split at step
    · rename_i j isJ
      rw [right.bits isJ, Int.toNat_natCast] at step
      cases found : ((if t.basic = .s then none else laneShift false t.width (th.eval a) k) <|>
          floatShr (decide (t.basic = .s)) t.width (th.eval a) k) with
      | none => rw [found] at step; cases step
      | some r =>
        rw [found] at step
        cases step
        refine ⟨r, ?_, rfl, rfl⟩
        cases lanes : (if t.basic = .s then none else laneShift false t.width (th.eval a) k) with
        | none =>
          rw [lanes] at found
          rw [shift_number left bitsA found]
          exact integer
        | some r' =>
          rw [lanes] at found
          obtain rfl : r' = r := Option.some.inj found
          split_ifs at lanes with signed
          obtain ⟨inside, held⟩ := shift_lanes left lanes
          have unsigned : t.read x = x := ite_eq_right signed
          have below : x / 2 ^ k < 2 ^ t.width.bits := lt_of_le_of_lt (Nat.div_le_self _ _) left.small
          rw [unsigned, Nat.min_eq_left inside]
          have cast : ((x : ℤ) / 2 ^ k) = ((x / 2 ^ k : ℕ) : ℤ) := by push_cast; rfl
          rw [cast, bits_of_code below]
          exact held
    · cases step

/-- For the types of `ShiftRightExpected`, this is the code that it gives. -/
theorem shr_agrees (L : Launch 𝕜) (tid : Nat) {t : ITy} {type : IntType} (same : SameType t type) (dst : Reg (.bits t.width))
    (a : Operand (.bits t.width)) (amount : Operand B32) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜) {x k : ℕ}
    (left : Holds false t.width (th.eval a) x) (right : Holds false .w32 (th.eval amount) k)
    (step : exec L tid (.shr t dst a amount) th sh = .next th' sh') :
    ∃ r, Holds true t.width r (type.width.wrap (type.read x / 2 ^ Min.min k type.width.bits)) ∧ th' = (th.set dst r).next ∧ sh' = sh := by
  obtain ⟨r, holds, rest⟩ := shr_codes L tid t dst a amount th th' sh sh' left right step
  exact ⟨r, by rw [same_bits same, ← same.read, ← same.width]; exact holds, rest⟩

/-! ### Which codes are in the relation -/

/-- The code of a number that the format has exactly. -/
theorem reads_code {f : FloatFormat} (known : Known f) {y : 𝕜} (fits : exponentField f y < 2 ^ f.ebits) {z : ℤ}
    (exact : FP.toBits f ((y : 𝕜) : ExtReal 𝕜) = some z) : ReadsAs false f ((y : 𝕜) : ExtReal 𝕜) z.toNat := by
  refine reads_number.mpr ⟨known, .inr ⟨fits, fraction f y, fraction_small f y, ?_, ?_, ?_⟩⟩
  all_goals rw [number_code f known y fits] at exact
  all_goals split_ifs at exact with is
  · cases exact; exact Int.toNat_natCast _
  · intro w isW
    rw [number_code f known y fits, ite_eq_left is] at isW
    cases exact; cases isW; rfl
  · intro none
    rw [number_code f known y fits, ite_eq_left is] at none
    cases none

/-- `2 ^ -151` is not 0 in PTX, and its rounded `f32` is the code 0. -/
theorem zero_differs : floatCodeCmp .eq ⟨.b, .w32⟩ (.num .fp32 (((1 / 2 ^ 151 : ℚ)) : ExtReal ℚ)) (.int 0) = some false ∧
    PtxSem.Semantics.Cmp.eval .eq (0 : ℤ) 0 = true := by
  refine ⟨?_, rfl⟩
  simp [floatCodeCmp, FloatFormat.regWidth?, FloatFormat.fp32, Width.bits, PtxSem.Semantics.Cmp.eval]

/-- The exponent field of `2 - 2 ^ -24` is 127, and that of its rounded `f32`, which is 2, is 128. -/
theorem binade_differs : floatBfe ⟨.u, .w32⟩ (.num .fp32 (((2 - 1 / 2 ^ 24 : ℚ)) : ExtReal ℚ)) 23 8 = some (.int 127) ∧
    PtxSem.Semantics.bfe ⟨.u, .w32⟩ 0x40000000 23 8 = 128 := by
  have log : Int.log 2 (2 - 1 / 2 ^ 24 : ℚ) = 0 := by
    have below : Int.log 2 (2 - 1 / 2 ^ 24 : ℚ) < 1 := (Int.lt_zpow_iff_log_lt (by norm_num) (by norm_num)).mp (by norm_num)
    have above : 0 ≤ Int.log 2 (2 - 1 / 2 ^ 24 : ℚ) := (Int.zpow_le_iff_le_log (by norm_num) (by norm_num)).mp (by norm_num)
    omega
  have fields : signExpBits .fp32 (2 - 1 / 2 ^ 24 : ℚ) = 127 * 2 ^ 23 := by
    have magnitude : |(2 - 1 / 2 ^ 24 : ℚ)| = 2 - 1 / 2 ^ 24 := abs_of_pos (by norm_num)
    have positive : ¬ (2 - 1 / 2 ^ 24 : ℚ) < 0 := by norm_num
    have normal : ¬ (2 - 1 / 2 ^ 24 : ℚ) < 2 ^ FloatFormat.fp32.emin := by norm_num [FloatFormat.emin, FloatFormat.fp32]
    simp only [signExpBits, magnitude, log, positive, normal, ite_false]
    rfl
  refine ⟨?_, by decide⟩
  have number : ExtReal.toReal? ((2 - 1 / 2 ^ 24 : ℚ) : ExtReal ℚ) = some (2 - 1 / 2 ^ 24) := rfl
  simp only [floatBfe, number, Option.bind_eq_bind, Option.bind_some, fields]
  decide

end AMDGPU.Lowering.Rows.PtxBits

#print axioms AMDGPU.Lowering.Rows.PtxBits.setp_codes
#print axioms AMDGPU.Lowering.Rows.PtxBits.setp_agrees
#print axioms AMDGPU.Lowering.Rows.PtxBits.bfe_codes
#print axioms AMDGPU.Lowering.Rows.PtxBits.bfe_agrees
#print axioms AMDGPU.Lowering.Rows.PtxBits.shr_codes
#print axioms AMDGPU.Lowering.Rows.PtxBits.shr_agrees
#print axioms AMDGPU.Lowering.Rows.PtxBits.ibin_codes
#print axioms AMDGPU.Lowering.Rows.PtxBits.ibin_agrees
#print axioms AMDGPU.Lowering.Rows.PtxBits.reads_code
#print axioms AMDGPU.Lowering.Rows.PtxBits.zero_differs
#print axioms AMDGPU.Lowering.Rows.PtxBits.binade_differs
