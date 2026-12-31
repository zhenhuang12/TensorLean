import AMDGPU.Reconstruct.Numerics.StandardModel
import AMDGPU.Semantics.FloatOps
import AMDGPU.Symbolic.MetaTheory.Cells

/-!
Values that a format holds without rounding. Encoding such a value and decoding the code gives it back, so
a conversion from binary16 and a rounding to an integer are exact in binary32.
-/

namespace AMDGPU.Symbolic

open Spec.Numerics Rounding

/-- A magnitude with a significand of at most 24 bits at a binary32 exponent. -/
def Representable (magnitude : ℚ) : Prop :=
  ∃ (n : ℕ) (k : ℤ), n < 2 ^ 24 ∧ -126 ≤ k ∧ k ≤ 127 ∧ magnitude = n * 2 ^ (k - 23)

/-- The finite magnitudes are representable. -/
def Holds : Value → Prop
  | .finite _ magnitude => Representable magnitude
  | _ => True

theorem decode_holds (bits : Word) : Holds (F32.decode bits) := by
  rw [F32.decode_eq_fields]
  have small := F32.mantField_lt bits.toNat
  have range : F32.expField bits.toNat < 256 := Nat.mod_lt _ (by norm_num)
  split_ifs with top fraction bottom
  · trivial
  · trivial
  · exact ⟨F32.mantField bits.toNat, -126, by omega, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨F32.mantField bits.toNat + 2 ^ 23, (F32.expField bits.toNat : ℤ) - 127, by omega, by omega, by omega, ?_⟩
    push_cast
    congr 2
    ring

theorem Representable.nonneg {q : ℚ} (h : Representable q) : 0 ≤ q := by
  obtain ⟨n, k, -, -, -, rfl⟩ := h
  positivity

theorem Representable.le_max {q : ℚ} (h : Representable q) : q ≤ FloatFormat.fp32.maxFinite := by
  obtain ⟨n, k, short, -, high, rfl⟩ := h
  rw [F32.maxFinite_eq]
  have : (n : ℚ) ≤ 2 ^ 24 - 1 := by
    have : (n : ℚ) + 1 ≤ 2 ^ 24 := by exact_mod_cast short
    linarith
  have power : (2 : ℚ) ^ (k - 23) ≤ 2 ^ (104 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact mul_le_mul this power (by positivity) (by norm_num)

/-- Rounding does not move a representable value. -/
theorem round_of_representable {x : ℚ} (h : Representable |x|) : FloatFormat.fp32.round x = x := by
  rcases eq_or_ne x 0 with rfl | nonzero
  · exact roundTo_zero _ _
  obtain ⟨n, k, short, low, -, value⟩ := h
  obtain ⟨m, -, significand, -⟩ :=
    normalize (mbits := 23) (emin := -126) (abs_pos.mpr nonzero) short.le low value
  have spacing : Spec.Numerics.ulp 24 (-126) x = 2 ^ (max (Int.log 2 |x|) (-126) - ((23 : ℕ) : ℤ)) := by
    unfold Spec.Numerics.ulp
    norm_num
  refine roundTo_of_multiple (p := 24) (emin := -126) (n := if x < 0 then -m else m) ?_
  rw [spacing]
  rcases lt_or_ge x 0 with negative | nonneg
  · rw [ite_eq_left negative]
    rw [abs_of_neg negative] at significand ⊢
    push_cast at significand ⊢
    linarith
  · rw [ite_eq_right (not_lt.mpr nonneg)]
    rw [abs_of_nonneg nonneg] at significand ⊢
    push_cast at significand ⊢
    linarith

theorem abs_signed {negative : Bool} {x : ℚ} (nonneg : 0 ≤ x) : |F32.signed negative x| = x := by
  cases negative <;> simp [F32.signed, abs_of_nonneg nonneg]

/-- Encoding a value that the format holds keeps it. -/
theorem decode_ofValue {value : Value} (h : Holds value) : F32.decode (F32.ofValue value) = value := by
  cases value with
  | nan => exact F32.decode_canonicalNaN
  | inf negative => exact F32.decode_encode_inf negative
  | finite negative x =>
    have size : |F32.signed negative x| = x := abs_signed h.nonneg
    have fixed := round_of_representable (x := F32.signed negative x) (by rwa [size])
    rw [F32.ofValue, F32.decode_ofExact, F32.rounded]
    by_cases zero : F32.signed negative x = 0
    · rw [ite_eq_left zero, ← size, zero, abs_zero]
    · have fits : F32.NoOverflow (F32.signed negative x) := by
        rw [F32.noOverflow_expected, fixed, size]
        exact h.le_max
      rw [ite_eq_right zero, ite_eq_left fits, fixed, size]
      have positive : 0 < x := lt_of_le_of_ne h.nonneg fun eq => zero (by
        rw [← eq]; cases negative <;> simp [F32.signed])
      cases negative <;> simp [F32.signed, positive, positive.le]

/-- The bits of a register hold their own value without rounding. -/
theorem holds_itself (bits : Word) : RoundsTo (.ofBits bits) bits :=
  ⟨F32.decode bits, rfl, (decode_ofValue (decode_holds bits)).symm⟩

/-- A number in a register is not moved by rounding. -/
theorem round_number {a : Word} {x : ℚ} (h : F32.number? a = some x) : FloatFormat.fp32.round x = x := by
  obtain ⟨negative, magnitude, decoded, rfl⟩ := F32.number?_eq_some h
  have holds := decode_holds a
  rw [decoded] at holds
  exact round_of_representable (by rwa [abs_signed (Representable.nonneg holds)])

/-! ### Rounding to an integer -/

/-- An integer within one unit of a representable number is representable, if rounding keeps integers. -/
theorem integer_representable {x : ℚ} {round : ℚ → ℤ} (h : Representable |x|) (keeps : ∀ n : ℤ, round n = n)
    (near : |(round x : ℚ) - x| ≤ 1) : Representable |(round x : ℚ)| := by
  obtain ⟨n, k, short, low, high, value⟩ := h
  by_cases large : 23 ≤ k
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 23 + j := ⟨(k - 23).toNat, by omega⟩
    have whole : ∃ z : ℤ, x = z := by
      have : |x| = ((n * 2 ^ j : ℕ) : ℤ) := by
        rw [value, add_sub_cancel_left, zpow_natCast]; push_cast; ring
      rcases abs_choice x with same | flip
      · exact ⟨_, same.symm.trans this⟩
      · exact ⟨-((n * 2 ^ j : ℕ) : ℤ), by push_cast at this ⊢; linarith⟩
    obtain ⟨z, rfl⟩ := whole
    rw [keeps]
    exact ⟨n, _, short, low, high, value⟩
  · have size : |x| ≤ 2 ^ (23 : ℕ) := by
      have power : (2 : ℚ) ^ (k - 23) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (n : ℚ) ≤ 2 ^ 24 := by exact_mod_cast short.le
      calc |x| = n * 2 ^ (k - 23) := value
        _ ≤ 2 ^ 24 * 2 ^ (-1 : ℤ) := mul_le_mul this power (by positivity) (by positivity)
        _ = _ := by norm_num
    have bound : |(round x : ℚ)| ≤ 2 ^ 23 + 1 := by
      have := abs_sub_abs_le_abs_sub (round x : ℚ) x
      linarith
    have bound' : (round x).natAbs ≤ 2 ^ 23 + 1 := by
      have : ((round x).natAbs : ℚ) ≤ 2 ^ 23 + 1 := by rwa [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast this
    refine ⟨(round x).natAbs, 23, by omega, by norm_num, by norm_num, ?_⟩
    rw [Nat.cast_natAbs, Int.cast_abs]
    norm_num

/-- `V_FLOOR_F32` and similar instructions give the exact integer. -/
theorem toIntegral_exact (target : Target) (op : FloatOp) {round : ℚ → ℤ} {real : ℝ → ℤ} (a : Word)
    (same : ∀ q : ℚ, real q = round q) (keeps : ∀ n : ℤ, round n = n)
    (near : ∀ q, |(round q : ℚ) - q| ≤ 1) :
    Exact.ofBits (F32.toIntegral target op round a) = (Exact.ofBits a).integral real := by
  have holds := decode_holds a
  unfold Exact.ofBits F32.toIntegral
  rw [F32.decode_withNaN]
  cases decoded : F32.decode a with
  | nan => simp only [decoded, Exact.ofValue, Exact.integral]
  | inf => simp only [decoded, Exact.ofValue, Exact.integral]
  | finite negative x =>
    rw [decoded] at holds
    simp only [Exact.ofValue, Exact.integral, same]
    have whole := integer_representable (x := F32.signed negative x)
      (by rwa [abs_signed (Representable.nonneg holds)]) keeps (near _)
    rw [F32.decode_ofExact, F32.rounded]
    split_ifs with zero fits
    · have none : (round (F32.signed negative x) : ℝ) = 0 := by exact_mod_cast zero
      simp only [none]
      cases negative <;> simp [F32.signed]
    · simp only [round_of_representable whole, signed_abs']
      simp
    · refine absurd ?_ fits
      rw [F32.noOverflow_expected, round_of_representable whole]
      exact whole.le_max
where
  signed_abs' {x : ℚ} : F32.signed (decide (x < 0)) |x| = x := by
    unfold F32.signed
    by_cases negative : x < 0
    · simp [negative, abs_of_neg negative]
    · simp [negative, abs_of_nonneg (not_lt.mp negative)]

theorem truncate_cast (q : ℚ) : Exact.truncate q = if q < 0 then ⌈q⌉ else ⌊q⌋ := by
  unfold Exact.truncate
  simp only [Rat.cast_lt_zero, Rat.floor_cast, Rat.ceil_cast]

theorem nearestEven_eq (q : ℚ) : F32.nearestEven q = roundEven q := by
  unfold F32.nearestEven roundEven
  dsimp only
  rcases lt_trichotomy (q - ⌊q⌋) (1 / 2) with less | equal | more
  · rw [ite_eq_left (.inl less), ite_eq_left less]
  · rw [ite_eq_right (show ¬q - ⌊q⌋ < 1 / 2 by rw [equal]; exact lt_irrefl _),
      ite_eq_right (show ¬1 / 2 < q - ⌊q⌋ by rw [equal]; exact lt_irrefl _)]
    simp [equal]
  · rw [ite_eq_right (by rintro (h | h) <;> linarith [h]), ite_eq_right more.not_gt, ite_eq_left more]

theorem floor_exact (target : Target) (a : Word) :
    Exact.ofBits (FOp1.floor.eval target a) = (Exact.ofBits a).integral Int.floor :=
  toIntegral_exact target _ a (fun q => Rat.floor_cast q) (fun n => Int.floor_intCast n) fun q => by
    rw [abs_le]; constructor <;> linarith [Int.floor_le q, Int.lt_floor_add_one q]

theorem ceil_exact (target : Target) (a : Word) :
    Exact.ofBits (FOp1.ceil.eval target a) = (Exact.ofBits a).integral Int.ceil :=
  toIntegral_exact target _ a (fun q => Rat.ceil_cast q) (fun n => Int.ceil_intCast n) fun q => by
    rw [abs_le]; constructor <;> linarith [Int.le_ceil q, Int.ceil_lt_add_one q]

theorem trunc_exact (target : Target) (a : Word) :
    Exact.ofBits (FOp1.trunc.eval target a) = (Exact.ofBits a).integral Exact.truncate := by
  have keeps (n : ℤ) : (if (n : ℚ) < 0 then ⌈(n : ℚ)⌉ else ⌊(n : ℚ)⌋) = n := by
    rw [Int.ceil_intCast, Int.floor_intCast, ite_self]
  have near (q : ℚ) : |((if q < 0 then ⌈q⌉ else ⌊q⌋ : ℤ) : ℚ) - q| ≤ 1 := by
    have := Int.le_ceil q
    have := Int.ceil_lt_add_one q
    have := Int.floor_le q
    have := Int.lt_floor_add_one q
    rw [abs_le]
    split <;> constructor <;> linarith
  exact toIntegral_exact target .trunc (round := fun q => if q < 0 then ⌈q⌉ else ⌊q⌋) a truncate_cast keeps near

theorem rndne_exact (target : Target) (a : Word) :
    Exact.ofBits (FOp1.rndne.eval target a) = (Exact.ofBits a).integral roundEven :=
  toIntegral_exact target _ a (fun q => by rw [nearestEven_eq, roundEven_cast])
    (fun n => by rw [nearestEven_eq]; exact roundEven_intCast n) fun q => by
      rw [nearestEven_eq]; exact (abs_roundEven_sub_le q).trans (by norm_num)

/-! ### Conversion to an integer -/

/-- The integer of `V_CVT_I32_F32` and `V_CVT_U32_F32` before it is written to the register. -/
theorem toInteger_eq (low high : ℤ) (a : Word) :
    F32.toInteger low high a = BitVec.ofInt 32 ((Exact.ofBits a).toInteger low high) := by
  have holds := decode_holds a
  unfold F32.toInteger Exact.ofBits
  cases decoded : F32.decode a with
  | nan => rfl
  | inf negative => rfl
  | finite negative x =>
    rw [decoded] at holds
    have nonneg : 0 ≤ x := Representable.nonneg holds
    simp only [Exact.ofValue, Exact.toInteger, truncate_cast]
    congr 3
    cases negative
    · simp [F32.signed, not_lt.mpr nonneg]
    · rcases eq_or_lt_of_le nonneg with rfl | positive
      · simp [F32.signed]
      · simp [F32.signed, positive, Int.ceil_neg]

theorem Exact.toInteger_range {low high : ℤ} (negative : low ≤ 0) (positive : 0 ≤ high) (x : Exact) :
    low ≤ x.toInteger low high ∧ x.toInteger low high ≤ high := by
  cases x with
  | inf sign => cases sign <;> simp [Exact.toInteger] <;> omega
  | finite => simp only [Exact.toInteger]; omega
  | _ => exact ⟨negative, positive⟩

/-! ### Binary16 -/

theorem fieldsValue_fp16 (negative : Bool) (exponent mantissa : ℕ) :
    fieldsValue .fp16 negative exponent mantissa =
      if exponent = 31 then if mantissa = 0 then .inf negative else .nan
      else if exponent = 0 then .finite negative (mantissa * (2 : ℚ) ^ (-24 : ℤ))
      else .finite negative ((mantissa + 2 ^ 10) * (2 : ℚ) ^ ((exponent : ℤ) - 25)) := by
  unfold fieldsValue
  by_cases special : exponent = 31
  · rw [ite_eq_left special, ite_eq_left (show exponent = 2 ^ FloatFormat.fp16.ebits - 1 from special)]
  · rw [ite_eq_right special, ite_eq_right (show ¬exponent = 2 ^ FloatFormat.fp16.ebits - 1 from special)]
    by_cases least : exponent = 0
    · subst least
      simp [FloatFormat.fp16]
    · have one : max exponent 1 = exponent := by omega
      rw [ite_eq_right least, ite_eq_right least, one]
      simp only [FloatFormat.fp16]
      congr 2
      · push_cast; ring
      · congr 1; push_cast; ring

/-- The value of a binary16 code. -/
theorem decode_fp16 (code : Half) : F16.decode code = codeValue .fp16 code.toNat := by
  have negative : code.getLsbD 15 = decide (code.toNat / 2 ^ (5 + 10) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [codeValue_eq rfl, fieldsValue_fp16]
  simp only [F16.decode, FloatFormat.fp16, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_zero, Nat.div_one, negative]
  rfl

theorem fp16_holds (code : Half) : Holds (F16.decode code) := by
  have fraction : (code.extractLsb' 0 10).toNat < 2 ^ 10 := (code.extractLsb' 0 10).isLt
  have range : (code.extractLsb' 10 5).toNat < 2 ^ 5 := (code.extractLsb' 10 5).isLt
  unfold F16.decode
  dsimp only
  split_ifs with top zero bottom
  · trivial
  · trivial
  · exact ⟨(code.extractLsb' 0 10).toNat, -1, by omega, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨(code.extractLsb' 0 10).toNat + 2 ^ 10, ((code.extractLsb' 10 5).toNat : ℤ) - 2, by omega, by omega,
      by omega, ?_⟩
    push_cast
    congr 2
    ring

/-- `V_CVT_F32_F16` is exact. -/
theorem cvtF32F16_exact (target : Target) (a : Word) : Exact.ofBits (FOp1.cvtF32F16.eval target a) =
    .ofCode .fp16 (a.extractLsb' 0 16).toNat := by
  unfold Exact.ofBits Exact.ofCode
  simp only [FOp1.eval, F16.toF32]
  rw [F32.decode_withNaN, decode_ofValue (fp16_holds _), decode_fp16]

theorem fp16_maxFinite : (FloatFormat.fp16.maxFinite : ℚ) = 65504 := by
  norm_num [FloatFormat.maxFinite, FloatFormat.fp16, FloatFormat.emax]

/-- The value of a binary16 code given by its fields. -/
theorem codeValue_fp16 (negative : Bool) {exponent fraction : ℕ} (small : exponent < 32)
    (short : fraction < 2 ^ 10) :
    codeValue .fp16 (((if negative then 0x8000 else 0) : Half) |||
      BitVec.ofNat 16 (exponent * 2 ^ 10 + fraction)).toNat = fieldsValue .fp16 negative exponent fraction := by
  have value : (((if negative then 0x8000 else 0) : Half) |||
      BitVec.ofNat 16 (exponent * 2 ^ 10 + fraction)).toNat =
      (if negative then 1 else 0) * 2 ^ 15 + (exponent * 2 ^ 10 + fraction) := by
    have inside : exponent * 2 ^ 10 + fraction < 2 ^ 15 := by omega
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    cases negative
    · simp
    · have := Nat.two_pow_add_eq_or_of_lt inside 1
      simpa using this.symm
  rw [codeValue_eq rfl, value]
  simp only [FloatFormat.fp16]
  congr 1
  · cases negative <;> simp <;> omega
  · cases negative <;> simp <;> omega
  · cases negative <;> simp <;> omega

/-- A magnitude with a significand of at most 11 bits on the binary16 grid has a code. -/
theorem codeValue_encode (negative : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 11) (grid : -14 ≤ k)
    (range : (n : ℚ) * 2 ^ (k - 10) ≤ FloatFormat.fp16.maxFinite) :
    codeValue .fp16 (F16.encode negative (n * 2 ^ (k - 10))).toNat = .finite negative (n * 2 ^ (k - 10)) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · rw [Nat.cast_zero, zero_mul]
    have code : F16.encode negative 0 = (if negative then 0x8000 else 0) ||| BitVec.ofNat 16 (0 * 2 ^ 10 + 0) := by
      cases negative <;> decide +kernel
    rw [code, codeValue_fp16 negative (by norm_num) (by norm_num)]
    simp [fieldsValue, FloatFormat.fp16]
  generalize value : (n : ℚ) * 2 ^ (k - 10) = q at range
  have qPos : 0 < q := by rw [← value]; positivity
  set e := max (Int.log 2 q) (-14) with exponent
  have top : e ≤ 15 := by
    have : q < 2 ^ (16 : ℤ) := lt_of_le_of_lt range (by rw [fp16_maxFinite]; norm_num)
    have := (lt_two_zpow_iff qPos _).mp this
    omega
  obtain ⟨m, mShort, significand, subnormal⟩ :=
    normalize (mbits := 10) (emin := -14) qPos short grid value.symm
  rw [← exponent] at subnormal
  replace significand : q = m * 2 ^ (e - 10) := significand
  have quotient : (q / 2 ^ (e - 10)).floor.toNat = m := by
    rw [significand, mul_div_cancel_right₀ _ (two_zpow_pos _).ne']
    exact F32.floor_natCast m
  rcases lt_or_ge m (2 ^ 10) with small | large
  · have bottom := subnormal small
    have code : F16.encode negative q =
        (if negative then 0x8000 else 0) ||| BitVec.ofNat 16 (0 * 2 ^ 10 + m) := by
      simp only [F16.encode, ite_eq_right (not_lt.mpr range), ← exponent, quotient, ite_eq_left small]
      simp
    rw [code, codeValue_fp16 negative (by norm_num) small, significand, bottom]
    simp [fieldsValue, FloatFormat.fp16]
  · have code : F16.encode negative q =
        (if negative then 0x8000 else 0) ||| BitVec.ofNat 16 ((e + 15).toNat * 2 ^ 10 + (m - 2 ^ 10)) := by
      simp only [F16.encode, ite_eq_right (not_lt.mpr range), ← exponent, quotient,
        ite_eq_right (not_lt.mpr large)]
      rw [show (e + 14).toNat * 2 ^ 10 + m = (e + 15).toNat * 2 ^ 10 + (m - 2 ^ 10) by omega]
    have one : max (e + 15).toNat 1 = (e + 15).toNat := by omega
    rw [code, codeValue_fp16 negative (by omega) (by omega)]
    unfold fieldsValue
    rw [ite_eq_right (by simp only [FloatFormat.fp16]; omega), ite_eq_right (by omega), one, significand]
    simp only [FloatFormat.fp16]
    congr 1
    rw [Nat.sub_add_cancel large]
    congr 2
    push_cast
    omega

theorem codeValue_encode_overflow (negative : Bool) {q : ℚ} (large : FloatFormat.fp16.maxFinite < q) :
    codeValue .fp16 (F16.encode negative q).toNat = .inf negative := by
  have code : F16.encode negative q =
      (if negative then 0x8000 else 0) ||| BitVec.ofNat 16 (31 * 2 ^ 10 + 0) := by
    simp only [F16.encode, ite_eq_left large]
    rfl
  rw [code, codeValue_fp16 negative (by norm_num) (by norm_num)]
  simp [fieldsValue, FloatFormat.fp16]

/-- `V_CVT_F16_F32` rounds the number of its operand once to binary16. A magnitude above the largest
binary16 value gives an infinity, and a NaN a NaN. -/
theorem cvtF16F32_rounds (target : Target) (a : Word) :
    ∃ value, Exact.ofValue value = Exact.ofBits a ∧
      codeValue .fp16 ((FOp1.cvtF16F32.eval target a).extractLsb' 0 16).toNat = match value with
        | .nan => .nan
        | .inf negative => .inf negative
        | .finite negative x => if FloatFormat.fp16.maxFinite < FloatFormat.fp16.round x then .inf negative
            else .finite negative (FloatFormat.fp16.round x) := by
  refine ⟨F32.decode a, rfl, ?_⟩
  have low : (FOp1.cvtF16F32.eval target a).extractLsb' 0 16 = F16.ofF32 target a := by
    refine BitVec.eq_of_getLsbD_eq fun i h => ?_
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, decide_eq_true h, Bool.true_and]
    exact (BitVec.getLsbD_append).trans (ite_eq_left h)
  rw [low]
  have holds := decode_holds a
  unfold F16.ofF32
  cases decoded : F32.decode a with
  | nan =>
    have large := of_decide_eq_true ((device target).nanF16 a).property
    rw [BitVec.toNat_and] at large
    change 0x7c00 < _ &&& 2 ^ 15 - 1 at large
    rw [Nat.and_two_pow_sub_one_eq_mod] at large
    rw [codeValue_eq rfl, fieldsValue_fp16]
    simp only [FloatFormat.fp16]
    generalize ((device target).nanF16 a).val.toNat = code at large
    have top : code / 2 ^ 10 % 2 ^ 5 = 31 := by omega
    have fraction : code % 2 ^ 10 ≠ 0 := by omega
    exact (ite_eq_left top).trans (ite_eq_right fraction)
  | inf negative => exact codeValue_encode_overflow negative (by rw [fp16_maxFinite]; norm_num)
  | finite negative x =>
    rw [decoded] at holds
    have nonneg : 0 ≤ x := Representable.nonneg holds
    dsimp only
    split_ifs with large
    · exact codeValue_encode_overflow negative large
    · obtain ⟨n, short, value⟩ := abs_roundTo_grid 11 (-14) x
      rw [abs_of_nonneg (roundTo_nonneg nonneg)] at value
      have grid : FloatFormat.fp16.round x = n * 2 ^ (max (Int.log 2 |x|) (-14) - 10) := value
      rw [grid] at large ⊢
      exact codeValue_encode negative n _ short (le_max_right _ _) (not_lt.mp large)

end AMDGPU.Symbolic
