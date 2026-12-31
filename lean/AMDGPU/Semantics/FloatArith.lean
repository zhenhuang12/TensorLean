import AMDGPU.Semantics.FloatArithSpec
import AMDGPU.Semantics.FloatRound

namespace AMDGPU.F32

open Spec.Numerics Rounding

/-! ### Fields of a code -/

private def signBit (negative : Bool) : Word := if negative then 0x80000000 else 0

theorem sign_field (negative : Bool) (code : Word) (clear : code.getLsbD 31 = false) :
    (signBit negative ||| code).getLsbD 31 = negative := by
  rw [BitVec.getLsbD_or, clear]
  cases negative <;> simp [signBit]

theorem exponent_field (negative : Bool) (code : Word) :
    (signBit negative ||| code).extractLsb' 23 8 = code.extractLsb' 23 8 := by
  rw [BitVec.extractLsb'_or]
  cases negative <;> simp [signBit]

theorem fraction_field (negative : Bool) (code : Word) :
    (signBit negative ||| code).extractLsb' 0 23 = code.extractLsb' 0 23 := by
  rw [BitVec.extractLsb'_or]
  cases negative <;> simp [signBit]

theorem decode_of_fields {bits : Word} {negative : Bool} {exponent fraction : ℕ}
    (sign : bits.getLsbD 31 = negative) (he : (bits.extractLsb' 23 8).toNat = exponent)
    (hf : (bits.extractLsb' 0 23).toNat = fraction) :
    decode bits =
      if exponent = 255 then if fraction = 0 then .inf negative else .nan
      else if exponent = 0 then .finite negative (fraction * (2 : ℚ) ^ (-149 : ℤ))
      else .finite negative ((fraction + 2 ^ 23) * (2 : ℚ) ^ ((exponent : ℤ) - 150)) := by
  subst sign he hf
  rfl

/-- The value of a code given by its sign, exponent field and fraction field. -/
theorem decode_fields (negative : Bool) (exponent fraction : ℕ)
    (he : exponent < 256) (hf : fraction < 2 ^ 23) :
    decode (signBit negative ||| BitVec.ofNat 32 (exponent * 2 ^ 23 + fraction)) =
      if exponent = 255 then if fraction = 0 then .inf negative else .nan
      else if exponent = 0 then .finite negative (fraction * (2 : ℚ) ^ (-149 : ℤ))
      else .finite negative ((fraction + 2 ^ 23) * (2 : ℚ) ^ ((exponent : ℤ) - 150)) := by
  apply decode_of_fields
  · apply sign_field
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (by omega), Bool.and_false]
  · rw [exponent_field, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [fraction_field, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

/-! ### The encoder -/

theorem maxFinite_eq : (FloatFormat.fp32.maxFinite : ℚ) = (2 ^ 24 - 1) * 2 ^ (104 : ℤ) := by
  norm_num [FloatFormat.maxFinite, FloatFormat.fp32, FloatFormat.emax]

theorem decode_encode_overflow (negative : Bool) {magnitude : ℚ}
    (large : FloatFormat.fp32.maxFinite < magnitude) :
    decode (encode negative magnitude) = .inf negative := by
  have fields := decode_fields negative 255 0 (by norm_num) (by norm_num)
  have code : encode negative magnitude =
      signBit negative ||| BitVec.ofNat 32 (255 * 2 ^ 23 + 0) := by
    simp only [encode, ite_eq_left large, signBit]
    rfl
  rw [code, fields]
  rfl

theorem floor_natCast (n : ℕ) : (n : ℚ).floor.toNat = n := by
  rw [← Int.cast_natCast, Rat.floor_intCast, Int.toNat_natCast]

theorem decode_encode_inf (negative : Bool) :
    decode (encode negative (2 ^ 128)) = .inf negative :=
  decode_encode_overflow negative (by rw [maxFinite_eq]; norm_num)

theorem decode_encode_zero (negative : Bool) :
    decode (encode negative 0) = .finite negative 0 := by
  cases negative <;> decide +kernel

/-- A magnitude with a significand of at most 24 bits, on the binary32 grid and in range, has a
code. -/
theorem decode_encode (negative : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 24) (grid : -126 ≤ k)
    (range : (n : ℚ) * 2 ^ (k - 23) ≤ FloatFormat.fp32.maxFinite) :
    decode (encode negative (n * 2 ^ (k - 23))) = .finite negative (n * 2 ^ (k - 23)) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · rw [Nat.cast_zero, zero_mul]
    exact decode_encode_zero negative
  generalize value : (n : ℚ) * 2 ^ (k - 23) = q at range
  have qPos : 0 < q := by rw [← value]; positivity
  set e := max (Int.log 2 q) (-126) with exponent
  have below : q < 2 ^ (e + 1) := (lt_two_zpow_iff qPos _).mpr (by omega)
  have top : e ≤ 127 := by
    have : q < 2 ^ (128 : ℤ) := lt_of_le_of_lt range (by rw [maxFinite_eq]; norm_num)
    have := (lt_two_zpow_iff qPos _).mp this
    omega
  -- The significand at the exponent the encoder uses.
  obtain ⟨m, significand⟩ : ∃ m : ℕ, q = m * 2 ^ (e - 23) := by
    rcases le_or_gt e k with le | gt
    · refine ⟨n * 2 ^ (k - e).toNat, ?_⟩
      rw [← value]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ two_ne_zero]
      congr 2
      ring
    · have normal : 2 ^ e ≤ q := (two_zpow_le_iff qPos _).mpr (by omega)
      have split : (2 : ℚ) ^ e = 2 ^ (23 + (e - k)).toNat * 2 ^ (k - 23) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
        congr 1
        ring
      rw [split, ← value, mul_le_mul_iff_left₀ (two_zpow_pos _)] at normal
      have least : 2 ^ (23 + (e - k)).toNat ≤ n := by exact_mod_cast normal
      have next : e = k + 1 := by
        by_contra ne
        have := Nat.pow_le_pow_right (n := 2) (by norm_num)
          (by omega : 25 ≤ (23 + (e - k)).toNat)
        omega
      have full : n = 2 ^ 24 := by
        rw [next, show (23 + (k + 1 - k)).toNat = 24 by omega] at least
        omega
      refine ⟨2 ^ 23, ?_⟩
      rw [← value, full, next, show k + 1 - 23 = (k - 23) + 1 by ring, zpow_add_one₀ two_ne_zero]
      push_cast
      ring
  have mShort : m < 2 ^ 24 := by
    have split : (2 : ℚ) ^ (e + 1) = 2 ^ 24 * 2 ^ (e - 23) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      push_cast
      ring
    rw [split, significand, mul_lt_mul_iff_left₀ (two_zpow_pos _)] at below
    exact_mod_cast below
  have quotient : (q / 2 ^ (e - 23)).floor.toNat = m := by
    rw [significand, mul_div_cancel_right₀ _ (two_zpow_pos _).ne']
    exact floor_natCast m
  rcases lt_or_ge m (2 ^ 23) with small | large
  · have bottom : e = -126 := by
      by_contra ne
      have normal : (2 : ℚ) ^ e ≤ q := (two_zpow_le_iff qPos _).mpr (by omega)
      have split : (2 : ℚ) ^ e = 2 ^ 23 * 2 ^ (e - 23) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        congr 1
        push_cast
        ring
      rw [split, significand, mul_le_mul_iff_left₀ (two_zpow_pos _)] at normal
      have : 2 ^ 23 ≤ m := by exact_mod_cast normal
      omega
    have code : encode negative q = signBit negative ||| BitVec.ofNat 32 (0 * 2 ^ 23 + m) := by
      simp only [encode, ite_eq_right (not_lt.mpr range), signBit, ← exponent, quotient, ite_eq_left small]
      simp
    rw [code, decode_fields negative 0 m (by norm_num) small, significand, bottom]
    norm_num
  · have code : encode negative q =
        signBit negative ||| BitVec.ofNat 32 ((e + 127).toNat * 2 ^ 23 + (m - 2 ^ 23)) := by
      simp only [encode, ite_eq_right (not_lt.mpr range), signBit, ← exponent, quotient,
        ite_eq_right (not_lt.mpr large)]
      rw [show (e + 126).toNat * 2 ^ 23 + m = (e + 127).toNat * 2 ^ 23 + (m - 2 ^ 23) by omega]
    rw [code, decode_fields negative _ _ (by omega) (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), significand, Nat.cast_sub large, Int.toNat_of_nonneg (by omega)]
    congr 1
    push_cast
    rw [show e + 127 - 150 = e - 23 by ring]
    ring

theorem noOverflow_expected : NoOverflowExpected := fun exact => (fp32_round_le_iff exact).symm

theorem decode_ofExact (exact : ℚ) (zeroNegative : Bool) :
    decode (ofExact exact zeroNegative) = rounded exact zeroNegative := by
  unfold ofExact rounded
  by_cases zero : exact = 0
  · rw [ite_eq_left zero, ite_eq_left zero, decode_encode_zero]
  · rw [ite_eq_right zero, ite_eq_right zero]
    by_cases fits : NoOverflow exact
    · rw [ite_eq_left fits]
      have range := (noOverflow_expected exact).mp fits
      obtain ⟨n, short, value⟩ := abs_roundTo_grid 24 (-126) exact
      have grid : |FloatFormat.fp32.round exact| =
          n * 2 ^ (max (Int.log 2 |exact|) (-126) - 23) := value
      rw [grid] at range ⊢
      exact decode_encode _ n _ short (le_max_right _ _) range
    · rw [ite_eq_right fits]
      exact decode_encode_overflow _ (not_le.mp fun le => fits ((noOverflow_expected exact).mpr le))

/-! ### Operations -/

theorem decode_canonicalNaN : decode canonicalNaN = .nan := by
  simp [decode, canonicalNaN]

theorem decode_addValue (a b : Value) : decode (addValue a b) = addExpected a b := by
  cases a <;> cases b <;>
    simp only [addValue, addExpected, decode_canonicalNaN, decode_encode_inf, decode_ofExact]
  split <;> simp only [decode_canonicalNaN, decode_encode_inf]

theorem signed_mul (a b : Bool) (x y : ℚ) : signed (a ^^ b) (x * y) = signed a x * signed b y := by
  cases a <;> cases b <;> simp [signed]

theorem add_expected : AddExpected := fun _ _ => decode_addValue _ _

theorem mul_expected : MulExpected := by
  intro a b
  unfold mul
  generalize decode a = a
  generalize decode b = b
  rcases a with _ | _ | ⟨_, x⟩ <;> rcases b with _ | _ | ⟨_, y⟩ <;>
    simp only [exactMul, ofValue, mulExpected, decode_canonicalNaN, decode_encode_inf,
      decode_ofExact, signed_mul]
  · by_cases zero : y = 0 <;>
      simp only [zero, ite_true, ite_false, decode_canonicalNaN, decode_encode_inf]
  · by_cases zero : x = 0 <;>
      simp only [zero, ite_true, ite_false, decode_canonicalNaN, decode_encode_inf]

theorem fma_expected : FmaExpected := by
  intro a b c
  unfold fma
  rw [decode_addValue]
  generalize decode a = a
  generalize decode b = b
  generalize decode c = c
  cases a <;> cases b <;> cases c <;>
    simp only [exactMul, fmaExpected, fmaExpected.infPlus] <;>
    first
    | rfl
    | split_ifs <;> simp_all [addExpected]
    | simp only [addExpected, signed_mul]

/-! ### Finite results -/

theorem number?_eq_some {bits : Word} {x : ℚ} (h : number? bits = some x) :
    ∃ negative magnitude, decode bits = .finite negative magnitude ∧
      x = signed negative magnitude := by
  unfold number? at h
  split at h
  · rename_i negative magnitude eq
    exact ⟨negative, magnitude, eq, (Option.some.inj h).symm⟩
  · contradiction

theorem number?_of_rounded {bits : Word} {exact : ℚ} {zeroNegative : Bool}
    (h : decode bits = rounded exact zeroNegative) (fits : NoOverflow exact) :
    number? bits = some (FloatFormat.fp32.round exact) := by
  unfold rounded at h
  unfold number?
  have zeroRound : FloatFormat.fp32.round (0 : ℚ) = 0 := roundTo_zero _ _
  split_ifs at h with zero
  · subst zero
    rw [h, zeroRound]
    cases zeroNegative <;> simp [signed]
  · rw [h]
    rcases lt_or_ge exact 0 with neg | nonneg
    · have nonpos : FloatFormat.fp32.round exact ≤ 0 := by
        have := roundTo_nonneg (p := FloatFormat.fp32.p) (emin := FloatFormat.fp32.emin)
          (neg_nonneg.mpr neg.le)
        rw [roundTo_neg] at this
        exact neg_nonneg.mp this
      simp [signed, neg, abs_of_nonpos nonpos]
    · have nonneg' : 0 ≤ FloatFormat.fp32.round exact := roundTo_nonneg nonneg
      simp [signed, not_lt.mpr nonneg, abs_of_nonneg nonneg']

theorem inf_of_rounded {bits : Word} {exact : ℚ} {zeroNegative : Bool}
    (h : decode bits = rounded exact zeroNegative) (overflow : ¬ NoOverflow exact) :
    decode bits = .inf (exact < 0) := by
  have nonzero : exact ≠ 0 := by
    rintro rfl
    apply overflow
    unfold NoOverflow
    rw [maxFinite_eq]
    norm_num
  rw [h, rounded, ite_eq_right nonzero, ite_eq_right overflow]

/-- The results of the three operations on finite operands, before the overflow distinction. -/
theorem decode_of_numbers {a b c : Word} {x y z : ℚ} (ha : number? a = some x)
    (hb : number? b = some y) (hc : number? c = some z) :
    (∃ s, decode (add a b) = rounded (x + y) s) ∧ (∃ s, decode (mul a b) = rounded (x * y) s) ∧
      ∃ s, decode (fma a b c) = rounded (x * y + z) s := by
  obtain ⟨p, _, da, rfl⟩ := number?_eq_some ha
  obtain ⟨q, _, db, rfl⟩ := number?_eq_some hb
  obtain ⟨r, _, dc, rfl⟩ := number?_eq_some hc
  refine ⟨⟨p && q, ?_⟩, ⟨p ^^ q, ?_⟩, ⟨(p ^^ q) && r, ?_⟩⟩
  · rw [add_expected, da, db]; rfl
  · rw [mul_expected, da, db]; rfl
  · rw [fma_expected, da, db, dc]; rfl

theorem finite_results_expected : FiniteResultsExpected := by
  intro a b c x y z ha hb hc
  obtain ⟨⟨_, sum⟩, ⟨_, product⟩, ⟨_, fused⟩⟩ := decode_of_numbers ha hb hc
  exact ⟨number?_of_rounded sum, number?_of_rounded product, number?_of_rounded fused⟩

theorem overflow_expected : OverflowExpected := by
  intro a b c x y z ha hb hc
  obtain ⟨⟨_, sum⟩, ⟨_, product⟩, ⟨_, fused⟩⟩ := decode_of_numbers ha hb hc
  exact ⟨inf_of_rounded sum, inf_of_rounded product, inf_of_rounded fused⟩

/-! ### bf16 -/

/-- A word whose low half is zero has the value of its high half. -/
theorem decode_of_low_zero (bits : Word) (low : bits.toNat % 2 ^ 16 = 0) :
    decode bits = decodeBf16 (bits.extractLsb' 16 16) := by
  have sign : (bits.extractLsb' 16 16).getLsbD 15 = bits.getLsbD 31 := by
    simp
  have exponent : ((bits.extractLsb' 16 16).extractLsb' 7 8).toNat =
      (bits.extractLsb' 23 8).toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have fraction : (bits.extractLsb' 0 23).toNat =
      ((bits.extractLsb' 16 16).extractLsb' 0 7).toNat * 2 ^ 16 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [decode, decodeBf16, sign, exponent, fraction]
  generalize ((bits.extractLsb' 16 16).extractLsb' 0 7).toNat = f
  generalize (bits.extractLsb' 23 8).toNat = e
  have subnormal : ((f * 2 ^ 16 : ℕ) : ℚ) * 2 ^ (-149 : ℤ) = f * 2 ^ (-133 : ℤ) := by
    push_cast
    norm_num
    ring
  have normal : (((f * 2 ^ 16 : ℕ) : ℚ) + 2 ^ 23) * 2 ^ ((e : ℤ) - 150) =
      (f + 2 ^ 7) * 2 ^ ((e : ℤ) - 134) := by
    rw [show (e : ℤ) - 134 = (e : ℤ) - 150 + 16 by ring, zpow_add₀ two_ne_zero]
    push_cast
    norm_num
    ring
  rw [subnormal, normal]
  simp

theorem shifted_high (pair : Word) :
    (pair <<< 16).extractLsb' 16 16 = pair.extractLsb' 0 16 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_shiftLeft]
  simp [show 16 + i < 32 by omega]

theorem masked_high (pair : Word) :
    (0xffff0000 &&& pair).extractLsb' 16 16 = pair.extractLsb' 16 16 := by
  rw [BitVec.extractLsb'_and, show (0xffff0000 : Word).extractLsb' 16 16 = BitVec.allOnes 16 by decide,
    BitVec.allOnes_and]

theorem shifted_low (pair : Word) : (pair <<< 16).toNat % 2 ^ 16 = 0 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem masked_low (pair : Word) : (0xffff0000 &&& pair).toNat % 2 ^ 16 = 0 := by
  have zero : (0xffff0000 &&& pair).extractLsb' 0 16 = 0 := by
    rw [BitVec.extractLsb'_and, show (0xffff0000 : Word).extractLsb' 0 16 = 0 by decide]
    exact BitVec.zero_and
  have := congrArg BitVec.toNat zero
  rwa [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at this

theorem bf16_widen_expected : Bf16WidenExpected := by
  refine ⟨fun bits => ?_, fun pair => ?_, fun pair => ?_⟩
  · rw [decode_of_low_zero _ (shifted_low _), shifted_high]
    apply congrArg decodeBf16
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
    simp [show i < 32 by omega, hi]
  · rw [decode_of_low_zero _ (shifted_low _), shifted_high]
  · rw [decode_of_low_zero _ (masked_low _), masked_high]

end AMDGPU.F32
