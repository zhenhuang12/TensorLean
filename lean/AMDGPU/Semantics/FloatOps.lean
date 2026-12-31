import AMDGPU.Semantics.FloatOpsSpec
import AMDGPU.Semantics.FloatCodeIdioms
import Mathlib.Tactic.IntervalCases

namespace AMDGPU.F32

open Spec.Numerics Rounding

/-! ### Fields -/

theorem sign_eq (bits : Word) : bits.getLsbD 31 = decide (bits.toNat / 2 ^ 31 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have := bits.isLt
  congr 1
  apply propext
  omega

theorem exponent_eq (bits : Word) : (bits.extractLsb' 23 8).toNat = expField bits.toNat := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rfl

theorem fraction_eq (bits : Word) : (bits.extractLsb' 0 23).toNat = mantField bits.toNat := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rfl

theorem decode_eq_fields (bits : Word) :
    decode bits =
      if expField bits.toNat = 255 then
        if mantField bits.toNat = 0 then .inf (bits.getLsbD 31) else .nan
      else if expField bits.toNat = 0 then
        .finite (bits.getLsbD 31) (mantField bits.toNat * (2 : ℚ) ^ (-149 : ℤ))
      else .finite (bits.getLsbD 31)
        ((mantField bits.toNat + 2 ^ 23) * (2 : ℚ) ^ ((expField bits.toNat : ℤ) - 150)) := by
  simp only [decode, exponent_eq, fraction_eq]

theorem and_magnitude (bits : Word) : (bits &&& 0x7fffffff).toNat = bits.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 31

theorem isInf_iff (bits : Word) :
    isInf bits = true ↔ expField bits.toNat = 255 ∧ mantField bits.toNat = 0 := by
  rw [isInf, beq_iff_eq, ← BitVec.toNat_inj, and_magnitude]
  change bits.toNat % 2 ^ 31 = 0x7f800000 ↔ _
  unfold expField mantField
  omega

theorem isZero_iff (bits : Word) :
    isZero bits = true ↔ expField bits.toNat = 0 ∧ mantField bits.toNat = 0 := by
  rw [isZero, beq_iff_eq, ← BitVec.toNat_inj, and_magnitude]
  change bits.toNat % 2 ^ 31 = 0 ↔ _
  unfold expField mantField
  omega

theorem classes_expected : ClassesExpected := by
  intro bits
  refine ⟨by simp [isNaN], ?_, ?_, ?_⟩
  · rw [isInf_iff, decode_eq_fields]
    split_ifs <;> simp_all
  · rw [isZero_iff, decode_eq_fields]
    have pos : (0 : ℚ) < mantField bits.toNat + 2 ^ 23 := by positivity
    split_ifs with top bottom <;> simp_all
    exact ⟨pos.ne', (two_zpow_pos _).ne'⟩
  · have small : (mantField bits.toNat : ℚ) < 2 ^ 23 := by exact_mod_cast mantField_lt _
    have power : (2 : ℚ) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by norm_num
    have test : isDenormal bits = true ↔ expField bits.toNat = 0 ∧ mantField bits.toNat ≠ 0 := by
      have zero := isZero_iff bits
      rw [isDenormal, Bool.and_eq_true, beq_iff_eq, exponent, exponent_eq, Bool.not_eq_true',
        ← Bool.not_eq_true, zero]
      tauto
    rw [test, decode_eq_fields]
    split_ifs with top fraction bottom
    · simp [top]
    · simp [top]
    · simp only [bottom, true_and, Value.finite.injEq]
      constructor
      · intro nonzero
        have : (0 : ℚ) < mantField bits.toNat := by exact_mod_cast Nat.pos_of_ne_zero nonzero
        refine ⟨_, _, ⟨rfl, rfl⟩, by positivity, ?_⟩
        rw [power]
        exact mul_lt_mul_of_pos_right small (by positivity)
      · rintro ⟨_, _, ⟨_, rfl⟩, pos, _⟩ zero
        simp [zero] at pos
    · simp only [bottom, false_and, false_iff, not_exists, not_and, Value.finite.injEq]
      rintro s m ⟨_, rfl⟩ _
      rw [not_lt, power, show (2 : ℚ) ^ 23 * 2 ^ (-149 : ℤ) = 2 ^ 23 * 2 ^ (((1 : ℕ) : ℤ) - 150) by norm_num]
      gcongr
      · simp
      · norm_num
      · omega

theorem finite_nonneg {bits : Word} {s : Bool} {m : ℚ} (h : decode bits = .finite s m) :
    0 ≤ m ∧ bits.getLsbD 31 = s := by
  rw [decode_eq_fields] at h
  split_ifs at h <;> simp only [Value.finite.injEq] at h <;> obtain ⟨sign, rfl⟩ := h <;>
    exact ⟨by positivity, sign⟩

/-! ### Negation -/

theorem signed_not (s : Bool) (m : ℚ) : signed (!s) m = -signed s m := by cases s <;> simp [signed]

theorem decode_flip (bits : Word) : decode (bits ^^^ 0x80000000) = opposite (decode bits) := by
  have exponent : (bits ^^^ 0x80000000).extractLsb' 23 8 = bits.extractLsb' 23 8 := by
    rw [BitVec.extractLsb'_xor]; simp
  have fraction : (bits ^^^ 0x80000000).extractLsb' 0 23 = bits.extractLsb' 0 23 := by
    rw [BitVec.extractLsb'_xor]; simp
  have sign : (bits ^^^ 0x80000000).getLsbD 31 = !bits.getLsbD 31 := by simp
  simp only [decode, exponent, fraction, sign]
  split_ifs <;> rfl

theorem decode_negate (target : Target) (bits : Word) :
    decode (negate target bits) = opposite (decode bits) :=
  (decode_withNaN ..).trans (decode_flip bits)

theorem negate_expected : NegateExpected := by
  have number (target : Target) (bits : Word) (x : ℚ) (h : number? bits = some x) :
      number? (negate target bits) = some (-x) := by
    obtain ⟨s, m, value, rfl⟩ := number?_eq_some h
    rw [number?, decode_negate, value, ← signed_not]
    rfl
  refine ⟨decode_negate, number, fun target a b x y ha hb fits => ?_⟩
  rw [sub_eq_add_neg] at fits ⊢
  exact (finite_results_expected target a (negate target b) a x (-y) x ha (number target b y hb) ha).1 fits

/-! ### Comparison -/

theorem lessValue_iff (a b : Value) :
    lessValue a b = true ↔ ∃ p q, order a = some p ∧ order b = some q ∧ p < q := by
  rcases a with _ | ⟨_ | _⟩ | ⟨s, x⟩ <;> rcases b with _ | ⟨_ | _⟩ | ⟨t, y⟩ <;>
    simp [lessValue, order, WithBot.coe_lt_coe, WithTop.coe_lt_coe, WithBot.bot_lt_coe]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)

theorem order_none {a : Value} : order a = none ↔ a = .nan := by
  rcases a with _ | ⟨_ | _⟩ | _ <;> simp [order]

theorem order_some {a : Value} (h : a ≠ .nan) : ∃ p, order a = some p :=
  Option.ne_none_iff_exists'.mp (mt order_none.mp h)

theorem compare_expected : CompareExpected := by
  intro a b
  refine ⟨lessValue_iff _ _, ?_⟩
  simp only [equal, isNaN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, ab⟩, ba⟩
    obtain ⟨p, hp⟩ := order_some ha
    obtain ⟨q, hq⟩ := order_some hb
    have notAB : ¬ p < q := fun lt => by
      rw [less, (lessValue_iff _ _).mpr ⟨p, q, hp, hq, lt⟩] at ab; cases ab
    have notBA : ¬ q < p := fun lt => by
      rw [less, (lessValue_iff _ _).mpr ⟨q, p, hq, hp, lt⟩] at ba; cases ba
    exact ⟨p, hp, by rw [hq, le_antisymm (not_lt.mp notAB) (not_lt.mp notBA)]⟩
  · rintro ⟨p, hp, hq⟩
    have irrefl {u v : Value} (hu : order u = some p) (hv : order v = some p) :
        lessValue u v = false := by
      rw [← Bool.not_eq_true, lessValue_iff]
      rintro ⟨r, s, hr, hs, lt⟩
      rw [hu] at hr; rw [hv] at hs
      cases hr; cases hs
      exact lt_irrefl _ lt
    exact ⟨⟨⟨fun h => by simp [h, order] at hp, fun h => by simp [h, order] at hq⟩, irrefl hp hq⟩,
      irrefl hq hp⟩

/-! ### Maximum -/

theorem decode_quiet {bits : Word} (h : decode bits = .nan) : decode (quiet bits) = .nan := by
  have top : (bits.extractLsb' 23 8).toNat = 255 := by
    rw [exponent_eq]
    rw [decode_eq_fields] at h
    split_ifs at h with top
    exact top
  have exponent : (quiet bits).extractLsb' 23 8 = bits.extractLsb' 23 8 := by
    rw [quiet, BitVec.extractLsb'_or]; simp
  have fraction : ((quiet bits).extractLsb' 0 23).toNat ≠ 0 := by
    intro zero
    have bit : ((quiet bits).extractLsb' 0 23).getLsbD 22 = true := by simp [quiet]
    rw [BitVec.getLsbD, zero] at bit
    simp at bit
  simp only [decode, exponent, top, fraction, ite_true, ite_false]

theorem not_signaling {bits : Word} (h : decode bits ≠ .nan) : isSignaling bits = false := by
  simp [isSignaling, isNaN, h]

theorem eq_zero_iff (bits : Word) : bits = 0 ↔ decode bits = .finite false 0 := by
  constructor
  · rintro rfl; simp [decode]
  · intro h
    have sign := (finite_nonneg h).2
    have zero := (isZero_iff bits).mp ((classes_expected bits).2.2.1.mpr ⟨_, h⟩)
    rw [sign_eq, decide_eq_false_iff_not] at sign
    apply BitVec.eq_of_toNat_eq
    change _ = 0
    have := bits.isLt
    unfold expField mantField at zero
    omega

/-- `MaxExpected` before the choice of a NaN, with `b` for a quiet NaN `a`. -/
theorem maxValue_cases (a b : Word) :
    (∀ p q, order (decode a) = some p → order (decode b) = some q →
      order (decode (maxValue a b)) = some (p ⊔ q) ∧ (maxValue a b = a ∨ maxValue a b = b)) ∧
    (∀ s t, decode a = .finite s 0 → decode b = .finite t 0 →
      decode (maxValue a b) = .finite (s && t) 0) ∧
    (isSignaling a = true ∨ isSignaling b = true → decode (maxValue a b) = .nan) ∧
    (isSignaling a = false → isSignaling b = false → decode a = .nan → maxValue a b = b) ∧
    (isSignaling a = false → isSignaling b = false → decode a ≠ .nan → decode b = .nan →
      maxValue a b = a) := by
  have zero := fun bits => (classes_expected bits).2.2.1
  refine ⟨fun p q hp hq => ?_, fun s t ha hb => ?_, fun signaling => ?_, fun sa sb ha => ?_,
    fun sa sb ha hb => ?_⟩
  · have ha : decode a ≠ .nan := fun h => by simp [h, order] at hp
    have hb : decode b ≠ .nan := fun h => by simp [h, order] at hq
    simp only [maxValue, not_signaling ha, not_signaling hb, isNaN, ha, hb, decide_false,
      Bool.false_eq_true, ite_false]
    split_ifs with zeros first lt
    · rw [Bool.and_eq_true, zero, zero] at zeros
      obtain ⟨⟨s, za⟩, ⟨t, zb⟩⟩ := zeros
      rw [za] at hp; rw [zb] at hq
      have : p = q := by
        rw [← Option.some_inj, ← hp, ← hq]; cases s <;> cases t <;> simp [order, signed]
      rw [za, hp, this, sup_idem]
      exact ⟨rfl, .inl rfl⟩
    · rw [Bool.and_eq_true, zero, zero] at zeros
      obtain ⟨⟨s, za⟩, ⟨t, zb⟩⟩ := zeros
      rw [za] at hp; rw [zb] at hq
      have : p = q := by
        rw [← Option.some_inj, ← hp, ← hq]; cases s <;> cases t <;> simp [order, signed]
      rw [zb, hq, this, sup_idem]
      exact ⟨rfl, .inr rfl⟩
    · obtain ⟨p', q', hp', hq', lt⟩ := (lessValue_iff _ _).mp lt
      rw [hp] at hp'; rw [hq] at hq'
      cases hp'; cases hq'
      rw [hq, sup_of_le_right lt.le]
      exact ⟨rfl, .inr rfl⟩
    · have ge : q ≤ p := not_lt.mp fun less => lt ((lessValue_iff _ _).mpr ⟨p, q, hp, hq, less⟩)
      rw [hp, sup_of_le_left ge]
      exact ⟨rfl, .inl rfl⟩
  · have na : decode a ≠ .nan := by rw [ha]; simp
    have nb : decode b ≠ .nan := by rw [hb]; simp
    have za := (zero a).mpr ⟨s, ha⟩
    have zb := (zero b).mpr ⟨t, hb⟩
    simp only [maxValue, not_signaling na, not_signaling nb, isNaN, nb, za, zb, decide_false,
      Bool.false_eq_true, ite_false, Bool.and_self, ite_true, eq_zero_iff, ha, Value.finite.injEq,
      and_true]
    cases s <;> simp [ha, hb]
  · have nan {bits : Word} (h : isSignaling bits = true) : decode bits = .nan := by
      simp only [isSignaling, isNaN, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    unfold maxValue
    split_ifs with sa sb
    · exact decode_quiet (nan sa)
    · exact decode_quiet (nan sb)
    all_goals simp_all
  · simp [maxValue, sa, sb, isNaN, ha]
  · simp [maxValue, sa, sb, isNaN, ha, hb]

theorem max_expected : MaxExpected := by
  intro target a b
  obtain ⟨numbers, zeros, signaling, quietFirst, quietSecond⟩ := maxValue_cases a b
  have value : decode (max target a b) = decode (maxValue a b) := decode_withNaN ..
  have same (number : decode (maxValue a b) ≠ .nan) : max target a b = maxValue a b :=
    withNaN_number number
  refine ⟨fun p q hp hq => ?_, fun s t ha hb => value.trans (zeros s t ha hb),
    fun h => value.trans (signaling h), fun sa sb ha => ?_, fun sa sb ha hb => ?_⟩
  · obtain ⟨place, choice⟩ := numbers p q hp hq
    rw [same fun nan => by simp [nan, order] at place]
    exact ⟨place, choice⟩
  · have result := quietFirst sa sb ha
    refine ⟨by rw [value, result], fun number => ?_⟩
    rw [same (by rwa [result]), result]
  · have result := quietSecond sa sb ha hb
    rw [same (by rwa [result]), result]

/-! ### Scaling -/

theorem scale_expected : ScaleExpected := by
  intro bits power
  unfold scale
  cases h : decode bits with
  | nan => exact decode_canonicalNaN
  | inf s => exact h
  | finite s m => exact decode_ofExact _ _

theorem ldexp_expected : LdexpExpected := fun _ bits power =>
  (decode_withNaN ..).trans (scale_expected bits power.toInt)

/-! ### bf16 -/

/-- Dropping 16 bits and rounding to nearest even. -/
theorem roundEven_shift (n : ℕ) :
    roundEven ((n : ℚ) / 2 ^ 16) =
      ((n / 2 ^ 16 + if 2 ^ 15 < n % 2 ^ 16 ∨ (n % 2 ^ 16 = 2 ^ 15 ∧ n / 2 ^ 16 % 2 = 1) then 1 else 0 :
        ℕ) : ℤ) := by
  have split : (n : ℚ) = (n / 2 ^ 16 : ℕ) * 65536 + (n % 2 ^ 16 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' n (2 ^ 16)).symm
  have low : ((n % 2 ^ 16 : ℕ) : ℚ) < 65536 := by exact_mod_cast Nat.mod_lt n (by norm_num)
  have nonneg : (0 : ℚ) ≤ (n % 2 ^ 16 : ℕ) := Nat.cast_nonneg _
  rw [split]
  generalize n / 2 ^ 16 = q at *
  generalize n % 2 ^ 16 = r at *
  apply roundEven_unique
  · split_ifs with up
    · have : (32768 : ℚ) ≤ r := by exact_mod_cast (by omega : 32768 ≤ r)
      rw [abs_le]; push_cast; constructor <;> linarith
    · have : (r : ℚ) ≤ 32768 := by exact_mod_cast (by omega : r ≤ 32768)
      rw [abs_le]; push_cast; constructor <;> linarith
  · split_ifs with up
    · intro tie
      have : (r : ℚ) = 32768 := by
        have : (32768 : ℚ) ≤ r := by exact_mod_cast (by omega : 32768 ≤ r)
        rw [abs_of_nonneg (by push_cast; linarith)] at tie
        push_cast at tie
        linarith
      have : r = 32768 := by exact_mod_cast this
      omega
    · intro tie
      have : (r : ℚ) = 32768 := by
        rw [abs_of_nonpos (by push_cast; linarith)] at tie
        push_cast at tie
        linarith
      have : r = 32768 := by exact_mod_cast this
      omega

theorem decodeBf16_of_fields {code : Half} {s : Bool} {e f : ℕ} (he : e < 256) (hf : f < 128)
    (value : code.toNat = (if s then 1 else 0) * 2 ^ 15 + e * 2 ^ 7 + f) :
    decodeBf16 code =
      if e = 255 then if f = 0 then .inf s else .nan
      else if e = 0 then .finite s (f * (2 : ℚ) ^ (-133 : ℤ))
      else .finite s ((f + 2 ^ 7) * (2 : ℚ) ^ ((e : ℤ) - 134)) := by
  have sign : code.getLsbD 15 = s := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, value]
    cases s <;> simp <;> omega
  have exponent : (code.extractLsb' 7 8).toNat = e := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, value]
    cases s <;> simp <;> omega
  have fraction : (code.extractLsb' 0 7).toNat = f := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, value]
    cases s <;> simp <;> omega
  simp only [decodeBf16, sign, exponent, fraction]

theorem ofBf16_toNat (code : Half) : (ofBf16 code).toNat = code.toNat * 2 ^ 16 := by
  have : (ofBf16 code).toNat = code.toNat <<< 16 ||| (0 : BitVec 16).toNat := BitVec.toNat_append ..
  rw [this]
  simp [Nat.shiftLeft_eq]

theorem decode_ofBf16 (code : Half) : decode (ofBf16 code) = decodeBf16 code := by
  rw [decode_of_low_zero _ (by rw [ofBf16_toNat]; omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ofBf16_toNat]
  have := code.isLt
  omega

/-- The carry of the conversion to bf16. -/
def carry (n : ℕ) : ℕ :=
  if 2 ^ 15 < n % 2 ^ 16 ∨ (n % 2 ^ 16 = 2 ^ 15 ∧ n / 2 ^ 16 % 2 = 1) then 1 else 0

theorem toBf16_toNat (target : Target) {bits : Word} (h : decode bits ≠ .nan) :
    (toBf16 target bits).toNat = bits.toNat / 2 ^ 16 + carry bits.toNat := by
  have bound : bits.toNat % 2 ^ 31 ≤ 255 * 2 ^ 23 := by
    rw [decode_eq_fields] at h
    have := mantField_lt bits.toNat
    split_ifs at h <;> unfold expField mantField at * <;> first | omega | exact absurd rfl h
  have := bits.isLt
  have bit : (bits >>> 16 &&& 1).toNat = bits.toNat / 2 ^ 16 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  rw [toBf16, isNaN, decide_eq_false h]
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_add, bit]
  change ((bits.toNat + 0x7fff) % 2 ^ 32 + bits.toNat / 2 ^ 16 % 2) % 2 ^ 32 / 2 ^ 16 % 2 ^ 16 = _
  have high : bits.toNat ≤ 0xff800000 := by omega
  rw [Nat.mod_eq_of_lt (by omega : bits.toNat + 0x7fff < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : bits.toNat + 0x7fff + bits.toNat / 2 ^ 16 % 2 < 2 ^ 32)]
  unfold carry
  have split := Nat.div_add_mod bits.toNat (2 ^ 16)
  have low := Nat.mod_lt bits.toNat (by norm_num : 0 < 2 ^ 16)
  have quotient : bits.toNat / 2 ^ 16 < 2 ^ 16 - 1 := by omega
  generalize bits.toNat / 2 ^ 16 = q at *
  generalize bits.toNat % 2 ^ 16 = r at *
  have parity := Nat.mod_lt q (by norm_num : 0 < 2)
  generalize q % 2 = t at *
  have sum : (bits.toNat + 0x7fff + t) / 2 ^ 16 = q + (r + 0x7fff + t) / 2 ^ 16 := by omega
  have carried : (r + 0x7fff + t) / 2 ^ 16 =
      if 2 ^ 15 < r ∨ (r = 2 ^ 15 ∧ t = 1) then 1 else 0 := by split_ifs <;> omega
  rw [sum, carried]
  exact Nat.mod_eq_of_lt (by split_ifs <;> omega)

theorem bf16_maxFinite : (FloatFormat.bf16.maxFinite : ℚ) = 255 * 2 ^ (120 : ℤ) := by
  norm_num [FloatFormat.maxFinite, FloatFormat.bf16, FloatFormat.emax]

theorem abs_signed {s : Bool} {m : ℚ} (h : 0 ≤ m) : |signed s m| = m := by
  cases s <;> simp [signed, abs_of_nonneg h]

/-- The rounded magnitude: the high half of the significand plus the carry, on the bf16 grid. -/
theorem bf16_round {bits : Word} {s : Bool} {m : ℚ} (h : decode bits = .finite s m) :
    |FloatFormat.bf16.round (signed s m)| =
      ((mantField bits.toNat / 2 ^ 16 + (if expField bits.toNat = 0 then 0 else 128) +
        carry bits.toNat : ℕ) : ℚ) *
        2 ^ ((Nat.max (expField bits.toNat) 1 : ℤ) - 134) := by
  have nonneg := (finite_nonneg h).1
  have small := mantField_lt bits.toNat
  have number : decodeF32 bits.toNat = some (signed s m) := by
    rw [← number?_eq_decode, number?, h]
  have carryEq : carry bits.toNat = carry (mantField bits.toNat) := by
    unfold carry mantField
    congr 1
    apply propext
    omega
  have round : |FloatFormat.bf16.round (signed s m)| = roundTo 8 (-126) m := by
    have := abs_roundTo 8 (-126) (signed s m)
    rw [abs_signed nonneg] at this
    exact this
  have lower (h1 : 1 ≤ expField bits.toNat) : Int.log 2 m = (expField bits.toNat : ℤ) - 127 := by
    have log := log_normal number h1
    rwa [abs_signed nonneg] at log
  rw [decode_eq_fields] at h
  rw [round, carryEq]
  generalize expField bits.toNat = e at *
  generalize mantField bits.toNat = f at *
  -- the significand `n` on the binary32 grid, whose exponent the bf16 grid shares
  obtain ⟨n, k, value, grid, high⟩ : ∃ (n : ℕ) (k : ℤ), m = n * 2 ^ (k - 23) ∧
      (m ≠ 0 → Int.log 2 m ⊔ (-126) = k) ∧ (Nat.max e 1 : ℤ) - 134 = k - 7 ∧
        n / 2 ^ 16 + carry n = f / 2 ^ 16 + (if e = 0 then 0 else 128) + carry f := by
    split_ifs at h with top fraction bottom
    · simp only [Value.finite.injEq] at h
      refine ⟨f, -126, by rw [← h.2]; norm_num, fun nonzero => ?_, by rw [bottom]; norm_num, by
        simp [bottom]⟩
      have pos : 0 < m := lt_of_le_of_ne nonneg (Ne.symm nonzero)
      apply sup_eq_right.mpr
      refine ((lt_two_zpow_iff pos _).mp ?_).le
      rw [← h.2, show (2 : ℚ) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) by norm_num]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast small) (by positivity)
    · simp only [Value.finite.injEq] at h
      have one : 1 ≤ e := by omega
      refine ⟨f + 2 ^ 23, (e : ℤ) - 127, by rw [← h.2]; push_cast; ring_nf, fun _ => ?_, by
        rw [show Nat.max e 1 = e from Nat.max_eq_left one]; ring, ?_⟩
      · rw [lower one]
        exact sup_eq_left.mpr (by omega)
      · rw [ite_eq_right bottom]
        unfold carry
        split_ifs <;> omega
  rw [high.1, ← high.2]
  by_cases zero : m = 0
  · have : n = 0 := by
      rw [zero] at value
      have := (two_zpow_pos (𝕜 := ℚ) (k - 23)).ne'
      simpa [this] using value.symm
    rw [zero, roundTo_zero, this]
    simp [carry]
  · have spacing : ulp 8 (-126) m = 2 ^ (k - 7) := by
      rw [ulp, abs_of_nonneg nonneg]
      change (2 : ℚ) ^ (Int.log 2 m ⊔ (-126) - (((8 : ℕ) : ℤ) - 1)) = _
      rw [grid zero]
      norm_num
    have quotient : m / 2 ^ (k - 7) = (n : ℚ) / 2 ^ 16 := by
      rw [value, show k - 7 = k - 23 + 16 by ring, zpow_add₀ two_ne_zero]
      have := (two_zpow_pos (𝕜 := ℚ) (k - 23)).ne'
      norm_num
      field_simp
    rw [roundTo, spacing, quotient, roundEven_shift]
    change _ * (((n / 2 ^ 16 + carry n : ℕ) : ℤ) : ℚ) = _
    rw [Int.cast_natCast, mul_comm]

theorem to_bf16_expected : ToBf16Expected := by
  refine ⟨fun target bits h => ?_, fun target bits s h => ?_, fun target bits s m h => ?_⟩
  · rw [toBf16, isNaN, h, ← decode_ofBf16]
    exact ((device target).nanBf16 bits).property
  · have code := toBf16_toNat target (bits := bits) (by rw [h]; simp)
    rw [decode_eq_fields] at h
    split_ifs at h with top fraction
    have sign : bits.getLsbD 31 = s := by simpa using h
    rw [sign_eq] at sign
    have := bits.isLt
    rw [decodeBf16_of_fields (s := s) (e := 255) (f := 0) (by norm_num) (by norm_num) (by
      rw [code]
      unfold carry
      unfold expField at top
      unfold mantField at fraction
      cases s <;> simp at sign ⊢ <;> split_ifs <;> omega)]
    simp
  · have code := toBf16_toNat target (bits := bits) (by rw [h]; simp)
    have round := bf16_round h
    have small := mantField_lt bits.toNat
    have sign := (finite_nonneg h).2
    rw [sign_eq] at sign
    have range : expField bits.toNat ≤ 254 := expField_le (y := signed s m) (by
      rw [← number?_eq_decode, number?, h])
    have := bits.isLt
    have carryLe : carry bits.toNat ≤ 1 := by unfold carry; split_ifs <;> omega
    set e := expField bits.toNat with he
    set top := mantField bits.toNat / 2 ^ 16 + carry bits.toNat with htop
    have topLe : top ≤ 128 := by omega
    -- the fields of the result, after a carry into the exponent
    have fields : decodeBf16 (toBf16 target bits) = _ :=
      decodeBf16_of_fields (s := s) (e := e + top / 128) (f := top % 128) (by omega)
        (Nat.mod_lt _ (by norm_num)) (by
          rw [code]
          have split : bits.toNat = (if s then 1 else 0) * 2 ^ 31 + e * 2 ^ 23 + mantField bits.toNat := by
            rw [he]
            unfold expField mantField
            cases s <;> simp at sign ⊢ <;> omega
          cases s <;> simp at split ⊢ <;> omega)
    have round' : |FloatFormat.bf16.round (signed s m)| =
        ((top + (if e = 0 then 0 else 128) : ℕ) : ℚ) * 2 ^ ((Nat.max e 1 : ℤ) - 134) := by
      rw [round]; congr 2; omega
    have fits : FitsBf16 (signed s m) ↔ e + top / 128 ≤ 254 := by
      rw [FitsBf16, round', bf16_maxFinite]
      constructor
      · intro le
        by_contra over
        have e254 : e = 254 := by omega
        have t128 : top = 128 := by omega
        rw [e254, t128] at le
        norm_num at le
      · intro le
        have bound : ((top + (if e = 0 then 0 else 128) : ℕ) : ℚ) ≤ 256 := by
          exact_mod_cast (by split_ifs <;> omega : top + (if e = 0 then 0 else 128) ≤ 256)
        by_cases last : e = 254
        · have : top ≤ 127 := by omega
          have : ((top + (if e = 0 then 0 else 128) : ℕ) : ℚ) ≤ 255 := by
            exact_mod_cast (by split_ifs <;> omega : top + (if e = 0 then 0 else 128) ≤ 255)
          rw [last] at this ⊢
          norm_num at this ⊢
          linarith
        · have exponent : ((Nat.max e 1 : ℕ) : ℤ) - 134 ≤ 119 := by
            have : Nat.max e 1 ≤ 253 := Nat.max_le.mpr ⟨by omega, by norm_num⟩
            omega
          have power : (2 : ℚ) ^ (((Nat.max e 1 : ℕ) : ℤ) - 134) ≤ 2 ^ (119 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) exponent
          calc _ ≤ (256 : ℚ) * 2 ^ (119 : ℤ) := by gcongr
            _ ≤ _ := by norm_num
    constructor
    · intro fit
      have le := fits.mp fit
      rw [fields, round', ite_eq_right (by omega)]
      by_cases bottom : e = 0
      · rw [bottom]
        rcases topLe.lt_or_eq with lt | eq
        · rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
          norm_num
        · rw [eq]
          norm_num
      · have : Nat.max e 1 = e := Nat.max_eq_left (by omega)
        rw [this, ite_eq_right (by omega : e + top / 128 ≠ 0), ite_eq_right bottom]
        rcases topLe.lt_or_eq with lt | eq
        · rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
          norm_num
        · rw [eq]
          congr 1
          push_cast
          norm_num
          rw [show (e : ℤ) + 1 - 134 = (e : ℤ) - 134 + 1 by ring, zpow_add_one₀ two_ne_zero]
          ring
    · intro over
      have e255 : e + top / 128 = 255 := by
        have := mt fits.mpr over
        omega
      have t128 : top = 128 := by omega
      rw [fields, ite_eq_left e255, t128]
      rfl

theorem of_bf16_expected : OfBf16Expected := by
  intro target code
  refine ⟨decode_ofBf16 code, ?_⟩
  by_cases nan : decode (ofBf16 code) = .nan
  · rw [to_bf16_expected.1 _ _ nan, ← decode_ofBf16, nan]
  · congr 1
    apply BitVec.eq_of_toNat_eq
    rw [toBf16_toNat target nan, ofBf16_toNat]
    unfold carry
    split_ifs <;> omega

/-! ### Division -/

theorem isInf_eq (bits : Word) :
    isInf bits = match decode bits with | .inf _ => true | _ => false := by
  rw [Bool.eq_iff_iff, (classes_expected bits).2.1]
  cases decode bits <;> simp

theorem isZero_eq (bits : Word) :
    isZero bits = match decode bits with | .finite _ m => decide (m = 0) | _ => false := by
  rw [Bool.eq_iff_iff, (classes_expected bits).2.2.1]
  cases decode bits <;> simp

theorem sign_of_inf {bits : Word} {s : Bool} (h : decode bits = .inf s) : bits.getLsbD 31 = s := by
  rw [decode_eq_fields] at h
  split_ifs at h
  simpa using h

/-- Replacing the sign bit of a finite code. -/
theorem decode_replace_sign {value : Word} {s : Bool} {m : ℚ} (h : decode value = .finite s m)
    (negative : Bool) :
    decode ((if negative then 0x80000000 else 0) ||| (value &&& 0x7fffffff)) =
      .finite negative m := by
  set result : Word := (if negative then 0x80000000 else 0) ||| (value &&& 0x7fffffff)
  have exponent : result.extractLsb' 23 8 = value.extractLsb' 23 8 := by
    rw [BitVec.extractLsb'_or, BitVec.extractLsb'_and]
    cases negative <;> simp <;> exact BitVec.and_allOnes
  have fraction : result.extractLsb' 0 23 = value.extractLsb' 0 23 := by
    rw [BitVec.extractLsb'_or, BitVec.extractLsb'_and]
    cases negative <;> simp <;> exact BitVec.and_allOnes
  have sign : result.getLsbD 31 = negative := by
    simp only [result]
    cases negative <;> simp
  simp only [decode, exponent, fraction, sign] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem div_fixup_expected : DivFixupExpected := by
  intro target value denominator numerator
  have zeroCode (s : Bool) : decode (if s then 0x80000000 else 0) = .finite s 0 := by
    cases s <;> simp [decode]
  have infCode (s : Bool) : decode ((if s then 0x80000000 else 0) ||| 0x7f800000) = .inf s := by
    cases s <;> simp [decode]
  have nanCode : decode 0xffc00000 = .nan := by simp [decode]
  have decoded : decode (divFixup target value denominator numerator) =
      decode (divFixupValue target value denominator numerator) := decode_withNaN ..
  rw [decoded]
  constructor
  · intro q special
    rcases hn : decode numerator with _ | a | ⟨a, x⟩ <;>
      rcases hd : decode denominator with _ | b | ⟨b, y⟩ <;>
      rw [hn, hd] at special <;>
      simp only [specialQuotient, Option.some.injEq] at special <;>
      simp only [divFixupValue, isNaN, isInf_eq, isZero_eq, hn, hd]
    case nan.nan | nan.inf | nan.finite =>
      subst special
      simpa using decode_quiet hn
    case inf.nan | finite.nan =>
      subst special
      simpa using decode_quiet hd
    case inf.inf =>
      subst special
      simpa using nanCode
    case inf.finite =>
      subst special
      rw [sign_of_inf hn, (finite_nonneg hd).2, Bool.xor_comm]
      simpa using infCode (a ^^ b)
    case finite.inf =>
      subst special
      rw [sign_of_inf hd, (finite_nonneg hn).2, Bool.xor_comm]
      simpa using zeroCode (a ^^ b)
    case finite.finite =>
      rw [(finite_nonneg hd).2, (finite_nonneg hn).2, Bool.xor_comm]
      split_ifs at special with yZero xZero xZero
      · simp only [Option.some.injEq] at special
        subst special
        simpa [yZero, xZero] using nanCode
      · simp only [Option.some.injEq] at special
        subst special
        simpa [yZero, xZero] using infCode (a ^^ b)
      · simp only [Option.some.injEq] at special
        subst special
        simpa [yZero, xZero] using zeroCode (a ^^ b)
  · intro a b x y hn hd hx hy exponents s m hv
    simp only [divFixupValue, isNaN, isInf_eq, isZero_eq, hn, hd, hv]
    rw [(finite_nonneg hd).2, (finite_nonneg hn).2, Bool.xor_comm]
    simpa [hx, hy, not_lt.mpr exponents] using decode_replace_sign hv (a ^^ b)

end AMDGPU.F32
