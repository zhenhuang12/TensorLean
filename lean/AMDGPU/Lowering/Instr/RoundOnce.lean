import AMDGPU.Lowering.Instr.RoundOnceSpec
import AMDGPU.Lowering.Instr.RoundCell
import AMDGPU.Lowering.Instr.DoubleIntegers
import AMDGPU.Lowering.Instr.UnaryRows
import AMDGPU.Reconstruct.Numerics.StandardModel

/-! Proofs for `cvt` with one rounding. -/

namespace AMDGPU

open Spec.Numerics Rounding

namespace F32

/-- The magnitude of a code without a sign. Infinity counts as `2 ^ 128`. -/
def codeMagnitude (code : ℕ) : ℚ :=
  if code < 2 ^ 23 then code * 2 ^ (-149 : ℤ) else ((code % 2 ^ 23 : ℕ) + 2 ^ 23) * 2 ^ ((code / 2 ^ 23 : ℕ) - 150 : ℤ)

theorem codeMagnitude_step (code : ℕ) : codeMagnitude code < codeMagnitude (code + 1) := by
  unfold codeMagnitude
  have pos (k : ℤ) : (0 : ℚ) < 2 ^ k := by positivity
  rcases lt_trichotomy (code + 1) (2 ^ 23) with small | edge | large
  · rw [ite_eq_left (by omega), ite_eq_left small]
    push_cast
    nlinarith [pos (-149)]
  · have : code = 2 ^ 23 - 1 := by omega
    subst this
    norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases carry : (code + 1) % 2 ^ 23 = 0
    · have fraction : code % 2 ^ 23 = 2 ^ 23 - 1 := by omega
      have exponent : (code + 1) / 2 ^ 23 = code / 2 ^ 23 + 1 := by omega
      rw [carry, fraction, exponent]
      have : ((code / 2 ^ 23 + 1 : ℕ) - 150 : ℤ) = 1 + ((code / 2 ^ 23 : ℕ) - 150 : ℤ) := by push_cast; ring
      rw [this, zpow_one_add₀ two_ne_zero]
      have := pos ((code / 2 ^ 23 : ℕ) - 150)
      generalize (2 : ℚ) ^ ((code / 2 ^ 23 : ℕ) - 150 : ℤ) = unit at *
      norm_num
      linarith
    · have fraction : (code + 1) % 2 ^ 23 = code % 2 ^ 23 + 1 := by omega
      have exponent : (code + 1) / 2 ^ 23 = code / 2 ^ 23 := by omega
      rw [fraction, exponent]
      push_cast
      exact mul_lt_mul_of_pos_right (by linarith) (pos _)

theorem codeMagnitude_mono : StrictMono codeMagnitude := strictMono_nat_of_lt_succ codeMagnitude_step

theorem decode_code (code : ℕ) (finite : code < 0x7f800000) :
    decode (BitVec.ofNat 32 code) = .finite false (codeMagnitude code) := by
  have fields : decode (0 ||| BitVec.ofNat 32 (code / 2 ^ 23 * 2 ^ 23 + code % 2 ^ 23)) = _ :=
    decode_fields false (code / 2 ^ 23) (code % 2 ^ 23) (by omega) (Nat.mod_lt _ (by norm_num))
  rw [show code / 2 ^ 23 * 2 ^ 23 + code % 2 ^ 23 = code by omega] at fields
  rw [show ∀ word : Word, 0 ||| word = word from fun _ => BitVec.zero_or] at fields
  rw [fields, ite_eq_right (by omega), codeMagnitude]
  split_ifs with zero small small
  · rw [show code % 2 ^ 23 = code by omega]
  · omega
  · omega
  · rfl

/-- A short number on the grid of the format has an even code. -/
theorem even_code (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 12) (low : -134 ≤ k) (range : (n : ℚ) * 2 ^ k < 2 ^ (128 : ℤ)) :
    ∃ code, code < 0x7f800000 ∧ code % 2 = 0 ∧ codeMagnitude code = n * 2 ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · exact ⟨0, by norm_num, rfl, by simp [codeMagnitude]⟩
  generalize value : (n : ℚ) * 2 ^ k = q at range
  have qPos : 0 < q := by rw [← value]; positivity
  set e := Max.max (Int.log 2 q) (-126) with exponent
  have top : e ≤ 127 := by
    have := (lt_two_zpow_iff qPos _).mp range
    omega
  have near : e ≤ k + 12 := by
    have : q < 2 ^ (k + 13) := by
      have count : (n : ℚ) ≤ 2 ^ (12 : ℤ) := by exact_mod_cast short
      calc q = n * 2 ^ k := value.symm
        _ ≤ 2 ^ (12 : ℤ) * 2 ^ k := mul_le_mul_of_nonneg_right count (by positivity)
        _ = 2 ^ (k + 12) := by rw [← zpow_add₀ two_ne_zero]; congr 1; ring
        _ < 2 ^ (k + 13) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have := (lt_two_zpow_iff qPos _).mp this
    omega
  set j := (k - (e - 23)).toNat with shift
  have even : 1 ≤ j := by omega
  have significand : q = ((n * 2 ^ j : ℕ) : ℚ) * 2 ^ (e - 23) := by
    rw [← value]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, shift, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring
  have parity : (n * 2 ^ j) % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, pow_succ, ← mul_assoc]
    omega
  generalize n * 2 ^ j = m at significand parity
  have upper : m < 2 ^ 24 := by
    have below : q < 2 ^ (e + 1) := (lt_two_zpow_iff qPos _).mpr (by omega)
    have power : (2 : ℚ) ^ (e + 1) = 2 ^ 24 * 2 ^ (e - 23) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
    rw [significand, power] at below
    exact_mod_cast lt_of_mul_lt_mul_right below (by positivity)
  rcases lt_or_ge m (2 ^ 23) with small | large
  · have bottom : e = -126 := by
      by_contra other
      have full : (2 : ℚ) ^ e ≤ q := (two_zpow_le_iff qPos _).mpr (by omega)
      have power : (2 : ℚ) ^ e = 2 ^ 23 * 2 ^ (e - 23) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
      rw [significand, power] at full
      have : (2 ^ 23 : ℚ) ≤ m := le_of_mul_le_mul_right full (by positivity)
      have : 2 ^ 23 ≤ m := by exact_mod_cast this
      omega
    refine ⟨m, by omega, parity, ?_⟩
    rw [codeMagnitude, ite_eq_left small, significand, bottom]
    norm_num
  · refine ⟨(e + 127).toNat * 2 ^ 23 + (m - 2 ^ 23), by omega, by omega, ?_⟩
    have fraction : ((e + 127).toNat * 2 ^ 23 + (m - 2 ^ 23)) % 2 ^ 23 = m - 2 ^ 23 := by omega
    have field : ((e + 127).toNat * 2 ^ 23 + (m - 2 ^ 23)) / 2 ^ 23 = (e + 127).toNat := by omega
    rw [codeMagnitude, ite_eq_right (by omega), fraction, field, significand, Nat.cast_sub large, Int.toNat_of_nonneg (by omega)]
    push_cast
    rw [show e + 127 - 150 = e - 23 by ring]
    ring

/-- The code of a value without a sign. -/
theorem code_of_decode {word : Word} :
    (∀ m, decode word = .finite false m → word.toNat < 0x7f800000 ∧ codeMagnitude word.toNat = m) ∧
    (decode word = .inf false → word.toNat = 0x7f800000) := by
  have back : BitVec.ofNat 32 word.toNat = word := by simp
  have positive : word.getLsbD 31 = false → word.toNat < 2 ^ 31 := fun clear => by
    have := word.isLt
    rw [sign_eq, decide_eq_false_iff_not] at clear
    omega
  constructor
  · intro m value
    have sign : word.getLsbD 31 = false := by
      rw [decode_eq_fields] at value
      split_ifs at value <;> exact (Value.finite.inj value).1
    have small := positive sign
    have finite : word.toNat < 0x7f800000 := by
      by_contra large
      have field : expField word.toNat = 255 := by simp only [expField]; omega
      rw [decode_eq_fields, ite_eq_left field] at value
      split_ifs at value
    have same := decode_code word.toNat finite
    rw [back, value] at same
    exact ⟨finite, (Value.finite.inj same).2.symm⟩
  · intro value
    have sign : word.getLsbD 31 = false ∧ expField word.toNat = 255 ∧ mantField word.toNat = 0 := by
      rw [decode_eq_fields] at value
      split_ifs at value with top zero
      · exact ⟨Value.inf.inj value, top, zero⟩
    have small := positive sign.1
    have := sign.2
    simp only [expField, mantField] at this
    omega

theorem codeMagnitude_top : codeMagnitude 0x7f800000 = 2 ^ (128 : ℤ) := by
  norm_num [codeMagnitude]

/-- A code as a number of 24 bits. -/
theorem codeMagnitude_grid (code : ℕ) (range : code ≤ 0x7f800000) :
    ∃ (n : ℕ) (k : ℤ), n < 2 ^ 24 ∧ -149 ≤ k ∧ codeMagnitude code = n * 2 ^ k := by
  unfold codeMagnitude
  split_ifs with small
  · exact ⟨code, -149, by omega, le_rfl, rfl⟩
  · exact ⟨code % 2 ^ 23 + 2 ^ 23, (code / 2 ^ 23 : ℕ) - 150, by omega, by omega, by push_cast; rfl⟩

/-- Rounding does not pass a number of the format. -/
theorem round_side {p : ℕ} {emin : ℤ} (some_ : 0 < p) (n : ℕ) (k : ℤ) (short : n < 2 ^ p) (low : emin - (p - 1) ≤ k) {x : ℚ}
    (hx : 0 < x) : ((n : ℚ) * 2 ^ k ≤ x → (n : ℚ) * 2 ^ k ≤ roundTo p emin x) ∧
    (x ≤ n * 2 ^ k → roundTo p emin x ≤ n * 2 ^ k) := by
  set e := Max.max (Int.log 2 x) emin with exponent
  have spacing : Spec.Numerics.ulp p emin x = 2 ^ (e - (p - 1)) := by
    rw [Spec.Numerics.ulp, abs_of_pos hx, ← exponent]
  have uPos : (0 : ℚ) < 2 ^ (e - (p - 1)) := by positivity
  have below (j : ℤ) (h : (j : ℚ) * 2 ^ (e - (p - 1)) ≤ x) : (j : ℚ) * 2 ^ (e - (p - 1)) ≤ roundTo p emin x := by
    rw [roundTo, spacing, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ uPos.le
    have : j ≤ ⌊x / 2 ^ (e - (p - 1))⌋ := Int.le_floor.mpr ((le_div_iff₀ uPos).mpr h)
    have : j ≤ roundEven (x / 2 ^ (e - (p - 1))) := by
      refine this.trans ?_
      unfold roundEven
      dsimp only
      split_ifs <;> omega
    exact_mod_cast this
  have above (j : ℤ) (h : x ≤ (j : ℚ) * 2 ^ (e - (p - 1))) : roundTo p emin x ≤ (j : ℚ) * 2 ^ (e - (p - 1)) := by
    rw [roundTo, spacing, mul_comm (j : ℚ)]
    refine mul_le_mul_of_nonneg_left ?_ uPos.le
    have quotient : x / 2 ^ (e - (p - 1)) ≤ j := (div_le_iff₀ uPos).mpr h
    have near := (abs_le.mp (abs_roundEven_sub_le (x / 2 ^ (e - (p - 1))))).2
    have : (roundEven (x / 2 ^ (e - (p - 1))) : ℚ) < (j + 1 : ℤ) := by push_cast; linarith
    have : roundEven (x / 2 ^ (e - (p - 1))) ≤ j := by
      have : roundEven (x / 2 ^ (e - (p - 1))) < j + 1 := by exact_mod_cast this
      omega
    exact_mod_cast this
  rcases le_or_gt (e - (p - 1)) k with coarse | fine
  · have multiple : (n : ℚ) * 2 ^ k = ((n * 2 ^ (k - (e - (p - 1))).toNat : ℤ) : ℚ) * 2 ^ (e - (p - 1)) := by
      push_cast
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
      congr 2; ring
    rw [multiple]
    exact ⟨below _, above _⟩
  · have log : e = Int.log 2 x := by omega
    have power : (2 : ℚ) ^ e = ((2 ^ (p - 1) : ℤ) : ℚ) * 2 ^ (e - (p - 1)) := by
      rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Nat.cast_sub some_]
      congr 1; push_cast; ring
    have full : (2 : ℚ) ^ e ≤ x := (two_zpow_le_iff hx _).mpr log.le
    have small : (n : ℚ) * 2 ^ k < 2 ^ e := by
      have count : (n : ℚ) < 2 ^ (p : ℤ) := by exact_mod_cast short
      calc (n : ℚ) * 2 ^ k < 2 ^ (p : ℤ) * 2 ^ k := mul_lt_mul_of_pos_right count (by positivity)
        _ = 2 ^ (p + k) := by rw [← zpow_add₀ two_ne_zero]
        _ ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine ⟨fun _ => small.le.trans ?_, fun h => absurd (full.trans h) (not_le.mpr small)⟩
    rw [power] at full ⊢
    exact below _ full

theorem code_side (code : ℕ) (range : code ≤ 0x7f800000) {x : ℚ} (hx : 0 < x) :
    (codeMagnitude code ≤ x → codeMagnitude code ≤ FloatFormat.fp32.round x) ∧
    (x ≤ codeMagnitude code → FloatFormat.fp32.round x ≤ codeMagnitude code) := by
  obtain ⟨n, k, short, low, value⟩ := codeMagnitude_grid code range
  rw [value]
  change (_ → _ ≤ roundTo 24 (-126) x) ∧ (_ → roundTo 24 (-126) x ≤ _)
  exact round_side (p := 24) (emin := -126) (by norm_num) n k short (by norm_num; exact low) hx

/-- The last bit set. -/
theorem or_one (n : ℕ) : n ||| 1 = 2 * (n / 2) + 1 := by
  have split : n = 2 ^ 1 * (n / 2) ||| n % 2 := by
    rw [← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  rw [split, Nat.or_assoc]
  have last : n % 2 ||| 1 = 1 := by rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl
  rw [last, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  have : (2 ^ 1 * (n / 2) + n % 2) / 2 = n / 2 := by omega
  rw [Nat.two_pow_add_eq_or_of_lt (by omega)] at this
  omega

end F32

namespace F64

open F32 (codeMagnitude codeMagnitude_mono code_side code_of_decode codeMagnitude_top)

/-- The code of a rounded number is exact, or its last bit is set and the number is between its neighbours. -/
theorem odd_code (target : Target) {x : Double} {m : ℚ} (value : decode x = .finite false m) (positive : 0 < m)
    (range : m < 2 ^ (128 : ℤ)) :
    ∃ code, code < 0x7f800000 ∧ oddMagnitude target x = BitVec.ofNat 32 code ∧
      (codeMagnitude code = m ∨ code % 2 = 1 ∧ codeMagnitude (code - 1) < m ∧ m < codeMagnitude (code + 1)) := by
  have near := double_expected.2.2.2.2 target x
  rw [value] at near
  simp only [Exact.of, Exact.round, F32.signed, Bool.false_eq_true, ite_false] at near
  have wide := double_expected.2.2.2.1 target (toF32 target x)
  -- The rounded code, and on which side of the number it is.
  obtain ⟨code, small, word, sideLow, sideHigh, lessUp, lessDown⟩ : ∃ code ≤ 0x7f800000,
      toF32 target x = BitVec.ofNat 32 code ∧ (∀ c ≤ 0x7f800000, codeMagnitude c ≤ m → c ≤ code) ∧
      (∀ c ≤ 0x7f800000, m ≤ codeMagnitude c → code ≤ c) ∧
      (less x (ofF32 target (toF32 target x)) = decide (m < codeMagnitude code)) ∧
      (less (ofF32 target (toF32 target x)) x = decide (codeMagnitude code < m)) := by
    unfold F32.rounded at near
    rw [ite_eq_right positive.ne'] at near
    have sign : decide (m < 0) = false := decide_eq_false (not_lt.mpr positive.le)
    have nonneg : 0 ≤ FloatFormat.fp32.round m := roundTo_nonneg positive.le
    split_ifs at near with fits
    · rw [sign, abs_of_nonneg nonneg] at near
      obtain ⟨finite, number⟩ := code_of_decode.1 _ near
      refine ⟨_, finite.le, (BitVec.ofNat_toNat 32 _ ▸ (by simp)), fun c inside h => ?_, fun c inside h => ?_, ?_, ?_⟩
      · exact codeMagnitude_mono.le_iff_le.mp (number ▸ (code_side c inside positive).1 h)
      · exact codeMagnitude_mono.le_iff_le.mp (number ▸ (code_side c inside positive).2 h)
      · rw [less, value, wide, near, number]; simp [F32.signed]
      · rw [less, value, wide, near, number]; simp [F32.signed]
    · rw [sign] at near
      have top := code_of_decode.2 near
      refine ⟨0x7f800000, le_rfl, by rw [← top]; simp, fun c inside _ => inside, fun c inside h => ?_, ?_, ?_⟩
      · by_contra lower
        refine fits ?_
        have most : codeMagnitude 0x7f7fffff = FloatFormat.fp32.maxFinite := by
          rw [F32.maxFinite_eq]; norm_num [codeMagnitude]
        unfold F32.NoOverflow
        rw [abs_of_pos positive]
        have : codeMagnitude c ≤ codeMagnitude 0x7f7fffff := codeMagnitude_mono.monotone (by omega)
        refine (h.trans (this.trans_eq most)).trans_lt ?_
        have : (0 : ℚ) < 2 ^ (103 : ℤ) := by positivity
        linarith
      · rw [less, value, wide, near, codeMagnitude_top]; exact (decide_eq_true range).symm
      · rw [less, value, wide, near, codeMagnitude_top]; exact (decide_eq_false (not_lt.mpr range.le)).symm
  have bits (c : ℕ) (inside : c ≤ 0x7f800000) : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat]; omega
  rw [oddMagnitude]
  simp only [lessUp, lessDown, decide_eq_true_eq]
  rw [word]
  rcases lt_trichotomy (codeMagnitude code) m with under | equal | beyond
  · have next : m < codeMagnitude (code + 1) := by
      by_contra h
      have finite : code + 1 ≤ 0x7f800000 := by
        by_contra top
        have : code = 0x7f800000 := by omega
        rw [this, codeMagnitude_top] at under
        exact absurd (under.trans range) (lt_irrefl _)
      have := sideLow (code + 1) finite (not_lt.mp h)
      omega
    have finite : code < 0x7f800000 := by
      by_contra top
      have : code = 0x7f800000 := by omega
      rw [this, codeMagnitude_top] at under
      exact absurd (under.trans range) (lt_irrefl _)
    refine ⟨2 * (code / 2) + 1, by omega, ?_, .inr ⟨by omega, ?_, ?_⟩⟩
    · rw [ite_eq_right (not_lt.mpr under.le), ite_eq_left under]
      apply BitVec.eq_of_toNat_eq
      rw [show ∀ word : Word, word - 0 = word from fun word => BitVec.sub_zero word, BitVec.toNat_or, bits code small, bits _ (by omega)]
      exact F32.or_one code
    · exact (codeMagnitude_mono.monotone (by omega)).trans_lt under
    · exact next.trans_le (codeMagnitude_mono.monotone (by omega))
  · refine ⟨code, lt_of_le_of_ne small fun top => ?_, ?_, .inl equal⟩
    · rw [top, codeMagnitude_top] at equal
      exact absurd (equal ▸ range) (lt_irrefl _)
    · rw [ite_eq_right (by rw [equal]; exact lt_irrefl _), ite_eq_right (by rw [equal]; exact lt_irrefl _)]
      exact BitVec.or_zero.trans (BitVec.sub_zero ..)
  · have some_ : 1 ≤ code := by
      by_contra zero
      have : code = 0 := by omega
      rw [this] at beyond
      have : codeMagnitude 0 = 0 := by simp [codeMagnitude]
      rw [this] at beyond
      exact absurd (beyond.trans positive) (lt_irrefl _)
    have last : codeMagnitude (code - 1) < m := by
      by_contra h
      have := sideHigh (code - 1) (by omega) (not_lt.mp h)
      omega
    refine ⟨2 * ((code - 1) / 2) + 1, by omega, ?_, .inr ⟨by omega, ?_, ?_⟩⟩
    · rw [ite_eq_left beyond, ite_eq_right (not_lt.mpr beyond.le)]
      apply BitVec.eq_of_toNat_eq
      have less : (BitVec.ofNat 32 code - 1).toNat = code - 1 := by
        rw [BitVec.toNat_sub, bits code small, show (1 : Word).toNat = 1 from rfl]
        omega
      rw [BitVec.toNat_or, less, bits _ (by omega)]
      exact F32.or_one (code - 1)
    · exact (codeMagnitude_mono.monotone (by omega)).trans_lt last
    · refine beyond.trans_le (codeMagnitude_mono.monotone (by omega))

/-- The code is on the same side of every number of up to 12 bits. -/
theorem odd_cell {code p : ℕ} {emin : ℤ} {m : ℚ} (small : code < 0x7f800000) (range : m < 2 ^ (128 : ℤ)) (bits : p ≤ 11)
    (low : -134 ≤ emin - p) (near : codeMagnitude code = m ∨ code % 2 = 1 ∧ codeMagnitude (code - 1) < m ∧ m < codeMagnitude (code + 1)) :
    Lowering.Rows.SameCell p emin m (codeMagnitude code) := by
  intro n k short grid
  rcases near with same | ⟨odd, before, after⟩
  · rw [same]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have count : n ≤ 2 ^ 12 := short.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases lt_or_ge ((n : ℚ) * 2 ^ k) (2 ^ (128 : ℤ)) with inside | outside
  · obtain ⟨other, -, even, value⟩ := F32.even_code n k count (by omega) inside
    rw [← value, codeMagnitude_mono.le_iff_le, codeMagnitude_mono.le_iff_le]
    rcases lt_or_ge code other with above | below
    · have : codeMagnitude (code + 1) ≤ codeMagnitude other := codeMagnitude_mono.monotone above
      exact ⟨iff_of_false (not_le.mpr (after.trans_le this)) (by omega), iff_of_true (after.le.trans this) above.le⟩
    · have : codeMagnitude other ≤ codeMagnitude (code - 1) := codeMagnitude_mono.monotone (by omega)
      exact ⟨iff_of_true (this.trans before.le) below, iff_of_false (not_le.mpr (this.trans_lt before)) (by omega)⟩
  · have top : codeMagnitude code < 2 ^ (128 : ℤ) := codeMagnitude_top ▸ codeMagnitude_mono small
    exact ⟨iff_of_false (not_le.mpr (range.trans_le outside)) (not_le.mpr (top.trans_le outside)),
      iff_of_true (range.le.trans outside) (top.le.trans outside)⟩

/-- A number too large for binary32 gives its largest one. -/
theorem odd_large (target : Target) {x : Double} {m : ℚ} (value : decode x = .finite false m) (large : 2 ^ (128 : ℤ) ≤ m) :
    oddMagnitude target x = 0x7f7fffff := by
  have positive : 0 < m := lt_of_lt_of_le (by positivity) large
  have near := double_expected.2.2.2.2 target x
  rw [value] at near
  simp only [Exact.of, Exact.round, F32.signed, Bool.false_eq_true, ite_false, F32.rounded, positive.ne'] at near
  have beyond : ¬F32.NoOverflow m := by
    unfold F32.NoOverflow
    rw [abs_of_pos positive, F32.maxFinite_eq, not_lt]
    refine le_trans ?_ large
    norm_num
  rw [ite_eq_right beyond, decide_eq_false (not_lt.mpr positive.le)] at near
  have wide := double_expected.2.2.2.1 target (toF32 target x)
  rw [near] at wide
  have word : toF32 target x = 0x7f800000 := BitVec.eq_of_toNat_eq (code_of_decode.2 near)
  have up : less x (ofF32 target (toF32 target x)) = true := by rw [less, value, wide]; rfl
  have down : less (ofF32 target (toF32 target x)) x = false := by rw [less, value, wide]
  rw [word] at up down
  rw [oddMagnitude, word]
  simp only [up, down]
  decide

end F64

namespace F32

/-- A sign on a code without one. -/
theorem decode_sign (word high : Word) :
    (decode word = .nan → decode (word ||| 0x80000000 &&& high) = .nan) ∧
    (decode word = .inf false → decode (word ||| 0x80000000 &&& high) = .inf (high.getLsbD 31)) ∧
    ∀ m, decode word = .finite false m → decode (word ||| 0x80000000 &&& high) = .finite (high.getLsbD 31) m := by
  have exponent : (word ||| 0x80000000 &&& high).extractLsb' 23 8 = word.extractLsb' 23 8 := by
    rw [BitVec.extractLsb'_or, BitVec.extractLsb'_and, show (0x80000000 : Word).extractLsb' 23 8 = 0#8 by decide, BitVec.zero_and,
      BitVec.or_zero]
  have fraction : (word ||| 0x80000000 &&& high).extractLsb' 0 23 = word.extractLsb' 0 23 := by
    rw [BitVec.extractLsb'_or, BitVec.extractLsb'_and, show (0x80000000 : Word).extractLsb' 0 23 = 0#23 by decide, BitVec.zero_and,
      BitVec.or_zero]
  have sign : (word ||| 0x80000000 &&& high).getLsbD 31 = (word.getLsbD 31 || high.getLsbD 31) := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, show (0x80000000 : Word).getLsbD 31 = true by decide, Bool.true_and]
  simp only [decode, exponent, fraction, sign]
  refine ⟨fun h => ?_, fun h => ?_, fun m h => ?_⟩ <;> split_ifs at h ⊢
  · rfl
  · rw [Value.inf.inj h, Bool.false_or]
  · rw [(Value.finite.inj h).1, (Value.finite.inj h).2, Bool.false_or]
  · rw [(Value.finite.inj h).1, (Value.finite.inj h).2, Bool.false_or]

theorem rounds_once_bf16 {word : Word} {code : Half} (h : Lowering.Rows.RoundsToBf16 word code) :
    decodeBf16 code = roundBf16 (decode word) := by
  unfold Lowering.Rows.RoundsToBf16 at h
  unfold roundBf16
  cases value : decode word with
  | nan => rw [value] at h; exact h
  | inf s => rw [value] at h; exact h
  | finite s m =>
    rw [value] at h
    have nonneg : 0 ≤ m := (finite_nonneg value).1
    have size : |FloatFormat.bf16.round (signed s m)| = FloatFormat.bf16.round m := by
      change |roundTo _ _ _| = roundTo _ _ _
      rw [abs_roundTo, abs_signed nonneg]
    simp only [FitsBf16, size] at h ⊢
    split_ifs with large
    · exact h.2 (not_le.mpr large)
    · exact h.1 (not_lt.mp large)

end F32

namespace Lowering.Rows

/-- The word that `roundOdd` leaves. -/
def oddWord (target : Target) (high low : Word) : Word :=
  F64.oddMagnitude target ((0x7fffffff &&& high) ++ low) ||| 0x80000000 &&& high

theorem bf16_large (m : ℚ) (large : m = F32.codeMagnitude 0x7f7fffff ∨ 2 ^ (128 : ℤ) ≤ m) :
    FloatFormat.bf16.maxFinite < FloatFormat.bf16.round m := by
  rw [F32.bf16_maxFinite]
  change _ < roundTo 8 (-126) m
  rcases large with rfl | large
  · have value : F32.codeMagnitude 0x7f7fffff = (2 ^ 24 - 1) * 2 ^ (104 : ℤ) := by norm_num [F32.codeMagnitude]
    have positive : 0 < F32.codeMagnitude 0x7f7fffff := by rw [value]; norm_num
    have log : Int.log 2 (F32.codeMagnitude 0x7f7fffff) = 127 := by
      apply le_antisymm
      · have := (lt_two_zpow_iff positive 128).mp (by rw [value]; norm_num)
        omega
      · exact (two_zpow_le_iff positive 127).mp (by rw [value]; norm_num)
    have error := Reconstruct.Numerics.abs_roundTo_sub_le_half_ulp 8 (-126) (F32.codeMagnitude 0x7f7fffff)
    rw [Spec.Numerics.ulp, abs_of_pos positive, log, value] at error
    have := (abs_le.mp error).1
    rw [value]
    norm_num at this ⊢
    linarith
  · have side := (F32.round_side (p := 8) (emin := -126) (by norm_num) 1 128 (by norm_num) (by norm_num)
      (lt_of_lt_of_le (by positivity) large)).1 (by simpa using large)
    refine lt_of_lt_of_le ?_ side
    norm_num

theorem f16_large (m : ℚ) (large : m = F32.codeMagnitude 0x7f7fffff ∨ 2 ^ (128 : ℤ) ≤ m) :
    FloatFormat.fp16.maxFinite < FloatFormat.fp16.round m := by
  have least : 2 ^ (127 : ℤ) ≤ m := by
    rcases large with rfl | large
    · norm_num [F32.codeMagnitude]
    · exact le_trans (by norm_num) large
  have side := (F32.round_side (p := 11) (emin := -14) (by norm_num) 1 127 (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by positivity) least)).1 (by simpa using least)
  change _ < roundTo 11 (-14) m
  refine lt_of_lt_of_le ?_ side
  norm_num [FloatFormat.maxFinite, FloatFormat.fp16, FloatFormat.emax]

/-- The word keeps a special value and the sign. Otherwise its code is exact, or its last bit is set and the number is between
its neighbours, or the number is too large for binary32. -/
theorem odd_word_parts (target : Target) (high low : Word) :
    (F64.decode (high ++ low) = .nan → F32.decode (oddWord target high low) = .nan) ∧
    (∀ s, F64.decode (high ++ low) = .inf s → F32.decode (oddWord target high low) = .inf s) ∧
    (∀ s, F64.decode (high ++ low) = .finite s 0 → F32.decode (oddWord target high low) = .finite s 0) ∧
    ∀ s m, F64.decode (high ++ low) = .finite s m → 0 < m → high.getLsbD 31 = s ∧ ∃ code < 0x7f800000,
      oddWord target high low = BitVec.ofNat 32 code ||| 0x80000000 &&& high ∧
      (m < 2 ^ (128 : ℤ) ∧ (F32.codeMagnitude code = m ∨
        code % 2 = 1 ∧ F32.codeMagnitude (code - 1) < m ∧ m < F32.codeMagnitude (code + 1)) ∨
      2 ^ (128 : ℤ) ≤ m ∧ code = 0x7f7fffff) := by
  have clear : ((0x7fffffff &&& high) ++ low : Double) = (high ++ low) &&& 0x7fffffffffffffff := by
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    rw [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_append]
    have mask : (0x7fffffffffffffff : Double).getLsbD i = decide (i < 63) := by
      rw [show (0x7fffffffffffffff : Double) = BitVec.ofNat 64 (2 ^ 63 - 1) by decide, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp [inside]
    have mask' : (0x7fffffff : Word).getLsbD (i - 32) = decide (i - 32 < 31) := by
      rw [show (0x7fffffff : Word) = BitVec.ofNat 32 (2 ^ 31 - 1) by decide, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [show i - 32 < 32 by omega]
    rw [mask, BitVec.getLsbD_and, mask']
    split_ifs with lower
    · simp [show i < 63 by omega]
    · rw [Bool.and_comm]
      congr 1
      exact decide_eq_decide.mpr (by omega)
  have magnitude := double_magnitude (high ++ low)
  rw [← clear] at magnitude
  have top : (high ++ low : Double).getLsbD 63 = high.getLsbD 31 := by
    rw [BitVec.getLsbD_append, ite_eq_right (by decide)]
  have signs := F32.decode_sign (F64.oddMagnitude target ((0x7fffffff &&& high) ++ low)) high
  have special (value : F32.decode (F64.toF32 target ((0x7fffffff &&& high) ++ low)) = F64.decode ((0x7fffffff &&& high) ++ low)) :
      F64.oddMagnitude target ((0x7fffffff &&& high) ++ low) = F64.toF32 target ((0x7fffffff &&& high) ++ low) := by
    have wide := F64.double_expected.2.2.2.1 target (F64.toF32 target ((0x7fffffff &&& high) ++ low))
    rw [value] at wide
    have same : ∀ x y : Double, F64.decode x = F64.decode y → F64.less x y = false := fun x y h => by
      rw [F64.less, h]
      rcases F64.decode y with _ | (_ | _) | _ <;> simp
    rw [F64.oddMagnitude]
    simp only [same _ _ wide, same _ _ wide.symm, Bool.false_eq_true, ite_false]
    exact BitVec.or_zero.trans (BitVec.sub_zero ..)
  rw [oddWord]
  generalize ((0x7fffffff &&& high) ++ low : Double) = x at magnitude signs special
  have near := F64.double_expected.2.2.2.2 target x
  refine ⟨fun value => ?_, fun s value => ?_, fun s value => ?_, fun s m value positive => ?_⟩
  · rw [value] at magnitude
    simp only [magnitude, magnitudeValue, Exact.of, Exact.round] at near
    exact signs.1 (special (near.trans magnitude.symm) ▸ near)
  · have sign := F64.sign_of (.inl value)
    rw [value] at magnitude
    simp only [magnitude, magnitudeValue, Exact.of, Exact.round] at near
    rw [signs.2.1 (special (near.trans magnitude.symm) ▸ near), ← top, sign]
  · have sign := F64.sign_of (.inr ⟨0, value⟩)
    rw [value] at magnitude
    simp only [magnitude, magnitudeValue, Exact.of, Exact.round, F32.signed, Bool.false_eq_true, ite_false, F32.rounded, ite_true] at near
    rw [signs.2.2 0 (special (near.trans magnitude.symm) ▸ near), ← top, sign]
  · have sign := F64.sign_of (.inr ⟨m, value⟩)
    rw [value] at magnitude
    simp only [magnitudeValue] at magnitude
    refine ⟨top.symm.trans sign, ?_⟩
    rcases lt_or_ge m (2 ^ (128 : ℤ)) with range | large
    · obtain ⟨code, small, word, near⟩ := F64.odd_code target magnitude positive range
      exact ⟨code, small, by rw [word], .inl ⟨range, near⟩⟩
    · exact ⟨0x7f7fffff, by norm_num, by rw [F64.odd_large target magnitude large]; rfl, .inr ⟨large, rfl⟩⟩

/-- A number and its code round to the same number of 16 bits. -/
theorem odd_rounds {code : ℕ} {m : ℚ} (small : code < 0x7f800000) (positive : 0 < m) (some_ : 0 < F32.codeMagnitude code)
    (near : m < 2 ^ (128 : ℤ) ∧ (F32.codeMagnitude code = m ∨
        code % 2 = 1 ∧ F32.codeMagnitude (code - 1) < m ∧ m < F32.codeMagnitude (code + 1)) ∨
      2 ^ (128 : ℤ) ≤ m ∧ code = 0x7f7fffff) (s : Bool) :
    F16.roundValue (.finite s (F32.codeMagnitude code)) = F16.roundValue (.finite s m) ∧
      F32.roundBf16 (.finite s (F32.codeMagnitude code)) = F32.roundBf16 (.finite s m) := by
  rcases near with ⟨range, near⟩ | ⟨large, rfl⟩
  · have cell16 := round_cell (p := 11) (emin := -14) (by norm_num) positive some_
      (F64.odd_cell small range (by norm_num) (by norm_num) near)
    have cell8 := round_cell (p := 8) (emin := -126) (by norm_num) positive some_
      (F64.odd_cell small range (by norm_num) (by norm_num) near)
    have same16 : FloatFormat.fp16.round m = FloatFormat.fp16.round (F32.codeMagnitude code) := cell16
    have same8 : FloatFormat.bf16.round m = FloatFormat.bf16.round (F32.codeMagnitude code) := cell8
    simp only [F16.roundValue, F16.rounded, F32.roundBf16, same16, same8, and_self]
  · simp only [F16.roundValue, F16.rounded, F32.roundBf16, bf16_large _ (.inl rfl), bf16_large m (.inr large),
      f16_large _ (.inl rfl), f16_large m (.inr large), ite_true, and_self]

theorem odd_positive {code : ℕ} {m : ℚ} (positive : 0 < m)
    (near : m < 2 ^ (128 : ℤ) ∧ (F32.codeMagnitude code = m ∨
        code % 2 = 1 ∧ F32.codeMagnitude (code - 1) < m ∧ m < F32.codeMagnitude (code + 1)) ∨
      2 ^ (128 : ℤ) ≤ m ∧ code = 0x7f7fffff) : 0 < F32.codeMagnitude code := by
  have some_ (h : 0 < code) : 0 < F32.codeMagnitude code := by
    have : F32.codeMagnitude 0 < F32.codeMagnitude code := F32.codeMagnitude_mono h
    simpa [F32.codeMagnitude] using this
  rcases near with ⟨-, same | ⟨odd, -, -⟩⟩ | ⟨-, rfl⟩
  · rwa [same]
  · exact some_ (by omega)
  · exact some_ (by norm_num)

/-- Both 16-bit types round the word as they round the operand. -/
theorem odd_word (target : Target) (high low : Word) :
    F16.roundValue (F32.decode (oddWord target high low)) = F16.roundValue (F64.decode (high ++ low)) ∧
    F32.roundBf16 (F32.decode (oddWord target high low)) = F32.roundBf16 (F64.decode (high ++ low)) := by
  obtain ⟨nan, inf, zero, number⟩ := odd_word_parts target high low
  cases value : F64.decode (high ++ low) with
  | nan => rw [nan value]; exact ⟨rfl, rfl⟩
  | inf s => rw [inf s value]; exact ⟨rfl, rfl⟩
  | finite s m =>
    rcases (F64.finite_nonneg value).eq_or_lt with none_ | positive
    · subst none_
      rw [zero s value]
      exact ⟨rfl, rfl⟩
    · obtain ⟨sign, code, small, word, near⟩ := number s m value positive
      rw [word, (F32.decode_sign _ high).2.2 _ (F32.decode_code code small), sign]
      exact odd_rounds small positive (odd_positive positive near) near s

def roundOddSteps (target : Target) (temp p : Nat) : List LaneStep :=
  let magnitude : FSrc64 := ⟨.vgpr (temp + 2), false⟩
  let back : FSrc64 := ⟨.vgpr (temp + 6), false⟩
  let zero : VSrc := .scalar (.lit 0)
  let one : VSrc := .scalar (.lit 1)
  [.one (.vop1 .mov (temp + 2) (.vgpr temp)) (temp + 2) fun view => view.word temp,
    .one (.vop2 .and (temp + 3) (.scalar (.lit 0x7fffffff)) (.vgpr (temp + 1))) (temp + 3)
      fun view => 0x7fffffff &&& view.word (temp + 1),
    .one (.cvtF32F64 target false (temp + 5) magnitude) (temp + 5) fun view => F64.toF32 target (view.pair (temp + 2)),
    .two (.cvtF64F32 target false (temp + 6) (.vgpr (temp + 5))) (temp + 6) fun view => F64.ofF32 target (view.word (temp + 5)),
    .flag (.vcmpLtF64 p magnitude back) p fun view => F64.less (view.pair (temp + 2)) (view.pair (temp + 6)),
    .one (.vcndmask (temp + 4) zero one p) (temp + 4) fun view => if view.bit p then 1 else 0,
    .one (.vop2 .subU32 (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))) (temp + 5)
      fun view => view.word (temp + 5) - view.word (temp + 4),
    .flag (.vcmpLtF64 p back magnitude) p fun view => F64.less (view.pair (temp + 6)) (view.pair (temp + 2)),
    .one (.vcndmask (temp + 4) (.vgpr (temp + 4)) one p) (temp + 4) fun view => if view.bit p then 1 else view.word (temp + 4),
    .one (.vop2 .or (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))) (temp + 5)
      fun view => view.word (temp + 5) ||| view.word (temp + 4),
    .one (.vop2 .and (temp + 4) (.scalar (.lit 0x80000000)) (.vgpr (temp + 1))) (temp + 4)
      fun view => 0x80000000 &&& view.word (temp + 1),
    .one (.vop2 .or (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))) (temp + 5)
      fun view => view.word (temp + 5) ||| view.word (temp + 4)]

theorem select_valid (dst : Nat) (a b : VSrc) (p : Nat) (value : LaneView → Word)
    (reads : ∀ (r : Regs) (lane : Fin 64), value (viewOf r [p] lane) = if r.mask p lane then r.vsrc lane b else r.vsrc lane a) :
    (LaneStep.one (.vcndmask dst a b p) dst value).Valid [p] := by
  intro r next
  simp only [reads]
  rfl

theorem round_odd (target : Target) (temp p : Nat) (r : Regs) (free : p + 2 ≤ execReg) :
    ∃ r', Run (roundOdd target temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        (r'.vgpr (temp + 5))[lane] = oddWord target (r.vgpr (temp + 1))[lane] (r.vgpr temp)[lane]) ∧
      Keeps r r' ((List.range 12).map (temp + ·)) [p, p + 1] := by
  have bit (r : Regs) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]
  obtain ⟨r', run, active, -, keeps⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (roundOddSteps target temp p) (by
    simp only [roundOddSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs,
      false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_, ?_, select_valid _ _ _ _ _ (fun r lane => ?_),
      ?_, ?_, ?_⟩
    all_goals first
      | exact fun _ _ => rfl
      | (rw [bit]; rfl)) r
  refine ⟨r', run, fun lane on => ?_, keeps.mono (fun index member => ?_) (fun index member => ?_)⟩
  · refine (congrArg (fun view => view.word (temp + 5)) (active lane on)).trans ?_
    simp only [roundOddSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.add_assoc,
      Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, one_ne_zero, pair_code]
    rfl
  · simp only [roundOddSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega
  · simp only [roundOddSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.pairs,
      List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

theorem narrow_once_expected : NarrowOnceExpected := by
  intro target element dst temp p r wide free apart
  have short (short : element = .f16 ∨ element = .bf16) :
      TypedResult (roundOdd target temp p ++ storeElement target element dst (temp + 5) (temp + 6) p) r dst
        ((List.range 12).map (temp + ·)) ((List.range 4).map (p + ·))
        fun lane value => element.HoldsOnce (F64.decode (r.vsrc64 lane (.vgpr temp))) value := by
    obtain ⟨r₁, run₁, word, keeps₁⟩ := round_odd target temp p r (by omega)
    obtain ⟨r₂, value, run₂, writes₂, rounds, keeps₂⟩ := store_element target element wide dst (temp + 5) (temp + 6) p r₁ free
      (by omega) (by omega)
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp; omega)
    refine ⟨r₂, value, run₁.append run₂, fun lane => ?_, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ ?_⟩
    · rw [writes₂ lane, exec, keeps₁.1 dst (by simp; omega)]
    · have here := rounds lane
      rw [word lane on] at here
      have both := odd_word target (r.vgpr (temp + 1))[lane] (r.vgpr temp)[lane]
      rcases short with rfl | rfl
      · exact here.trans both.1
      · exact (F32.rounds_once_bf16 here).trans both.2
    · intro index member
      simp only [List.mem_append, List.mem_cons, mem_block] at member ⊢
      omega
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
      omega
  cases element with
  | f64 => exact absurd rfl wide
  | f16 => exact short (.inl rfl)
  | bf16 => exact short (.inr rfl)
  | f32 =>
    obtain ⟨r', word, run, writes, value, keeps⟩ := word_step target dst temp r
    exact ⟨r', word, run, writes, fun lane _ => value lane, keeps.mono (by simp) (by simp)⟩

end Lowering.Rows

end AMDGPU
