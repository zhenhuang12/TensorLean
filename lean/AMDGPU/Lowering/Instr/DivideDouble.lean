import AMDGPU.Lowering.Instr.DivideDoubleSpec
import AMDGPU.Lowering.Instr.LaneSteps
import AMDGPU.Lowering.Instr.Divide
import AMDGPU.Lowering.Instr.DoubleOrder
import AMDGPU.Reconstruct.Numerics.StandardModel

/-! Proof for `div.f64`. -/

namespace AMDGPU

namespace F64

open Spec.Numerics Rounding
open F32 (signed)
open Reconstruct.Numerics

theorem two_le {a b : ℤ} (h : a ≤ b) : (2 : ℚ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

theorem two_join (a b : ℤ) : (2 : ℚ) ^ a * 2 ^ b = 2 ^ (a + b) := (zpow_add₀ two_ne_zero a b).symm

theorem number_finite {bits : Double} {x : ℚ} (h : number? bits = some x) :
    ∃ s m, decode bits = .finite s m ∧ x = signed s m := by
  unfold number? at h
  split at h
  · rename_i s m value
    exact ⟨s, m, value, (Option.some.inj h).symm⟩
  · cases h

theorem number_of {bits : Double} {s : Bool} {m : ℚ} (h : decode bits = .finite s m) : number? bits = some (signed s m) := by
  simp [number?, h]

theorem format_round (x : ℚ) : format.round x = roundTo 53 (-1022) x := rfl

theorem round_relative (x : ℚ) (normal : 2 ^ (-1022 : ℤ) ≤ |x|) : |format.round x - x| ≤ 2 ^ (-53 : ℤ) * |x| := by
  rw [format_round]
  simpa only [Nat.cast_ofNat] using abs_roundTo_sub_le_normal 53 (-1022) x normal

theorem round_general (x : ℚ) : |format.round x - x| ≤ 2 ^ (-53 : ℤ) * |x| + 2 ^ (-1075 : ℤ) := by
  have error := abs_roundTo_sub_le 53 (-1022) x
  rw [show (-1022 : ℤ) - (53 : ℕ) = -1075 by norm_num] at error
  rw [format_round]
  simpa only [Nat.cast_ofNat] using error

theorem round_zero : format.round (0 : ℚ) = 0 := by
  rw [format_round]
  exact roundTo_zero 53 (-1022)

theorem round_nonneg {x : ℚ} (h : 0 ≤ x) : 0 ≤ format.round x := by
  rw [format_round]
  exact roundTo_nonneg h

theorem round_neg (x : ℚ) : format.round (-x) = -format.round x := by
  rw [format_round, format_round]
  exact roundTo_neg ..

/-- A rounded number that is not too large. -/
theorem rounded_number {x : ℚ} (size : |x| ≤ 2 ^ (1022 : ℤ)) (zero : Bool) :
    ∃ s m, rounded x zero = .finite s m ∧ signed s m = format.round x := by
  unfold rounded
  split_ifs with none large
  · refine ⟨zero, 0, rfl, ?_⟩
    rw [none, round_zero]
    cases zero <;> simp [signed]
  · exfalso
    have error := round_general x
    have triangle := abs_sub_abs_le_abs_sub (format.round x) x
    have power : (2 : ℚ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
      rw [← zpow_one_add₀ two_ne_zero]; norm_num
    have small : (2 : ℚ) ^ (-1075 : ℤ) ≤ 2 ^ (1022 : ℤ) * 2 ^ (-1 : ℤ) := by
      rw [two_join]
      exact two_le (by norm_num)
    have top : (2 : ℚ) ^ (1023 : ℤ) ≤ format.maxFinite := by
      rw [maxFinite_eq, show (1023 : ℤ) = 52 + 971 by norm_num, zpow_add₀ two_ne_zero]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have relative : (2 : ℚ) ^ (-53 : ℤ) * |x| ≤ 2 ^ (-53 : ℤ) * 2 ^ (1022 : ℤ) := by gcongr
    have pos : (0 : ℚ) < 2 ^ (1022 : ℤ) := by positivity
    rw [power] at top
    generalize (2 : ℚ) ^ (1022 : ℤ) = big at *
    generalize (2 : ℚ) ^ (-1075 : ℤ) = tiny at *
    have half : (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    have unit : (2 : ℚ) ^ (-53 : ℤ) ≤ 1 / 4 := by norm_num
    have product : (2 : ℚ) ^ (-53 : ℤ) * big ≤ 1 / 4 * big := mul_le_mul_of_nonneg_right unit pos.le
    rw [half] at small
    have above : 2 * big < |format.round x| := top.trans_lt large
    have upper := (sub_le_iff_le_add'.mp triangle).trans
      (add_le_add size (error.trans (add_le_add (relative.trans product) small)))
    exact absurd (above.trans_le upper) (not_lt.mpr (by linarith only [pos]))
  · refine ⟨_, _, rfl, ?_⟩
    have sign : x < 0 → format.round x ≤ 0 := fun negative => by
      have := round_nonneg (neg_nonneg.mpr negative.le)
      rw [round_neg] at this
      exact neg_nonneg.mp this
    by_cases negative : x < 0
    · simp [signed, negative, abs_of_nonpos (sign negative)]
    · have : 0 ≤ format.round x := round_nonneg (not_lt.mp negative)
      simp [signed, negative, abs_of_nonneg this]

theorem fma_number (target : Target) {a b c : Double} {x y z : ℚ} (ha : number? a = some x) (hb : number? b = some y)
    (hc : number? c = some z) (size : |x * y + z| ≤ 2 ^ (1022 : ℤ)) :
    number? (F64Op.fma.eval target a b c) = some (format.round (x * y + z)) := by
  obtain ⟨s, m, va, rfl⟩ := number_finite ha
  obtain ⟨t, n, vb, rfl⟩ := number_finite hb
  obtain ⟨u, k, vc, rfl⟩ := number_finite hc
  have value := double_expected.2.2.1 target a b c
  rw [va, vb, vc] at value
  obtain ⟨v, j, result, same⟩ := rounded_number size ((s ^^ t) && u)
  rw [number_of (value.trans result), same]

theorem mul_number (target : Target) {a b c : Double} {x y : ℚ} (ha : number? a = some x) (hb : number? b = some y)
    (size : |x * y| ≤ 2 ^ (1022 : ℤ)) : number? (F64Op.mul.eval target a b c) = some (format.round (x * y)) := by
  obtain ⟨s, m, va, rfl⟩ := number_finite ha
  obtain ⟨t, n, vb, rfl⟩ := number_finite hb
  have value := double_expected.2.1 target a b c
  rw [va, vb] at value
  obtain ⟨v, j, result, same⟩ := rounded_number size (s ^^ t)
  rw [number_of (value.trans result), same]

theorem negate_number {a : Double} {x : ℚ} (h : number? a = some x) : number? (a ^^^ 0x8000000000000000) = some (-x) := by
  obtain ⟨s, m, value, rfl⟩ := number_finite h
  have opposite := Lowering.Rows.double_negate a
  rw [value] at opposite
  rw [number_of opposite]
  cases s <;> simp [signed]

theorem number_one : number? 0x3ff0000000000000 = some 1 := by
  have value : decode 0x3ff0000000000000 = .finite false 1 := by
    simp [decode, exponent]
  rw [number_of value]
  rfl

/-! ### One refinement -/

/-- The relative error after `quotient + (n - d * quotient) * reciprocal`, from the error `γ` of the quotient and `β` of the
reciprocal. -/
def refinedError (β γ : ℚ) : ℚ := 2 ^ (-53 : ℤ) + 2 ^ (-50 : ℤ) * γ + 2 * (γ * β) + 2 ^ (-600 : ℤ)

/-- The two exact values that a refinement rounds. -/
theorem refinement {x y b c β γ e : ℚ} (hb : |b| ≤ β) (hc : |c| ≤ γ) (smallβ : β ≤ 2 ^ (-22 : ℤ)) (smallγ : γ ≤ 2 ^ (-22 : ℤ))
    (xLow : 2 ^ (-390 : ℤ) ≤ |x|) (yNonzero : y ≠ 0) (low : 2 ^ (-800 : ℤ) ≤ |x / y|)
    (he : e = format.round (-y * (x / y * (1 + c)) + x)) :
    |e * ((1 + b) / y) + x / y * (1 + c)| ≤ 2 * |x / y| ∧
    ∃ c', format.round (e * ((1 + b) / y) + x / y * (1 + c)) = x / y * (1 + c') ∧ |c'| ≤ refinedError β γ ∧
      ∃ v, x / y * (1 + c') = format.round (x / y * (1 + v)) ∧ |v| ≤ 2 ^ (-52 : ℤ) * γ + 2 * 2 ^ (-685 : ℤ) + γ * β := by
  have xPos : 0 < |x| := lt_of_lt_of_le (by positivity) xLow
  have xNonzero : x ≠ 0 := abs_pos.mp xPos
  have gPos : 0 < |x / y| := lt_of_lt_of_le (by positivity) low
  have gNonzero : x / y ≠ 0 := abs_pos.mp gPos
  have βNonneg : 0 ≤ β := (abs_nonneg _).trans hb
  have γNonneg : 0 ≤ γ := (abs_nonneg _).trans hc
  have exact₁ : -y * (x / y * (1 + c)) + x = -(x * c) := by field_simp; ring
  rw [exact₁] at he
  have error₁ := round_general (-(x * c))
  rw [← he, abs_neg, sub_neg_eq_add, abs_mul] at error₁
  set t := (e + x * c) / x with ht
  have eEq : e = x * (t - c) := by rw [ht]; field_simp; ring
  have tSize : |t| ≤ 2 ^ (-53 : ℤ) * γ + 2 ^ (-685 : ℤ) := by
    rw [ht, abs_div, div_le_iff₀ xPos]
    have eta : (2 : ℚ) ^ (-1075 : ℤ) ≤ 2 ^ (-685 : ℤ) * |x| := by
      calc (2 : ℚ) ^ (-1075 : ℤ) = 2 ^ (-685 : ℤ) * 2 ^ (-390 : ℤ) := by rw [two_join]; norm_num
        _ ≤ _ := by gcongr
    have first : (2 : ℚ) ^ (-53 : ℤ) * (|x| * |c|) ≤ 2 ^ (-53 : ℤ) * (|x| * γ) := by gcongr
    calc _ ≤ _ := error₁
      _ ≤ 2 ^ (-53 : ℤ) * (|x| * γ) + 2 ^ (-685 : ℤ) * |x| := add_le_add first eta
      _ = _ := by ring
  set v := t + t * b - c * b with hv
  have exact₂ : e * ((1 + b) / y) + x / y * (1 + c) = x / y * (1 + v) := by
    rw [eEq, hv]; field_simp; ring
  have tiny : (0 : ℚ) < 2 ^ (-685 : ℤ) := by positivity
  have tinier : (2 : ℚ) ^ (-685 : ℤ) ≤ 2 ^ (-600 : ℤ) * 2 ^ (-10 : ℤ) := by
    rw [two_join]; exact two_le (by norm_num)
  have last : (0 : ℚ) < 2 ^ (-600 : ℤ) := by positivity
  have lastSmall : (2 : ℚ) ^ (-600 : ℤ) ≤ 2 ^ (-10 : ℤ) := two_le (by norm_num)
  have nonneg : 0 ≤ γ * β := mul_nonneg γNonneg βNonneg
  have product : γ * β ≤ 2 ^ (-22 : ℤ) * 2 ^ (-22 : ℤ) := by gcongr
  have vSize : |v| ≤ 2 ^ (-52 : ℤ) * γ + 2 * 2 ^ (-685 : ℤ) + γ * β := by
    have tb : |t * b| ≤ (2 ^ (-53 : ℤ) * γ + 2 ^ (-685 : ℤ)) * 1 := by
      rw [abs_mul]
      exact mul_le_mul tSize (hb.trans (smallβ.trans (by norm_num))) (abs_nonneg _)
        (add_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) γNonneg) tiny.le)
    have cb : |c * b| ≤ γ * β := by rw [abs_mul]; gcongr
    have split : |v| ≤ |t| + |t * b| + |c * b| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have half : (2 : ℚ) ^ (-52 : ℤ) = 2 * 2 ^ (-53 : ℤ) := by norm_num
    rw [half]
    generalize (2 : ℚ) ^ (-685 : ℤ) = tail at *
    generalize (2 : ℚ) ^ (-53 : ℤ) = unit at *
    linarith
  have normalPower : (2 : ℚ) ^ (-1022 : ℤ) ≤ 2 ^ (-800 : ℤ) * 2 ^ (-1 : ℤ) := by
    rw [two_join]; exact two_le (by norm_num)
  have vKept := vSize
  generalize (2 : ℚ) ^ (-685 : ℤ) = tail at *
  have vSmall : |v| ≤ 1 / 4 := by
    generalize (2 : ℚ) ^ (-600 : ℤ) = end' at *
    norm_num at vSize product tinier lastSmall smallγ ⊢
    linarith
  have near := abs_le.mp vSmall
  have factor : |1 + v| ≤ 1 + |v| := by simpa using abs_add_le 1 v
  have factorLow : 1 / 2 ≤ |1 + v| := by rw [abs_of_nonneg (by linarith)]; linarith
  rw [exact₂]
  refine ⟨by rw [abs_mul]; nlinarith, format.round (x / y * (1 + v)) / (x / y) - 1, by
    rw [add_sub_cancel, mul_div_cancel₀ _ gNonzero], ?_, v, by rw [add_sub_cancel, mul_div_cancel₀ _ gNonzero], vKept⟩
  have normal : (2 : ℚ) ^ (-1022 : ℤ) ≤ |x / y * (1 + v)| := by
    rw [abs_mul]
    exact normalPower.trans (mul_le_mul low (by simpa using factorLow) (by positivity) gPos.le)
  have error₂ := round_relative _ normal
  have split : format.round (x / y * (1 + v)) / (x / y) - 1 =
      (format.round (x / y * (1 + v)) - x / y * (1 + v)) / (x / y) + v := by
    rw [sub_div, mul_div_cancel_left₀ _ gNonzero]; ring
  have first : |(format.round (x / y * (1 + v)) - x / y * (1 + v)) / (x / y)| ≤ 2 ^ (-53 : ℤ) * (1 + |v|) := by
    rw [abs_div, div_le_iff₀ gPos]
    refine error₂.trans ?_
    rw [abs_mul, mul_comm |x / y|, ← mul_assoc]
    gcongr
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add first le_rfl).trans ?_)
  unfold refinedError
  generalize (2 : ℚ) ^ (-600 : ℤ) = end' at *
  norm_num at vSize tinier ⊢
  linarith

/-! ### The operands -/

/-- The exponent field from the size of the number. -/
theorem ordinary_of {bits : Double} {s : Bool} {m : ℚ} (value : decode bits = .finite s m)
    (low : 2 ^ (-383 : ℤ) ≤ m) (high : m < 2 ^ (384 : ℤ)) : ordinary bits = true := by
  have mantissa : ((bits.extractLsb' 0 52).toNat : ℚ) < 2 ^ (52 : ℤ) := by
    exact_mod_cast (bits.extractLsb' 0 52).isLt
  simp only [decode] at value
  generalize (bits.extractLsb' 0 52).toNat = j at *
  split_ifs at value with top whole bottom
  · exfalso
    cases value
    have : (j : ℚ) * 2 ^ (-1074 : ℤ) < 2 ^ (52 : ℤ) * 2 ^ (-1074 : ℤ) := by gcongr
    rw [two_join] at this
    exact absurd (low.trans_lt this) (not_lt.mpr (two_le (by norm_num)))
  · cases value
    unfold ordinary
    rw [decide_eq_true_eq]
    constructor
    · by_contra small
      have bound : ((j : ℚ) + 2 ^ 52) * 2 ^ ((exponent bits : ℤ) - 1075) <
          2 ^ (53 : ℤ) * 2 ^ ((exponent bits : ℤ) - 1075) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [show (2 : ℚ) ^ (53 : ℤ) = 2 ^ (52 : ℤ) + 2 ^ 52 by norm_num]
        exact add_lt_add_left mantissa _
      rw [two_join] at bound
      exact absurd (low.trans_lt bound) (not_lt.mpr (two_le (by omega)))
    · by_contra large
      have bound : (2 : ℚ) ^ (52 : ℤ) * 2 ^ ((exponent bits : ℤ) - 1075) ≤
          ((j : ℚ) + 2 ^ 52) * 2 ^ ((exponent bits : ℤ) - 1075) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        norm_num
      rw [two_join] at bound
      exact absurd (bound.trans_lt high) (not_lt.mpr (two_le (by omega)))

/-- A finite code is a number of 53 bits. -/
theorem grid (bits : Double) {s : Bool} {m : ℚ} (value : decode bits = .finite s m) :
    s = bits.getLsbD 63 ∧ ∃ n : ℕ, n < 2 ^ 53 ∧ m = n * 2 ^ (max (exponent bits : ℤ) 1 - 1075) ∧
      (exponent bits ≠ 0 → 2 ^ 52 ≤ n) := by
  have mantissa := (bits.extractLsb' 0 52).isLt
  simp only [decode] at value
  split_ifs at value with top whole bottom
  · cases value
    exact ⟨rfl, (bits.extractLsb' 0 52).toNat, by omega, by rw [bottom]; norm_num, fun h => absurd bottom h⟩
  · cases value
    refine ⟨rfl, (bits.extractLsb' 0 52).toNat + 2 ^ 52, by omega, ?_, fun _ => by omega⟩
    rw [max_eq_left (by omega)]
    push_cast
    ring

theorem finite_nonneg {bits : Double} {s : Bool} {m : ℚ} (value : decode bits = .finite s m) : 0 ≤ m := by
  obtain ⟨-, n, -, rfl, -⟩ := grid bits value
  exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)

/-- Rounding keeps a number of 53 bits that is not too large. -/
theorem rounded_fits (s : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 53) (low : -1022 ≤ k)
    (fits : (n : ℚ) * 2 ^ (k - 52) ≤ format.maxFinite) :
    rounded (signed s (n * 2 ^ (k - 52))) s = .finite s (n * 2 ^ (k - 52)) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · cases s <;> simp [rounded, signed]
  generalize value : (n : ℚ) * 2 ^ (k - 52) = q
  have pos : 0 < q := by rw [← value]; positivity
  obtain ⟨m, -, significand, -⟩ := normalize (mbits := 52) (emin := -1022) pos short low (by exact_mod_cast value.symm)
  have magnitude (sign : Bool) : |signed sign q| = q := by cases sign <;> simp [signed, abs_of_pos pos]
  have fixed (x : ℚ) (abs : |x| = q) : |format.round x| = q := by
    have same : roundTo 53 (-1022) q = q := by
      refine roundTo_of_multiple (n := m) ?_
      nth_rw 1 [significand]
      have spacing : Spec.Numerics.ulp 53 (-1022) q = 2 ^ (max (Int.log 2 q) (-1022) - (52 : ℕ)) := by
        simp only [Spec.Numerics.ulp, abs_of_pos pos]
        norm_num
      rw [spacing, mul_comm, Int.cast_natCast]
    change |roundTo 53 (-1022) x| = q
    rw [abs_roundTo, abs, same]
  have range : q ≤ format.maxFinite := value ▸ fits
  have nonzero : signed s q ≠ 0 := by
    intro zero
    have := magnitude s
    rw [zero, abs_zero] at this
    exact pos.ne this
  rw [rounded, ite_eq_right nonzero, fixed _ (magnitude s), ite_eq_right (not_lt.mpr range)]
  congr 1
  cases s <;> simp [signed, pos, pos.le]

/-- Rounding keeps a number of 53 bits above the denormal range. -/
theorem rounded_grid (s : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 53) (low : -1022 ≤ k) (high : k ≤ 1000) :
    rounded (signed s (n * 2 ^ (k - 52))) s = .finite s (n * 2 ^ (k - 52)) := by
  refine rounded_fits s n k short low ?_
  rw [maxFinite_eq]
  have first : (n : ℚ) ≤ 2 ^ 53 := by exact_mod_cast short
  have second : (2 : ℚ) ^ (k - 52) ≤ 2 ^ (948 : ℤ) := two_le (by omega)
  have split : (2 : ℚ) ^ (971 : ℤ) = 2 ^ (948 : ℤ) * 2 ^ (23 : ℤ) := by rw [two_join]; norm_num
  have scale : (0 : ℚ) < 2 ^ (948 : ℤ) := by positivity
  rw [split]
  calc (n : ℚ) * 2 ^ (k - 52) ≤ 2 ^ 53 * 2 ^ (948 : ℤ) :=
        mul_le_mul first second (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_comm ((2 : ℚ) ^ (948 : ℤ)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) scale.le

theorem decode_ldexp (target : Target) (value : Double) (power : Word) :
    decode (ldexp target value power) = match decode value with
      | .nan => .nan
      | .inf s => .inf s
      | .finite s m => rounded (signed s m * 2 ^ power.toInt) s := by
  have back : (power.setWidth 64).setWidth 32 = power := by
    apply BitVec.eq_of_toNat_eq
    have := power.isLt
    simp only [BitVec.toNat_setWidth]
    omega
  simp only [ldexp, F64Op.eval, decode_withNaN, scale, back]
  cases h : decode value <;> simp only [decode_ofValue, decode_ofExact, Exact.of, Exact.round]

theorem exponent_word (bits : Double) : exponentWord (bits.extractLsb' 32 32) = BitVec.ofNat 32 (exponent bits) := by
  apply BitVec.eq_of_toNat_eq
  have small := (bits.extractLsb' 52 11).isLt
  have mask : ((1 : Word) <<< ((11 : Word).toNat % 32)) - 1 = BitVec.ofNat 32 (2 ^ 11 - 1) := by decide
  rw [exponentWord, Lowering.Ops.bfeU32, mask, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, exponent]
  rw [Nat.mod_eq_of_lt (show 2 ^ 11 - 1 < 2 ^ 32 by norm_num), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (bits.extractLsb' 52 11).toNat < 2 ^ 32 by omega)]
  have shift : (20 : Word).toNat % 32 = 20 := by decide
  simp only [shift, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem difference (a b : ℕ) (ha : a < 2048) (hb : b < 2048) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b : Word).toInt = (a : ℤ) - b := by
  have value (c : ℕ) (hc : c < 2048) : (BitVec.ofNat 32 c).toInt = c := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod_def]
    omega
  rw [BitVec.toInt_sub, value a ha, value b hb]
  simp only [Int.bmod_def]
  omega

/-- An operand in the middle of the range. -/
theorem decode_centred (target : Target) (bits : Double) :
    decode (centred target bits) = match decode bits with
      | .nan => .nan
      | .inf s => .inf s
      | .finite s m => .finite s (m * 2 ^ (1023 - exponent bits : ℤ)) := by
  have small : exponent bits < 2048 := (bits.extractLsb' 52 11).isLt
  have power : ((0x3ff : Word) - exponentWord (bits.extractLsb' 32 32)).toInt = 1023 - exponent bits := by
    have literal : (0x3ff : Word) = BitVec.ofNat 32 1023 := rfl
    rw [exponent_word, literal, difference 1023 _ (by norm_num) small, Nat.cast_ofNat]
  rw [centred, decode_ldexp, power]
  cases value : decode bits with
  | nan => rfl
  | inf => rfl
  | finite s m =>
    obtain ⟨-, n, short, rfl, -⟩ := grid bits value
    simp only
    have same : (n : ℚ) * 2 ^ (max (exponent bits : ℤ) 1 - 1075) * 2 ^ (1023 - exponent bits : ℤ) =
        n * 2 ^ ((max (exponent bits : ℤ) 1 - exponent bits) - 52) := by
      rw [mul_assoc, two_join, show max (exponent bits : ℤ) 1 - 1075 + (1023 - exponent bits) =
        max (exponent bits : ℤ) 1 - exponent bits - 52 by omega]
    have move : signed s (n * 2 ^ (max (exponent bits : ℤ) 1 - 1075)) * 2 ^ (1023 - exponent bits : ℤ) =
        signed s (n * 2 ^ ((max (exponent bits : ℤ) 1 - exponent bits) - 52)) := by
      rw [← same]
      cases s <;> simp [signed]
    rw [move, rounded_grid s n _ short.le (by omega) (by omega), same]

theorem centred_size {bits : Double} {s : Bool} {m : ℚ} (value : decode bits = .finite s m) (nonzero : m ≠ 0) :
    2 ^ (-51 : ℤ) ≤ m * 2 ^ (1023 - exponent bits : ℤ) ∧ m * 2 ^ (1023 - exponent bits : ℤ) < 2 ^ (1 : ℤ) := by
  obtain ⟨-, n, short, rfl, normal⟩ := grid bits value
  rw [mul_assoc, ← zpow_add₀ two_ne_zero]
  have positive : 0 < n := Nat.pos_of_ne_zero fun zero => nonzero (by simp [zero])
  have top : (n : ℚ) < 2 ^ (53 : ℤ) := by exact_mod_cast short
  by_cases denormal : exponent bits = 0
  · have power : max (exponent bits : ℤ) 1 - 1075 + (1023 - exponent bits) = -51 := by omega
    rw [power]
    have small : n < 2 ^ 52 := by
      have mantissa := (bits.extractLsb' 0 52).isLt
      simp only [decode, denormal] at value
      generalize (bits.extractLsb' 0 52).toNat = j at value mantissa
      norm_num at value
      have : n = j := by exact_mod_cast value.2.symm
      omega
    have first : (1 : ℚ) ≤ n := by exact_mod_cast positive
    have second : (n : ℚ) < 2 ^ 52 := by exact_mod_cast small
    rw [show (2 : ℚ) ^ (-51 : ℤ) = 1 / 2 ^ 51 by norm_num, zpow_one, mul_one_div, le_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    norm_num only at second ⊢
    exact ⟨first, second⟩
  · have bottom : (2 : ℚ) ^ (52 : ℤ) ≤ n := by exact_mod_cast normal denormal
    rw [show max (exponent bits : ℤ) 1 - 1075 + (1023 - exponent bits) = -52 by omega]
    rw [show (2 : ℚ) ^ (-52 : ℤ) = 1 / 2 ^ (52 : ℤ) by norm_num, zpow_one, mul_one_div, le_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    refine ⟨le_trans (by norm_num) bottom, top.trans_le (by norm_num)⟩

/-! ### The last step of the sequence -/

theorem sign_of {bits : Double} {s : Bool} (h : decode bits = .inf s ∨ ∃ m, decode bits = .finite s m) :
    bits.getLsbD 63 = s := by
  simp only [decode] at h
  split_ifs at h <;> simp_all

theorem fixup_special (target : Target) (value d n : Double) (q : Value)
    (special : F32.specialQuotient (decode n) (decode d) = some q) :
    decode (F64Op.divFixup.eval target value d n) = q := by
  simp only [F64Op.eval, divFixup?]
  cases hd : decode d with
  | nan => cases hn : decode n <;> simp_all [F32.specialQuotient, decode_withNaN, decode_canonicalNaN]
  | inf t =>
    have signD := sign_of (.inl hd)
    cases hn : decode n with
    | nan => simp_all [F32.specialQuotient, decode_withNaN, decode_canonicalNaN]
    | inf s => simp_all [F32.specialQuotient, decode_withNaN, decode_canonicalNaN]
    | finite s m =>
      have signN := sign_of (.inr ⟨m, hn⟩)
      simp_all [F32.specialQuotient, decode_withNaN, decode_encode_zero, Bool.xor_comm]
  | finite t k =>
    have signD := sign_of (.inr ⟨k, hd⟩)
    cases hn : decode n with
    | nan => simp_all [F32.specialQuotient, decode_withNaN, decode_canonicalNaN]
    | inf s =>
      have signN := sign_of (.inl hn)
      simp_all [F32.specialQuotient, decode_withNaN, decode_infinity, Bool.xor_comm]
    | finite s m =>
      have signN := sign_of (.inr ⟨m, hn⟩)
      rw [hn, hd] at special
      simp only [F32.specialQuotient] at special
      by_cases kz : k = 0 <;> by_cases mz : m = 0 <;>
        simp_all [decode_withNaN, decode_canonicalNaN, decode_infinity, decode_encode_zero, Bool.xor_comm]

theorem or_disjoint (x y : Double) (h : x &&& y = 0) : x ||| y = y ^^^ x := by
  ext i hi
  have := congrArg (fun z : Double => z.getLsbD i) h
  simp only [BitVec.getLsbD_and] at this
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

/-- The sign of the operands on the magnitude of the quotient. -/
theorem fixup_number (target : Target) {value d n : Double} {s t u : Bool} {m k w : ℚ} (hn : decode n = .finite s m)
    (hd : decode d = .finite t k) (hv : decode value = .finite u w) (mz : m ≠ 0) (kz : k ≠ 0)
    (on : ordinary n = true) (od : ordinary d = true) :
    decode (F64Op.divFixup.eval target value d n) = .finite (s ^^ t) w := by
  have signD := sign_of (.inr ⟨k, hd⟩)
  have signN := sign_of (.inr ⟨m, hn⟩)
  have magnitude := Lowering.Rows.double_magnitude value
  rw [hv] at magnitude
  have negative := Lowering.Rows.double_negate (value &&& 0x7fffffffffffffff)
  rw [magnitude] at negative
  have join : (0x8000000000000000 : Double) ||| value &&& 0x7fffffffffffffff =
      (value &&& 0x7fffffffffffffff) ^^^ 0x8000000000000000 := by
    refine or_disjoint _ _ ?_
    rw [BitVec.and_comm, BitVec.and_assoc, show (0x7fffffffffffffff : Double) &&& 0x8000000000000000 = 0 by decide,
      show ∀ code : Double, code &&& 0 = 0 from fun _ => BitVec.and_zero]
  have none (code : Double) : (0 : Double) ||| code = code := BitVec.zero_or
  simp only [F64Op.eval, divFixup?, hn, hd, hv, mz, kz, on, od, signD, signN, ite_false, ne_eq, reduceCtorEq,
    not_false_eq_true, decide_true, Bool.and_self, ite_true, decode_withNaN]
  cases s <;> cases t <;> simp only [Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, none, join]
  · exact magnitude
  · exact negative
  · exact negative
  · exact magnitude

/-! ### The sequence -/

theorem divScale_ordinary (target : Target) {value d n : Double} (operand : value = d ∨ value = n) (od : ordinary d = true)
    (on : ordinary n = true) : divScale target value d n = (value, false) := by
  simp only [divScale, operand, od, on, and_self, ite_true]

/-- `V_DIV_FMAS_F64` without the bit of `VCC`. -/
theorem fmas_number (target : Target) {a b c : Double} {r : ℚ} (value : number? (F64Op.fma.eval target a b c) = some r)
    (normal : 2 ^ (-1022 : ℤ) ≤ |r|) : (F64Op.divFmas false).eval target a b c = F64Op.fma.eval target a b c := by
  obtain ⟨s, m, code, rfl⟩ := number_finite value
  have finite : decode (fma a b c) = .finite s m := by rw [← code]; exact (decode_withNaN ..).symm
  have mNonneg : 0 ≤ m := finite_nonneg finite
  have size : |signed s m| = m := by cases s <;> simp [signed, abs_of_nonneg mNonneg]
  rw [size] at normal
  have positive : exponent (fma a b c) ≠ 0 := by
    intro denormal
    have mantissa : (((fma a b c).extractLsb' 0 52).toNat : ℚ) < 2 ^ (52 : ℤ) := by
      exact_mod_cast ((fma a b c).extractLsb' 0 52).isLt
    simp only [decode, denormal] at finite
    generalize ((fma a b c).extractLsb' 0 52).toNat = j at finite mantissa
    rw [ite_eq_right (by norm_num)] at finite
    simp only [ite_true] at finite
    cases finite
    have : (j : ℚ) * 2 ^ (-1074 : ℤ) < 2 ^ (52 : ℤ) * 2 ^ (-1074 : ℤ) := mul_lt_mul_of_pos_right mantissa (by positivity)
    rw [two_join] at this
    exact absurd (normal.trans_lt this) (not_lt.mpr (two_le (by norm_num)))
  simp only [F64Op.eval, positive, false_and, or_false, Bool.false_eq_true, ite_false]
  rw [withNaN, withNaN, ite_eq_right (by rw [finite]; simp), ite_eq_right (by rw [finite]; simp)]

/-- The estimate of the device as a relative error. -/
theorem estimate_number (target : Target) (accurate : ApproximateDouble (device target)) {d : Double} {y : ℚ}
    (hd : number? d = some y) (low : 2 ^ (-1022 : ℤ) ≤ |y|) (high : |y| ≤ 2 ^ (1022 : ℤ)) :
    ∃ b, number? ((device target).recip64 d) = some ((1 + b) / y) ∧ |b| ≤ 2 ^ (-23 : ℤ) := by
  obtain ⟨t, k, value, rfl⟩ := number_finite hd
  have kNonneg : 0 ≤ k := finite_nonneg value
  have size : |signed t k| = k := by cases t <;> simp [signed, abs_of_nonneg kNonneg]
  rw [size] at low high
  have kPos : 0 < k := lt_of_lt_of_le (by positivity) low
  have yPos : 0 < |signed t k| := by rw [size]; exact kPos
  have yNonzero : signed t k ≠ 0 := abs_pos.mp yPos
  obtain ⟨s, m, result, error⟩ := accurate.rcp d t k value low high
  generalize signed t k = y at *
  have inverse : 0 < |1 / y| := by rw [abs_div, abs_one]; positivity
  have log := (two_zpow_le_iff inverse _).mpr le_rfl
  have error : |signed s m - 1 / y| ≤ 2 ^ (-23 : ℤ) * |1 / y| := by
    refine error.trans ?_
    rw [sub_eq_add_neg, ← two_join, show (2 : ℚ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num,
      show (2 : ℚ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]
    linarith
  refine ⟨signed s m * y - 1, by
    rw [number_of result, add_sub_cancel, mul_div_cancel_right₀ _ yNonzero], ?_⟩
  have eq : signed s m * y - 1 = (signed s m - 1 / y) * y := by field_simp
  have one : |1 / y| * |y| = 1 := by rw [← abs_mul, one_div_mul_cancel yNonzero, abs_one]
  rw [eq, abs_mul]
  calc _ ≤ 2 ^ (-23 : ℤ) * |1 / y| * |y| := by gcongr
    _ = 2 ^ (-23 : ℤ) := by rw [mul_assoc, one, mul_one]

/-- One refinement in the codes. -/
theorem refine_number (target : Target) {n d quotient reciprocal : Double} {x y b c β γ : ℚ} (hn : number? n = some x)
    (hd : number? d = some y) (hq : number? quotient = some (x / y * (1 + c))) (hr : number? reciprocal = some ((1 + b) / y))
    (hb : |b| ≤ β) (hc : |c| ≤ γ) (smallβ : β ≤ 2 ^ (-22 : ℤ)) (smallγ : γ ≤ 2 ^ (-22 : ℤ)) (xLow : 2 ^ (-390 : ℤ) ≤ |x|)
    (xHigh : |x| ≤ 2 ^ (390 : ℤ)) (yNonzero : y ≠ 0) (low : 2 ^ (-800 : ℤ) ≤ |x / y|) (high : |x / y| ≤ 2 ^ (800 : ℤ)) :
    ∃ c', number? (F64Op.fma.eval target (F64Op.fma.eval target (d ^^^ 0x8000000000000000) quotient n) reciprocal quotient) =
      some (x / y * (1 + c')) ∧ |c'| ≤ refinedError β γ ∧
      ∃ v, x / y * (1 + c') = format.round (x / y * (1 + v)) ∧ |v| ≤ 2 ^ (-52 : ℤ) * γ + 2 * 2 ^ (-685 : ℤ) + γ * β := by
  have exact₁ : -y * (x / y * (1 + c)) + x = -(x * c) := by field_simp; ring
  have inner := fma_number target (negate_number hd) hq hn (by
    rw [exact₁, abs_neg, abs_mul]
    calc |x| * |c| ≤ 2 ^ (390 : ℤ) * 2 ^ (0 : ℤ) := by
          refine mul_le_mul xHigh (hc.trans (smallγ.trans (two_le (by norm_num)))) (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [two_join]; exact two_le (by norm_num))
  obtain ⟨size, c', result, error, last⟩ := refinement hb hc smallβ smallγ xLow yNonzero low rfl
  have outer := fma_number target inner hr hq (size.trans (by
    calc 2 * |x / y| ≤ 2 ^ (1 : ℤ) * 2 ^ (800 : ℤ) := by rw [zpow_one]; gcongr
      _ ≤ _ := by rw [two_join]; exact two_le (by norm_num)))
  exact ⟨c', outer.trans (congrArg some result), error, last⟩

theorem sequence_number (target : Target) {estimate : Double → Double} {n d : Double} {s t : Bool} {m k : ℚ}
    (near : ∃ b, number? (estimate d) = some ((1 + b) / signed t k) ∧ |b| ≤ 2 ^ (-23 : ℤ))
    (hn : decode n = .finite s m) (hd : decode d = .finite t k) (mLow : 2 ^ (-51 : ℤ) ≤ m) (mHigh : m < 2 ^ (1 : ℤ))
    (kLow : 2 ^ (-51 : ℤ) ≤ k) (kHigh : k < 2 ^ (1 : ℤ)) :
    ∃ c, decode (divisionFrom target estimate n d) = .finite (s ^^ t) (m / k * (1 + c)) ∧ |c| ≤ divisionUnit ∧
      ∃ v, m / k * (1 + c) = format.round (m / k * (1 + v)) ∧ |v| ≤ 2 ^ (-100 : ℤ) := by
  have mPos : 0 < m := lt_of_lt_of_le (by positivity) mLow
  have kPos : 0 < k := lt_of_lt_of_le (by positivity) kLow
  have on := ordinary_of hn ((two_le (by norm_num)).trans mLow) (mHigh.trans_le (two_le (by norm_num)))
  have od := ordinary_of hd ((two_le (by norm_num)).trans kLow) (kHigh.trans_le (two_le (by norm_num)))
  have xSize : |signed s m| = m := by cases s <;> simp [signed, abs_of_pos mPos]
  have ySize : |signed t k| = k := by cases t <;> simp [signed, abs_of_pos kPos]
  have nn := number_of hn
  have nd := number_of hd
  have yNonzero : signed t k ≠ 0 := abs_pos.mp (by rw [ySize]; exact kPos)
  have xNonzero : signed s m ≠ 0 := abs_pos.mp (by rw [xSize]; exact mPos)
  have quotientLow : (2 : ℚ) ^ (-60 : ℤ) ≤ m / k := by
    rw [le_div_iff₀ kPos]
    calc (2 : ℚ) ^ (-60 : ℤ) * k ≤ 2 ^ (-60 : ℤ) * 2 ^ (1 : ℤ) := by gcongr
      _ ≤ 2 ^ (-51 : ℤ) := by rw [two_join]; exact two_le (by norm_num)
      _ ≤ m := mLow
  have quotientHigh : m / k ≤ 2 ^ (60 : ℤ) := by
    rw [div_le_iff₀ kPos]
    calc m ≤ 2 ^ (1 : ℤ) := mHigh.le
      _ ≤ 2 ^ (60 : ℤ) * 2 ^ (-51 : ℤ) := by rw [two_join]; exact two_le (by norm_num)
      _ ≤ _ := by gcongr
  have inverseLow : (2 : ℚ) ^ (-60 : ℤ) ≤ 1 / k := by
    rw [le_div_iff₀ kPos]
    calc (2 : ℚ) ^ (-60 : ℤ) * k ≤ 2 ^ (-60 : ℤ) * 2 ^ (1 : ℤ) := by gcongr
      _ ≤ 1 := by rw [two_join]; norm_num
  have inverseHigh : 1 / k ≤ 2 ^ (60 : ℤ) := by
    rw [div_le_iff₀ kPos]
    calc (1 : ℚ) ≤ 2 ^ (60 : ℤ) * 2 ^ (-51 : ℤ) := by rw [two_join]; norm_num
      _ ≤ _ := by gcongr
  obtain ⟨b₀, h₀, size₀⟩ := near
  simp only [divisionFrom, divScale_ordinary target (.inl rfl) od on, divScale_ordinary target (.inr rfl) od on]
  generalize signed s m = x at *
  generalize signed t k = y at *
  have ratio : |x / y| = m / k := by rw [abs_div, xSize, ySize]
  have inverse : |1 / y| = 1 / k := by rw [abs_div, abs_one, ySize]
  have move (b : ℚ) : (1 + b) / y = 1 / y * (1 + b) := by ring
  have one : |(1 : ℚ)| = 2 ^ (0 : ℤ) := by simp
  have wideLow : (2 : ℚ) ^ (-800 : ℤ) ≤ 2 ^ (-60 : ℤ) := two_le (by norm_num)
  have wideHigh : (2 : ℚ) ^ (60 : ℤ) ≤ 2 ^ (800 : ℤ) := two_le (by norm_num)
  have tail : (2 : ℚ) ^ (-600 : ℤ) ≤ 2 ^ (-110 : ℤ) := two_le (by norm_num)
  -- two refinements of the reciprocal
  obtain ⟨b₁, h₁, size₁, -⟩ := refine_number target number_one nd (h₀.trans (congrArg some (move b₀))) h₀ size₀ size₀
    (two_le (by norm_num)) (two_le (by norm_num)) (by rw [one]; exact two_le (by norm_num))
    (by rw [one]; exact two_le (by norm_num)) yNonzero (by rw [inverse]; exact wideLow.trans inverseLow)
    (by rw [inverse]; exact inverseHigh.trans wideHigh)
  have size₁ : |b₁| ≤ 2 ^ (-44 : ℤ) := by
    refine size₁.trans ?_
    unfold refinedError
    generalize (2 : ℚ) ^ (-600 : ℤ) = small at *
    norm_num at tail ⊢
    linarith
  obtain ⟨b₂, h₂, size₂, -⟩ := refine_number target number_one nd h₁ (h₁.trans (congrArg some (move b₁).symm)) size₁ size₁
    (two_le (by norm_num)) (two_le (by norm_num)) (by rw [one]; exact two_le (by norm_num))
    (by rw [one]; exact two_le (by norm_num)) yNonzero (by rw [inverse]; exact wideLow.trans inverseLow)
    (by rw [inverse]; exact inverseHigh.trans wideHigh)
  have size₂ : |b₂| ≤ 2 ^ (-52 : ℤ) := by
    refine size₂.trans ?_
    unfold refinedError
    generalize (2 : ℚ) ^ (-600 : ℤ) = small at *
    norm_num at tail ⊢
    linarith
  rw [← move b₂] at h₂
  generalize F64Op.fma.eval target (F64Op.fma.eval target (d ^^^ 0x8000000000000000) _ 0x3ff0000000000000) _ _ = reciprocal
    at h₂ ⊢
  -- the first quotient
  have gPos : 0 < |x / y| := by rw [ratio]; exact lt_of_lt_of_le (by positivity) quotientLow
  have gNonzero : x / y ≠ 0 := abs_pos.mp gPos
  have product : x * ((1 + b₂) / y) = x / y * (1 + b₂) := by ring
  have near := abs_le.mp (size₂.trans (show (2 : ℚ) ^ (-52 : ℤ) ≤ 1 / 4 by norm_num))
  have factor : |1 + b₂| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have factorLow : (2 : ℚ) ^ (-1 : ℤ) ≤ |1 + b₂| := by
    rw [abs_of_nonneg (by linarith), show (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith
  have h₃ := mul_number target (c := 0) nn h₂ (by
    rw [product, abs_mul, ratio]
    calc m / k * |1 + b₂| ≤ 2 ^ (60 : ℤ) * 2 ^ (1 : ℤ) := by
          rw [zpow_one]; exact mul_le_mul quotientHigh factor (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [two_join]; exact two_le (by norm_num))
  have error₃ := round_relative (x * ((1 + b₂) / y)) (by
    rw [product, abs_mul, ratio]
    calc (2 : ℚ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) * 2 ^ (-1 : ℤ) := by rw [two_join]; exact two_le (by norm_num)
      _ ≤ _ := mul_le_mul quotientLow factorLow (by positivity) (by positivity))
  rw [product] at h₃ error₃
  set q := format.round (x / y * (1 + b₂))
  have h₃ : number? (F64Op.mul.eval target n reciprocal 0) = some (x / y * (1 + (q / (x / y) - 1))) := by
    rw [h₃, add_sub_cancel, mul_div_cancel₀ _ gNonzero]
  have size₃ : |q / (x / y) - 1| ≤ 2 ^ (-51 : ℤ) := by
    have split : q / (x / y) - 1 = (q - x / y * (1 + b₂)) / (x / y) + b₂ := by
      rw [sub_div, mul_div_cancel_left₀ _ gNonzero]; ring
    have first : |(q - x / y * (1 + b₂)) / (x / y)| ≤ 2 ^ (-53 : ℤ) * 2 := by
      rw [abs_div, div_le_iff₀ gPos]
      refine error₃.trans ?_
      rw [abs_mul, mul_comm |x / y|, ← mul_assoc]
      gcongr
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add first size₂).trans ?_)
    norm_num
  -- its refinement
  obtain ⟨c, h₄, size₄, v, rounds, vSize⟩ := refine_number target nn nd h₃ h₂ size₂ size₃ (two_le (by norm_num)) (two_le (by norm_num))
    (by rw [xSize]; exact (two_le (by norm_num)).trans mLow) (by rw [xSize]; exact mHigh.le.trans (two_le (by norm_num)))
    yNonzero (by rw [ratio]; exact wideLow.trans quotientLow) (by rw [ratio]; exact quotientHigh.trans wideHigh)
  have size₄ : |c| ≤ divisionUnit := by
    refine size₄.trans ?_
    unfold refinedError divisionUnit
    generalize (2 : ℚ) ^ (-600 : ℤ) = small at *
    norm_num at tail ⊢
    linarith
  have cNear := abs_le.mp (size₄.trans (show divisionUnit ≤ 1 / 4 by norm_num [divisionUnit]))
  have cPos : 0 < 1 + c := by linarith
  have resultSize : |x / y * (1 + c)| = m / k * (1 + c) := by rw [abs_mul, ratio, abs_of_pos cPos]
  rw [fmas_number target h₄ (by
    rw [resultSize]
    calc (2 : ℚ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) * 2 ^ (-1 : ℤ) := by rw [two_join]; exact two_le (by norm_num)
      _ ≤ _ := mul_le_mul quotientLow (by rw [show (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith) (by positivity)
        (by positivity))]
  obtain ⟨u, w, code, same⟩ := number_finite h₄
  have wNonneg : 0 ≤ w := finite_nonneg code
  have wSize : |signed u w| = w := by cases u <;> simp [signed, abs_of_nonneg wNonneg]
  have vSize : |v| ≤ 2 ^ (-100 : ℤ) := by
    refine vSize.trans ?_
    have tail : (2 : ℚ) ^ (-685 : ℤ) ≤ 2 ^ (-110 : ℤ) := two_le (by norm_num)
    generalize (2 : ℚ) ^ (-685 : ℤ) = small at *
    norm_num at tail ⊢
    linarith
  have vPos : 0 < 1 + v := by
    have := abs_le.mp (vSize.trans (show (2 : ℚ) ^ (-100 : ℤ) ≤ 1 / 4 by norm_num))
    linarith
  refine ⟨c, ?_, size₄, v, ?_, vSize⟩
  swap
  · rw [← resultSize, rounds, format_round, format_round, abs_roundTo, abs_mul, ratio, abs_of_pos vPos]
  rw [fixup_number target hn hd code mPos.ne' kPos.ne' on od, ← wSize, ← same, resultSize]

theorem quotient_expected : QuotientExpected := by
  intro target x y
  constructor
  · intro q special
    have centredSpecial : F32.specialQuotient (decode (centred target x)) (decode (centred target y)) = some q := by
      have scale (e : ℤ) : (2 : ℚ) ^ e ≠ 0 := (zpow_pos (by norm_num) _).ne'
      rw [decode_centred, decode_centred]
      cases hx : decode x <;> cases hy : decode y <;> simp_all [F32.specialQuotient]
    have value : decode (divisionSequence target (centred target x) (centred target y)) = q := by
      unfold divisionSequence divisionFrom
      exact fixup_special target _ _ _ q centredSpecial
    rw [quotient, decode_ldexp, value]
    cases q with
    | nan => rfl
    | inf => rfl
    | finite s m =>
      have zero : m = 0 := by
        cases hx : decode x <;> cases hy : decode y <;> simp only [hx, hy, F32.specialQuotient] at special <;>
          first | (split_ifs at special <;> simp_all) | simp_all
      subst zero
      cases s <;> simp [signed, rounded]
  · intro accurate s t m n hx hy mz nz exact
    obtain ⟨xLow, xHigh⟩ := centred_size hx mz
    obtain ⟨yLow, yHigh⟩ := centred_size hy nz
    have cx : decode (centred target x) = .finite s (m * 2 ^ (1023 - exponent x : ℤ)) := by rw [decode_centred, hx]
    have cy : decode (centred target y) = .finite t (n * 2 ^ (1023 - exponent y : ℤ)) := by rw [decode_centred, hy]
    have centredSize : |signed t (n * 2 ^ (1023 - exponent y : ℤ))| = n * 2 ^ (1023 - exponent y : ℤ) := by
      have positive := lt_of_lt_of_le (by positivity) yLow
      cases t <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false, abs_neg, abs_of_pos positive]
    obtain ⟨c, value, size, -⟩ := sequence_number target (estimate_number target accurate (number_of cy)
      (by rw [centredSize]; exact (two_le (by norm_num)).trans yLow) (by rw [centredSize]; exact yHigh.le.trans (two_le (by norm_num))))
      cx cy xLow xHigh yLow yHigh
    change decode (divisionSequence target (centred target x) (centred target y)) = _ at value
    have ex : exponent x < 2048 := (x.extractLsb' 52 11).isLt
    have ey : exponent y < 2048 := (y.extractLsb' 52 11).isLt
    have cPos : 0 < 1 + c := by
      have := abs_le.mp (size.trans (show divisionUnit ≤ 1 / 4 by norm_num [divisionUnit]))
      linarith
    have exactNonzero : exact ≠ 0 := by
      have sign (s : Bool) (m : ℚ) (h : m ≠ 0) : signed s m ≠ 0 := by cases s <;> simpa [signed] using h
      exact div_ne_zero (sign s m mz) (sign t n nz)
    refine ⟨exact * (1 + c), ?_, ?_⟩
    · rw [show exact * (1 + c) - exact = c * exact by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right size (abs_nonneg _)
    · have scale : m * 2 ^ (1023 - exponent x : ℤ) / (n * 2 ^ (1023 - exponent y : ℤ)) * (1 + c) * 2 ^ ((exponent x : ℤ) - exponent y) =
          m / n * (1 + c) := by
        have powers : (2 : ℚ) ^ (1023 - exponent x : ℤ) * 2 ^ ((exponent x : ℤ) - exponent y) = 2 ^ (1023 - exponent y : ℤ) := by
          rw [two_join]; congr 1; ring
        have positive : (0 : ℚ) < 2 ^ (1023 - exponent y : ℤ) := by positivity
        calc _ = m * (2 ^ (1023 - exponent x : ℤ) * 2 ^ ((exponent x : ℤ) - exponent y)) / (n * 2 ^ (1023 - exponent y : ℤ)) *
              (1 + c) := by ring
          _ = _ := by rw [powers, mul_div_mul_right _ _ positive.ne']
      have signs : signed (s ^^ t) (m * 2 ^ (1023 - exponent x : ℤ) / (n * 2 ^ (1023 - exponent y : ℤ)) * (1 + c)) *
          2 ^ ((exponent x : ℤ) - exponent y) = exact * (1 + c) := by
        have pull (w p : ℚ) : signed (s ^^ t) w * p = signed (s ^^ t) (w * p) := by cases s <;> cases t <;> simp [signed]
        rw [pull, scale]
        simp only [exact]
        cases s <;> cases t <;> simp [signed, neg_div, div_neg, neg_mul]
      rw [quotient, decode_ldexp, value, exponent_word, exponent_word, difference _ _ ex ey]
      simp only [signs]
      have nonzero : exact * (1 + c) ≠ 0 := mul_ne_zero exactNonzero cPos.ne'
      simp only [rounded, nonzero, ite_false]

end F64

namespace Lowering.Rows

/-- The instructions of `divideDouble` with what each computes. -/
def divideSteps (target : Target) (dst a b temp p : Nat) : List LaneStep :=
  [.one (.vop3 .bfeU32 temp (.vgpr (a + 1)) (.scalar (.lit 20)) (.scalar (.lit 11))) temp
      fun view => F64.exponentWord (view.word (a + 1)),
    .one (.vop3 .bfeU32 (temp + 1) (.vgpr (b + 1)) (.scalar (.lit 20)) (.scalar (.lit 11))) (temp + 1)
      fun view => F64.exponentWord (view.word (b + 1)),
    .one (.vop2 .subU32 (temp + 2) (.scalar (.lit 0x3ff)) (.vgpr temp)) (temp + 2) fun view => 0x3ff - view.word temp,
    .one (.vop2 .subU32 (temp + 3) (.scalar (.lit 0x3ff)) (.vgpr (temp + 1))) (temp + 3)
      fun view => 0x3ff - view.word (temp + 1),
    .two (.f64Ldexp target (temp + 4) ⟨.vgpr a, false⟩ (.vgpr (temp + 2))) (temp + 4)
      fun view => F64.ldexp target (view.pair a) (view.word (temp + 2)),
    .two (.f64Ldexp target (temp + 6) ⟨.vgpr b, false⟩ (.vgpr (temp + 3))) (temp + 6)
      fun view => F64.ldexp target (view.pair b) (view.word (temp + 3)),
    .both (.f64Scale target (temp + 8) p ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 4), false⟩)
      (temp + 8) p
      fun view => F64.divScale target (view.pair (temp + 6)) (view.pair (temp + 6)) (view.pair (temp + 4)),
    .two (.f64 target .rcp (temp + 10) ⟨.vgpr (temp + 8), false⟩ ⟨.scalar (.lit 0), false⟩ ⟨.scalar (.lit 0), false⟩) (temp + 10)
      fun view => (device target).recip64 (view.pair (temp + 8)),
    .two (.f64 target .fma (temp + 14) ⟨.vgpr (temp + 8), true⟩ ⟨.vgpr (temp + 10), false⟩ ⟨.scalar (.lit 0x3ff0000000000000), false⟩) (temp + 14)
      fun view => F64Op.fma.eval target (view.pair (temp + 8) ^^^ 0x8000000000000000) (view.pair (temp + 10)) 0x3ff0000000000000,
    .two (.f64 target .fma (temp + 10) ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 10), false⟩ ⟨.vgpr (temp + 10), false⟩) (temp + 10)
      fun view => F64Op.fma.eval target (view.pair (temp + 14)) (view.pair (temp + 10)) (view.pair (temp + 10)),
    .two (.f64 target .fma (temp + 14) ⟨.vgpr (temp + 8), true⟩ ⟨.vgpr (temp + 10), false⟩ ⟨.scalar (.lit 0x3ff0000000000000), false⟩) (temp + 14)
      fun view => F64Op.fma.eval target (view.pair (temp + 8) ^^^ 0x8000000000000000) (view.pair (temp + 10)) 0x3ff0000000000000,
    .two (.f64 target .fma (temp + 10) ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 10), false⟩ ⟨.vgpr (temp + 10), false⟩) (temp + 10)
      fun view => F64Op.fma.eval target (view.pair (temp + 14)) (view.pair (temp + 10)) (view.pair (temp + 10)),
    .both (.f64Scale target (temp + 12) vccReg ⟨.vgpr (temp + 4), false⟩ ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 4), false⟩)
      (temp + 12) vccReg
      fun view => F64.divScale target (view.pair (temp + 4)) (view.pair (temp + 6)) (view.pair (temp + 4)),
    .two (.f64 target .mul (temp + 16) ⟨.vgpr (temp + 12), false⟩ ⟨.vgpr (temp + 10), false⟩ ⟨.scalar (.lit 0), false⟩) (temp + 16)
      fun view => F64Op.mul.eval target (view.pair (temp + 12)) (view.pair (temp + 10)) 0,
    .two (.f64 target .fma (temp + 14) ⟨.vgpr (temp + 8), true⟩ ⟨.vgpr (temp + 16), false⟩ ⟨.vgpr (temp + 12), false⟩) (temp + 14)
      fun view => F64Op.fma.eval target (view.pair (temp + 8) ^^^ 0x8000000000000000) (view.pair (temp + 16)) (view.pair (temp + 12)),
    .two (.f64Fmas target (temp + 14) ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 10), false⟩ ⟨.vgpr (temp + 16), false⟩) (temp + 14)
      fun view => (F64Op.divFmas (view.bit vccReg)).eval target (view.pair (temp + 14)) (view.pair (temp + 10)) (view.pair (temp + 16)),
    .two (.f64 target .divFixup (temp + 14) ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 4), false⟩) (temp + 14)
      fun view => F64Op.divFixup.eval target (view.pair (temp + 14)) (view.pair (temp + 6)) (view.pair (temp + 4)),
    .one (.vop2 .subU32 temp (.vgpr temp) (.vgpr (temp + 1))) temp fun view => view.word temp - view.word (temp + 1),
    .two (.f64Ldexp target dst ⟨.vgpr (temp + 14), false⟩ (.vgpr temp)) (dst)
      fun view => F64.ldexp target (view.pair (temp + 14)) (view.word temp)]

/-- `V_DIV_FMAS_F64` reads `VCC`. -/
theorem fmas_valid (target : Target) (flags : List Nat) (known : vccReg ∈ flags) (dst a b c : Nat) :
    (LaneStep.two (.f64Fmas target dst ⟨.vgpr a, false⟩ ⟨.vgpr b, false⟩ ⟨.vgpr c, false⟩) dst fun view =>
      (F64Op.divFmas (view.bit vccReg)).eval target (view.pair a) (view.pair b) (view.pair c)).Valid flags := by
  intro r next
  have bit : ∀ lane, (viewOf r flags lane).bit vccReg = r.mask vccReg lane := fun lane => by simp [viewOf, known]
  simp only [bit]
  rfl

theorem divide_double_expected : DivideDoubleExpected := by
  intro target dst a b temp p r free left right out
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec : @Eq ℕ execReg 126 := rfl
  have apart : Apart [p, vccReg] := by
    refine ⟨fun low member => ?_, fun x hx y hy different => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      omega
  have code : (divideSteps target dst a b temp p).map LaneStep.instr = divideDouble target dst a b temp p := rfl
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_run [p, vccReg] apart (divideSteps target dst a b temp p) (by
    simp only [divideSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs,
      false_imp_iff, implies_true, and_true, true_or, or_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fmas_valid target _ (by simp) _ _ _ _, ?_, ?_, ?_⟩ <;>
      exact fun _ _ => rfl) r
  rw [code] at run
  refine ⟨r', run, fun lane on => ?_, fun lane off => ?_, keeps.mono ?_ ?_⟩
  · have result := congrArg (fun view => view.pair dst) (active lane on)
    have away (k : Nat) : a ≠ temp + k ∧ a + 1 ≠ temp + k ∧ b ≠ temp + k ∧ b + 1 ≠ temp + k := by omega
    have start : a ≠ temp ∧ a + 1 ≠ temp ∧ b ≠ temp ∧ b + 1 ≠ temp := by omega
    refine result.trans ?_
    simp only [divideSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, away, start, ite_true, ite_false, Nat.add_assoc,
      Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero,
      one_ne_zero, pair_code]
    simp only [F64.quotient, F64.divisionSequence, F64.divisionFrom, F64.centred, viewOf, Regs.vsrc64, (pair_parts _ _).2]
  · have high := idle lane off (dst + 1)
    have low := idle lane off dst
    simp only [Regs.vsrc64, high, low]
  · intro index member
    simp only [divideSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    simp only [List.mem_cons, mem_block]
    omega
  · intro index member
    simp only [divideSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.pairs, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

end Lowering.Rows

end AMDGPU
