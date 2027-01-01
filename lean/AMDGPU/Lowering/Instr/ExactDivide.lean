import AMDGPU.Lowering.Instr.ExactDivideSpec
import AMDGPU.Lowering.Instr.RoundFacts

/-! Proof that `div.f64` rounds the exact quotient once. -/

namespace AMDGPU

namespace F64

open Spec.Numerics Rounding
open F32 (signed)

/-! ### Operands -/

theorem centred_special {target : Target} {x y : Double} {q : Value} (special : F32.specialQuotient (decode x) (decode y) = some q) :
    F32.specialQuotient (decode (centred target x)) (decode (centred target y)) = some q := by
  have scale (e : ℤ) : (2 : ℚ) ^ e ≠ 0 := (zpow_pos (by norm_num) _).ne'
  rw [decode_centred, decode_centred]
  cases hx : decode x <;> cases hy : decode y <;> simp_all [F32.specialQuotient]

/-- A special quotient is not a nonzero number, so a power of two does not change it. -/
theorem special_scaled (target : Target) {x y code : Double} {q : Value} (special : F32.specialQuotient (decode x) (decode y) = some q)
    (value : decode code = q) (power : Word) : decode (ldexp target code power) = q := by
  rw [decode_ldexp, value]
  cases q with
  | nan => rfl
  | inf => rfl
  | finite s m =>
    have zero : m = 0 := by
      cases hx : decode x <;> cases hy : decode y <;> simp only [hx, hy, F32.specialQuotient] at special <;>
        first | (split_ifs at special <;> simp_all) | simp_all
    subst zero
    cases s <;> simp [signed, rounded]

theorem special_round {x y q : Value} (special : F32.specialQuotient x y = some q) : (Exact.of q).round rounded = q := by
  cases q with
  | nan => rfl
  | inf => rfl
  | finite s m =>
    have zero : m = 0 := by
      cases x <;> cases y <;> simp only [F32.specialQuotient] at special <;>
        first | (split_ifs at special <;> simp_all) | simp_all
    subst zero
    cases s <;> simp [Exact.of, Exact.round, signed, rounded]

/-- The significand of a number that is not zero has 53 bits after `normalized`. -/
theorem decode_normalized (target : Target) {bits : Double} {s : Bool} {m : ℚ} (value : decode bits = .finite s m) (nonzero : m ≠ 0) :
    ∃ n : ℕ, 2 ^ 52 ≤ n ∧ n < 2 ^ 53 ∧ decode (normalized target bits) = .finite s (n * 2 ^ (-52 : ℤ)) ∧
      m = n * 2 ^ (-52 : ℤ) * 2 ^ ((exponent bits : ℤ) + exponent (centred target bits) - 2046) := by
  have once : decode (centred target bits) = .finite s (m * 2 ^ (1023 - exponent bits : ℤ)) := by rw [decode_centred, value]
  obtain ⟨low, -⟩ := centred_size value nonzero
  obtain ⟨-, n, short, grid_, full⟩ := grid _ once
  have normal : exponent (centred target bits) ≠ 0 := by
    intro zero
    rw [grid_, zero] at low
    have count : (n : ℚ) ≤ 2 ^ (53 : ℤ) := by exact_mod_cast short.le
    have : (n : ℚ) * 2 ^ (max ((0 : ℕ) : ℤ) 1 - 1075) ≤ 2 ^ (53 : ℤ) * 2 ^ (max ((0 : ℕ) : ℤ) 1 - 1075) := by gcongr
    rw [two_join] at this
    exact absurd (low.trans this) (not_le.mpr (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨n, full normal, short, ?_, ?_⟩
  · rw [normalized, decode_centred, once]
    simp only
    rw [grid_, mul_assoc, two_join]
    congr 3
    omega
  · have back : m = m * 2 ^ (1023 - exponent bits : ℤ) * 2 ^ ((exponent bits : ℤ) - 1023) := by
      rw [mul_assoc, two_join, show (1023 - exponent bits + ((exponent bits : ℤ) - 1023)) = 0 by ring, zpow_zero, mul_one]
    rw [back, grid_, mul_assoc, mul_assoc, two_join, two_join]
    congr 2
    omega

theorem binary_word (target : Target) (bits : Double) :
    binary target bits = BitVec.ofNat 32 (exponent bits + exponent (centred target bits)) := by
  rw [binary, exponent_word, exponent_word, BitVec.ofNat_add]

theorem word_toInt {word : Word} {z : ℤ} (value : word = BitVec.ofInt 32 z) (low : -2 ^ 31 ≤ z) (high : z < 2 ^ 31) : word.toInt = z := by
  rw [value, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ### Numbers -/

theorem number_decode {bits : Double} {x : ℚ} (value : number? bits = some x) (nonneg : 0 ≤ x) : ∃ u, decode bits = .finite u x := by
  obtain ⟨u, m, finite, rfl⟩ := number_finite value
  have mNonneg := finite_nonneg finite
  refine ⟨u, ?_⟩
  cases u with
  | false => exact finite
  | true =>
    have : m = 0 := by simp only [signed, ite_true] at nonneg; linarith
    subst this
    simpa [signed] using finite

theorem scaled_number (target : Target) {a : Double} {x : ℚ} (value : number? a = some x) (power : Word)
    (size : |x * 2 ^ power.toInt| ≤ 2 ^ (1022 : ℤ)) : number? (ldexp target a power) = some (format.round (x * 2 ^ power.toInt)) := by
  obtain ⟨s, m, finite, rfl⟩ := number_finite value
  have code := decode_ldexp target a power
  rw [finite] at code
  obtain ⟨t, k, result, same⟩ := rounded_number size s
  rw [number_of (code.trans result), same]

theorem add_number (target : Target) {a b c : Double} {x y : ℚ} (ha : number? a = some x) (hb : number? b = some y)
    (size : |x + y| ≤ 2 ^ (1022 : ℤ)) : number? (F64Op.add.eval target a b c) = some (format.round (x + y)) := by
  obtain ⟨s, m, va, rfl⟩ := number_finite ha
  obtain ⟨t, n, vb, rfl⟩ := number_finite hb
  have value := double_expected.1 target a b c
  rw [va, vb] at value
  obtain ⟨v, j, result, same⟩ := rounded_number size (s && t)
  rw [number_of (value.trans result), same]

theorem less_number {a b : Double} {x y : ℚ} (ha : number? a = some x) (hb : number? b = some y) : less a b = decide (x < y) := by
  obtain ⟨s, m, va, rfl⟩ := number_finite ha
  obtain ⟨t, n, vb, rfl⟩ := number_finite hb
  rw [less, va, vb]

theorem nearest_even (q : ℚ) : F32.nearestEven q = roundEven q := by
  unfold F32.nearestEven roundEven
  dsimp only
  rcases lt_trichotomy (q - ⌊q⌋) (1 / 2) with less | equal | more
  · rw [ite_eq_left (.inl less), ite_eq_left less]
  · rw [ite_eq_right (show ¬q - ⌊q⌋ < 1 / 2 by rw [equal]; exact lt_irrefl _),
      ite_eq_right (show ¬1 / 2 < q - ⌊q⌋ by rw [equal]; exact lt_irrefl _)]
    simp [equal]
  · rw [ite_eq_right (by rintro (h | h) <;> linarith [h]), ite_eq_right more.not_gt, ite_eq_left more]

theorem rndne_number (target : Target) {a b c : Double} {x : ℚ} (value : number? a = some x) :
    number? (F64Op.rndne.eval target a b c) = some ((roundEven x : ℤ) : ℚ) := by
  have := integral_number target .nearest (b := b) (c := c) value
  rw [show Lowering.Rows.IntegerRound.nearest.round x = roundEven x from nearest_even x] at this
  exact this

theorem ofInt_sub (a b : ℤ) : (BitVec.ofInt 32 (a - b) : Word) = BitVec.ofInt 32 a - BitVec.ofInt 32 b := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem step_number (up down : Prop) [Decidable up] [Decidable down] :
    number? ((if down then (0xbff00000 : Word) else if up then 0x3ff00000 else 0) ++ (0 : Word)) =
      some (if down then -1 else if up then 1 else 0) := by
  split_ifs
  · have : decode ((0xbff00000 : Word) ++ (0 : Word)) = .finite true 1 := by norm_num [decode, exponent]
    rw [number_of this]; rfl
  · exact number_one
  · have : decode ((0 : Word) ++ (0 : Word)) = .finite false 0 := by norm_num [decode, exponent]
    rw [number_of this]; rfl

/-! ### The last scaling -/

/-- A number and its integer on the grid of the format round to the same value. -/
theorem rounded_grid_number {M : ℚ} {e : ℤ} {i : ℤ} (pos : 0 < M) (spacing : max (Int.log 2 M) (-1022) - 52 = e)
    (nearest : roundEven (M / 2 ^ e) = i) (s z : Bool) : rounded (signed s i * 2 ^ e) s = rounded (signed s M) z := by
  have value : format.round M = i * 2 ^ e := by
    have : Spec.Numerics.ulp 53 (-1022) M = 2 ^ e := by
      rw [Spec.Numerics.ulp, abs_of_pos pos, ← spacing]; norm_num
    rw [format_round, roundTo, this, nearest, mul_comm]
  have kept : format.round ((i : ℚ) * 2 ^ e) = i * 2 ^ e := by rw [← value]; exact round_short (round_is_short M)
  have nonneg : 0 ≤ (i : ℚ) * 2 ^ e := value ▸ round_nonneg pos.le
  have signs (x : ℚ) : format.round (signed s x) = signed s (format.round x) := by
    cases s
    · rfl
    · exact round_neg x
  have size (x : ℚ) : |signed s x| = |x| := by cases s <;> simp [signed]
  have pull : signed s (i : ℚ) * 2 ^ e = signed s (i * 2 ^ e) := by cases s <;> simp [signed]
  have nonzero : signed s M ≠ 0 := by cases s <;> simp [signed, pos.ne']
  have sign : decide (signed s M < 0) = s := by cases s <;> simp [signed, pos, pos.le]
  rw [pull]
  simp only [rounded, nonzero, ite_false, signs, kept, value, size, sign, abs_of_nonneg nonneg]
  rcases nonneg.eq_or_lt with zero | positive
  · have : signed s ((i : ℚ) * 2 ^ e) = 0 := by rw [← zero]; cases s <;> simp [signed]
    rw [ite_eq_left this, ← zero, ite_eq_right (not_lt.mpr maxFinite_pos.le)]
  · have some_ : signed s ((i : ℚ) * 2 ^ e) ≠ 0 := by cases s <;> simp only [signed, ite_true, ne_eq, neg_eq_zero, Bool.false_eq_true, ite_false] <;> exact positive.ne'
    have sign' : decide (signed s ((i : ℚ) * 2 ^ e) < 0) = s := by cases s <;> simp only [signed, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> linarith
    simp only [some_, ite_false, sign']

theorem min_word (a b : Word) : (VOp2.minI32.eval a b).toInt = min a.toInt b.toInt := by
  change (if a.slt b then a else b).toInt = _
  rw [BitVec.slt]
  split_ifs with h
  · exact (min_eq_left (of_decide_eq_true h).le).symm
  · exact (min_eq_right (not_lt.mp fun less => h (decide_eq_true less))).symm

/-! ### The first estimate -/

/-- Rounding a number of moderate size. -/
theorem round_moderate {x : ℚ} (size : |x| ≤ 4) : |format.round x - x| ≤ 1 / 2 ^ 50 := by
  refine (round_general x).trans ?_
  have tiny : (2 : ℚ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) := two_le (by norm_num)
  have scaled : (2 : ℚ) ^ (-53 : ℤ) * |x| ≤ 2 ^ (-53 : ℤ) * 4 := by gcongr
  have total : (2 : ℚ) ^ (-53 : ℤ) * 4 + 2 ^ (-53 : ℤ) ≤ (1 / 2 ^ 50) := by norm_num
  exact (add_le_add scaled tiny).trans total

/-- A refinement squares the relative error `1 - y * z` of an estimate `z`. -/
theorem start_refine (target : Target) {d estimate : Double} {y z β : ℚ} (hd : number? d = some y) (hz : number? estimate = some z)
    (low : 1 ≤ y) (high : y ≤ 2) (error : |1 - y * z| ≤ β) (small : β ≤ 1 / 4) :
    ∃ z', number? (F64Op.fma.eval target (F64Op.fma.eval target (d ^^^ 0x8000000000000000) estimate 0x3ff0000000000000) estimate estimate) =
      some z' ∧ |1 - y * z'| ≤ β ^ 2 + (1 / 2 ^ 48) := by
  have errorBounds := abs_le.mp error
  have zLow : 0 ≤ z := by nlinarith
  have zHigh : z ≤ 5 / 4 := by nlinarith
  have wide (x : ℚ) (size : |x| ≤ 4) : |x| ≤ 2 ^ (1022 : ℤ) := size.trans ((by norm_num : (4 : ℚ) ≤ 2 ^ (2 : ℤ)).trans (two_le (by norm_num)))
  have first : |-y * z + 1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have inner := fma_number target (negate_number hd) hz number_one (wide _ first)
  have inexact := abs_le.mp (round_moderate first)
  generalize format.round (-y * z + 1) = e at inner inexact
  have unit : (1 : ℚ) / 2 ^ 50 ≤ 1 / 4 := by norm_num
  have eBound : |e| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have eBounds := abs_le.mp eBound
  have second : |e * z + z| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  have outer := fma_number target inner hz hz (wide _ second)
  refine ⟨_, outer, ?_⟩
  have rounding := abs_le.mp (round_moderate second)
  generalize format.round (e * z + z) = z' at rounding ⊢
  have split : 1 - y * z' = (1 - y * z) ^ 2 + (y * z * (1 - y * z - e) - y * (z' - (e * z + z))) := by ring
  have square : (1 - y * z) ^ 2 ≤ β ^ 2 := by rw [← sq_abs]; gcongr
  have product : 0 ≤ y * z ∧ y * z ≤ 5 / 4 := ⟨by positivity, by linarith⟩
  have step : |y * z * (1 - y * z - e)| ≤ 5 / 4 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_of_nonneg product.1]
    refine mul_le_mul product.2 ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have last : |y * (z' - (e * z + z))| ≤ 2 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ y)]
    exact mul_le_mul high (abs_le.mpr rounding) (abs_nonneg _) (by norm_num)
  have total : (5 / 4 + 2) * (1 : ℚ) / 2 ^ 50 ≤ (1 / 2 ^ 48) := by norm_num
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have rest := (abs_sub _ _).trans (add_le_add step last)
  linarith

/-- The estimate needs no premise about the accuracy of an approximate instruction. -/
theorem start_number (target : Target) {d : Double} {y : ℚ} (hd : number? d = some y) (low : 1 ≤ y) (high : y ≤ 2) :
    ∃ b, number? (reciprocalStart target d) = some ((1 + b) / y) ∧ |b| ≤ 2 ^ (-23 : ℤ) := by
  have minusOne : number? 0xbff0000000000000 = some (-1) := negate_number number_one
  have half : number? 0xbfe0000000000000 = some (-(1 / 2)) := by
    rw [number_of (s := true) (m := 1 / 2) (by simp [decode, exponent]; norm_num)]
    rfl
  have wide (x : ℚ) (size : |x| ≤ 4) : |x| ≤ 2 ^ (1022 : ℤ) := size.trans ((by norm_num : (4 : ℚ) ≤ 2 ^ (2 : ℤ)).trans (two_le (by norm_num)))
  have first : |y + -1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have less := add_number target (c := 0) hd minusOne (wide _ first)
  have lessError := abs_le.mp (round_moderate first)
  generalize format.round (y + -1) = w at less lessError
  have unit : (1 : ℚ) / 2 ^ 50 ≤ 1 / 4 := by norm_num
  have second : |w * -(1 / 2) + 1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have begun := fma_number target less half number_one (wide _ second)
  have begunError := abs_le.mp (round_moderate second)
  generalize format.round (w * -(1 / 2) + 1) = z at begun begunError
  have start : |1 - y * z| ≤ 1 / 8 + (1 / 2 ^ 48) := by
    have parts : 1 - y * z = (y - 1) * (y - 2) / 2 - y * (z - (1 - (y - 1) / 2)) := by ring
    have near : |z - (1 - (y - 1) / 2)| ≤ 2 * (1 / 2 ^ 50) := by rw [abs_le]; constructor <;> linarith
    have curve : |(y - 1) * (y - 2) / 2| ≤ 1 / 8 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * y - 3)]
    have last : |y * (z - (1 - (y - 1) / 2))| ≤ 2 * (2 * (1 / 2 ^ 50)) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ y)]
      exact mul_le_mul high near (abs_nonneg _) (by norm_num)
    have total : 2 * (2 * (1 : ℚ) / 2 ^ 50) ≤ (1 / 2 ^ 48) := by norm_num
    rw [parts]
    exact (abs_sub _ _).trans ((add_le_add curve last).trans (by linarith))
  obtain ⟨z₁, h₁, e₁⟩ := start_refine target hd begun low high start (by norm_num)
  obtain ⟨z₂, h₂, e₂⟩ := start_refine target hd h₁ low high e₁ (by norm_num)
  obtain ⟨z₃, h₃, e₃⟩ := start_refine target hd h₂ low high e₂ (by norm_num)
  have yNonzero : y ≠ 0 := by linarith
  refine ⟨y * z₃ - 1, ?_, ?_⟩
  · rw [add_sub_cancel, mul_div_cancel_left₀ _ yNonzero]
    exact h₃
  · rw [abs_sub_comm]
    exact e₃.trans (by norm_num)

set_option maxHeartbeats 1600000 in
theorem exact_quotient_number (target : Target) {x y : Double} {s t : Bool} {m n : ℚ}
    (hx : decode x = .finite s m) (hy : decode y = .finite t n) (mz : m ≠ 0) (nz : n ≠ 0) :
    decode (exactQuotient target x y) = rounded (signed s m / signed t n) false := by
  obtain ⟨X, X₀, X₁, decodeN, mEq⟩ := decode_normalized target hx mz
  obtain ⟨Y, Y₀, Y₁, decodeD, nEq⟩ := decode_normalized target hy nz
  have X₀' : (2 ^ 52 : ℚ) ≤ X := by exact_mod_cast X₀
  have X₁' : (X : ℚ) < 2 ^ 53 := by exact_mod_cast X₁
  have Y₀' : (2 ^ 52 : ℚ) ≤ Y := by exact_mod_cast Y₀
  have Y₁' : (Y : ℚ) < 2 ^ 53 := by exact_mod_cast Y₁
  have unit : (2 : ℚ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
  have decodeU := Lowering.Rows.double_magnitude (normalized target x)
  have decodeV := Lowering.Rows.double_magnitude (normalized target y)
  rw [decodeN] at decodeU
  rw [decodeD] at decodeV
  simp only [Lowering.Rows.magnitudeValue] at decodeU decodeV
  have e₁ : exponent x < 2048 := (x.extractLsb' 52 11).isLt
  have e₂ : exponent (centred target x) < 2048 := ((centred target x).extractLsb' 52 11).isLt
  have e₃ : exponent y < 2048 := (y.extractLsb' 52 11).isLt
  have e₄ : exponent (centred target y) < 2048 := ((centred target y).extractLsb' 52 11).isLt
  set e : ℤ := ((exponent x + exponent (centred target x) : ℕ) : ℤ) - (exponent y + exponent (centred target y) : ℕ) with power
  have powerWord : (binary target x - binary target y : Word) = BitVec.ofInt 32 e := by
    rw [binary_word, binary_word, power, ofInt_sub, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  clear_value e
  have nu := number_of decodeU
  have nv := number_of decodeV
  simp only [signed, Bool.false_eq_true, ite_false] at nu nv
  have on := ordinary_of decodeN ((two_le (by norm_num : (-383 : ℤ) ≤ 0)).trans (by rw [zpow_zero, unit]; linarith))
    (lt_of_lt_of_le (b := (2 : ℚ) ^ (1 : ℤ)) (by rw [zpow_one, unit]; linarith) (two_le (by norm_num)))
  have od := ordinary_of decodeD ((two_le (by norm_num : (-383 : ℤ) ≤ 0)).trans (by rw [zpow_zero, unit]; linarith))
    (lt_of_lt_of_le (b := (2 : ℚ) ^ (1 : ℤ)) (by rw [zpow_one, unit]; linarith) (two_le (by norm_num)))
  have low (z : ℕ) (h : (2 ^ 52 : ℚ) ≤ z) : (2 : ℚ) ^ (-51 : ℤ) ≤ z * 2 ^ (-52 : ℤ) :=
    (two_le (by norm_num : (-51 : ℤ) ≤ 0)).trans (by rw [zpow_zero, unit]; linarith)
  have high (z : ℕ) (h : (z : ℚ) < 2 ^ 53) : (z : ℚ) * 2 ^ (-52 : ℤ) < 2 ^ (1 : ℤ) := by rw [zpow_one, unit]; linarith
  have y₁ : 1 ≤ (Y : ℚ) * 2 ^ (-52 : ℤ) := by rw [unit]; linarith
  have y₂ : (Y : ℚ) * 2 ^ (-52 : ℤ) < 2 := by rw [unit]; linarith
  have near : ∃ b, number? (reciprocalStart target (normalized target y &&& 0x7fffffffffffffff)) =
      some ((1 + b) / signed false ((Y : ℚ) * 2 ^ (-52 : ℤ))) ∧ |b| ≤ 2 ^ (-23 : ℤ) := start_number target nv y₁ y₂.le
  obtain ⟨c, sequence, -, v', rounds, small⟩ := sequence_number target near decodeU decodeV (low X X₀') (high X X₁') (low Y Y₀') (high Y Y₁')
  simp only [exactQuotient]
  rw [powerWord]
  generalize normalized target x = N at *
  generalize normalized target y = D at *
  generalize hU : N &&& 0x7fffffffffffffff = U at *
  generalize hV : D &&& 0x7fffffffffffffff = V at *
  have xPos : 0 < (X : ℚ) * 2 ^ (-52 : ℤ) := by rw [unit]; linarith
  have yPos : 0 < (Y : ℚ) * 2 ^ (-52 : ℤ) := by rw [unit]; linarith
  have x₁ : 1 ≤ (X : ℚ) * 2 ^ (-52 : ℤ) := by rw [unit]; linarith
  have x₂ : (X : ℚ) * 2 ^ (-52 : ℤ) < 2 := by rw [unit]; linarith
  have yShort : Short ((Y : ℚ) * 2 ^ (-52 : ℤ) * 2 ^ (-1 : ℤ)) := ⟨Y, -53, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast Y₁.le, by norm_num, by
    rw [mul_assoc, two_join]; rfl⟩
  have core := @quotient_integer _ _ _ X Y rfl rfl X₀ X₁ Y₀ Y₁ _ small rounds
  have mn : m / n = (X : ℚ) * 2 ^ (-52 : ℤ) / (Y * 2 ^ (-52 : ℤ)) * 2 ^ e := by
    rw [mEq, nEq, mul_div_mul_comm, ← zpow_sub₀ two_ne_zero]
    congr 2
    rw [power]; push_cast; ring
  have sizeMn : 0 < m / n := by rw [mn]; positivity
  clear mEq nEq hU hV
  generalize (X : ℚ) * 2 ^ (-52 : ℤ) = u at *
  generalize (Y : ℚ) * 2 ^ (-52 : ℤ) = v at *
  -- The scale.
  rw [less_number nu nv]
  have shiftInt : (VOp2.minI32.eval (1074 + BitVec.ofInt 32 e) (if decide (u < v) = true then 53 else 52) : Word).toInt =
      min (1074 + e) (if u < v then 53 else 52) := by
    rw [min_word, word_toInt (z := 1074 + e) (by rw [BitVec.ofInt_add]; rfl) (by omega) (by omega)]
    congr 1
    by_cases less : u < v <;> simp only [less, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> decide
  have moveInt : ∀ word : Word, word.toInt = min (1074 + e) (if u < v then 53 else 52) →
      (BitVec.ofInt 32 e - word).toInt = e - min (1074 + e) (if u < v then 53 else 52) := by
    intro word value
    refine word_toInt ?_ (by split_ifs <;> omega) (by split_ifs <;> omega)
    rw [ofInt_sub, ← value, BitVec.ofInt_toInt]
  generalize (VOp2.minI32.eval (1074 + BitVec.ofInt 32 e) (if decide (u < v) = true then 53 else 52) : Word) = shift at *
  have moved := moveInt shift shiftInt
  clear moveInt
  set k := min (1074 + e) (if u < v then (53 : ℤ) else 52) with scale
  have kTop : k ≤ if u < v then 53 else 52 := min_le_right _ _
  have kHigh : k ≤ 53 := by split_ifs at kTop <;> omega
  have core := core (k := k) kTop
  dsimp only at core
  have vPos : 0 < v := by linarith
  have uPos : 0 < u := by linarith
  have ratio : u / v * 2 ^ k ≤ 2 ^ 53 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ vPos]
    split_ifs at kTop with less
    · have : (2 : ℚ) ^ k ≤ 2 ^ 53 := (two_le kTop).trans_eq (by norm_num)
      have p : (0 : ℚ) < 2 ^ k := by positivity
      nlinarith
    · have : (2 : ℚ) ^ k ≤ 2 ^ 52 := (two_le kTop).trans_eq (by norm_num)
      have p : (0 : ℚ) < 2 ^ k := by positivity
      nlinarith
  have nonneg : 0 ≤ u / v * 2 ^ k := by positivity
  have kPower : (2 : ℚ) ^ k ≤ 2 ^ 53 := (two_le kHigh).trans_eq (by norm_num)
  have kPos : (0 : ℚ) < 2 ^ k := by positivity
  have big (z : ℚ) (h : |z| ≤ 2 ^ 60) : |z| ≤ 2 ^ (1022 : ℤ) := h.trans ((by norm_num : (2 ^ 60 : ℚ) ≤ 2 ^ (60 : ℤ)).trans (two_le (by norm_num)))
  have sixty (z : ℚ) (h : |z| ≤ 2 ^ 60) : |format.round z| ≤ 2 ^ 60 := by
    have short : Short (2 ^ 60) := by simpa using short_power 60 (by norm_num)
    have := abs_le.mp h
    exact abs_le.mpr ⟨round_ge short.neg this.1, round_le short this.2⟩
  have four : Short 4 := ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
  have estimate : 0 ≤ u / v * (1 + c) ∧ u / v * (1 + c) ≤ 4 := by
    have tiny : (2 : ℚ) ^ (-100 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
    have bounds := abs_le.mp (small.trans tiny)
    have top : u / v ≤ 2 := by rw [div_le_iff₀ vPos]; linarith
    have bottom : 0 < u / v := by positivity
    rw [rounds]
    exact ⟨round_nonneg (by nlinarith), round_le four (by nlinarith)⟩
  have nq := number_of sequence
  simp only [Bool.xor_self, signed, Bool.false_eq_true, ite_false] at nq
  generalize divisionFrom target (reciprocalStart target) U V = estimateCode at nq ⊢
  generalize u / v * (1 + c) = q at nq estimate core rounds
  have scaledQ := scaled_number target nq shift (by
    rw [shiftInt]
    refine big _ ?_
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith)
  rw [shiftInt] at scaledQ
  have whole := rndne_number target (b := 0) (c := 0) scaledQ
  have scaledU := scaled_number target nu shift (by
    rw [shiftInt]
    refine big _ ?_
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith)
  rw [shiftInt] at scaledU
  have uSize : |format.round (u * 2 ^ k)| ≤ 2 ^ 54 := by
    have short : Short (2 ^ 54) := by simpa using short_power 54 (by norm_num)
    rw [abs_of_nonneg (round_nonneg (by nlinarith))]
    exact round_le short (by nlinarith)
  have iSize : |((roundEven (format.round (q * 2 ^ k)) : ℤ) : ℚ)| ≤ 2 ^ 56 := by
    have short : Short (2 ^ 55) := by simpa using short_power 55 (by norm_num)
    have top : format.round (q * 2 ^ k) ≤ 2 ^ 55 := round_le short (by nlinarith)
    have bottom : 0 ≤ format.round (q * 2 ^ k) := round_nonneg (by nlinarith)
    have := abs_le.mp (abs_roundEven_sub_le (format.round (q * 2 ^ k)))
    rw [abs_le]
    constructor <;> linarith
  generalize roundEven (format.round (q * 2 ^ k)) = i at *
  generalize format.round (u * 2 ^ k) = scaled at *
  have rest := fma_number target (negate_number nv) whole scaledU (by
    refine big _ ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_neg, abs_of_pos vPos]
    have := abs_nonneg (i : ℚ)
    nlinarith)
  have minus : (-1 : Word).toInt = -1 := by decide
  have half := scaled_number target nv (-1) (by
    rw [minus]
    refine big _ ?_
    rw [abs_of_nonneg (by positivity)]
    norm_num
    linarith)
  rw [minus, round_short yShort, show v * (2 : ℚ) ^ (-1 : ℤ) = v / 2 by norm_num; ring] at half
  rw [less_number half rest, less_number rest (negate_number half)]
  simp only [decide_eq_true_eq]
  generalize format.round (-v * (i : ℚ) + scaled) = r at core ⊢
  have sum := add_number target (c := 0) whole (step_number (v / 2 < r) (r < -(v / 2))) (by
    refine big _ ((abs_add_le _ _).trans ?_)
    have : |(if r < -(v / 2) then -1 else if v / 2 < r then 1 else 0 : ℚ)| ≤ 1 := by split_ifs <;> norm_num
    linarith)
  have integer : (i : ℚ) + (if r < -(v / 2) then -1 else if v / 2 < r then 1 else 0) = (corrected v r i : ℤ) := by
    unfold corrected
    split_ifs <;> push_cast <;> ring
  have result₀ : 0 ≤ roundEven (u / v * 2 ^ k) := roundEven_nonneg nonneg
  have result₁ : roundEven (u / v * 2 ^ k) ≤ 2 ^ 53 := by
    have := (abs_le.mp (abs_roundEven_sub_le (u / v * 2 ^ k))).2
    have : (roundEven (u / v * 2 ^ k) : ℚ) < (2 ^ 53 + 1 : ℤ) := by push_cast; linarith
    have : roundEven (u / v * 2 ^ k) < 2 ^ 53 + 1 := by exact_mod_cast this
    omega
  rw [integer, core] at sum
  generalize hj : roundEven (u / v * 2 ^ k) = j at *
  rw [round_short ⟨j, 0, by rw [abs_of_nonneg result₀]; exact result₁, by norm_num, by simp⟩] at sum
  obtain ⟨w, finite⟩ := number_decode sum (by exact_mod_cast result₀)
  rw [decode_ldexp, fixup_number target decodeN decodeD finite xPos.ne' yPos.ne' on od, moved]
  simp only
  have signs : signed s m / signed t n = signed (s ^^ t) (m / n) := by cases s <;> cases t <;> simp [signed, neg_div, div_neg]
  rw [signs]
  refine rounded_grid_number sizeMn ?_ ?_ _ _
  · rw [scale]
    have ePos : (0 : ℚ) < 2 ^ e := by positivity
    split_ifs with less
    · have log : Int.log 2 (m / n) = e - 1 := by
        apply le_antisymm
        · have := (lt_two_zpow_iff sizeMn e).mp (by
            rw [mn]
            have : u / v < 1 := by rw [div_lt_iff₀ vPos]; linarith
            nlinarith)
          omega
        · refine (two_zpow_le_iff sizeMn _).mp ?_
          rw [mn, zpow_sub_one₀ two_ne_zero, mul_comm]
          have : 2⁻¹ ≤ u / v := by rw [le_div_iff₀ vPos]; linarith
          exact mul_le_mul_of_nonneg_right this ePos.le
      rw [log]; omega
    · have log : Int.log 2 (m / n) = e := by
        apply le_antisymm
        · have := (lt_two_zpow_iff sizeMn (e + 1)).mp (by
            rw [mn, zpow_add_one₀ two_ne_zero]
            have : u / v < 2 := by rw [div_lt_iff₀ vPos]; linarith
            nlinarith)
          omega
        · refine (two_zpow_le_iff sizeMn _).mp ?_
          rw [mn]
          have : 1 ≤ u / v := by rw [le_div_iff₀ vPos]; linarith
          nlinarith
      rw [log]; omega
  · rw [mn, mul_div_assoc, ← zpow_sub₀ two_ne_zero, show e - (e - k) = k by ring]
    exact hj

theorem exact_quotient_expected : ExactQuotientExpected := by
  intro target x y
  unfold exactDivision
  cases special : F32.specialQuotient (decode x) (decode y) with
  | some q =>
    simp only
    rw [special_round special]
    have twice := centred_special (target := target) (centred_special (target := target) special)
    exact special_scaled target special (fixup_special target _ _ _ q twice) _
  | none =>
    cases hx : decode x with
    | nan => rw [hx] at special; simp [F32.specialQuotient] at special
    | inf s => rw [hx] at special; cases hy : decode y <;> rw [hy] at special <;> simp [F32.specialQuotient] at special
    | finite s m =>
      cases hy : decode y with
      | nan => rw [hx, hy] at special; simp [F32.specialQuotient] at special
      | inf t => rw [hx, hy] at special; simp [F32.specialQuotient] at special
      | finite t n =>
        rw [hx, hy] at special
        simp only [F32.specialQuotient] at special
        have some_ : n ≠ 0 ∧ m ≠ 0 := by split_ifs at special; simp_all
        exact exact_quotient_number target hx hy some_.2 some_.1

end F64

end AMDGPU
