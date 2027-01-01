import AMDGPU.Lowering.Instr.OnceValue

/-! The exact sums and quotients of two elements, and what the sequences find about them. -/

namespace AMDGPU.Lowering.Rows

open Spec.Numerics Rounding
open F32 (signed codeMagnitude)
open F64 (number? format Brief Short)

/-! ### Elements as short numbers -/

theorem short_element {element : Element} (short : element = .f16 ∨ element = .bf16) {low high : Word} {s : Bool} {m : ℚ}
    (value : element.value low high = .finite s m) : ∃ (n : ℕ) (k : ℤ), n < 2 ^ 11 ∧ -133 ≤ k ∧ k ≤ 120 ∧ m = n * 2 ^ k := by
  rcases short with rfl | rfl
  · simp only [Element.value, F16.decode] at value
    have mantissa := ((half low false).extractLsb' 0 10).isLt
    have exponent := ((half low false).extractLsb' 10 5).isLt
    split_ifs at value <;> cases value
    · exact ⟨_, -24, by omega, by norm_num, by norm_num, rfl⟩
    · exact ⟨((half low false).extractLsb' 0 10).toNat + 2 ^ 10, ((half low false).extractLsb' 10 5).toNat - 25, by omega, by omega, by omega, by push_cast; rfl⟩
  · simp only [Element.value, F32.decodeBf16] at value
    have mantissa := ((half low false).extractLsb' 0 7).isLt
    have exponent := ((half low false).extractLsb' 7 8).isLt
    split_ifs at value <;> cases value
    · exact ⟨_, -133, by omega, by norm_num, by norm_num, rfl⟩
    · exact ⟨((half low false).extractLsb' 0 7).toNat + 2 ^ 7, ((half low false).extractLsb' 7 8).toNat - 134, by omega, by omega, by omega, by push_cast; rfl⟩

theorem word_element {element : Element} (wide : element ≠ .f64) {low high : Word} {s : Bool} {m : ℚ}
    (value : element.value low high = .finite s m) : ∃ (n : ℕ) (k : ℤ), n < 2 ^ 24 ∧ -149 ≤ k ∧ k ≤ 120 ∧ m = n * 2 ^ k := by
  have brief (short : element = .f16 ∨ element = .bf16) : ∃ (n : ℕ) (k : ℤ), n < 2 ^ 24 ∧ -149 ≤ k ∧ k ≤ 120 ∧ m = n * 2 ^ k := by
    obtain ⟨n, k, count, low, high, same⟩ := short_element short value
    exact ⟨n, k, by omega, by omega, high, same⟩
  cases element with
  | f64 => exact absurd rfl wide
  | f16 => exact brief (.inl rfl)
  | bf16 => exact brief (.inr rfl)
  | f32 =>
    change F32.decode low = _ at value
    simp only [F32.decode] at value
    have mantissa := (low.extractLsb' 0 23).isLt
    have exponent := (low.extractLsb' 23 8).isLt
    split_ifs at value <;> cases value
    · exact ⟨_, -149, by omega, by norm_num, by norm_num, rfl⟩
    · exact ⟨(low.extractLsb' 0 23).toNat + 2 ^ 23, (low.extractLsb' 23 8).toNat - 150, by omega, by omega, by omega, by push_cast; rfl⟩

theorem signed_abs (s : Bool) {m : ℚ} (nonneg : 0 ≤ m) : |signed s m| = m := by
  cases s <;> simp [signed, abs_of_nonneg nonneg]

/-- A number with a bounded magnitude that is a multiple of a fixed unit. -/
def Bounded (x : ℚ) : Prop := Brief x ∧ |x| ≤ 2 ^ (300 : ℤ)

theorem bounded_of {s : Bool} {m : ℚ} {n : ℕ} {k : ℤ} (count : n ≤ 2 ^ 22) (low : -400 ≤ k) (high : k ≤ 270) (value : m = n * 2 ^ k) :
    Bounded (signed s m) := by
  have size : |signed s m| ≤ 2 ^ (300 : ℤ) := by
    rw [signed_abs s (by rw [value]; positivity), value]
    calc (n : ℚ) * 2 ^ k ≤ 2 ^ (22 : ℤ) * 2 ^ (270 : ℤ) := by
          gcongr
          · exact_mod_cast count
          · norm_num
      _ ≤ _ := by rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨⟨if s then -n else n, k, ?_, low, ?_⟩, size⟩
  · cases s <;> simp <;> exact_mod_cast count
  · cases s <;> simp [signed, value]

/-! ### Products -/

theorem signed_product (s t : Bool) (m n : ℚ) : signed s m * signed t n = signed (s ^^ t) (m * n) := by
  cases s <;> cases t <;> simp [signed]

theorem once_product_value {a b : Value} {s t : Bool} {m n : ℚ} (ha : a = .finite s m) (hb : b = .finite t n) (m₀ : 0 ≤ m) (n₀ : 0 ≤ n) :
    (Exact.mul a b).value = .finite (s ^^ t) (m * n) := by
  subst ha hb
  have same := signed_product s t m n
  have nonneg : 0 ≤ m * n := mul_nonneg m₀ n₀
  rw [Exact.mul, Exact.value, same, signed_abs _ nonneg]
  congr 1
  rcases nonneg.eq_or_lt with zero | positive
  · rw [← zero]; cases (s ^^ t) <;> simp [signed]
  · cases (s ^^ t) <;> simp [signed, positive.ne', positive, positive.le]

theorem brief_fits : (2 : ℚ) ^ (300 : ℤ) ≤ F64.format.maxFinite := by
  have : (2 : ℚ) ^ (300 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine this.trans ?_
  rw [FloatFormat.maxFinite, show FloatFormat.emax F64.format = 1023 by rfl]
  have unit : (0 : ℚ) < 2 ^ (1023 : ℤ) := by positivity
  refine le_mul_of_one_le_left unit.le ?_
  norm_num [F64.format]

/-- Two roundings of a product that is exact are no rounding. -/
theorem product_exact {element : Element} (short : element = .f16 ∨ element = .bf16) (a b : Word) :
    (Exact.mul (element.value a 0) (element.value b 0)).round F64.rounded = (Exact.mul (element.value a 0) (element.value b 0)).value ∧
      ∀ s m, (Exact.mul (element.value a 0) (element.value b 0)).value = .finite s m → Bounded (signed s m) := by
  cases va : element.value a 0 with
  | nan => exact ⟨rfl, nofun⟩
  | inf s => cases element.value b 0 with
    | nan => exact ⟨rfl, nofun⟩
    | inf t => exact ⟨rfl, nofun⟩
    | finite t n => by_cases zero : n = 0 <;> simp [Exact.mul, zero, Exact.round, Exact.value]
  | finite s m => cases vb : element.value b 0 with
    | nan => exact ⟨rfl, nofun⟩
    | inf t => by_cases zero : m = 0 <;> simp [Exact.mul, zero, Exact.round, Exact.value]
    | finite t n =>
      obtain ⟨N, k, count, low, high, rfl⟩ := short_element short va
      obtain ⟨M, j, count', low', high', rfl⟩ := short_element short vb
      have value := once_product_value (a := .finite s (N * 2 ^ k)) (b := .finite t (M * 2 ^ j)) rfl rfl (by positivity) (by positivity)
      have joined : (N : ℚ) * 2 ^ k * (M * 2 ^ j) = (N * M : ℕ) * 2 ^ (k + j) := by rw [zpow_add₀ two_ne_zero]; push_cast; ring
      have size : N * M ≤ 2 ^ 22 := (Nat.mul_le_mul count.le count'.le).trans (by norm_num)
      have bounded (u : Bool) := bounded_of (s := u) size (by omega) (by omega) joined
      refine ⟨?_, fun u v same => ?_⟩
      · rw [value]
        obtain ⟨brief, large⟩ := bounded (s ^^ t)
        have same := signed_product s t (N * 2 ^ k) (M * 2 ^ j)
        rw [Exact.mul, Exact.round, same]
        have positive : 0 ≤ (N : ℚ) * 2 ^ k * (M * 2 ^ j) := by positivity
        generalize (N : ℚ) * 2 ^ k * (M * 2 ^ j) = p at brief large positive
        have small : |format.round (signed (s ^^ t) p)| ≤ F64.format.maxFinite := by
          rw [F64.round_short brief.short]
          refine large.trans ?_
          exact brief_fits
        rcases positive.eq_or_lt with zero | positive
        · rw [← zero]; cases (s ^^ t) <;> simp [signed, F64.rounded]
        · rw [F64.rounded, ite_eq_right (by cases (s ^^ t) <;> simp [signed, positive.ne'])]
          simp only [not_lt.mpr small, ite_false]
          rw [F64.round_short brief.short, signed_abs _ positive.le]
          cases (s ^^ t) <;> simp [signed, positive, positive.le]
      · rw [value] at same
        cases same
        exact bounded _

/-- A fused operation is a sum with the exact product. -/
theorem fused_sum (a b c : Value) (a₀ : ∀ s m, a = .finite s m → 0 ≤ m) (b₀ : ∀ s m, b = .finite s m → 0 ≤ m) :
    Exact.add (Exact.mul a b).value c = Exact.fma a b c := by
  cases a with
  | nan => cases b <;> cases c <;> rfl
  | inf s => cases b with
    | nan => cases c <;> rfl
    | inf t => cases c <;> simp only [Exact.mul, Exact.value, Exact.add, Exact.fma, Exact.fma.infPlus] <;> split_ifs with h <;> simp [h]
    | finite t n =>
      by_cases zero : n = 0 <;> cases c <;>
        simp only [Exact.mul, Exact.value, Exact.add, Exact.fma, Exact.fma.infPlus, zero, ite_true, ite_false] <;> split_ifs with h <;> simp [h]
  | finite s m => cases b with
    | nan => cases c <;> rfl
    | inf t =>
      by_cases zero : m = 0 <;> cases c <;>
        simp only [Exact.mul, Exact.value, Exact.add, Exact.fma, Exact.fma.infPlus, zero, ite_true, ite_false, Bool.xor_comm t s] <;>
        split_ifs with h <;> simp [h]
    | finite t n =>
      rw [once_product_value rfl rfl (a₀ s m rfl) (b₀ t n rfl)]
      cases c with
      | nan => rfl
      | inf u => rfl
      | finite u k =>
        simp only [Exact.add, Exact.fma]
        rw [signed_product]

/-! ### The side of a sum -/

/-- The flags that `sumCode` leaves. -/
def sumAbove (target : Target) (x y : Double) : Bool :=
  let sum := F64Op.add.eval target x y 0
  F64.less (F64Op.add.eval target sum (y ^^^ 0x8000000000000000) 0) x || F64.less (F64Op.add.eval target sum (x ^^^ 0x8000000000000000) 0) y

def sumBelow (target : Target) (x y : Double) : Bool :=
  let sum := F64Op.add.eval target x y 0
  F64.less x (F64Op.add.eval target sum (y ^^^ 0x8000000000000000) 0) || F64.less y (F64Op.add.eval target sum (x ^^^ 0x8000000000000000) 0)

theorem brief_tiny {x y : ℚ} (hx : Brief x) (hy : Brief y) (nonzero : x + y ≠ 0) : 2 ^ (-900 : ℤ) ≤ |x + y| := by
  obtain ⟨X, i, -, low, rfl⟩ := hx
  obtain ⟨Y, j, -, low', rfl⟩ := hy
  have grid : (X : ℚ) * 2 ^ i + Y * 2 ^ j = ((X * 2 ^ (i + 400).toNat + Y * 2 ^ (j + 400).toNat : ℤ) : ℚ) * 2 ^ (-400 : ℤ) := by
    push_cast
    rw [add_mul, mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 3 <;> ring
  rw [grid] at nonzero ⊢
  generalize X * 2 ^ (i + 400).toNat + Y * 2 ^ (j + 400).toNat = Z at nonzero
  have some_ : (1 : ℤ) ≤ |Z| := Int.one_le_abs (by rintro rfl; simp at nonzero)
  rw [abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ (-400 : ℤ) by positivity), ← Int.cast_abs]
  have some' : (1 : ℚ) ≤ (|Z| : ℤ) := by exact_mod_cast some_
  calc (2 : ℚ) ^ (-900 : ℤ) ≤ 2 ^ (-400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) some'

theorem power_double (k : ℤ) : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring

theorem sum_sides (target : Target) {x y : Double} (hx : ∀ s m, F64.decode x = .finite s m → Bounded (signed s m))
    (hy : ∀ s m, F64.decode y = .finite s m → Bounded (signed s m)) :
    (∀ q zero, Exact.add (F64.decode x) (F64.decode y) = .number q zero → |q| ≤ 2 ^ (1000 : ℤ) ∧ (q ≠ 0 → 2 ^ (-900 : ℤ) ≤ |q|) ∧
      sumAbove target x y = decide (format.round q < q) ∧ sumBelow target x y = decide (q < format.round q)) ∧
    ((∀ q zero, Exact.add (F64.decode x) (F64.decode y) ≠ .number q zero) → sumAbove target x y = false ∧ sumBelow target x y = false) := by
  obtain ⟨add, -⟩ := F64.double_expected
  constructor
  · intro q zero same
    cases vx : F64.decode x with
    | nan => rw [vx] at same; cases same
    | inf s => rw [vx] at same; cases vy : F64.decode y <;> rw [vy] at same <;> simp only [Exact.add] at same <;> first | cases same | (split_ifs at same <;> cases same)
    | finite s m => cases vy : F64.decode y with
      | nan => rw [vx, vy] at same; cases same
      | inf t => rw [vx, vy] at same; cases same
      | finite t n =>
        rw [vx, vy] at same
        cases same
        obtain ⟨briefX, sizeX⟩ := hx s m vx
        obtain ⟨briefY, sizeY⟩ := hy t n vy
        have nx := F64.number_of vx
        have ny := F64.number_of vy
        generalize signed s m = a at *
        generalize signed t n = b at *
        have p₁ : (2 : ℚ) ^ (301 : ℤ) = 2 * 2 ^ (300 : ℤ) := by rw [show (301 : ℤ) = 300 + 1 by norm_num, power_double]
        have p₂ : (2 : ℚ) ^ (302 : ℤ) = 2 * 2 ^ (301 : ℤ) := by rw [show (302 : ℤ) = 301 + 1 by norm_num, power_double]
        have sum₁ : |a + b| ≤ 2 ^ (301 : ℤ) := (abs_add_le a b).trans (by rw [p₁]; generalize (2 : ℚ) ^ (300 : ℤ) = unit at *; linarith)
        have big {k : ℤ} (h : k ≤ 1022) : (2 : ℚ) ^ k ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h
        have rounded₁ : |format.round (a + b)| ≤ 2 ^ (301 : ℤ) := by
          have short := F64.short_power 301 (by norm_num)
          exact abs_le.mpr ⟨F64.round_ge short.neg (abs_le.mp sum₁).1, F64.round_le short (abs_le.mp sum₁).2⟩
        have up : (2 : ℚ) ^ (300 : ℤ) ≤ 2 ^ (301 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have ns := F64.add_number target (c := 0) nx ny (sum₁.trans (big (by norm_num)))
        have size {c : ℚ} (h : |c| ≤ 2 ^ (300 : ℤ)) : |format.round (a + b) + -c| ≤ 2 ^ (1022 : ℤ) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          have := big (k := 302) (by norm_num)
          generalize (2 : ℚ) ^ (1022 : ℤ) = most at *
          generalize (2 : ℚ) ^ (302 : ℤ) = larger at *
          generalize (2 : ℚ) ^ (301 : ℤ) = large at *
          generalize (2 : ℚ) ^ (300 : ℤ) = unit at *
          linarith
        have first := F64.add_number target (c := 0) ns (F64.negate_number ny) (size sizeY)
        have second := F64.add_number target (c := 0) ns (F64.negate_number nx) (size sizeX)
        obtain ⟨aboveIff, belowIff⟩ := F64.sum_side briefX briefY
        simp only [← sub_eq_add_neg] at first second
        refine ⟨sum₁.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)), brief_tiny briefX briefY, ?_, ?_⟩
        · rw [sumAbove]
          simp only [F64.less_number first nx, F64.less_number second ny, ← Bool.decide_or]
          exact decide_eq_decide.mpr aboveIff
        · rw [sumBelow]
          simp only [F64.less_number nx first, F64.less_number ny second, ← Bool.decide_or]
          exact decide_eq_decide.mpr belowIff
  · intro special
    have sum := add target x y 0
    have first := add target (F64Op.add.eval target x y 0) (y ^^^ 0x8000000000000000) 0
    have second := add target (F64Op.add.eval target x y 0) (x ^^^ 0x8000000000000000) 0
    rw [sum, double_negate] at first second
    rw [sumAbove, sumBelow]
    simp only [F64.less, first, second]
    cases vx : F64.decode x with
    | nan => cases F64.decode y <;> simp [Exact.add, Exact.round]
    | inf s => cases vy : F64.decode y with
      | nan => simp [Exact.add, Exact.round]
      | inf t => cases s <;> cases t <;> simp [Exact.add, Exact.round, F32.opposite]
      | finite t n => cases s <;> simp [Exact.add, Exact.round, F32.opposite]
    | finite s m => cases vy : F64.decode y with
      | nan => simp [Exact.add, Exact.round]
      | inf t => cases t <;> simp [Exact.add, Exact.round, F32.opposite]
      | finite t n => exact absurd (by rw [vx, vy]; rfl) (special _ _)

/-! ### Quotients -/

/-- Infinity starts at a number of 25 bits. -/
theorem overflow_edge : (FloatFormat.fp32.maxFinite : ℚ) + 2 ^ (103 : ℤ) = ((33554431 : ℕ) : ℚ) * 2 ^ (103 : ℤ) := by
  rw [F32.maxFinite_eq]; norm_num

theorem word_round (u : Bool) {x : ℚ} (pos : 0 < x) : Element.f32.roundOnce (.finite u x) =
    if F32.NoOverflow x then .finite u |FloatFormat.fp32.round x| else .inf u := by
  have some_ : signed u x ≠ 0 := by cases u <;> simp [signed, pos.ne']
  have sign : decide (signed u x < 0) = u := by cases u <;> simp [signed, pos, pos.le]
  have fits : F32.NoOverflow (signed u x) ↔ F32.NoOverflow x := by
    unfold F32.NoOverflow; rw [signed_abs u pos.le, abs_of_pos pos]
  have rounds : |FloatFormat.fp32.round (signed u x)| = |FloatFormat.fp32.round x| := by
    rw [FloatFormat.round, FloatFormat.round, abs_roundTo, abs_roundTo, signed_abs u pos.le, abs_of_pos pos]
  simp only [Element.roundOnce, Exact.of, Exact.round]
  rw [F32.rounded, ite_eq_right some_, if_congr fits rfl rfl, sign, rounds]

theorem overflow_side {z r : ℚ} (z₀ : 0 < z) (r₀ : 0 < r)
    (side : ((33554431 : ℕ) : ℚ) * 2 ^ (103 : ℤ) ≤ z ↔ ((33554431 : ℕ) : ℚ) * 2 ^ (103 : ℤ) ≤ r) : F32.NoOverflow z ↔ F32.NoOverflow r := by
  rw [F32.NoOverflow, F32.NoOverflow, abs_of_pos z₀, abs_of_pos r₀, overflow_edge, ← not_le, ← not_le, side]

theorem rounds_same {element : Element} (wide : element ≠ .f64) (u : Bool) {z r : ℚ} (z₀ : 0 < z) (r₀ : 0 < r)
    (cell : ∀ (p : ℕ) (emin : ℤ), p ≤ 24 → -1074 ≤ emin - p → 0 < p → roundTo p emin z = roundTo p emin r)
    (edge : F32.NoOverflow z ↔ F32.NoOverflow r) : element.roundOnce (.finite u r) = element.roundOnce (.finite u z) := by
  cases element with
  | f64 => exact absurd rfl wide
  | f16 =>
    have here : roundTo 11 (-14) z = roundTo 11 (-14) r := cell 11 (-14) (by norm_num) (by norm_num) (by norm_num)
    have same : FloatFormat.fp16.round z = FloatFormat.fp16.round r := here
    simp only [Element.roundOnce, F16.roundValue, F16.rounded, same]
  | bf16 =>
    have here : roundTo 8 (-126) z = roundTo 8 (-126) r := cell 8 (-126) (by norm_num) (by norm_num) (by norm_num)
    have same : FloatFormat.bf16.round z = FloatFormat.bf16.round r := here
    simp only [Element.roundOnce, F32.roundBf16, same]
  | f32 =>
    have here : roundTo 24 (-126) z = roundTo 24 (-126) r := cell 24 (-126) (by norm_num) (by norm_num) (by norm_num)
    have same : FloatFormat.fp32.round z = FloatFormat.fp32.round r := here
    rw [word_round _ z₀, word_round _ r₀, if_congr edge rfl rfl, same]

set_option maxHeartbeats 1000000 in
theorem quotient_near (element : Element) (wide : element ≠ .f64) (a b : Word) :
    Near element (F64.exactDivision (element.value a 0) (element.value b 0)).value
      ((F64.exactDivision (element.value a 0) (element.value b 0)).round F64.rounded) := by
  cases special : F32.specialQuotient (element.value a 0) (element.value b 0) with
  | some q =>
    left
    have same : F64.exactDivision (element.value a 0) (element.value b 0) = .of q := by simp only [F64.exactDivision, special]
    rw [same, F64.special_round special]
    cases q with
    | nan => rfl
    | inf => rfl
    | finite s m =>
      have zero : m = 0 := by
        generalize element.value a 0 = x at special
        generalize element.value b 0 = y at special
        cases x <;> cases y <;> simp only [F32.specialQuotient] at special <;>
          first | (split_ifs at special <;> simp_all) | simp_all
      subst zero
      cases s <;> simp [Exact.of, Exact.value, signed]
  | none =>
    cases va : element.value a 0 with
    | nan => rw [va] at special; cases special
    | inf s => rw [va] at special; cases vb : element.value b 0 <;> rw [vb] at special <;> cases special
    | finite s m => cases vb : element.value b 0 with
      | nan => rw [va, vb] at special; cases special
      | inf t => rw [va, vb] at special; cases special
      | finite t n =>
        rw [va, vb] at special
        have same : F64.exactDivision (.finite s m) (.finite t n) = .number (signed s m / signed t n) false := by
          rw [F64.exactDivision, special]
        have nonzero : n ≠ 0 ∧ m ≠ 0 := by
          simp only [F32.specialQuotient] at special
          split_ifs at special with h h' <;> first | exact ⟨h, h'⟩ | exact ⟨h, by assumption⟩
        obtain ⟨A, i, countA, lowA, highA, rfl⟩ := word_element wide va
        obtain ⟨B, j, countB, lowB, highB, rfl⟩ := word_element wide vb
        have A₀ : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; simp at nonzero)
        have B₀ : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at nonzero)
        have A₀' : (0 : ℚ) < A := by exact_mod_cast A₀
        have B₀' : (0 : ℚ) < B := by exact_mod_cast B₀
        have shape : (A : ℚ) * 2 ^ i / (B * 2 ^ j) = A / B * 2 ^ (i - j) := by
          rw [zpow_sub₀ two_ne_zero]; field_simp
        set z := (A : ℚ) / B * 2 ^ (i - j) with quotient
        have zPos : 0 < z := by positivity
        have divided : signed s (A * 2 ^ i) / signed t (B * 2 ^ j) = signed (s ^^ t) z := by
          rw [← shape]; cases s <;> cases t <;> simp [signed, neg_div, div_neg]
        have bounds : 2 ^ (-900 : ℤ) ≤ z ∧ z ≤ 2 ^ (900 : ℤ) := by
          have A₁ : (A : ℚ) ≤ 2 ^ (24 : ℤ) := by exact_mod_cast countA.le
          have B₁ : (B : ℚ) ≤ 2 ^ (24 : ℤ) := by exact_mod_cast countB.le
          have one : (1 : ℚ) ≤ A := by exact_mod_cast A₀
          have one' : (1 : ℚ) ≤ B := by exact_mod_cast B₀
          constructor
          · calc (2 : ℚ) ^ (-900 : ℤ) ≤ 2 ^ (-24 : ℤ) * 2 ^ (-269 : ℤ) := by
                  rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              _ ≤ A / B * 2 ^ (i - j) := by
                  have : (2 : ℚ) ^ (-24 : ℤ) ≤ A / B := by
                    rw [zpow_neg, le_div_iff₀ B₀']
                    calc ((2 : ℚ) ^ (24 : ℤ))⁻¹ * B ≤ (2 ^ (24 : ℤ))⁻¹ * 2 ^ (24 : ℤ) := by gcongr
                      _ = 1 := inv_mul_cancel₀ (by positivity)
                      _ ≤ A := one
                  have step : (2 : ℚ) ^ (-269 : ℤ) ≤ 2 ^ (i - j) := zpow_le_zpow_right₀ (by norm_num) (by omega)
                  exact mul_le_mul this step (by positivity) (by positivity)
          · calc (A : ℚ) / B * 2 ^ (i - j) ≤ 2 ^ (24 : ℤ) * 2 ^ (269 : ℤ) := by
                  have : (A : ℚ) / B ≤ 2 ^ (24 : ℤ) := (div_le_self A₀'.le one').trans A₁
                  have step : (2 : ℚ) ^ (i - j) ≤ 2 ^ (269 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
                  exact mul_le_mul this step (by positivity) (by positivity)
              _ ≤ _ := by rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have side (n : ℕ) (k : ℤ) (count : n ≤ 2 ^ 25) (low : -1074 ≤ k) := F64.quotient_side countA B₀ countB A₀ count low bounds.1
        simp only [← quotient] at side
        have rPos : 0 < format.round z := (show (0 : ℚ) < 2 ^ (-900 : ℤ) by positivity).trans_le
          (F64.round_ge (F64.short_power _ (by norm_num)) bounds.1)
        have cell (p : ℕ) (emin : ℤ) (few : p ≤ 24) (low : -1074 ≤ emin - p) (some_ : 0 < p) :
            roundTo p emin z = roundTo p emin (format.round z) :=
          round_cell some_ zPos rPos fun n k count grid =>
            side n k (count.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
        -- The rounded quotient as a value.
        obtain ⟨u, r, finite, number⟩ := F64.rounded_number (x := signed (s ^^ t) z)
          (by rw [signed_abs _ zPos.le]; exact bounds.2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) false
        have signs : format.round (signed (s ^^ t) z) = signed (s ^^ t) (format.round z) := by
          cases (s ^^ t)
          · rfl
          · exact F64.round_neg z
        have value : F64.rounded (signed (s ^^ t) z) false = .finite (s ^^ t) (format.round z) := by
          rw [signs] at number
          have rounded := finite
          unfold F64.rounded at rounded ⊢
          have some_ : signed (s ^^ t) z ≠ 0 := by cases (s ^^ t) <;> simp [signed, zPos.ne']
          rw [ite_eq_right some_] at rounded ⊢
          split_ifs at rounded ⊢ with large
          rw [signs, signed_abs _ rPos.le]
          congr 1
          cases (s ^^ t) <;> simp [signed, zPos, zPos.le]
        have shown : (Exact.number (signed (s ^^ t) z) false).value = .finite (s ^^ t) z := by
          rw [Exact.value, ite_eq_right (by cases (s ^^ t) <;> simp [signed, zPos.ne']), signed_abs _ zPos.le]
          congr 1
          cases (s ^^ t) <;> simp [signed, zPos, zPos.le]
        rw [same, divided, shown, Exact.round, value]
        refine .inr ⟨s ^^ t, z, format.round z, rfl, rfl, zPos, rPos, by simpa using (side 1 0 (by norm_num) (by norm_num)).1, ?_⟩
        have edge := overflow_side zPos rPos (side 33554431 103 (by norm_num) (by norm_num)).1
        exact rounds_same wide _ zPos rPos cell edge

end AMDGPU.Lowering.Rows
