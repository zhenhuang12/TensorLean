import AMDGPU.Lowering.Instr.DoubleIntegersSpec
import AMDGPU.Lowering.Instr.DivideDouble
import AMDGPU.Lowering.Instr.ConversionRows
import AMDGPU.Lowering.Instr.Max3Rows

/-! Proofs for conversions between `.f64` and integers. -/

namespace AMDGPU

namespace F64

open Rounding
open F32 (signed order)
open Lowering.Rows (IntegerRound)

/-- `x` is a number of the format, so that rounding keeps it. -/
def Exactly (x : ℚ) : Prop := ∀ s, ∃ t m, rounded x s = .finite t m ∧ signed t m = x

theorem number_rounded {bits : Double} {x : ℚ} {s : Bool} (value : decode bits = rounded x s) (exact : Exactly x) :
    number? bits = some x := by
  obtain ⟨t, m, finite, same⟩ := exact s
  rw [number_of (value.trans finite), same]

theorem exactly_grid (t : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 53) (low : -1022 ≤ k)
    (fits : (n : ℚ) * 2 ^ (k - 52) ≤ format.maxFinite) : Exactly (signed t (n * 2 ^ (k - 52))) := by
  intro s
  have value := rounded_fits t n k short low fits
  by_cases zero : signed t ((n : ℚ) * 2 ^ (k - 52)) = 0
  · refine ⟨s, 0, ?_, ?_⟩
    · rw [zero]; simp [rounded]
    · rw [zero]; cases s <;> simp [signed]
  · refine ⟨t, _, ?_, rfl⟩
    rw [← value]
    simp only [rounded, zero, ite_false]

theorem code_fits {bits : Double} {s : Bool} {m : ℚ} (value : decode bits = .finite s m) : m ≤ format.maxFinite := by
  obtain ⟨-, n, short, rfl, -⟩ := grid bits value
  have top : exponent bits ≠ 2047 := by
    intro top
    simp only [decode, top] at value
    split_ifs at value
  have small : exponent bits < 2048 := (bits.extractLsb' 52 11).isLt
  rw [maxFinite_eq]
  have count : (n : ℚ) ≤ 2 ^ 53 - 1 := by
    have : (n : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast short
    linarith
  exact mul_le_mul count (two_le (by omega)) (by positivity) (by norm_num)

theorem number_grid {bits : Double} {x : ℚ} (h : number? bits = some x) :
    ∃ (s : Bool) (n : ℕ) (k : ℤ), n < 2 ^ 53 ∧ -1022 ≤ k ∧ x = signed s (n * 2 ^ (k - 52)) ∧
      (n : ℚ) * 2 ^ (k - 52) ≤ format.maxFinite := by
  obtain ⟨s, m, value, rfl⟩ := number_finite h
  have fits := code_fits value
  obtain ⟨-, n, short, rfl, -⟩ := grid bits value
  refine ⟨s, n, max (exponent bits : ℤ) 1 - 1023, short, by omega, ?_, ?_⟩
  · rw [show max (exponent bits : ℤ) 1 - 1023 - 52 = max (exponent bits : ℤ) 1 - 1075 by ring]
  · rwa [show max (exponent bits : ℤ) 1 - 1023 - 52 = max (exponent bits : ℤ) 1 - 1075 by ring]

theorem exactly_number {bits : Double} {x : ℚ} (h : number? bits = some x) : Exactly x := by
  obtain ⟨s, n, k, short, low, rfl, fits⟩ := number_grid h
  exact exactly_grid s n k short.le low fits

theorem fits_of_size {x : ℚ} (small : x ≤ 2 ^ (1000 : ℤ)) : x ≤ format.maxFinite := by
  refine small.trans ?_
  rw [maxFinite_eq]
  have : (2 : ℚ) ^ (1000 : ℤ) = 2 ^ (29 : ℤ) * 2 ^ (971 : ℤ) := by rw [two_join]; norm_num
  rw [this]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- An integer of 53 bits times a power of two. -/
theorem exactly_scaled (z : ℤ) (k : ℤ) (short : |z| ≤ 2 ^ 53) (low : -100 ≤ k) (high : k ≤ 100) : Exactly (z * 2 ^ k) := by
  have count : z.natAbs ≤ 2 ^ 53 := by
    have : ((z.natAbs : ℕ) : ℤ) ≤ 2 ^ 53 := by rwa [Int.natCast_natAbs]
    exact_mod_cast this
  have cast : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have form : (z : ℚ) * 2 ^ k = signed (decide (z < 0)) ((z.natAbs : ℕ) * 2 ^ (k + 52 - 52)) := by
    rw [cast, show k + 52 - 52 = k by ring]
    by_cases negative : z < 0
    · have : (z : ℚ) < 0 := by exact_mod_cast negative
      simp [signed, negative, abs_of_neg this]
    · have : (0 : ℚ) ≤ z := by exact_mod_cast not_lt.mp negative
      simp [signed, negative, abs_of_nonneg this]
  rw [form]
  refine exactly_grid _ _ _ count (by omega) (fits_of_size ?_)
  have first : ((z.natAbs : ℕ) : ℚ) ≤ 2 ^ (53 : ℤ) := by exact_mod_cast count
  calc ((z.natAbs : ℕ) : ℚ) * 2 ^ (k + 52 - 52) ≤ 2 ^ (53 : ℤ) * 2 ^ (100 : ℤ) :=
        mul_le_mul first (two_le (by omega)) (by positivity) (by positivity)
    _ ≤ _ := by rw [two_join]; exact two_le (by norm_num)

theorem exactly_integer (z : ℤ) (short : |z| ≤ 2 ^ 53) : Exactly z := by
  simpa using exactly_scaled z 0 short (by norm_num) (by norm_num)

/-- The integer near a number of the format is in the format. -/
theorem exactly_round (mode : IntegerRound) {bits : Double} {x : ℚ} (h : number? bits = some x) :
    Exactly (mode.round x : ℚ) := by
  have near := Lowering.Rows.takes_near mode x _ (Lowering.Rows.round_takes mode x)
  have self := exactly_number h
  obtain ⟨s, n, k, short, low, value, fits⟩ := number_grid h
  rcases le_or_gt 52 k with whole | part
  · obtain ⟨X, integer⟩ : ∃ X : ℤ, x = X := by
      refine ⟨if s then -(n * 2 ^ (k - 52).toNat : ℕ) else (n * 2 ^ (k - 52).toNat : ℕ), ?_⟩
      have power : (2 : ℚ) ^ (k - 52) = ((2 ^ (k - 52).toNat : ℕ) : ℚ) := by
        rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rfl
      rw [value, power]
      cases s <;> simp [signed]
    have same : (mode.round x : ℚ) = x := by
      rw [integer]
      have floor : ⌊(X : ℚ)⌋ = X := Int.floor_intCast X
      have ceil : ⌈(X : ℚ)⌉ = X := Int.ceil_intCast X
      cases mode <;> simp [IntegerRound.round, F32.nearestEven]
    rw [same]
    exact self
  · refine exactly_integer _ ?_
    have small : |x| ≤ 2 ^ 52 := by
      have count : (n : ℚ) ≤ 2 ^ 53 := by exact_mod_cast short.le
      have product : (n : ℚ) * 2 ^ (k - 52) ≤ 2 ^ 53 * 2 ^ (-1 : ℤ) :=
        mul_le_mul count (two_le (by omega)) (by positivity) (by norm_num)
      have nonneg : (0 : ℚ) ≤ n * 2 ^ (k - 52) := by positivity
      have size : |x| = n * 2 ^ (k - 52) := by
        rw [value]
        cases s
        · exact abs_of_nonneg nonneg
        · exact (abs_neg _).trans (abs_of_nonneg nonneg)
      rw [size]
      exact product.trans (by norm_num)
    generalize mode.round x = z at near ⊢
    have bound : |(z : ℚ)| ≤ 2 ^ 53 := by
      have := abs_sub_abs_le_abs_sub (z : ℚ) x
      rw [abs_sub_comm] at near
      norm_num at small ⊢
      linarith
    exact_mod_cast bound

theorem decode_integral (target : Target) (mode : IntegerRound) (bits b c : Double) :
    decode (mode.opcode64.eval target bits b c) = match decode bits with
      | .finite s m => rounded (mode.round (signed s m) : ℚ) s
      | value => value := by
  have form : ∃ op, mode.opcode64.eval target bits b c = withNaN target op [bits] (toIntegral mode.round bits) := by
    cases mode <;> exact ⟨_, rfl⟩
  obtain ⟨op, eval⟩ := form
  rw [eval, decode_withNaN, toIntegral]
  cases h : decode bits with
  | finite s m => exact decode_ofExact _ _
  | inf s => exact h
  | nan => exact h

theorem integral_number (target : Target) (mode : IntegerRound) {bits b c : Double} {x : ℚ} (h : number? bits = some x) :
    number? (mode.opcode64.eval target bits b c) = some (mode.round x : ℚ) := by
  have exact := exactly_round mode h
  obtain ⟨s, m, value, rfl⟩ := number_finite h
  have eval := decode_integral target mode bits b c
  rw [value] at eval
  exact number_rounded eval exact

/-- The conversion of an integral number. -/
theorem toInteger_number (low high : ℤ) {bits : Double} {z : ℤ} (h : number? bits = some (z : ℚ)) :
    toInteger low high bits = BitVec.ofInt 32 (max low (min high z)) := by
  obtain ⟨s, m, finite, same⟩ := number_finite h
  have whole : (if s then -⌊m⌋ else ⌊m⌋) = z := by
    cases s
    · have : m = z := same.symm
      simp [this]
    · have : m = ((-z : ℤ) : ℚ) := by
        simp only [signed, ite_true] at same
        push_cast
        linarith
      simp only [ite_true]
      rw [this, Int.floor_intCast]
      omega
  simp only [toInteger, finite, whole]

theorem toInt_eq (signed : Bool) (bits : Double) :
    toInt signed bits = toInteger (Lowering.Rows.integerLow signed 32) (Lowering.Rows.integerHigh signed 32) bits := by
  cases signed <;> rfl

theorem ofInt_number (signed : Bool) (bits : Word) :
    number? (ofInt signed bits) = some ((if signed then bits.toInt else bits.toNat : ℤ) : ℚ) := by
  refine number_rounded (decode_ofExact _ _) (exactly_integer _ ?_)
  have := bits.isLt
  have := Lowering.Rows.toInt_cases bits
  rw [abs_le]
  cases signed <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs at this <;> constructor <;> omega

/-! ### The two words of a 64-bit integer -/

theorem order_number {bits : Double} {x : ℚ} (h : number? bits = some x) :
    order (decode bits) = some ((x : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  obtain ⟨s, m, value, rfl⟩ := number_finite h
  rw [value]; rfl

theorem number_order {bits : Double} {x : ℚ} (h : order (decode bits) = some ((x : WithTop ℚ) : WithBot (WithTop ℚ))) :
    number? bits = some x := by
  unfold number?
  cases value : decode bits with
  | nan => rw [value] at h; cases h
  | inf s =>
    rw [value] at h
    cases s <;> simp [order, ← WithBot.coe_top] at h
  | finite s m =>
    rw [value] at h
    simpa [order] using h

theorem ldexp_number (target : Target) {bits : Double} {z : ℤ} (h : number? bits = some (z : ℚ)) :
    number? (ldexp target bits (-32)) = some ((z : ℚ) * 2 ^ (-32 : ℤ)) := by
  have power : (-32 : Word).toInt = -32 := by decide
  have exact : Exactly ((z : ℚ) * 2 ^ (-32 : ℤ)) := by
    rcases le_or_gt |z| (2 ^ 53) with short | long
    · exact exactly_scaled z (-32) short (by norm_num) (by norm_num)
    · obtain ⟨s, n, k, short, low, value, fits⟩ := number_grid h
      have large : 0 ≤ k := by
        by_contra negative
        have size : |(z : ℚ)| = n * 2 ^ (k - 52) := by
          have nonneg : (0 : ℚ) ≤ n * 2 ^ (k - 52) := by positivity
          rw [value]
          cases s
          · exact abs_of_nonneg nonneg
          · exact (abs_neg _).trans (abs_of_nonneg nonneg)
        have count : (n : ℚ) ≤ 2 ^ 53 := by exact_mod_cast short.le
        have product : (n : ℚ) * 2 ^ (k - 52) ≤ 2 ^ 53 * 2 ^ (-52 : ℤ) :=
          mul_le_mul count (two_le (by omega)) (by positivity) (by norm_num)
        have : (2 ^ 53 : ℚ) < |(z : ℚ)| := by exact_mod_cast long
        rw [size] at this
        have := this.trans_le product
        norm_num at this
      have move : (z : ℚ) * 2 ^ (-32 : ℤ) = signed s (n * 2 ^ (k - 32 - 52)) := by
        have : (n : ℚ) * 2 ^ (k - 32 - 52) = n * 2 ^ (k - 52) * 2 ^ (-32 : ℤ) := by
          rw [mul_assoc, two_join]; congr 2; ring
        rw [this, value]
        cases s <;> simp [signed]
      rw [move]
      refine exactly_grid s n (k - 32) short.le (by omega) (le_trans ?_ fits)
      exact mul_le_mul_of_nonneg_left (two_le (by omega)) (Nat.cast_nonneg _)
  obtain ⟨s, m, value, same⟩ := number_finite h
  have eval := decode_ldexp target bits (-32)
  rw [value, power] at eval
  simp only [← same] at eval
  exact number_rounded eval exact

theorem floor_scaled (z : ℤ) : ⌊(z : ℚ) * 2 ^ (-32 : ℤ)⌋ = z / 2 ^ 32 := by
  rw [Int.floor_eq_iff]
  have split := Int.emod_add_mul_ediv z (2 ^ 32)
  have low := Int.emod_nonneg z (show (2 ^ 32 : ℤ) ≠ 0 by norm_num)
  have high := Int.emod_lt_of_pos z (show (0 : ℤ) < 2 ^ 32 by norm_num)
  generalize z / 2 ^ 32 = q at *
  generalize z % 2 ^ 32 = r at *
  have value : (z : ℚ) = r + 2 ^ 32 * q := by rw [← split]; push_cast; ring
  have first : (0 : ℚ) ≤ r := by exact_mod_cast low
  have second : (r : ℚ) < 2 ^ 32 := by exact_mod_cast high
  rw [value, show (2 : ℚ) ^ (-32 : ℤ) = 1 / 2 ^ 32 by norm_num]
  constructor <;> field_simp <;> linarith

/-- The low word of a number is clamped by the conversion. -/
theorem low_word {bits : Double} {e : ℤ} {s : Bool} (value : decode bits = rounded (e : ℚ) s) :
    toInt false bits = BitVec.ofInt 32 (max 0 (min (2 ^ 32 - 1) e)) := by
  rcases le_or_gt |e| (2 ^ 53) with short | long
  · exact toInteger_number 0 (2 ^ 32 - 1) (number_rounded value (exactly_integer e short))
  have nonzero : (e : ℚ) ≠ 0 := by
    intro zero
    have : e = 0 := by exact_mod_cast zero
    rw [this] at long
    norm_num at long
  simp only [toInt, Bool.false_eq_true, ite_false, toInteger, value, rounded, nonzero]
  have sizeQ : (2 ^ 53 : ℚ) < |(e : ℚ)| := by exact_mod_cast long
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · have below : e < 0 := by exact_mod_cast negative
    have clamp : max 0 (min (2 ^ 32 - 1) e) = 0 := by omega
    rw [clamp]
    split_ifs with large
    · simp [negative]
    · have : 0 ≤ ⌊|format.round (e : ℚ)|⌋ := Int.floor_nonneg.mpr (abs_nonneg _)
      simp only [negative, decide_true, ite_true]
      congr 1
      omega
  · have above : 2 ^ 53 < e := by
      have : 0 < e := by exact_mod_cast positive
      rwa [abs_of_pos this] at long
    have clamp : max 0 (min (2 ^ 32 - 1) e) = 2 ^ 32 - 1 := by omega
    rw [clamp]
    have sign : ¬(e : ℚ) < 0 := not_lt.mpr (le_of_lt positive)
    split_ifs with large
    · simp [sign]
    · have error := round_relative (e : ℚ) (le_trans (by
        exact (two_le (show (-1022 : ℤ) ≤ 0 by norm_num)).trans (by norm_num)) sizeQ.le)
      have triangle := abs_sub_abs_le_abs_sub (e : ℚ) (format.round e)
      rw [abs_sub_comm] at triangle
      have bound : ((2 ^ 32 : ℤ) : ℚ) ≤ |format.round (e : ℚ)| := by
        push_cast
        norm_num at error sizeQ ⊢
        linarith
      have := Int.le_floor.mpr bound
      simp only [sign, decide_false, Bool.false_eq_true, ite_false]
      congr 1
      omega

theorem join_words (signed : Bool) (z : ℤ) :
    let low := Lowering.Rows.integerLow signed 32
    let high := Lowering.Rows.integerHigh signed 32
    BitVec.ofInt 32 (max low (min high (z / 2 ^ 32))) ++
        BitVec.ofInt 32 (max 0 (min (2 ^ 32 - 1) (z - min (max (z / 2 ^ 32) low) high * 2 ^ 32))) =
      BitVec.ofInt 64 (max (Lowering.Rows.integerLow signed 64) (min (Lowering.Rows.integerHigh signed 64) z)) := by
  intro low high
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofInt, low, high]
  cases signed <;>
    simp only [Lowering.Rows.integerLow, Lowering.Rows.integerHigh, Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub] <;>
    norm_num <;> omega

/-- What `doubleToPair` computes in a lane. -/
def toPair (target : Target) (mode : IntegerRound) (signed : Bool) (x : Double) : BitVec 64 :=
  let whole := mode.opcode64.eval target x 0 0
  let high := F64Op.floor.eval target (ldexp target whole (-32)) 0 0
  let least := F64Op.max.eval target high (Lowering.Rows.highLowest signed) 0
  let clamped := F64Op.min.eval target least (Lowering.Rows.highLargest signed) 0
  toInt signed high ++ toInt false (F64Op.fma.eval target clamped 0xc1f0000000000000 whole)

theorem constant_numbers (signed : Bool) :
    number? (Lowering.Rows.highLowest signed) = some ((Lowering.Rows.integerLow signed 32 : ℤ) : ℚ) ∧
    number? (Lowering.Rows.highLargest signed) = some ((Lowering.Rows.integerHigh signed 32 : ℤ) : ℚ) ∧
    decode 0xc1f0000000000000 = .finite true (2 ^ 32) := by
  refine ⟨?_, ?_, ?_⟩
  · cases signed <;>
      norm_num [number?, decode, exponent, Lowering.Rows.highLowest, Lowering.Rows.integerLow, F32.signed, zpow_ofNat]
  · cases signed <;>
      norm_num [number?, decode, exponent, Lowering.Rows.highLargest, Lowering.Rows.integerHigh, F32.signed, zpow_ofNat]
  · norm_num [decode, exponent, zpow_ofNat]

theorem to_pair (target : Target) (mode : IntegerRound) (signed : Bool) (x : Double) :
    Lowering.Rows.ClampedInteger mode (Lowering.Rows.integerLow signed 64) (Lowering.Rows.integerHigh signed 64) x
      (toPair target mode signed x) := by
  obtain ⟨lowest, largest, factor⟩ := constant_numbers signed
  have integral := decode_integral target mode x 0 0
  have fma := fun clamped whole => double_expected.2.2.1 target clamped 0xc1f0000000000000 whole
  refine ⟨fun y h => ⟨mode.round y, Lowering.Rows.round_takes mode y, ?_⟩, fun negative h => ?_, fun h => ?_⟩
  · have whole := integral_number target mode (b := 0) (c := 0) h
    have high := integral_number target .down (b := 0) (c := 0) (ldexp_number target whole)
    change number? (F64Op.floor.eval target _ 0 0) = some ((⌊_⌋ : ℤ) : ℚ) at high
    rw [floor_scaled] at high
    have least := Lowering.Rows.double_max_order target _ _ 0 (order_number high) (order_number lowest)
    have clamped := Lowering.Rows.double_min_order target _ _ 0 least (order_number largest)
    have number := number_order (x := ((min (max (mode.round y / 2 ^ 32) (Lowering.Rows.integerLow signed 32))
      (Lowering.Rows.integerHigh signed 32) : ℤ) : ℚ)) (clamped.trans (by push_cast; rfl))
    obtain ⟨s, m, valueC, sameC⟩ := number_finite number
    obtain ⟨t, n, valueW, sameW⟩ := number_finite whole
    have rest := fma (F64Op.min.eval target (F64Op.max.eval target
      (F64Op.floor.eval target (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0)
      (Lowering.Rows.highLowest signed) 0) (Lowering.Rows.highLargest signed) 0) (mode.opcode64.eval target x 0 0)
    rw [valueC, factor, valueW] at rest
    simp only [Exact.fma, Exact.round, ← sameC, ← sameW] at rest
    have exact : ((min (max (mode.round y / 2 ^ 32) (Lowering.Rows.integerLow signed 32))
        (Lowering.Rows.integerHigh signed 32) : ℤ) : ℚ) * F32.signed true (2 ^ 32) + (mode.round y : ℚ) =
        ((mode.round y - min (max (mode.round y / 2 ^ 32) (Lowering.Rows.integerLow signed 32))
          (Lowering.Rows.integerHigh signed 32) * 2 ^ 32 : ℤ) : ℚ) := by
      simp only [F32.signed, ite_true]
      push_cast
      ring
    rw [exact] at rest
    rw [toPair]
    rw [low_word rest, toInt_eq, toInteger_number _ _ high]
    exact join_words signed (mode.round y)
  · rw [h] at integral
    have scaled := decode_ldexp target (mode.opcode64.eval target x 0 0) (-32)
    rw [integral] at scaled
    have high := decode_integral target .down (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0
    rw [scaled] at high
    change decode (F64Op.floor.eval target _ 0 0) = .inf negative at high
    have place : order (decode (F64Op.floor.eval target (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0)) =
      some (if negative then ⊥ else ⊤) := by rw [high]; cases negative <;> rfl
    have least := Lowering.Rows.double_max_order target _ _ 0 place (order_number lowest)
    have clamped := Lowering.Rows.double_min_order target _ _ 0 least (order_number largest)
    have number : ∃ y, number? (F64Op.min.eval target (F64Op.max.eval target
        (F64Op.floor.eval target (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0)
        (Lowering.Rows.highLowest signed) 0) (Lowering.Rows.highLargest signed) 0) = some y := by
      cases negative
      · exact ⟨_, number_order (clamped.trans (by simp only [Bool.false_eq_true, ite_false, top_sup_eq, top_inf_eq]; rfl))⟩
      · exact ⟨_, number_order (clamped.trans (by simp only [ite_true, bot_sup_eq]; rw [← WithBot.coe_inf, ← WithTop.coe_inf]))⟩
    obtain ⟨y, number⟩ := number
    obtain ⟨s, m, valueC, -⟩ := number_finite number
    have rest := fma (F64Op.min.eval target (F64Op.max.eval target
      (F64Op.floor.eval target (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0)
      (Lowering.Rows.highLowest signed) 0) (Lowering.Rows.highLargest signed) 0) (mode.opcode64.eval target x 0 0)
    rw [valueC, factor, integral] at rest
    simp only [Exact.fma, Exact.round] at rest
    rw [toPair]
    simp only [toInt_eq, toInteger, high, rest]
    cases signed <;> cases negative <;> decide
  · rw [h] at integral
    have scaled := decode_ldexp target (mode.opcode64.eval target x 0 0) (-32)
    rw [integral] at scaled
    have high := decode_integral target .down (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0
    rw [scaled] at high
    change decode (F64Op.floor.eval target _ 0 0) = .nan at high
    have rest := fma (F64Op.min.eval target (F64Op.max.eval target
      (F64Op.floor.eval target (ldexp target (mode.opcode64.eval target x 0 0) (-32)) 0 0)
      (Lowering.Rows.highLowest signed) 0) (Lowering.Rows.highLargest signed) 0) (mode.opcode64.eval target x 0 0)
    rw [factor, integral] at rest
    have none : ∀ value, (Exact.fma value (.finite true (2 ^ 32)) .nan).round rounded = .nan := by
      intro value; cases value <;> rfl
    rw [none] at rest
    rw [toPair]
    simp only [toInt_eq, toInteger, high, rest]
    decide

end F64

namespace Lowering.Rows

theorem double_integral_expected : DoubleIntegralExpected := by
  intro target mode dst a r
  refine double_result (fun _ => rfl) fun lane => ?_
  have eval := F64.decode_integral target mode (r.fsrc64 lane ⟨a, false⟩) 0 0
  refine ⟨fun x h => ⟨mode.round x, round_takes mode x, F64.integral_number target mode h⟩, fun negative h => ?_, fun h => ?_⟩
  · rw [h] at eval; exact eval
  · rw [h] at eval; exact eval

theorem double_to_word_expected : DoubleToWordExpected := by
  intro target mode signed dst a temp r
  let steps : List LaneStep := [
    .two (.f64 target mode.opcode64 temp (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0)) temp
      fun view => mode.opcode64.eval target (view.pair a) 0 0,
    .one (.cvtIntF64 signed dst (doubleRegister temp)) dst fun view => F64.toInt signed (view.pair temp)]
  obtain ⟨r', run⟩ := lanes_plain steps (by
    simp only [steps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine run.typed rfl (by simp [steps, LaneStep.words]) fun lane => ?_
  simp only [steps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, Nat.left_eq_add, one_ne_zero, ite_false,
    pair_code]
  change ClampedInteger _ _ _ (r.vsrc64 lane (.vgpr a)) (F64.toInt signed (mode.opcode64.eval target (r.vsrc64 lane (.vgpr a)) 0 0))
  generalize r.vsrc64 lane (.vgpr a) = operand
  have eval := F64.decode_integral target mode operand 0 0
  rw [F64.toInt_eq]
  refine ⟨fun x h => ⟨mode.round x, round_takes mode x, F64.toInteger_number _ _ (F64.integral_number target mode h)⟩,
    fun negative h => ?_, fun h => ?_⟩
  · rw [h] at eval
    simp only [F64.toInteger, eval]
  · rw [h] at eval
    simp only [F64.toInteger, eval]

theorem word_to_double_expected : WordToDoubleExpected := by
  intro signed dst a r
  exact double_result (fun _ => rfl) fun lane => F64.ofInt_number signed _

/-- A constant in a pair, in a run of lane steps. -/
def loadDoubleSteps (dst : Nat) (code : Double) : List LaneStep :=
  [.one (.vop1 .mov dst (.scalar (.lit (code.extractLsb' 0 32)))) dst fun _ => code.extractLsb' 0 32,
    .one (.vop1 .mov (dst + 1) (.scalar (.lit (code.extractLsb' 32 32)))) (dst + 1) fun _ => code.extractLsb' 32 32]

def doubleToPairSteps (target : Target) (mode : IntegerRound) (signed : Bool) (dst a temp : Nat) : List LaneStep :=
  let zero := doubleLiteral 0
  let high := doubleRegister (temp + 2)
  let constant := doubleRegister (temp + 4)
  [.two (.f64 target mode.opcode64 temp (doubleRegister a) zero zero) temp fun view => mode.opcode64.eval target (view.pair a) 0 0,
    .one (.vop1 .mov (temp + 4) (.scalar (.lit (-32)))) (temp + 4) fun _ => -32,
    .two (.f64Ldexp target (temp + 2) (doubleRegister temp) (.vgpr (temp + 4))) (temp + 2)
      fun view => F64.ldexp target (view.pair temp) (view.word (temp + 4)),
    .two (.f64 target .floor (temp + 2) high zero zero) (temp + 2)
      fun view => F64Op.floor.eval target (view.pair (temp + 2)) 0 0,
    .one (.cvtIntF64 signed (dst + 1) high) (dst + 1) fun view => F64.toInt signed (view.pair (temp + 2))] ++
  loadDoubleSteps (temp + 4) (highLowest signed) ++
  .two (.f64 target .max (temp + 2) high constant zero) (temp + 2)
    (fun view => F64Op.max.eval target (view.pair (temp + 2)) (view.pair (temp + 4)) 0) ::
  loadDoubleSteps (temp + 4) (highLargest signed) ++
  .two (.f64 target .min (temp + 2) high constant zero) (temp + 2)
    (fun view => F64Op.min.eval target (view.pair (temp + 2)) (view.pair (temp + 4)) 0) ::
  loadDoubleSteps (temp + 4) 0xc1f0000000000000 ++
  [.two (.f64 target .fma (temp + 2) high constant (doubleRegister temp)) (temp + 2)
      fun view => F64Op.fma.eval target (view.pair (temp + 2)) (view.pair (temp + 4)) (view.pair temp),
    .one (.cvtIntF64 false dst high) dst fun view => F64.toInt false (view.pair (temp + 2))]

theorem double_to_pair_expected : DoubleToPairExpected := by
  intro target mode signed dst a temp r away
  obtain ⟨r', run⟩ := lanes_plain (doubleToPairSteps target mode signed dst a temp) (by
    simp only [doubleToPairSteps, loadDoubleSteps, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ => rfl) rfl r
  refine run.double rfl (fun index member => ?_) fun lane => ?_
  · simp only [doubleToPairSteps, loadDoubleSteps, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      LaneStep.words, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [List.mem_cons, mem_block]
    omega
  · have value : (runLanes (doubleToPairSteps target mode signed dst a temp) (viewOf r [] lane)).pair dst =
        F64.toPair target mode signed (r.vsrc64 lane (.vgpr a)) := by
      have apart (k : Nat) (small : k < 6) : temp + k ≠ dst ∧ temp + k ≠ dst + 1 ∧ dst ≠ temp + k ∧ dst + 1 ≠ temp + k := by omega
      have start : temp ≠ dst ∧ temp ≠ dst + 1 ∧ dst ≠ temp ∧ dst + 1 ≠ temp := by omega
      have h1 := apart 1 (by norm_num)
      have h2 := apart 2 (by norm_num)
      have h3 := apart 3 (by norm_num)
      have h4 := apart 4 (by norm_num)
      have h5 := apart 5 (by norm_num)
      simp only [doubleToPairSteps, loadDoubleSteps, List.cons_append, List.nil_append, runLanes, List.foldl, LaneStep.apply,
        LaneView.pair, start, h1, h2, h3, h4, h5, ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_cancel_iff,
        Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero, one_ne_zero, pair_code]
      rfl
    rw [value]
    exact F64.to_pair target mode signed _

/-- What `pairToDouble` computes in a lane. -/
def ofPair (target : Target) (signed : Bool) (high low : Word) : Double :=
  F64Op.add.eval target (F64.ldexp target (F64.ofInt signed high) 32) (F64.ofInt false low) 0

theorem of_pair (target : Target) (signed : Bool) (high low : Word) :
    F64.number? (ofPair target signed high low) =
      some (F64.format.round ((if signed then (high ++ low).toInt else (high ++ low).toNat : ℤ) : ℚ)) := by
  have join : (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]
  have first := F64.ofInt_number signed high
  have second := F64.ofInt_number false low
  have small := low.isLt
  have large := high.isLt
  have power : (32 : Word).toInt = 32 := by decide
  have range := toInt_cases high
  generalize wide : (if signed then high.toInt else high.toNat : ℤ) = top at first
  have bound : |top| ≤ 2 ^ 32 := by
    rw [abs_le, ← wide]
    cases signed <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs at range <;> constructor <;> omega
  have total : (if signed then (high ++ low).toInt else (high ++ low).toNat : ℤ) = top * 2 ^ 32 + low.toNat := by
    rw [← wide, BitVec.toInt_eq_toNat_cond, join]
    cases signed <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs at range ⊢ <;> push_cast <;> omega
  have scaled : F64.number? (F64.ldexp target (F64.ofInt signed high) 32) = some ((top : ℚ) * 2 ^ (32 : ℤ)) := by
    obtain ⟨s, m, value, same⟩ := F64.number_finite first
    have eval := F64.decode_ldexp target (F64.ofInt signed high) 32
    rw [value, power] at eval
    simp only [← same] at eval
    exact F64.number_rounded eval (F64.exactly_scaled top 32 (bound.trans (by norm_num)) (by norm_num) (by norm_num))
  obtain ⟨s, m, valueH, sameH⟩ := F64.number_finite scaled
  obtain ⟨t, n, valueL, sameL⟩ := F64.number_finite second
  have sum := F64.double_expected.1 target (F64.ldexp target (F64.ofInt signed high) 32) (F64.ofInt false low) 0
  rw [valueH, valueL] at sum
  simp only [Exact.add, Exact.round, ← sameH, ← sameL] at sum
  have exact : (top : ℚ) * 2 ^ (32 : ℤ) + ((if false = true then low.toInt else low.toNat : ℤ) : ℚ) =
      ((top * 2 ^ 32 + low.toNat : ℤ) : ℚ) := by
    push_cast
    norm_num
  rw [exact] at sum
  have size : |((top * 2 ^ 32 + low.toNat : ℤ) : ℚ)| ≤ 2 ^ (1022 : ℤ) := by
    have whole : |top * 2 ^ 32 + low.toNat| ≤ (2 : ℤ) ^ 65 := by
      rw [abs_le] at bound ⊢
      constructor <;> omega
    have : |((top * 2 ^ 32 + low.toNat : ℤ) : ℚ)| ≤ 2 ^ (65 : ℤ) := by exact_mod_cast whole
    exact this.trans (F64.two_le (by norm_num))
  obtain ⟨u, k, finite, same⟩ := F64.rounded_number size (s && t)
  rw [total, ← same]
  exact F64.number_of (sum.trans finite)

theorem pair_to_double_expected : PairToDoubleExpected := by
  intro target signed dst a temp r away
  let steps : List LaneStep := [
    .two (.cvtF64Int signed (temp + 2) (.vgpr (a + 1))) (temp + 2) fun view => F64.ofInt signed (view.word (a + 1)),
    .two (.cvtF64Int false temp (.vgpr a)) temp fun view => F64.ofInt false (view.word a),
    .two (.f64Ldexp target (temp + 2) (doubleRegister (temp + 2)) (.scalar (.lit 32))) (temp + 2)
      fun view => F64.ldexp target (view.pair (temp + 2)) 32,
    .two (.f64 target .add dst (doubleRegister (temp + 2)) (doubleRegister temp) (doubleLiteral 0)) dst
      fun view => F64Op.add.eval target (view.pair (temp + 2)) (view.pair temp) 0]
  obtain ⟨r', run⟩ := lanes_plain steps (by
    simp only [steps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine run.double rfl (fun index member => ?_) fun lane => ?_
  · simp only [steps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words, List.mem_cons,
      List.not_mem_nil, or_false] at member
    simp only [List.mem_cons, mem_block]
    omega
  · have value : (runLanes steps (viewOf r [] lane)).pair dst =
        ofPair target signed (r.vgpr (a + 1))[lane] (r.vgpr a)[lane] := by
      have low : a ≠ temp + 2 ∧ a ≠ temp + 3 := by omega
      simp only [steps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, low, ite_true, ite_false, Nat.add_assoc,
        Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero,
        one_ne_zero, pair_code]
      rfl
    rw [value]
    exact of_pair target signed _ _

end Lowering.Rows

end AMDGPU
