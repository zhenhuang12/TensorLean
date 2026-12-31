import AMDGPU.Symbolic.Softmax.Levels

/-!
One block of keys of a softmax that is computed block by block. The kernel keeps the largest score `m` so far,
the sum of `e ^ (score - m)` and the weighted sums of the values. A new block may raise `m`, so it scales both
sums by `e ^ (m - m')` before it adds its own keys. The errors grow by a constant for each block, whatever the
number of keys in the block is.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset

/-- The error of a rounded score. -/
def scoreError : ℝ := 94 / 100000

/-- `m` is a largest score of the keys that satisfy `p`. -/
abbrev Best (score : ℕ → ℝ) (p : ℕ → Prop) (m : WithBot ℚ) : Prop := BestOf scoreError score p m

/-- The weight of a key relative to the number `m` that the kernel subtracts. -/
def weight (score : ℕ → ℝ) (m : ℚ) (key : ℕ) : ℝ := Real.exp (score key - m)

def mass (score : ℕ → ℝ) (m : ℚ) (keys : Finset ℕ) : ℝ := ∑ key ∈ keys, weight score m key
def column (score value : ℕ → ℝ) (m : ℚ) (keys : Finset ℕ) : ℝ := ∑ key ∈ keys, value key * weight score m key
def columnSize (score value : ℕ → ℝ) (m : ℚ) (keys : Finset ℕ) : ℝ :=
  ∑ key ∈ keys, |value key| * weight score m key

variable {score value : ℕ → ℝ} {m m' : ℚ} {n n' : ℕ}

theorem weight_pos (score : ℕ → ℝ) (m : ℚ) (key : ℕ) : 0 < weight score m key := Real.exp_pos _

theorem weight_le (best : Best score (· < n) m) {key : ℕ} (small : key < n) : weight score m key ≤ 101 / 100 := by
  have less : score key - m ≤ 1 / 1000 := by
    have := best.2 key small
    norm_num [scoreError] at this
    linarith
  refine (Real.exp_le_exp.mpr less).trans ?_
  have := Real.abs_exp_sub_one_sub_id_le (x := (1 / 1000 : ℝ)) (by norm_num)
  linarith [(abs_le.mp this).2]

theorem mass_nonneg (score : ℕ → ℝ) (m : ℚ) (keys : Finset ℕ) : 0 ≤ mass score m keys :=
  sum_nonneg fun _ _ => (weight_pos _ _ _).le

theorem mass_ge (best : Best score (· < n) m) : 99 / 100 ≤ mass score m (range n) := by
  obtain ⟨⟨key, small, close⟩, -⟩ := best
  have one : 99 / 100 ≤ weight score m key := by
    have := Real.add_one_le_exp (score key - m)
    norm_num [scoreError] at close
    unfold weight
    linarith [(abs_le.mp close).2]
  exact one.trans (single_le_sum (f := weight score m) (fun _ _ => (weight_pos _ _ _).le) (mem_range.mpr small))

theorem mass_le (best : Best score (· < n) m) : mass score m (range n) ≤ 101 / 100 * n := by
  refine (sum_le_sum fun key member => weight_le best (mem_range.mp member)).trans ?_
  simp [mul_comm]

theorem columnSize_nonneg (score value : ℕ → ℝ) (m : ℚ) (keys : Finset ℕ) : 0 ≤ columnSize score value m keys :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (weight_pos _ _ _).le

theorem column_le (score value : ℕ → ℝ) (m : ℚ) (keys : Finset ℕ) :
    |column score value m keys| ≤ columnSize score value m keys := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun key _ => ?_))
  rw [abs_mul, abs_of_pos (weight_pos _ _ _)]

theorem columnSize_le (sizes : ∀ key, |value key| ≤ 6) (m : ℚ) (keys : Finset ℕ) :
    columnSize score value m keys ≤ 6 * mass score m keys := by
  rw [mass, mul_sum]
  exact sum_le_sum fun key _ => mul_le_mul_of_nonneg_right (sizes key) (weight_pos _ _ _).le

/-! ### A change of the subtracted number -/

theorem weight_moved (m m' : ℚ) (key : ℕ) :
    weight score m' key = weight score m key * Real.exp ((m : ℝ) - m') := by
  rw [weight, weight, ← Real.exp_add]
  ring_nf

theorem mass_moved (m m' : ℚ) (keys : Finset ℕ) :
    mass score m' keys = mass score m keys * Real.exp ((m : ℝ) - m') := by
  rw [mass, mass, sum_mul]
  exact sum_congr rfl fun key _ => weight_moved m m' key

theorem column_moved (m m' : ℚ) (keys : Finset ℕ) :
    column score value m' keys = column score value m keys * Real.exp ((m : ℝ) - m') := by
  rw [column, column, sum_mul]
  exact sum_congr rfl fun key _ => by rw [weight_moved m m' key, mul_assoc]

theorem columnSize_moved (m m' : ℚ) (keys : Finset ℕ) :
    columnSize score value m' keys = columnSize score value m keys * Real.exp ((m : ℝ) - m') := by
  rw [columnSize, columnSize, sum_mul]
  exact sum_congr rfl fun key _ => by rw [weight_moved m m' key, mul_assoc]

theorem range_split (f : ℕ → ℝ) (le : n ≤ n') :
    ∑ key ∈ range n', f key = ∑ key ∈ range n, f key + ∑ key ∈ Ico n n', f key :=
  (sum_range_add_sum_Ico f le).symm

/-! ### The invariant -/

/-- The relative error of the sum of the weights after `blocks` blocks. -/
def massError (blocks : ℕ) : ℝ := 14 / 10000 + 3 / 10000 * blocks

/-- The relative and the absolute error of a weighted sum of values after `blocks` blocks. -/
def columnError (blocks : ℕ) : ℝ := 54 / 10000 + 4 / 10000 * blocks
def columnFloor (blocks : ℕ) : ℝ := 1 / 10 ^ 12 * blocks

/-- `l` is the sum of the weights of the first `n` keys. Before the first block any small number is allowed,
because the kernel multiplies it by `e ^ -∞ = 0`. -/
def MassNear (score : ℕ → ℝ) (blocks n : ℕ) : WithBot ℚ → ℚ → Prop
  | ⊥, l => |(l : ℝ)| ≤ 1
  | (m : ℚ), l => |(l : ℝ) - mass score m (range n)| ≤ massError blocks * mass score m (range n)

/-- `s` is the weighted sum of the first `n` values. -/
def ColumnNear (score value : ℕ → ℝ) (blocks n : ℕ) : WithBot ℚ → ℚ → Prop
  | ⊥, s => |(s : ℝ)| ≤ 1
  | (m : ℚ), s => |(s : ℝ) - column score value m (range n)| ≤
      columnError blocks * columnSize score value m (range n) + columnFloor blocks

/-- `a` is the factor `e ^ (m - m')` of the sums so far. -/
def Decays (m' : ℚ) : WithBot ℚ → ℚ → Prop
  | ⊥, a => a = 0
  | (m : ℚ), a => (m : ℝ) ≤ m' ∧
      |(a : ℝ) - Real.exp ((m : ℝ) - m')| ≤ 27 / 100000 * Real.exp ((m : ℝ) - m') + 1 / 10 ^ 30

theorem best_empty (best : Best score (· < n) ⊥) : n = 0 := by
  by_contra positive
  exact best 0 (Nat.pos_of_ne_zero positive)

/-- The sum of the weights after one more block. -/
theorem mass_step {blocks : ℕ} (few : blocks < 32) (small : n ≤ 2048) (le : n ≤ n') {old : WithBot ℚ}
    (before : Best score (· < n) old) (best : Best score (· < n') m') {l a s l' : ℚ}
    (near : MassNear score blocks n old l) (decay : Decays m' old a)
    (added : |(s : ℝ) - mass score m' (Ico n n')| ≤ 132 / 100000 * mass score m' (Ico n n') + 1 / 10 ^ 9)
    (rounded : |(l' : ℝ) - (l * a + s)| ≤ 1 / 10 ^ 7 * |(l * a + s : ℝ)| + 1 / 10 ^ 12) :
    MassNear score (blocks + 1) n' m' l' := by
  have split := range_split (weight score m') le
  change mass score m' (range n') = mass score m' (range n) + mass score m' (Ico n n') at split
  have least := mass_ge best
  have rest := mass_nonneg score m' (Ico n n')
  have few : (blocks : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ few
  have many : (0 : ℝ) ≤ blocks := Nat.cast_nonneg _
  change |(l' : ℝ) - mass score m' (range n')| ≤ massError (blocks + 1) * mass score m' (range n')
  -- the sums so far, scaled
  have moved : |(l : ℝ) * a - mass score m' (range n)| ≤
      (massError blocks + 28 / 100000) * mass score m' (range n) + 1 / 10 ^ 20 := by
    cases old with
    | bot =>
      obtain rfl := best_empty before
      have zero : a = 0 := decay
      simp [zero, mass]
    | coe m =>
      obtain ⟨below, decay⟩ := decay
      change |(l : ℝ) - mass score m (range n)| ≤ _ at near
      have most := mass_le before
      have positive := mass_nonneg score m (range n)
      have small : (n : ℝ) ≤ 2048 := by exact_mod_cast small
      have x0 := Real.exp_pos ((m : ℝ) - m')
      have x1 : Real.exp ((m : ℝ) - m') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [mass_moved m m' (range n)]
      generalize mass score m (range n) = M at *
      generalize Real.exp ((m : ℝ) - m') = x at *
      have e1 : massError blocks ≤ 12 / 1000 := by unfold massError; linarith
      have e0 : 0 ≤ massError blocks := by unfold massError; linarith
      generalize massError blocks = e at *
      have eM : e * M ≤ 12 / 1000 * M := mul_le_mul_of_nonneg_right e1 positive
      have size : |(l : ℝ)| ≤ 1012 / 1000 * M := by
        have := abs_sub_abs_le_abs_sub (l : ℝ) M
        rw [abs_of_nonneg positive] at this
        linarith
      rw [show (l : ℝ) * a - M * x = l * (a - x) + (l - M) * x by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos x0]
      have first := mul_le_mul size decay (abs_nonneg _) (by linarith)
      have second := mul_le_mul_of_nonneg_right near x0.le
      have Mx : 0 ≤ M * x := mul_nonneg positive x0.le
      have : 1012 / 1000 * M * (27 / 100000 * x + 1 / 10 ^ 30) =
          1012 / 1000 * (27 / 100000) * (M * x) + 1012 / 1000 * M / 10 ^ 30 := by ring
      rw [this] at first
      have tail : 1012 / 1000 * M / 10 ^ 30 ≤ 1 / 10 ^ 20 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        norm_num
        linarith
      have : e * M * x = e * (M * x) := by ring
      rw [this] at second
      linarith
  have grown : massError (blocks + 1) = massError blocks + 3 / 10000 := by unfold massError; push_cast; ring
  have least' : 14 / 10000 ≤ massError blocks := by unfold massError; linarith
  have most' : massError blocks ≤ 12 / 1000 := by unfold massError; linarith
  have old0 := mass_nonneg score m' (range n)
  rw [grown, split]
  rw [split] at least
  generalize massError blocks = e at *
  generalize mass score m' (range n) = P at *
  generalize mass score m' (Ico n n') = R at *
  have eP : e * P ≤ 12 / 1000 * P := mul_le_mul_of_nonneg_right most' old0
  have eR : 14 / 10000 * R ≤ e * R := mul_le_mul_of_nonneg_right least' rest
  have both : |(l : ℝ) * a + s - (P + R)| ≤ (e + 28 / 100000) * P + 132 / 100000 * R + (1 / 10 ^ 20 + 1 / 10 ^ 9) := by
    rw [show (l : ℝ) * a + s - (P + R) = (l * a - P) + (s - R) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have size : |(l : ℝ) * a + s| ≤ 102 / 100 * (P + R) := by
    have := abs_sub_abs_le_abs_sub ((l : ℝ) * a + s) (P + R)
    rw [abs_of_nonneg (add_nonneg old0 rest)] at this
    norm_num at both ⊢
    linarith
  have := abs_sub_le (l' : ℝ) (l * a + s) (P + R)
  norm_num at *
  linarith

/-- A weighted sum of values after one more block. The accumulator is scaled first and the products of the block
are added to it. -/
theorem column_step {blocks : ℕ} (few : blocks < 32) (small : n ≤ 2048) (le : n ≤ n') {old : WithBot ℚ}
    (sizes : ∀ key, |value key| ≤ 6) (before : Best score (· < n) old) {l a b r : ℚ}
    (near : ColumnNear score value blocks n old l) (decay : Decays m' old a)
    (scaled : |(b : ℝ) - l * a| ≤ 1 / 10 ^ 7 * |(l * a : ℝ)| + 1 / 10 ^ 20)
    (added : |(r : ℝ) - (b + column score value m' (Ico n n'))| ≤ 54 / 10000 * columnSize score value m' (Ico n n') +
      2 / 10 ^ 6 * |(b : ℝ)| + 1 / 10 ^ 20) :
    ColumnNear score value (blocks + 1) n' m' r := by
  have split := range_split (fun key => value key * weight score m' key) le
  change column score value m' (range n') = column score value m' (range n) + column score value m' (Ico n n') at split
  have split' := range_split (fun key => |value key| * weight score m' key) le
  change columnSize score value m' (range n') =
    columnSize score value m' (range n) + columnSize score value m' (Ico n n') at split'
  have rest := columnSize_nonneg score value m' (Ico n n')
  have few : (blocks : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ few
  have many : (0 : ℝ) ≤ blocks := Nat.cast_nonneg _
  change |(r : ℝ) - column score value m' (range n')| ≤ columnError (blocks + 1) * columnSize score value m' (range n') +
    columnFloor (blocks + 1)
  have moved : |(l : ℝ) * a - column score value m' (range n)| ≤
      (columnError blocks + 28 / 100000) * columnSize score value m' (range n) +
        (columnFloor blocks + 1 / 10 ^ 13) := by
    have floor0 : 0 ≤ columnFloor blocks := by unfold columnFloor; positivity
    cases old with
    | bot =>
      obtain rfl := best_empty before
      have zero : a = 0 := decay
      simp [zero, column, columnSize]
      linarith
    | coe m =>
      obtain ⟨below, decay⟩ := decay
      change |(l : ℝ) - column score value m (range n)| ≤ _ at near
      have most := mass_le before
      have bound := columnSize_le (score := score) sizes m (range n)
      have inner := column_le score value m (range n)
      have positive := columnSize_nonneg score value m (range n)
      have small : (n : ℝ) ≤ 2048 := by exact_mod_cast small
      have x0 := Real.exp_pos ((m : ℝ) - m')
      have x1 : Real.exp ((m : ℝ) - m') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [column_moved m m' (range n), columnSize_moved m m' (range n)]
      have S1 : columnSize score value m (range n) ≤ 12500 := by linarith
      generalize column score value m (range n) = C at *
      generalize columnSize score value m (range n) = S at *
      generalize Real.exp ((m : ℝ) - m') = x at *
      have e1 : columnError blocks ≤ 18 / 1000 := by unfold columnError; linarith
      have e0 : 0 ≤ columnError blocks := by unfold columnError; linarith
      have f1 : columnFloor blocks ≤ 31 / 10 ^ 12 := by unfold columnFloor; norm_num; linarith
      generalize columnError blocks = e at *
      generalize columnFloor blocks = f at *
      have eS : e * S ≤ 18 / 1000 * S := mul_le_mul_of_nonneg_right e1 positive
      have size : |(l : ℝ)| ≤ 1018 / 1000 * S + f := by
        have := abs_sub_abs_le_abs_sub (l : ℝ) C
        linarith
      rw [show (l : ℝ) * a - C * x = l * (a - x) + (l - C) * x by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos x0]
      have first := mul_le_mul size decay (abs_nonneg _) (by linarith)
      have second := mul_le_mul_of_nonneg_right near x0.le
      have Sx : 0 ≤ S * x := mul_nonneg positive x0.le
      have fx : f * x ≤ f := mul_le_of_le_one_right floor0 x1
      rw [show (1018 / 1000 * S + f) * (27 / 100000 * x + 1 / 10 ^ 30) = 1018 / 1000 * (27 / 100000) * (S * x) +
        27 / 100000 * (f * x) + (1018 / 1000 * S + f) / 10 ^ 30 by ring] at first
      rw [show (e * S + f) * x = e * (S * x) + f * x by ring] at second
      have tail : (1018 / 1000 * S + f) / 10 ^ 30 ≤ 1 / 10 ^ 20 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        norm_num at f1 ⊢
        linarith
      norm_num at *
      linarith
  have grown : columnError (blocks + 1) = columnError blocks + 4 / 10000 := by unfold columnError; push_cast; ring
  have grown' : columnFloor (blocks + 1) = columnFloor blocks + 1 / 10 ^ 12 := by unfold columnFloor; push_cast; ring
  have least' : 54 / 10000 ≤ columnError blocks := by unfold columnError; linarith
  have most' : columnError blocks ≤ 18 / 1000 := by unfold columnError; linarith
  have floor1 : columnFloor blocks ≤ 31 / 10 ^ 12 := by unfold columnFloor; norm_num; linarith
  have old0 := columnSize_nonneg score value m' (range n)
  have inner := column_le score value m' (range n)
  rw [grown, grown', split, split']
  generalize columnError blocks = e at *
  generalize columnFloor blocks = f at *
  generalize columnSize score value m' (range n) = S at *
  generalize column score value m' (range n) = C at *
  generalize columnSize score value m' (Ico n n') = R at *
  generalize column score value m' (Ico n n') = D at *
  have eS : e * S ≤ 18 / 1000 * S := mul_le_mul_of_nonneg_right most' old0
  have eR : 54 / 10000 * R ≤ e * R := mul_le_mul_of_nonneg_right least' rest
  have size : |(l : ℝ) * a| ≤ 102 / 100 * S + 32 / 10 ^ 12 := by
    have := abs_sub_abs_le_abs_sub ((l : ℝ) * a) C
    norm_num at *
    linarith
  have size' : |(b : ℝ)| ≤ 103 / 100 * S + 33 / 10 ^ 12 := by
    have := abs_sub_abs_le_abs_sub (b : ℝ) (l * a)
    norm_num at *
    linarith
  have one := abs_sub_le (r : ℝ) (b + D) (C + D)
  have two := abs_sub_le (b : ℝ) (l * a) C
  rw [show (b : ℝ) + D - (C + D) = b - C by ring] at one
  norm_num at *
  linarith

end AMDGPU.Symbolic.Softmax
