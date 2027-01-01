import AMDGPU.Symbolic.Softmax.Weighted
import AMDGPU.Reconstruct.Numerics.Exponential

/-!
Errors of the gradients of an attention kernel. A weight is `exp (s * d - m)`, a score gradient is the weight times
`d' - delta`, and both are rounded to bf16 before the kernel adds their products with the rows of a tensor, 64 rows in
each pass. Every bound is relative to the magnitudes of the terms.
-/

noncomputable section

namespace AMDGPU.Symbolic.Gradients

open Finset Reconstruct.Numerics Softmax

/-- The word is a number within `e` of `x`. -/
def Near (word : Word) (x e : ℝ) : Prop := ∃ r : ℚ, F32.number? word = some r ∧ |(r : ℝ) - x| ≤ e

theorem Near.mono {word : Word} {x e e' : ℝ} (near : Near word x e) (le : e ≤ e') : Near word x e' :=
  near.imp fun _ h => ⟨h.1, h.2.trans le⟩

variable {target : Target}

theorem mul_near {a b : Word} {x y : ℚ} (ha : F32.number? a = some x) (hb : F32.number? b = some y)
    (small : |(x : ℝ) * y| ≤ 2 ^ (100 : ℕ)) :
    Near (F32.mul target a b) (x * y) (1 / 10 ^ 7 * |(x : ℝ) * y| + 2 ^ (-150 : ℤ)) := by
  have small : |x * y| ≤ 2 ^ (100 : ℕ) := by exact_mod_cast small
  obtain ⟨r, number, close⟩ := (operation_error_expected target a b b x y y ha hb hb).2.1
    (noOverflow_of_real (small.trans (by norm_num)))
  refine ⟨r, number, ?_⟩
  have close := cast_close close
  push_cast at close
  refine close.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _)) ?_)
  norm_num [eta32]

theorem add_near {a b : Word} {x y : ℚ} (ha : F32.number? a = some x) (hb : F32.number? b = some y)
    (small : |(x : ℝ) + y| ≤ 2 ^ (100 : ℕ)) : Near (F32.add target a b) (x + y) (1 / 10 ^ 7 * |(x : ℝ) + y|) := by
  have small : |x + y| ≤ 2 ^ (100 : ℕ) := by exact_mod_cast small
  obtain ⟨r, number, close⟩ := (operation_error_expected target a b b x y y ha hb hb).1
    (noOverflow_of_real (small.trans (by norm_num)))
  refine ⟨r, number, ?_⟩
  have close := cast_close close
  push_cast at close
  exact close.trans (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))

theorem fma_near {a b c : Word} {x y z : ℚ} (ha : F32.number? a = some x) (hb : F32.number? b = some y)
    (hc : F32.number? c = some z) (small : |(x : ℝ) * y + z| ≤ 2 ^ (100 : ℕ)) :
    Near (F32.fma target a b c) (x * y + z) (1 / 10 ^ 7 * |(x : ℝ) * y + z| + 2 ^ (-150 : ℤ)) := by
  have small : |x * y + z| ≤ 2 ^ (100 : ℕ) := by exact_mod_cast small
  obtain ⟨r, number, close⟩ := (operation_error_expected target a b c x y z ha hb hc).2.2
    (noOverflow_of_real (small.trans (by norm_num)))
  refine ⟨r, number, ?_⟩
  have close := cast_close close
  push_cast at close
  refine close.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _)) ?_)
  norm_num [eta32]

/-! ### Weights and gradients of scores -/

/-- The weight of a score, from a matrix product that is within 1 percent. -/
theorem weight_near (accurate : Approximate (device target)) {s dot sum : Word} {scale m : ℚ} {d : ℝ}
    (number : F32.number? s = some scale) (positive : 0 ≤ (scale : ℝ)) (one : (scale : ℝ) ≤ 1)
    (near : Near dot d (93 / 10000)) (size : |d| ≤ 4608) (sumNumber : F32.number? sum = some m)
    (sumSize : |(m : ℝ)| ≤ 1200) (bounded : Real.exp (scale * d - m) ≤ 1025 / 1024) :
    Near (exponential target (device target) (F32.fma target s dot (F32.negate target sum)))
      (Real.exp (scale * d - m)) (12 / 1000 * Real.exp (scale * d - m) + 2 ^ (-126 : ℤ)) := by
  obtain ⟨r, dotNumber, close⟩ := near
  have rSize : |(r : ℝ)| ≤ 4609 := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) d
    linarith
  have product : |(scale : ℝ) * r| ≤ 4609 := by
    rw [abs_mul, abs_of_nonneg positive]
    have := mul_le_mul_of_nonneg_right one (abs_nonneg (r : ℝ))
    linarith
  have total : |(scale : ℝ) * r + ((-m : ℚ) : ℝ)| ≤ 5809 := by
    push_cast
    have := abs_add_le ((scale : ℝ) * r) (-(m : ℝ))
    rw [abs_neg] at this
    linarith
  obtain ⟨t, tNumber, tClose⟩ := fma_near (target := target) number dotNumber (negate_number (target := target) sumNumber)
    (total.trans (by norm_num))
  push_cast at tClose total
  set x : ℝ := scale * d - m with x_eq
  have moved : |(scale : ℝ) * r + -m - x| ≤ 93 / 10000 := by
    rw [x_eq, show (scale : ℝ) * r + -m - (scale * d - m) = scale * (r - d) by ring, abs_mul, abs_of_nonneg positive]
    have := mul_le_mul_of_nonneg_right one (abs_nonneg ((r : ℝ) - d))
    linarith
  have tiny : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 10 ^ 7 := by norm_num
  have off : |(t : ℝ) - x| ≤ 99 / 10000 := by
    have := abs_sub_le (t : ℝ) (scale * r + -m) x
    linarith
  have below : x ≤ 1 := by
    by_contra above
    have : Real.exp 1 ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have tSize : |(t : ℝ)| ≤ 5810 := by
    have := abs_sub_abs_le_abs_sub (t : ℝ) (scale * r + -m)
    linarith
  obtain ⟨p, pNumber, pClose⟩ := exponential_expected target (device target) accurate _ t tNumber
    (by have := (abs_le.mp off).2; exact_mod_cast (by linarith : (t : ℝ) ≤ 88))
    (by exact_mod_cast tSize.trans (by norm_num : (5810 : ℝ) ≤ 2 ^ (20 : ℕ)))
  refine ⟨p, pNumber, ?_⟩
  have pos := Real.exp_pos x
  have ratio : |Real.exp t - Real.exp x| ≤ 1 / 100 * Real.exp x := by
    have split : Real.exp t - Real.exp x = Real.exp x * (Real.exp (t - x) - 1) := by
      rw [mul_sub, ← Real.exp_add]
      ring_nf
    rw [split, abs_mul, abs_of_pos pos]
    have := Real.abs_exp_sub_one_sub_id_le (x := (t : ℝ) - x) (off.trans (by norm_num))
    have square : ((t : ℝ) - x) ^ 2 ≤ 99 / 10000 * (99 / 10000) := by
      rw [← sq_abs, sq]
      exact mul_le_mul off off (abs_nonneg _) (by norm_num)
    have := abs_sub_abs_le_abs_sub (Real.exp (t - x) - 1) (t - x)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) pos.le
  have grown : (|(t : ℝ)| + 1) * 2 ^ (-22 : ℤ) ≤ 14 / 10000 := by
    have : (2 : ℝ) ^ (-22 : ℤ) ≤ 24 / 10 ^ 8 := by norm_num
    have := mul_le_mul (show |(t : ℝ)| + 1 ≤ 5811 by linarith) this (by positivity) (by norm_num)
    linarith
  have eT : Real.exp t ≤ 101 / 100 * Real.exp x := by
    have := (abs_le.mp ratio).2
    linarith
  have first := mul_le_mul_of_nonneg_right grown (Real.exp_pos (t : ℝ)).le
  have := abs_sub_le (p : ℝ) (Real.exp t) (Real.exp x)
  generalize (|(t : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp t = error at *
  generalize (2 : ℝ) ^ (-126 : ℤ) = tail at *
  clear tClose tiny grown
  linarith

/-- The gradient of a score, or 0 where the weight is 0. -/
theorem gradient_near {weight dot delta : Word} {p d size : ℝ} {q : ℚ} (near : Near weight p (12 / 1000 * p + 2 ^ (-126 : ℤ)))
    (positive : 0 ≤ p) (bounded : p ≤ 1025 / 1024) (dotNear : Near dot d (2 / 1000000 * size + 2 ^ (-110 : ℤ)))
    (below : |d| ≤ size) (small : size ≤ 4608) (number : F32.number? delta = some q) (deltaSize : |(q : ℝ)| ≤ 9216) :
    Near (F32.mul target weight (F32.add target dot (F32.negate target delta))) (p * (d - q))
      (122 / 10000 * (p * (size + |(q : ℝ)|)) + 2 ^ (-100 : ℤ)) := by
  obtain ⟨w, wNumber, wClose⟩ := near
  obtain ⟨r, rNumber, rClose⟩ := dotNear
  have t1 : (2 : ℝ) ^ (-110 : ℤ) = 1 / 1024 * 2 ^ (-100 : ℤ) := by norm_num
  have t2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 26 * 2 ^ (-100 : ℤ) := by norm_num
  have t3 : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 50 * 2 ^ (-100 : ℤ) := by norm_num
  have t4 : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have t5 : (0 : ℝ) < 2 ^ (-100 : ℤ) := by positivity
  rw [t1] at rClose
  rw [t2] at wClose
  have sizePos : 0 ≤ size := (abs_nonneg d).trans below
  have qPos := abs_nonneg (q : ℝ)
  set m := size + |(q : ℝ)| with m_eq
  have mSmall : m ≤ 13824 := by linarith
  have diff : |d - q| ≤ m := (abs_sub d (q : ℝ)).trans (by linarith)
  have whole : |(r : ℝ) + ((-q : ℚ) : ℝ) - (d - q)| ≤ 2 / 1000000 * m + 1 / 1024 * 2 ^ (-100 : ℤ) := by
    push_cast
    rw [show (r : ℝ) + -q - (d - q) = r - d by ring]
    linarith
  have wholeSize : |(r : ℝ) + ((-q : ℚ) : ℝ)| ≤ 1000002 / 1000000 * m + 1 / 1024 * 2 ^ (-100 : ℤ) := by
    have := abs_sub_abs_le_abs_sub ((r : ℝ) + ((-q : ℚ) : ℝ)) (d - q)
    linarith
  obtain ⟨f, fNumber, fClose⟩ := add_near (target := target) rNumber (negate_number (target := target) number)
    (wholeSize.trans (by
      have : (2 : ℝ) ^ (100 : ℕ) ≥ 100000 := by norm_num
      linarith))
  generalize (2 : ℝ) ^ (-100 : ℤ) = t at *
  have fOff : |(f : ℝ) - (d - q)| ≤ 3 / 1000000 * m + 1 / 1000 * t := by
    have := abs_sub_le (f : ℝ) ((r : ℝ) + ((-q : ℚ) : ℝ)) (d - q)
    linarith
  have fSize : |(f : ℝ)| ≤ 1000003 / 1000000 * m + 1 / 1000 * t := by
    have := abs_sub_abs_le_abs_sub (f : ℝ) (d - q)
    linarith
  have wSize : |(w : ℝ)| ≤ 1012 / 1000 * p + 1 / 2 ^ 26 * t := by
    have := abs_sub_abs_le_abs_sub (w : ℝ) p
    rw [abs_of_nonneg positive] at this
    linarith
  have pm : 0 ≤ p * m := by positivity
  have mPos : 0 ≤ m := by positivity
  have pt : p * t ≤ 1025 / 1024 * t := mul_le_mul_of_nonneg_right bounded t5.le
  have mt : m * t ≤ 13824 * t := mul_le_mul_of_nonneg_right mSmall t5.le
  have tt : t * t ≤ 1 / 10 ^ 9 * t := mul_le_mul_of_nonneg_right t4 t5.le
  have size' : |(w : ℝ) * f| ≤ 1013 / 1000 * (p * m) + 1 / 200 * t := by
    rw [abs_mul]
    refine (mul_le_mul wSize fSize (abs_nonneg _) (by positivity)).trans ?_
    calc _ = 1012 / 1000 * (1000003 / 1000000) * (p * m) + 1012 / 1000 * (1 / 1000) * (p * t) +
          1 / 2 ^ 26 * (1000003 / 1000000) * (m * t) + 1 / 2 ^ 26 * (1 / 1000) * (t * t) := by ring
      _ ≤ _ := by norm_num at *; linarith
  have pmSmall : p * m ≤ 14000 := by
    refine (mul_le_mul bounded mSmall mPos (by norm_num)).trans ?_
    norm_num
  obtain ⟨g, gNumber, gClose⟩ := mul_near (target := target) wNumber fNumber (size'.trans (by
    have : (2 : ℝ) ^ (100 : ℕ) ≥ 100000 := by norm_num
    linarith))
  refine ⟨g, gNumber, ?_⟩
  rw [t3] at gClose
  have exact_ : |(w : ℝ) * f - p * (d - q)| ≤ 1201 / 100000 * (p * m) + 1 / 100 * t := by
    rw [show (w : ℝ) * f - p * (d - q) = (w - p) * f + p * (f - (d - q)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg positive]
    have first := mul_le_mul wClose fSize (abs_nonneg _) (by positivity)
    have second := mul_le_mul_of_nonneg_left fOff positive
    have expand : (12 / 1000 * p + 1 / 2 ^ 26 * t) * (1000003 / 1000000 * m + 1 / 1000 * t) =
        12 / 1000 * (1000003 / 1000000) * (p * m) + 12 / 1000 * (1 / 1000) * (p * t) +
          1 / 2 ^ 26 * (1000003 / 1000000) * (m * t) + 1 / 2 ^ 26 * (1 / 1000) * (t * t) := by ring
    have expand' : p * (3 / 1000000 * m + 1 / 1000 * t) = 3 / 1000000 * (p * m) + 1 / 1000 * (p * t) := by ring
    rw [expand] at first
    rw [expand'] at second
    norm_num at *
    linarith
  have := abs_sub_le (g : ℝ) (w * f) (p * (d - q))
  norm_num at *
  linarith

/-- Rounding to bf16. -/
theorem code_near {word : Word} {x e : ℝ} (near : Near word x e) (small : |x| + e ≤ 2 ^ (100 : ℕ)) :
    ∃ y, IsCode (F32.toBf16 target word) y ∧ |y - x| ≤ e + (1 / 256 * (|x| + e) + 2 ^ (-134 : ℤ)) := by
  obtain ⟨r, number, close⟩ := near
  have size : |(r : ℝ)| ≤ |x| + e := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) x
    linarith
  obtain ⟨value, rounded⟩ := to_bf16_error target number (by
    have : |r| ≤ 2 ^ (100 : ℕ) := by exact_mod_cast size.trans small
    refine this.trans_lt ?_
    rw [F32.bf16_maxFinite]
    norm_num)
  refine ⟨_, ⟨_, value, rfl⟩, ?_⟩
  have rounded := cast_close rounded
  rw [bf16Unit, bf16Eta] at rounded
  push_cast at rounded
  have unit : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  rw [unit] at rounded
  have := abs_sub_le ((Spec.Numerics.FloatFormat.bf16.round r : ℚ) : ℝ) r x
  linarith

/-- The relative error of a rounded weight or gradient. -/
theorem rounded_near {word : Word} {x size : ℝ} (near : Near word x (122 / 10000 * size + 2 ^ (-100 : ℤ)))
    (below : |x| ≤ size) (small : size ≤ 2 ^ (20 : ℕ)) :
    ∃ y, IsCode (F32.toBf16 target word) y ∧ |y - x| ≤ 17 / 1000 * size + 2 ^ (-99 : ℤ) := by
  have tiny : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 := by norm_num
  obtain ⟨y, code, close⟩ := code_near (target := target) near (by
    have : (2 : ℝ) ^ (100 : ℕ) ≥ 2 ^ (20 : ℕ) * 2 + 1 := by norm_num
    linarith)
  refine ⟨y, code, close.trans ?_⟩
  have t1 : (2 : ℝ) ^ (-99 : ℤ) = 2 * 2 ^ (-100 : ℤ) := by norm_num
  have t2 : (2 : ℝ) ^ (-134 : ℤ) = 1 / 2 ^ 34 * 2 ^ (-100 : ℤ) := by norm_num
  have t3 : (0 : ℝ) < 2 ^ (-100 : ℤ) := by positivity
  have := (abs_nonneg x).trans below
  rw [t1, t2]
  norm_num at *
  linarith

/-! ### Sums over the rows -/

/-- The error of a sum after `passes` passes, whose terms have magnitude `size` together. -/
def sumError (passes : ℕ) (size : ℝ) : ℝ := (17 / 1000 + 3 / 1000000 * passes) * size + passes * 2 ^ (-80 : ℤ)

/-- One pass adds 64 products. Factor `w` is rounded and has the magnitude `z`. -/
theorem pass_near (close : ChainClose (device target)) {key : ℕ → ℕ → ℕ} {left right : ℕ → ℕ → Half} {x w z : ℕ → ℝ}
    (whole : ∀ f : ℕ → ℝ, ∑ s ∈ range 4, ∑ k ∈ range 16, f (key s k) = ∑ k ∈ range 64, f k)
    (xCode : ∀ s < 4, ∀ k < 16, IsCode (left s k) (x (key s k)))
    (wCode : ∀ s < 4, ∀ k < 16, ∃ y, IsCode (right s k) y ∧
      |y - w (key s k)| ≤ 17 / 1000 * z (key s k) + 2 ^ (-99 : ℤ))
    (xSize : ∀ k, |x k| ≤ 6) (wSize : ∀ k, |w k| ≤ z k) (zSize : ∀ k, z k ≤ 2 ^ (20 : ℕ))
    {passes : ℕ} (few : passes < 2048) {init : Word} {sum size : ℝ} (below : |sum| ≤ size)
    (bounded : size ≤ 2 ^ (50 : ℕ)) (start : Near init sum (sumError passes size)) :
    Near (chain (fun s => (device target).dot ((List.range 16).map fun k => (left s k, right s k))) init 4)
      (sum + ∑ k ∈ range 64, x k * w k) (sumError (passes + 1) (size + ∑ k ∈ range 64, |x k| * z k)) := by
  obtain ⟨b, bNumber, bClose⟩ := start
  choose! y yCode yClose using wCode
  have constant (c : ℝ) : ∑ s ∈ range 4, ∑ k ∈ range 16, c = 64 * c := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  have t1 : (2 : ℝ) ^ (-99 : ℤ) = 1 / 2 ^ 19 * 2 ^ (-80 : ℤ) := by norm_num
  have t2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 46 * 2 ^ (-80 : ℤ) := by norm_num
  have t3 : (2 : ℝ) ^ (-140 : ℤ) = 1 / 2 ^ 60 * 2 ^ (-80 : ℤ) := by norm_num
  have t4 : (2 : ℝ) ^ (-80 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have t5 : (0 : ℝ) < 2 ^ (-80 : ℤ) := by positivity
  have zPos (k : ℕ) : 0 ≤ z k := (abs_nonneg _).trans (wSize k)
  set U := ∑ k ∈ range 64, |x k| * z k with U_eq
  have U_sum : U = ∑ s ∈ range 4, ∑ k ∈ range 16, |x (key s k)| * z (key s k) := (whole _).symm
  have exact_ : ∑ k ∈ range 64, x k * w k = ∑ s ∈ range 4, ∑ k ∈ range 16, x (key s k) * w (key s k) := (whole _).symm
  have UPos : 0 ≤ U := sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (zPos k)
  have USmall : U ≤ 2 ^ (30 : ℕ) := by
    refine (sum_le_sum fun k _ => mul_le_mul (xSize k) (zSize k) (zPos k) (by norm_num)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    norm_num
  have sizePos : 0 ≤ size := (abs_nonneg _).trans below
  have nLe : (passes : ℝ) ≤ 2047 := by exact_mod_cast Nat.le_of_lt_succ few
  have nPos : (0 : ℝ) ≤ passes := Nat.cast_nonneg _
  rw [sumError] at bClose
  have nSize : (passes : ℝ) * size ≤ 2047 * size := mul_le_mul_of_nonneg_right nLe sizePos
  have nt : (passes : ℝ) * 2 ^ (-80 : ℤ) ≤ 2047 * 2 ^ (-80 : ℤ) := mul_le_mul_of_nonneg_right nLe t5.le
  have bSize : |(b : ℝ)| ≤ 103 / 100 * size + 2047 * 2 ^ (-80 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (b : ℝ) sum
    linarith
  rw [t1] at yClose
  obtain ⟨r, number, error⟩ := close 4 left right (fun s k => x (key s k)) y init b
    (102 / 100 * U + 2 ^ (-80 : ℤ)) (by norm_num) bNumber xCode yCode
    (by
      have tails : (2 : ℝ) ^ (-80 : ℤ) = ∑ s ∈ range 4, ∑ k ∈ range 16, 1 / 64 * (2 : ℝ) ^ (-80 : ℤ) := by
        rw [constant]
        ring
      rw [U_sum, mul_sum]
      conv_rhs => rw [tails]
      rw [← sum_add_distrib]
      refine sum_le_sum fun s hs => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      have near := yClose s (mem_range.mp hs) k (mem_range.mp hk)
      have v0 := abs_nonneg (x (key s k))
      have v1 := xSize (key s k)
      have z0 := zPos (key s k)
      have z1 := zSize (key s k)
      have yLe : |y s k| ≤ 1017 / 1000 * z (key s k) + 1 / 2 ^ 19 * 2 ^ (-80 : ℤ) := by
        have := abs_sub_abs_le_abs_sub (y s k) (w (key s k))
        have := wSize (key s k)
        linarith
      rw [t2]
      generalize (2 : ℝ) ^ (-80 : ℤ) = t at *
      generalize |x (key s k)| = v at *
      generalize z (key s k) = u at *
      have ut : u * t ≤ 2 ^ (20 : ℕ) * t := mul_le_mul_of_nonneg_right z1 t5.le
      have vt : v * t ≤ 6 * t := mul_le_mul_of_nonneg_right v1 t5.le
      have tt : t * t ≤ 1 / 10 ^ 9 * t := mul_le_mul_of_nonneg_right t4 t5.le
      have vu := mul_nonneg v0 z0
      calc (v + 1 / 2 ^ 46 * t) * (|y s k| + 1 / 2 ^ 46 * t)
          ≤ (v + 1 / 2 ^ 46 * t) * (1017 / 1000 * u + 1 / 2 ^ 18 * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            norm_num at *
            linarith
        _ = 1017 / 1000 * (v * u) + 1 / 2 ^ 18 * (v * t) + 1 / 2 ^ 46 * (1017 / 1000) * (u * t) +
            1 / 2 ^ 46 * (1 / 2 ^ 18) * (t * t) := by ring
        _ ≤ _ := by
            norm_num at *
            linarith)
    (by
      have : (2 : ℝ) ^ (100 : ℕ) ≥ 2 * 2 ^ (50 : ℕ) + 2 * 2 ^ (30 : ℕ) + 1 := by norm_num
      linarith)
  refine ⟨r, number, ?_⟩
  beta_reduce at error
  rw [exact_]
  have moved : |∑ s ∈ range 4, ∑ k ∈ range 16, x (key s k) * y s k -
      ∑ s ∈ range 4, ∑ k ∈ range 16, x (key s k) * w (key s k)| ≤ 17 / 1000 * U + 1 / 1000 * 2 ^ (-80 : ℤ) := by
    have tails : 1 / 1000 * (2 : ℝ) ^ (-80 : ℤ) = ∑ s ∈ range 4, ∑ k ∈ range 16, 1 / 64000 * (2 : ℝ) ^ (-80 : ℤ) := by
      rw [constant]
      ring
    rw [U_sum, ← sum_sub_distrib, mul_sum, tails, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [← mul_sub, abs_mul]
    have near := mul_le_mul_of_nonneg_left (yClose s (mem_range.mp hs) k (mem_range.mp hk)) (abs_nonneg (x (key s k)))
    have := mul_le_mul_of_nonneg_right (xSize (key s k)) (show (0 : ℝ) ≤ 1 / 2 ^ 19 * 2 ^ (-80 : ℤ) by positivity)
    norm_num at *
    linarith
  generalize ∑ s ∈ range 4, ∑ k ∈ range 16, x (key s k) * y s k = P at *
  generalize ∑ s ∈ range 4, ∑ k ∈ range 16, x (key s k) * w (key s k) = C at *
  have split := abs_sub_le (r : ℝ) (b + P) (sum + C)
  have split' : |(b : ℝ) + P - (sum + C)| ≤ |(b : ℝ) - sum| + |P - C| := by
    rw [show (b : ℝ) + P - (sum + C) = (b - sum) + (P - C) by ring]
    exact abs_add_le _ _
  unfold sumError
  push_cast
  have extra : 0 ≤ (passes : ℝ) * U := by positivity
  rw [t3] at error
  clear U_sum exact_ yClose yCode t1 t2 t3
  generalize (2 : ℝ) ^ (-80 : ℤ) = t at *
  norm_num at *
  linarith

/-- A sum that is rounded, after a product with a scale. -/
theorem output_near {word s : Word} {scale : ℚ} {passes : ℕ} (few : passes ≤ 2048) {sum size : ℝ} (below : |sum| ≤ size)
    (small : size ≤ 2 ^ (50 : ℕ)) (near : Near word sum (sumError passes size)) (number : F32.number? s = some scale)
    (positive : 0 ≤ (scale : ℝ)) (one : (scale : ℝ) ≤ 1) :
    ∃ y, IsCode (F32.toBf16 target (F32.mul target s word)) y ∧
      |y - scale * sum| ≤ 7 / 100 * (scale * size) + 1 / 100000 := by
  obtain ⟨r, rNumber, close⟩ := near
  have t4 : (2 : ℝ) ^ (-80 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have t5 : (0 : ℝ) < 2 ^ (-80 : ℤ) := by positivity
  have t6 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have t7 : (2 : ℝ) ^ (-134 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have sizePos : 0 ≤ size := (abs_nonneg _).trans below
  have nLe : (passes : ℝ) ≤ 2048 := by exact_mod_cast few
  have nPos : (0 : ℝ) ≤ passes := Nat.cast_nonneg _
  have nSize := mul_le_mul_of_nonneg_right nLe sizePos
  have nt := mul_le_mul nLe t4 t5.le (by norm_num)
  rw [sumError] at close
  have close : |(r : ℝ) - sum| ≤ 24 / 1000 * size + 1 / 400000 := by
    norm_num at *
    linarith
  have rSize : |(r : ℝ)| ≤ 1024 / 1000 * size + 1 / 400000 := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) sum
    linarith
  have scaled {u v : ℝ} (le : u ≤ v) : scale * u ≤ scale * v := mul_le_mul_of_nonneg_left le positive
  have product : |(scale : ℝ) * r| ≤ 1024 / 1000 * (scale * size) + 1 / 400000 := by
    rw [abs_mul, abs_of_nonneg positive]
    have := scaled rSize
    have := mul_le_mul_of_nonneg_right one (show (0 : ℝ) ≤ 1 / 400000 by norm_num)
    linarith
  have ss : (scale : ℝ) * size ≤ size := mul_le_of_le_one_left sizePos one
  have ssPos : 0 ≤ (scale : ℝ) * size := by positivity
  obtain ⟨m, mNumber, mClose⟩ := mul_near (target := target) number rNumber (product.trans (by
    have : (2 : ℝ) ^ (100 : ℕ) ≥ 2 * 2 ^ (50 : ℕ) + 1 := by norm_num
    linarith))
  have whole : Near (F32.mul target s word) (scale * sum) (25 / 1000 * (scale * size) + 1 / 300000) := by
    refine ⟨m, mNumber, ?_⟩
    have moved : |(scale : ℝ) * r - scale * sum| ≤ 24 / 1000 * (scale * size) + 1 / 400000 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg positive]
      have := scaled close
      have := mul_le_mul_of_nonneg_right one (show (0 : ℝ) ≤ 1 / 400000 by norm_num)
      linarith
    have := abs_sub_le (m : ℝ) (scale * r) (scale * sum)
    norm_num at *
    linarith
  have exact_ : |(scale : ℝ) * sum| ≤ scale * size := by
    rw [abs_mul, abs_of_nonneg positive]
    exact scaled below
  obtain ⟨y, code, near⟩ := code_near (target := target) whole (by
    have : (2 : ℝ) ^ (100 : ℕ) ≥ 2 * 2 ^ (50 : ℕ) + 1 := by norm_num
    linarith)
  refine ⟨y, code, near.trans ?_⟩
  norm_num at *
  linarith

/-- A sum that is rounded. -/
theorem plain_near {word : Word} {passes : ℕ} (few : passes ≤ 2048) {sum size : ℝ} (below : |sum| ≤ size)
    (small : size ≤ 2 ^ (50 : ℕ)) (near : Near word sum (sumError passes size)) :
    ∃ y, IsCode (F32.toBf16 target word) y ∧ |y - sum| ≤ 7 / 100 * size + 1 / 100000 := by
  have t4 : (2 : ℝ) ^ (-80 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have t5 : (0 : ℝ) < 2 ^ (-80 : ℤ) := by positivity
  have t7 : (2 : ℝ) ^ (-134 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have sizePos : 0 ≤ size := (abs_nonneg _).trans below
  have nLe : (passes : ℝ) ≤ 2048 := by exact_mod_cast few
  have nSize := mul_le_mul_of_nonneg_right nLe sizePos
  have nt := mul_le_mul nLe t4 t5.le (by norm_num)
  have near : Near word sum (24 / 1000 * size + 1 / 400000) := near.mono (by
    rw [sumError]
    norm_num at *
    linarith)
  obtain ⟨y, code, close⟩ := code_near (target := target) near (by
    have : (2 : ℝ) ^ (100 : ℕ) ≥ 2 * 2 ^ (50 : ℕ) + 1 := by norm_num
    linarith)
  refine ⟨y, code, close.trans ?_⟩
  norm_num at *
  linarith

end AMDGPU.Symbolic.Gradients
