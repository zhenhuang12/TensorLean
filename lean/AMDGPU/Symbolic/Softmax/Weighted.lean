import AMDGPU.Symbolic.Softmax.Step

/-!
The weighted sums of the values of a block, for both shapes of matrix products. The kernel rounds each weight to
bf16 and multiplies the weights with the values of their keys in steps of 8 or 16.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {S : ℕ → ℝ} {V : Rows} {block : Block} {sees : ℕ → Bool} {first line : ℕ}

/-- A weight that is rounded to bf16. -/
theorem weight_code {m : ℚ} (light : Light S sees first block.size m)
    (weights : WeightsNear block G env S sees first line m) {a : ℕ} (ha : a < 16 * block.groups) {lane : Fin 64} (here : lane.val % 32 = line) :
    ∃ x : ℝ, IsCode (F32.toBf16 target (G.value env (nth block.weights a) lane)) x ∧
      |x - blockWeight S sees first m (keyOf a (lane / 32))| ≤
        53 / 10000 * blockWeight S sees first m (keyOf a (lane / 32)) + 2 ^ (-125 : ℤ) := by
  obtain ⟨p, number, near⟩ := weights a ha lane here
  have w_le := light _ (keyOf_lt ha (show lane.val / 32 < 2 by omega))
  have w_pos := blockWeight_nonneg S sees first m (keyOf a (lane / 32))
  set w := blockWeight S sees first m (keyOf a (lane / 32))
  have tiny : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 100 := by norm_num
  have size : |(p : ℝ)| ≤ 10013 / 10000 * w + 2 ^ (-126 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (p : ℝ) w
    rw [abs_of_nonneg w_pos] at this
    linarith
  have small : |p| < Spec.Numerics.FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ) := by
    have : |p| ≤ 2 := by
      have : |(p : ℝ)| ≤ 2 := by linarith
      exact_mod_cast this
    refine this.trans_lt ?_
    rw [F32.bf16_maxFinite]
    norm_num
  obtain ⟨value, rounded⟩ := to_bf16_error target number small
  refine ⟨_, ⟨_, value, rfl⟩, ?_⟩
  have rounded : |((Spec.Numerics.FloatFormat.bf16.round p : ℚ) : ℝ) - p| ≤ 1 / 256 * |(p : ℝ)| + 2 ^ (-134 : ℤ) := by
    have := cast_close rounded
    refine this.trans (le_of_eq ?_)
    rw [bf16Unit, bf16Eta]
    push_cast
    norm_num
  have split := abs_sub_le ((Spec.Numerics.FloatFormat.bf16.round p : ℚ) : ℝ) p w
  have tail : (2 : ℝ) ^ (-134 : ℤ) = 1 / 256 * 2 ^ (-126 : ℤ) := by norm_num
  have double : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
  have positive : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  rw [tail] at rounded
  rw [double]
  generalize (2 : ℝ) ^ (-126 : ℤ) = t at *
  linarith


/-- The products of the weights of a block with the values of its keys, added to an accumulator. `key s k` is the key of product `k` of
step `s`. -/
theorem products_near {steps depth size : ℕ} (close : ChainCloseBy (device target) depth) (total : steps * depth = size) (most : size ≤ 128)
    {key : ℕ → ℕ → ℕ}
    (whole : ∀ f : ℕ → ℝ, ∑ s ∈ range steps, ∑ k ∈ range depth, f (key s k) = ∑ k ∈ range size, f k)
    (inside : ∀ s < steps, ∀ k < depth, key s k < size)
    (sizeV : ∀ r c, |V r c| ≤ 6) {m : ℚ} (light : Light S sees first size m) {c : ℕ}
    {vHalf pHalf : ℕ → ℕ → Half} {p : ℕ → ℕ → ℝ}
    (vCode : ∀ s < steps, ∀ k < depth, IsCode (vHalf s k) (V (first + key s k) c))
    (code : ∀ s < steps, ∀ k < depth, IsCode (pHalf s k) (p s k))
    (near : ∀ s < steps, ∀ k < depth, |p s k - blockWeight S sees first m (key s k)| ≤
      53 / 10000 * blockWeight S sees first m (key s k) + 2 ^ (-125 : ℤ))
    {init : Word} {b : ℚ} (start : F32.number? init = some b) (small : |(b : ℝ)| ≤ 100000) :
    ∃ r : ℚ, F32.number? (chain (fun s => (device target).dot ((List.range depth).map fun k => (vHalf s k, pHalf s k)))
        init steps) = some r ∧
      |(r : ℝ) - (b + column S (fun key => V key c) m (blockKeys sees first size))| ≤
        54 / 10000 * columnSize S (fun key => V key c) m (blockKeys sees first size) +
          2 / 10 ^ 6 * |(b : ℝ)| + 1 / 10 ^ 20 := by
  have constant (x : ℝ) : ∑ s ∈ range steps, ∑ k ∈ range depth, x = size * x := by
    have : (steps : ℝ) * depth = size := by exact_mod_cast total
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_assoc, this]
  set w : ℕ → ℝ := blockWeight S sees first m with w_eq
  have wPos (key : ℕ) : 0 ≤ w key := blockWeight_nonneg _ _ _ _ _
  have most' : (size : ℝ) ≤ 128 := by exact_mod_cast most
  have wLe {s k : ℕ} (hs : s < steps) (hk : k < depth) : w (key s k) ≤ 101 / 100 := light _ (inside s hs k hk)
  have vLe (key : ℕ) : |V (first + key) c| ≤ 6 := sizeV _ _
  have t1 : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
  have t2 : (2 : ℝ) ^ (-140 : ℤ) ≤ 2 ^ (-126 : ℤ) := by norm_num
  have t4 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 30 := by norm_num
  have tPos : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  rw [t1] at near
  have whole_ : columnSize S (fun key => V key c) m (blockKeys sees first size) =
      ∑ s ∈ range steps, ∑ k ∈ range depth, |V (first + key s k) c| * w (key s k) := by
    rw [whole fun key => |V (first + key) c| * w key, columnSize,
      ← sum_seen (fun key => |V key c| * weight S m key)]
    refine sum_congr rfl fun key _ => ?_
    simp only [w_eq, blockWeight, mul_ite, mul_zero]
  have exact_ : column S (fun key => V key c) m (blockKeys sees first size) =
      ∑ s ∈ range steps, ∑ k ∈ range depth, V (first + key s k) c * w (key s k) := by
    rw [whole fun key => V (first + key) c * w key, column,
      ← sum_seen (fun key => V key c * weight S m key)]
    refine sum_congr rfl fun key _ => ?_
    simp only [w_eq, blockWeight, mul_ite, mul_zero]
  have nonneg := columnSize_nonneg S (fun key => V key c) m (blockKeys sees first size)
  set T := columnSize S (fun key => V key c) m (blockKeys sees first size)
  set C := column S (fun key => V key c) m (blockKeys sees first size)
  have sizeLe : T ≤ 800 := by
    rw [whole_]
    refine (sum_le_sum fun s hs => sum_le_sum fun k hk =>
      mul_le_mul (vLe _) (wLe (mem_range.mp hs) (mem_range.mp hk)) (wPos _) (by norm_num)).trans ?_
    rw [constant]
    linarith
  obtain ⟨r, number, error⟩ := close steps
    vHalf pHalf
    (fun s k => V (first + key s k) c) p init b
    (101 / 100 * T + size * (32 * 2 ^ (-126 : ℤ))) (by rw [mul_comm, total]; assumption) start
    vCode code
    (by
      rw [whole_, mul_sum]
      have tails : (size : ℝ) * (32 * 2 ^ (-126 : ℤ)) =
          ∑ s ∈ range steps, ∑ k ∈ range depth, 32 * (2 : ℝ) ^ (-126 : ℤ) := (constant _).symm
      rw [tails, ← sum_add_distrib]
      refine sum_le_sum fun s hs => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      have w0 := wPos (key s k)
      have w1 := wLe (mem_range.mp hs) (mem_range.mp hk)
      have v0 := abs_nonneg (V (first + key s k) c)
      have v1 := vLe (key s k)
      have pLe : |p s k| ≤ 10053 / 10000 * w (key s k) + 2 * 2 ^ (-126 : ℤ) := by
        have := abs_sub_abs_le_abs_sub (p s k) (w (key s k))
        have := near s (mem_range.mp hs) k (mem_range.mp hk)
        rw [abs_of_nonneg w0] at *
        linarith
      generalize (2 : ℝ) ^ (-126 : ℤ) = t at *
      generalize |V (first + key s k) c| = v at *
      generalize w (key s k) = u at *
      calc (v + t) * (|p s k| + t) ≤ (v + t) * (10053 / 10000 * u + 3 * t) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 10053 / 10000 * (v * u) + (3 * v + 10053 / 10000 * u + 3 * t) * t := by ring
        _ ≤ _ := by
            have t5 : t ≤ 1 := t4.trans (by norm_num)
            have := mul_nonneg v0 w0
            have := mul_le_mul_of_nonneg_right (show 3 * v + 10053 / 10000 * u + 3 * t ≤ 32 by linarith) tPos.le
            linarith)
    (by
      have : (2 : ℝ) ^ (100 : ℕ) ≥ 1000000 := by norm_num
      norm_num at t4 ⊢
      linarith)
  refine ⟨r, number, ?_⟩
  beta_reduce at error
  have moved : |∑ s ∈ range steps, ∑ k ∈ range depth, V (first + key s k) c * p s k - C| ≤
      53 / 10000 * T + size * (12 * 2 ^ (-126 : ℤ)) := by
    have tails : (size : ℝ) * (12 * 2 ^ (-126 : ℤ)) =
        ∑ s ∈ range steps, ∑ k ∈ range depth, 12 * (2 : ℝ) ^ (-126 : ℤ) := (constant _).symm
    rw [whole_, exact_, ← sum_sub_distrib, mul_sum, tails, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [← mul_sub, abs_mul]
    have v1 := vLe (key s k)
    have := mul_le_mul_of_nonneg_left (near s (mem_range.mp hs) k (mem_range.mp hk))
      (abs_nonneg (V (first + key s k) c))
    have := mul_le_mul_of_nonneg_right v1 (show (0 : ℝ) ≤ 2 * 2 ^ (-126 : ℤ) by linarith)
    linarith
  generalize ∑ s ∈ range steps, ∑ k ∈ range depth, V (first + key s k) c * p s k = P at *
  have tail1 : (size : ℝ) * (32 * 2 ^ (-126 : ℤ)) ≤ 1 / 10 ^ 30 :=
    (mul_le_mul_of_nonneg_right most' (by positivity)).trans (by norm_num)
  have tail2 : (size : ℝ) * (12 * 2 ^ (-126 : ℤ)) ≤ 1 / 10 ^ 30 :=
    (mul_le_mul_of_nonneg_right most' (by positivity)).trans (by norm_num)
  have split := abs_sub_le (r : ℝ) (b + P) (b + C)
  rw [show (b : ℝ) + P - (b + C) = P - C by ring] at split
  clear whole_ exact_ near code t1
  generalize (2 : ℝ) ^ (-140 : ℤ) = u at *
  generalize (2 : ℝ) ^ (-126 : ℤ) = t at *
  norm_num at *
  linarith


end AMDGPU.Symbolic.Softmax
