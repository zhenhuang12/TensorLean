import AMDGPU.Symbolic.MetaTheory.GradientLoops

/-! The matrix products of a pass: the scores of 64 rows, and the sums of weighted rows in the registers. -/

noncomputable section

namespace AMDGPU.Symbolic

open Finset Reconstruct.Numerics Gradients

variable {G : Graph} {env : Env} {table : NodeTable} {supply : Supply} {wave : ℕ} {means : Meaning}

/-- What the checks of the factors take for granted about a wave. -/
structure Checked (G : Graph) (env : Env) (table : NodeTable) (supply : Supply) : Prop where
  wf : G.Wf
  right : table.Right G env
  tidy : Tidy table supply

theorem factor_sound (checked : Checked G env table supply) (transpose : BlockTranspose (device .gfx950))
    {registers : List Id} {place : ℕ → ℕ → ℕ} (fits : factorFits G table supply wave registers place = true)
    {line k : ℕ} (hl : line < 32) (hk : k < 16) (supplied : Supplied G env table supply wave means (place line k / 65536)) :
    means.at_ (place line k) (G.half env registers line k) := by
  have here := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fits (k % 8 / 2)
    (List.mem_range.mpr (by omega))) (k % 2) (List.mem_range.mpr (by omega))) (line + 32 * (k / 8))
      (List.mem_range.mpr (by omega))
  rw [force_eq, Bool.and_eq_true] at here
  obtain ⟨inside, same⟩ := here
  have same := Nat.eq_of_beq_eq_true same
  rw [show (line + 32 * (k / 8)) % 32 = line by omega,
    show 8 * ((line + 32 * (k / 8)) / 32) + 2 * (k % 8 / 2) + k % 2 = k by omega] at same
  have lane : (Fin.ofNat 64 (line + 32 * (k / 8))).val = line + 32 * (k / 8) := Nat.mod_eq_of_lt (by omega)
  have found := G.leaf_sound checked.wf checked.right checked.tidy transpose (means := means) (wave := wave)
    (id := registers.getD (k % 8 / 2) 0) (half := k % 2) (by omega) (Fin.ofNat 64 (line + 32 * (k / 8)))
    (place := place line k) (by rw [lane]; exact same)
    (by rw [← same]; exact Nat.ne_of_lt (Nat.blt_eq.mp inside)) supplied
  unfold Graph.half
  rw [show k % 8 % 2 = k % 2 by omega]
  exact found

/-- The tensors of a pass. `elements tag` has the 64 rows of the pass or of the workgroup by number, and `seen` are the
columns of the weights that matter. -/
structure PassRows where
  elements : ℕ → ℕ → ℕ → ℝ
  seen : ℕ → Prop
  weight : ℕ → ℕ → ℝ
  gradient : ℕ → ℕ → ℝ
  size : ℕ → ℕ → ℝ

/-- The code of a rounded factor. -/
def Rounded (half : Half) (x size : ℝ) : Prop := ∃ y, IsCode half y ∧ |y - x| ≤ 17 / 1000 * size + 2 ^ (-99 : ℤ)

/-- Tags 9 and 10 stand for the weights and the gradients of the scores. -/
def PassRows.meaning (rows : PassRows) : Meaning := fun tag row column half =>
  if tag = 9 then rows.seen column → Rounded half (rows.weight row column) (rows.weight row column)
  else if tag = 10 then rows.seen column → Rounded half (rows.gradient row column) (rows.size row column)
  else IsCode half (rows.elements tag row column)

variable {rows : PassRows}

theorem PassRows.meaning_element {tag row column : ℕ} {half : Half} (small : tag < 9) :
    rows.meaning tag row column half ↔ IsCode half (rows.elements tag row column) := by
  unfold PassRows.meaning
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

def scoreSum (x y : ℕ → ℝ) : ℝ := ∑ d ∈ range 128, x d * y d
def scoreSize (x y : ℕ → ℝ) : ℝ := ∑ d ∈ range 128, |x d| * |y d|

theorem scoreSum_le (x y : ℕ → ℝ) : |scoreSum x y| ≤ scoreSize x y :=
  (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun _ _ => abs_mul _ _))

theorem scoreSize_small {x y : ℕ → ℝ} (hx : ∀ d, |x d| ≤ 6) (hy : ∀ d, |y d| ≤ 6) : scoreSize x y ≤ 4608 := by
  refine (sum_le_sum fun d _ => mul_le_mul (hx d) (hy d) (abs_nonneg _) (by norm_num)).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  norm_num

/-- A product of 64 rows of the pass with 64 rows of the workgroup. -/
theorem Product.dot_near (checked : Checked G env table supply) (transpose : BlockTranspose (device .gfx950))
    (aligned : AlignedDot (device .gfx950)) {product : Product} {left right group : ℕ} (leftSmall : left < 9)
    (rightSmall : right < 9) (few : group < 2) (chained : product.chained G 8 = true)
    (zero : ∀ r < 16, ∀ lane, G.value env (product.bases.getD r 0) lane = 0)
    (fits : product.fits G table supply wave 8 (dotLeft left group) (dotRight right wave) = true)
    (suppliedL : Supplied G env table supply wave rows.meaning left)
    (suppliedR : Supplied G env table supply wave rows.meaning right)
    (small : ∀ tag < 9, ∀ i d, |rows.elements tag i d| ≤ 6) {r : ℕ} (hr : r < 16) (lane : Fin 64) :
    Near (G.value env (product.first + r) lane)
      (scoreSum (rows.elements left (leftRow (16 * group + r) lane)) (rows.elements right (rightRow wave lane)))
      (2 / 1000000 * scoreSize (rows.elements left (leftRow (16 * group + r) lane))
        (rows.elements right (rightRow wave lane)) + 2 ^ (-110 : ℤ)) := by
  rw [Graph.chain_sound checked.wf env lane 8 _ (List.all_eq_true.mp chained r (List.mem_range.mpr hr)), zero r hr]
  have laneSmall := lane.isLt
  set line := MfmaShape.m32x32x16.row r lane with line_eq
  have lineSmall : line < 32 := by rw [line_eq]; simp only [MfmaShape.row, MfmaShape.side, Nat.reduceDiv, Nat.reduceMul]; omega
  have rowEq : 32 * group + line = leftRow (16 * group + r) lane := by
    rw [line_eq]; simp only [MfmaShape.row, MfmaShape.side, leftRow, Nat.reduceDiv, Nat.reduceMul]; omega
  have rightEq : rightRow wave (lane.val % 32) = rightRow wave lane := by unfold rightRow; omega
  set x := rows.elements left (leftRow (16 * group + r) lane) with x_eq
  set y := rows.elements right (rightRow wave lane) with y_eq
  have rowSmall := rightRow_small wave lane
  have each (s : ℕ) (hs : s < 8) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits s (List.mem_range.mpr hs))
  have codeL : ∀ s < 8, ∀ k < 16, IsCode (G.half env (product.step s).1 line k) (x (16 * s + k)) := fun s hs k hk => by
    have tagEq : dotLeft left group s line k / 65536 = left := placeOf_tag (by omega)
    have here := factor_sound checked transpose (means := rows.meaning) (each s hs).1 lineSmall hk (by rw [tagEq]; exact suppliedL)
    have here := (Meaning.at_place (by omega) (by omega)).mp here
    rw [rowEq] at here
    exact (PassRows.meaning_element leftSmall).mp here
  have codeR : ∀ s < 8, ∀ k < 16, IsCode (G.half env (product.step s).2 (lane % 32) k) (y (16 * s + k)) :=
    fun s hs k hk => by
      have small' := rightRow_small wave lane
      rw [← rightEq] at small'
      have tagEq : dotRight right wave s (lane.val % 32) k / 65536 = right := placeOf_tag (by omega)
      have here := factor_sound checked transpose (means := rows.meaning) (each s hs).2 (Nat.mod_lt _ (by decide)) hk
        (by rw [tagEq]; exact suppliedR)
      have here := (Meaning.at_place (by omega) (by omega)).mp here
      rw [rightEq] at here
      exact (PassRows.meaning_element rightSmall).mp here
  have xSmall : ∀ d, |x d| ≤ 6 := small left leftSmall _
  have ySmall : ∀ d, |y d| ≤ 6 := small right rightSmall _
  have sumEq : ∑ s ∈ range 8, ∑ k ∈ range 16, x (16 * s + k) * y (16 * s + k) = scoreSum x y :=
    Softmax.sum_steps (fun d => x d * y d) 8
  have sizeEq : ∑ s ∈ range 8, ∑ k ∈ range 16, |x (16 * s + k)| * |y (16 * s + k)| = scoreSize x y :=
    Softmax.sum_steps (fun d => |x d| * |y d|) 8
  obtain ⟨n, number, close⟩ := chain_error aligned (init := 0) (by decide +kernel) codeL codeR
    (size := scoreSize x y + 2 ^ (-112 : ℤ)) (by
      have tails : (2 : ℝ) ^ (-112 : ℤ) = ∑ s ∈ range 8, ∑ k ∈ range 16, 2 ^ (-119 : ℤ) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        norm_num
      rw [← sizeEq, tails, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      have hx := xSmall (16 * s + k)
      have hy := ySmall (16 * s + k)
      have t1 : (2 : ℝ) ^ (-119 : ℤ) = 128 * 2 ^ (-126 : ℤ) := by norm_num
      have t2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 := by norm_num
      have t3 : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
      rw [t1]
      generalize (2 : ℝ) ^ (-126 : ℤ) = t at *
      have := mul_le_mul_of_nonneg_right hx t3.le
      have := mul_le_mul_of_nonneg_right hy t3.le
      have := mul_le_mul_of_nonneg_right t2 t3.le
      calc _ = |x (16 * s + k)| * |y (16 * s + k)| + (|x (16 * s + k)| * t + |y (16 * s + k)| * t + t * t) := by ring
        _ ≤ _ := by linarith)
    (by
      have := scoreSize_small xSmall ySmall
      have t : (2 : ℝ) ^ (-112 : ℤ) ≤ 1 := by norm_num
      have : (2 : ℝ) ^ (100 : ℕ) ≥ 4609 := by norm_num
      linarith)
  rw [sumEq] at close
  refine ⟨n, number, close.trans ?_⟩
  have t1 : (2 : ℝ) ^ (-112 : ℤ) = 1 / 4 * 2 ^ (-110 : ℤ) := by norm_num
  have t2 : (2 : ℝ) ^ (-140 : ℤ) ≤ 1 / 4 * 2 ^ (-110 : ℤ) := by norm_num
  have t3 : (0 : ℝ) < 2 ^ (-110 : ℤ) := by positivity
  rw [t1]
  generalize (2 : ℝ) ^ (-110 : ℤ) = t at *
  generalize (2 : ℝ) ^ (-140 : ℤ) = u at *
  linarith

theorem passRow_sum (f : ℕ → ℝ) : ∑ s ∈ range 4, ∑ k ∈ range 16, f (passRow s k) = ∑ k ∈ range 64, f k := by
  simp only [passRow, sum_range_succ, sum_range_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv]
  ring

/-- A sum of weighted rows after one more pass. `tag` is 9 or 10. -/
theorem Product.sum_near (checked : Checked G env table supply) (transpose : BlockTranspose (device .gfx950))
    (close : ChainClose (device .gfx950)) {product : Product} {left tag upper : ℕ} (leftSmall : left < 9) (few : upper < 2)
    (chained : product.chained G 4 = true)
    (fits : product.fits G table supply wave 4 (sumLeft left wave upper) (sumRight tag wave) = true)
    (waveSmall : wave < 4) (tagSmall : tag < 16) {w z : ℕ → ℕ → ℝ}
    (factor : ∀ row column half, rows.meaning tag row column half → rows.seen column → Rounded half (w row column) (z row column))
    (suppliedL : Supplied G env table supply wave rows.meaning left)
    (suppliedW : Supplied G env table supply wave rows.meaning tag)
    (small : ∀ tag < 9, ∀ i d, |rows.elements tag i d| ≤ 6) {r : ℕ} (hr : r < 16) (lane : Fin 64)
    (seen : rows.seen (32 * (wave / 2) + lane % 32))
    (wSize : ∀ k, |w k (32 * (wave / 2) + lane % 32)| ≤ z k (32 * (wave / 2) + lane % 32))
    (zSize : ∀ k, z k (32 * (wave / 2) + lane % 32) ≤ 2 ^ (20 : ℕ))
    {passes : ℕ} (early : passes < 2048) {sum size : ℝ} (below : |sum| ≤ size) (bounded : size ≤ 2 ^ (50 : ℕ))
    (start : Near (G.value env (product.bases.getD r 0) lane) sum (sumError passes size)) :
    Near (G.value env (product.first + r) lane)
      (sum + ∑ k ∈ range 64, rows.elements left k (64 * upper + 32 * (wave % 2) + leftRow r lane) *
        w k (32 * (wave / 2) + lane % 32))
      (sumError (passes + 1) (size + ∑ k ∈ range 64, |rows.elements left k (64 * upper + 32 * (wave % 2) + leftRow r lane)| *
        z k (32 * (wave / 2) + lane % 32))) := by
  rw [Graph.chain_sound checked.wf env lane 4 _ (List.all_eq_true.mp chained r (List.mem_range.mpr hr))]
  have laneSmall := lane.isLt
  set line := MfmaShape.m32x32x16.row r lane with line_eq
  have lineSmall : line < 32 := by rw [line_eq]; simp only [MfmaShape.row, MfmaShape.side, Nat.reduceDiv, Nat.reduceMul]; omega
  have rowEq : line = leftRow r lane := by
    rw [line_eq]; simp only [MfmaShape.row, MfmaShape.side, leftRow, Nat.reduceDiv, Nat.reduceMul]; omega
  rw [← rowEq]
  have each (s : ℕ) (hs : s < 4) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits s (List.mem_range.mpr hs))
  have inside {s k : ℕ} (hs : s < 4) (hk : k < 16) : passRow s k < 64 := by unfold passRow; omega
  refine pass_near close (target := .gfx950) passRow_sum (x := fun k => rows.elements left k _)
    (w := fun k => w k _) (z := fun k => z k _) ?_ ?_ (fun _ => small left leftSmall _ _) wSize zSize early below bounded start
  · intro s hs k hk
    have row := inside hs hk
    have tagEq : sumLeft left wave upper s line k / 65536 = left := placeOf_tag (by omega)
    have here := factor_sound checked transpose (means := rows.meaning) (each s hs).1 lineSmall hk (by rw [tagEq]; exact suppliedL)
    exact (PassRows.meaning_element leftSmall).mp ((Meaning.at_place (by omega) (by omega)).mp here)
  · intro s hs k hk
    have row := inside hs hk
    have tagEq : sumRight tag wave s (lane.val % 32) k / 65536 = tag := placeOf_tag (by omega)
    have here := factor_sound checked transpose (means := rows.meaning) (each s hs).2 (Nat.mod_lt _ (by decide)) hk
      (by rw [tagEq]; exact suppliedW)
    exact factor _ _ _ ((Meaning.at_place (by omega) (by omega)).mp here) seen

end AMDGPU.Symbolic
