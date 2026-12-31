import AMDGPU.Symbolic.Softmax.Scores

/-!
The induction step of a block-wise softmax. `State` says what the kernel holds after some blocks, and
`Row.step` that one more block keeps it, for any number of seen keys in the block. A block with hidden keys at
the end of a sequence is not a special case.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {shared : Shared} {block : Block}
  {first line : ℕ}

/-! ### Powers -/

/-- `(-∞ - m) * log₂ e` gives the weight 0. -/
theorem hidden_weight (accurate : Approximate (device target)) {w a : Word} {x : ℚ} (low : Level w ⊥)
    (ha : F32.number? a = some x) :
    F32.number? ((device target).exp2 (F32.mul target log2e (F32.add target w a))) = some 0 := by
  obtain ⟨_, _, da, -⟩ := decode_of_number ha
  have low : F32.decode w = .inf true := low
  have sum : F32.decode (F32.add target w a) = .inf true := by
    rw [F32.add_expected, da, low]
    rfl
  have product : F32.decode (F32.mul target log2e (F32.add target w a)) = .inf true := by
    rw [F32.mul_expected, sum, decode_log2e]
    simp [F32.mulExpected]
  rw [mul_comm_of (by rw [product]; simp)]
  have weight := (exponential_special_expected target _ accurate _).1 sum
  rw [exponential] at weight
  rw [F32.number?, weight]
  simp [F32.signed]

/-- The error of `e ^ d` for a number `d` close to `z`. -/
theorem power_near (accurate : Approximate (device target)) {word : Word} {d : ℚ} {z e : ℝ}
    (number : F32.number? word = some d) (near : |(d : ℝ) - z| ≤ e) (few : e ≤ 1 / 1000) (below : z ≤ 1 / 1000)
    (size : |z| ≤ 819) :
    ∃ p : ℚ, F32.number? ((device target).exp2 (F32.mul target log2e word)) = some p ∧
      |(p : ℝ) - Real.exp z| ≤ (201 / 1000000 + 1001 / 1000 * e) * Real.exp z + 2 ^ (-126 : ℤ) := by
  have e0 := (abs_nonneg _).trans near
  have dSize : |(d : ℝ)| ≤ 820 := by
    have := abs_sub_abs_le_abs_sub (d : ℝ) z
    linarith
  have dLow : (d : ℝ) ≤ 88 := by linarith [(abs_le.mp near).2]
  obtain ⟨p, found, error⟩ := weight_number accurate number (by exact_mod_cast dLow)
    (le_trans (by exact_mod_cast dSize : |d| ≤ 820) (by norm_num))
  refine ⟨p, found, ?_⟩
  have positive := Real.exp_pos z
  have ratio : Real.exp d = Real.exp z * Real.exp (d - z) := by rw [← Real.exp_add]; ring_nf
  have moved : |Real.exp (d - z) - 1| ≤ 1001 / 1000 * e := by
    have := Real.abs_exp_sub_one_sub_id_le (x := d - z) (near.trans (by linarith))
    have square : ((d : ℝ) - z) ^ 2 ≤ 1 / 1000 * e := by
      rw [← sq_abs, sq]
      exact mul_le_mul (near.trans few) near (abs_nonneg _) (by norm_num)
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, near.1, near.2]
  have growth : (|(d : ℝ)| + 1) * 2 ^ (-22 : ℤ) ≤ 196 / 1000000 := by
    have : (|(d : ℝ)| + 1) * 2 ^ (-22 : ℤ) ≤ 821 * 2 ^ (-22 : ℤ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine this.trans ?_
    norm_num
  have expD : Real.exp d ≤ 1002 / 1000 * Real.exp z := by
    rw [ratio, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp moved).2]) positive.le
  have one : (|(d : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp d ≤ 196 / 1000000 * (1002 / 1000 * Real.exp z) :=
    mul_le_mul growth expD (Real.exp_pos _).le (by norm_num)
  have two : |Real.exp d - Real.exp z| ≤ 1001 / 1000 * e * Real.exp z := by
    rw [ratio, show Real.exp z * Real.exp (d - z) - Real.exp z = (Real.exp (d - z) - 1) * Real.exp z by ring, abs_mul,
      abs_of_pos positive]
    exact mul_le_mul_of_nonneg_right moved positive.le
  have error := error.trans (add_le_add one le_rfl)
  have := abs_sub_le (p : ℝ) (Real.exp d) (Real.exp z)
  generalize (2 : ℝ) ^ (-126 : ℤ) = tiny at *
  linarith

theorem best_size (sizeQ : ∀ r c, |Q r c| ≤ 6) (sizeK : ∀ r c, |K r c| ≤ 6) {row n : ℕ} {m : ℚ}
    (best : Best (score Q K row) (· < n) m) : |(m : ℝ)| ≤ 4081 / 10 := by
  obtain ⟨⟨key, -, near⟩, -⟩ := best
  have := score_size sizeQ sizeK row key
  have := abs_sub_abs_le_abs_sub (m : ℝ) (score Q K row key)
  norm_num [scoreError] at *
  linarith

/-! ### The keys of a block -/

/-- The weight of a key of the block, or 0 if the row does not see it. -/
def blockWeight (S : ℕ → ℝ) (first keys : ℕ) (m : ℚ) (key : ℕ) : ℝ :=
  if key < keys then weight S m (first + key) else 0

theorem blockWeight_nonneg (S : ℕ → ℝ) (first keys : ℕ) (m : ℚ) (key : ℕ) : 0 ≤ blockWeight S first keys m key := by
  unfold blockWeight
  split
  · exact (weight_pos _ _ _).le
  · exact le_rfl

theorem blockWeight_le {S : ℕ → ℝ} {keys : ℕ} {m : ℚ} (best : Best S (· < first + keys) m) (key : ℕ) :
    blockWeight S first keys m key ≤ 101 / 100 := by
  unfold blockWeight
  split
  · exact weight_le best (by omega)
  · norm_num

theorem sum_seen (f : ℕ → ℝ) {keys : ℕ} (few : keys ≤ 64) :
    ∑ key ∈ range 64, (if key < keys then f (first + key) else 0) = ∑ key ∈ Ico first (first + keys), f key := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_filter]
  exact sum_congr (Finset.ext fun key => by simp only [mem_filter, mem_range]; omega) fun _ _ => rfl

/-- Every key belongs to one score register of one half of the lanes. -/
theorem sum_keys (f : ℕ → ℝ) :
    ∑ a ∈ range 32, f (keyOf a 0) + ∑ a ∈ range 32, f (keyOf a 1) = ∑ key ∈ range 64, f key := by
  have both : ∑ t ∈ range 2, ∑ a ∈ range 32, f (keyOf a t) = ∑ key ∈ range 64, f key := by
    rw [← sum_product']
    refine sum_nbij' (fun x => keyOf x.2 x.1)
      (fun key => (key % 8 / 4, 16 * (key / 32) + 4 * (key % 32 / 8) + key % 4)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_product, mem_range] at hx ⊢
      exact keyOf_lt hx.2 hx.1
    · intro key hk
      simp only [mem_product, mem_range] at hk ⊢
      omega
    · rintro ⟨t, a⟩ hx
      simp only [mem_product, mem_range] at hx
      simp only [keyOf, Prod.mk.injEq]
      omega
    · intro key hk
      simp only [mem_range] at hk
      simp only [keyOf]
      omega
    · intro x _
      rfl
  rwa [sum_range_succ, sum_range_one] at both

theorem stepKey_split : ∀ s < 4, ∀ k < 16, stepKey s k < 64 ∧ stepKey s k / 16 = s ∧
    8 * (stepKey s k % 8 / 4) + 4 * (stepKey s k % 16 / 8) + stepKey s k % 4 = k := by decide +kernel

theorem stepKey_join : ∀ key < 64, key / 16 < 4 ∧ 8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4 < 16 ∧
    stepKey (key / 16) (8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4) = key := by decide +kernel

theorem sum_stepKeys (f : ℕ → ℝ) :
    ∑ s ∈ range 4, ∑ k ∈ range 16, f (stepKey s k) = ∑ key ∈ range 64, f key := by
  rw [← sum_product']
  refine sum_nbij' (fun x => stepKey x.1 x.2)
    (fun key => (key / 16, 8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_range] at hx ⊢
    exact (stepKey_split _ hx.1 _ hx.2).1
  · intro key hk
    simp only [mem_product, mem_range] at hk ⊢
    exact ⟨(stepKey_join key hk).1, (stepKey_join key hk).2.1⟩
  · intro x hx
    simp only [mem_product, mem_range] at hx
    exact Prod.ext (stepKey_split _ hx.1 _ hx.2).2.1 (stepKey_split _ hx.1 _ hx.2).2.2
  · intro key hk
    exact (stepKey_join key (mem_range.mp hk)).2.2
  · intro x _
    rfl

theorem list_eq_nth {list : List Id} {n : ℕ} (length : list.length = n) : list = (List.range n).map (nth list) := by
  subst length
  refine List.ext_getElem (by simp) fun k h _ => ?_
  simp [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem sum_list (f : ℕ → ℚ) (n : ℕ) : ∑ a ∈ range n, f a = ((List.range n).map f).sum := by
  rw [Finset.sum, range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]

namespace Row

variable (row : Row target shared block G env i Q K V first line)

include row

/-! ### Weights -/

theorem mask_open {lane : Fin 64} {m : ℚ} (top : F32.number? (G.value env block.top lane) = some m) :
    G.value env block.mask lane = 0 := by
  have ok := row.parts.2.2.2.2.1
  unfold Block.topOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨term, member, value⟩ := isOne_sound row.wf env ok.2.2.2
  have forward := equal_bottom top
  have backward : F32.equal (G.value env block.top lane) bottom = false := by
    obtain ⟨_, _, decoded, -⟩ := decode_of_number top
    simp [F32.equal, F32.less, decoded, decode_bottom, F32.lessValue]
  rw [value]
  simp only [maskTerms, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    simp only [negInfTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, VCmp.eval]
  · rw [show F32.equal (BitVec.ofNat 32 0xff800000) (G.value env block.top lane) = false from forward]
    rfl
  · rw [show F32.equal (G.value env block.top lane) (BitVec.ofNat 32 0xff800000) = false from backward]
    rfl

omit row in
theorem power_eval {mask : Id} {difference : Term} {lane : Fin 64} (open_ : G.value env mask lane = 0) :
    (powerTerm target mask difference).eval env (G.value env) lane =
      (device target).exp2 (F32.mul target log2e (difference.eval env (G.value env) lane)) := by
  simp only [powerTerm, negInfTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, open_, ite_true]
  rfl

theorem weight_value (close : ChainClose (device target)) (accurate : Approximate (device target)) {a : ℕ}
    (ha : a < 32) {lane : Fin 64} (here : lane.val % 32 = line) {m : ℚ}
    (top : F32.number? (G.value env block.top lane) = some m)
    (best : Best (score Q K (32 * i + line)) (· < first + block.keys) m) :
    ∃ p : ℚ, F32.number? (G.value env (nth block.weights a) lane) = some p ∧
      |(p : ℝ) - blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a (lane / 32))| ≤
        13 / 10000 * blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a (lane / 32)) +
          2 ^ (-126 : ℤ) := by
  have ok := row.parts.2.2.2.2.2.1
  unfold Block.massOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨term, member, value⟩ := isOne_sound row.wf env (List.all_eq_true.mp ok.1 a (List.mem_range.mpr ha))
  obtain ⟨difference, member', rfl⟩ := List.mem_map.mp member
  replace member := member'
  rw [value, power_eval (row.mask_open top)]
  have scored := row.parts.2.2.2.1 a ha
  unfold Block.scoreOk at scored
  rw [Bool.and_eq_true] at scored
  have less := negate_number (target := target) top
  have entry := row.entry_value close ha here scored.1
  have mSize := best_size row.wave.sizeQ row.sizeK best
  have xSize := score_size row.wave.sizeQ row.sizeK (32 * i + line) (first + keyOf a (lane / 32))
  unfold blockWeight
  split at entry
  · rename_i sees
    rw [ite_eq_left sees]
    have below := best.2 (first + keyOf a (lane / 32)) (by omega)
    set x := score Q K (32 * i + line) (first + keyOf a (lane / 32)) with x_eq
    obtain ⟨t, number, near⟩ := entry
    have there : ∃ d : ℚ, F32.number? (difference.eval env (G.value env) lane) = some d ∧
        |(d : ℝ) - (x - m)| ≤ 1 / 1000 := by
      have added : |t + -m| ≤ 820 := by
        have : |((t + -m : ℚ) : ℝ)| ≤ 820 := by
          push_cast
          norm_num [scoreError] at near
          rw [abs_le] at *
          constructor <;> linarith [near.1, near.2, mSize.1, mSize.2, xSize.1, xSize.2]
        exact_mod_cast this
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨d, found, rounded⟩ := (operation_error_expected target _ _ _ _ _ _ number less number).1
          (noOverflow_of_real (added.trans (by norm_num)))
        refine ⟨d, found, ?_⟩
        have rounded := rounding_small (rounded.trans (le_add_of_nonneg_right (by norm_num [eta32])))
          (added.trans (by norm_num))
        push_cast at rounded
        norm_num [scoreError] at near
        rw [abs_le] at *
        constructor <;> linarith [near.1, near.2, rounded.1, rounded.2]
      · cases kind : block.score a with
        | seen raw =>
          rw [kind] at member scored
          simp only [Bool.and_eq_true] at scored
          obtain ⟨r, number, near⟩ := row.raw_value close ha scored.2.1 here sees
          obtain ⟨near, size⟩ := row.scaled_near near
          rw [← x_eq] at near
          have sum : |r * (11863283 / 134217728) + -m| ≤ 820 := by
            have : |((r * (11863283 / 134217728) + -m : ℚ) : ℝ)| ≤ 820 := by
              push_cast at near ⊢
              rw [abs_le] at *
              constructor <;> linarith [near.1, near.2, mSize.1, mSize.2, xSize.1, xSize.2]
            exact_mod_cast this
          have fused : ∃ d : ℚ, F32.number? (difference.eval env (G.value env) lane) = some d ∧
              |d - (r * (11863283 / 134217728) + -m)| ≤ unit32 * |r * (11863283 / 134217728) + -m| + eta32 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact (operation_error_expected target _ _ _ _ _ _ number scale_number less).2.2
                (noOverflow_of_real (sum.trans (by norm_num)))
            · have := (operation_error_expected target _ _ _ _ _ _ scale_number number less).2.2
                (noOverflow_of_real (by rw [mul_comm]; exact sum.trans (by norm_num)))
              rwa [mul_comm] at this
          obtain ⟨d, found, rounded⟩ := fused
          refine ⟨d, found, ?_⟩
          have rounded := rounding_small rounded (sum.trans (by norm_num))
          push_cast at rounded near
          rw [abs_le] at *
          constructor <;> linarith [near.1, near.2, rounded.1, rounded.2]
        | gated => rw [kind] at member; cases member
        | hidden => rw [kind] at member; cases member
    obtain ⟨d, found, near⟩ := there
    obtain ⟨p, number, error⟩ := power_near accurate found near le_rfl (by
        norm_num [scoreError] at below
        linarith) (by
        rw [abs_le] at *
        constructor <;> linarith [mSize.1, mSize.2, xSize.1, xSize.2])
    refine ⟨p, number, error.trans (add_le_add ?_ le_rfl)⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  · rename_i unseen
    rw [ite_eq_right unseen]
    have : difference = .app2 (.lanes (.fadd target)) (.ref (nth block.entries a))
        (.app1 (.lanes (.neg target)) (.ref block.top)) := by
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exfalso
        cases kind : block.score a with
        | seen raw =>
          rw [kind] at scored
          simp only [Bool.and_eq_true] at scored
          have := Nat.le_of_ble_eq_true scored.2.2
          unfold keyOf at this unseen
          omega
        | gated => rw [kind] at member; cases member
        | hidden => rw [kind] at member; cases member
    subst this
    exact ⟨0, hidden_weight accurate entry less, by simp⟩

/-! ### The sum of the weights -/

theorem own_mass (close : ChainClose (device target)) (accurate : Approximate (device target)) {lane : Fin 64}
    (here : lane.val % 32 = line) {m : ℚ} (top : F32.number? (G.value env block.top lane) = some m)
    (best : Best (score Q K (32 * i + line)) (· < first + block.keys) m) :
    ∃ s : ℚ, F32.number? (G.value env block.ownMass lane) = some s ∧
      |(s : ℝ) - ∑ a ∈ range 32, blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a (lane / 32))| ≤
        131 / 100000 * ∑ a ∈ range 32,
          blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a (lane / 32)) + 1 / 10 ^ 12 := by
  set w : ℕ → ℝ := fun a => blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a (lane / 32)) with w_eq
  have positive (a : ℕ) : 0 ≤ w a := blockWeight_nonneg _ _ _ _ _
  choose! p found near using fun a (ha : a < 32) => row.weight_value close accurate ha here top best
  have ok := row.parts.2.2.2.2.2.1
  unfold Block.massOk at ok
  simp only [Bool.and_eq_true] at ok
  have perm := List.isPerm_iff.mp ok.2.1
  let number (leaf : Id) : ℚ := (F32.number? (G.value env leaf lane)).getD 0
  have named (a : ℕ) (ha : a < 32) : number (nth block.weights a) = p a := by simp [number, found a ha]
  have listed := list_eq_nth row.parts.1
  have sums (f : ℚ → ℚ) : ((G.addends target 8 block.ownMass).map fun leaf => f (number leaf)).sum =
      ∑ a ∈ range 32, f (p a) := by
    rw [(perm.map _).sum_eq, listed, List.map_map, sum_list]
    refine congrArg List.sum (List.map_congr_left fun a member => ?_)
    simp only [Function.comp_apply]
    rw [named a (List.mem_range.mp member)]
  have magnitude (a : ℕ) (ha : a < 32) : |(p a : ℝ)| ≤ 10013 / 10000 * w a + 2 ^ (-126 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (p a : ℝ) (w a)
    have := near a ha
    rw [abs_of_nonneg (positive a)] at *
    linarith
  have total : ((∑ a ∈ range 32, |p a| : ℚ) : ℝ) ≤ 10013 / 10000 * ∑ a ∈ range 32, w a + 32 * 2 ^ (-126 : ℤ) := by
    push_cast
    refine (sum_le_sum fun a ha => magnitude a (mem_range.mp ha)).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum]
    simp
  have small : ∑ a ∈ range 32, w a ≤ 33 := by
    refine (sum_le_sum fun a _ => blockWeight_le best _).trans ?_
    simp
    norm_num
  have bounded : ∑ a ∈ range 32, |p a| ≤ 100 := by
    have : ((∑ a ∈ range 32, |p a| : ℚ) : ℝ) ≤ 100 := by
      refine total.trans ?_
      have : (32 : ℝ) * 2 ^ (-126 : ℤ) ≤ 1 := by norm_num
      linarith
    exact_mod_cast this
  have growth : (1 + unit32) ^ 8 - 1 ≤ 5 / 10000000 := by norm_num [unit32]
  have tail : 5 ^ 8 * eta32 ≤ 1 / 10 ^ 13 := by norm_num [eta32]
  obtain ⟨s, value, error⟩ := Graph.addends_sound (number := number) (env := env) (lane := lane) (target := target)
    row.wf 8 block.ownMass
    (fun leaf member => by
      have member := (perm.mem_iff).mp member
      rw [listed] at member
      obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
      rw [named a (List.mem_range.mp inside), found a (List.mem_range.mp inside)])
    (by
      rw [sums fun x => |x|]
      have := mul_le_mul (sub_le_iff_le_add.mp growth) bounded (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      refine (add_le_add this tail).trans (by norm_num))
  rw [sums fun x => |x|, sums fun x => x] at error
  refine ⟨s, value, ?_⟩
  have error : |(s : ℝ) - ∑ a ∈ range 32, (p a : ℝ)| ≤
      5 / 10000000 * ((∑ a ∈ range 32, |p a| : ℚ) : ℝ) + 1 / 10 ^ 13 := by
    have := cast_close (error.trans (add_le_add
      (mul_le_mul_of_nonneg_right growth (sum_nonneg fun _ _ => abs_nonneg _)) tail))
    push_cast at this ⊢
    exact this
  have each : |∑ a ∈ range 32, (p a : ℝ) - ∑ a ∈ range 32, w a| ≤
      13 / 10000 * ∑ a ∈ range 32, w a + 32 * 2 ^ (-126 : ℤ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => near a (mem_range.mp ha)).trans (le_of_eq ?_))
    rw [sum_add_distrib, ← mul_sum]
    simp
    rfl
  have split := abs_sub_le (s : ℝ) (∑ a ∈ range 32, (p a : ℝ)) (∑ a ∈ range 32, w a)
  have nonneg : 0 ≤ ∑ a ∈ range 32, w a := sum_nonneg fun a _ => positive a
  have tiny : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 20 := by norm_num
  norm_num at *
  linarith

/-- The sum of the weights of the block, which both lanes of a row compute. -/
theorem block_mass (close : ChainClose (device target)) (accurate : Approximate (device target)) {m : ℚ}
    (top : ∀ lane : Fin 64, lane.val % 32 = line → F32.number? (G.value env block.top lane) = some m)
    (best : Best (score Q K (32 * i + line)) (· < first + block.keys) m) {lane : Fin 64}
    (here : lane.val % 32 = line) :
    ∃ s : ℚ, F32.number? (F32.add target (G.value env block.ownMass (lowerLane lane))
        (G.value env block.ownMass (upperLane lane))) = some s ∧
      |(s : ℝ) - mass (score Q K (32 * i + line)) m (Ico first (first + block.keys))| ≤
        132 / 100000 * mass (score Q K (32 * i + line)) m (Ico first (first + block.keys)) + 1 / 10 ^ 9 ∧
      |(s : ℝ)| ≤ 100 := by
  have lowRow : (lowerLane lane).val % 32 = line := by rw [lowerLane_val]; omega
  have highRow : (upperLane lane).val % 32 = line := by rw [upperLane_val]; omega
  have lowHalf : (lowerLane lane).val / 32 = 0 := by rw [lowerLane_val]; omega
  have highHalf : (upperLane lane).val / 32 = 1 := by rw [upperLane_val]; omega
  obtain ⟨x, nx, cx⟩ := row.own_mass close accurate lowRow (top _ lowRow) best
  obtain ⟨y, ny, cy⟩ := row.own_mass close accurate highRow (top _ highRow) best
  rw [lowHalf] at cx
  rw [highHalf] at cy
  have whole := (sum_keys (blockWeight (score Q K (32 * i + line)) first block.keys m)).trans
    (sum_seen (first := first) (weight (score Q K (32 * i + line)) m) row.parts.2.1)
  change _ = mass (score Q K (32 * i + line)) m (Ico first (first + block.keys)) at whole
  have bound : mass (score Q K (32 * i + line)) m (Ico first (first + block.keys)) ≤ 65 := by
    refine (sum_le_sum fun key member => weight_le best (mem_Ico.mp member).2).trans ?_
    have : (block.keys : ℝ) ≤ 64 := by exact_mod_cast row.parts.2.1
    simp
    linarith
  have x0 : 0 ≤ ∑ a ∈ range 32, blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a 0) :=
    sum_nonneg fun _ _ => blockWeight_nonneg _ _ _ _ _
  have y0 : 0 ≤ ∑ a ∈ range 32, blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a 1) :=
    sum_nonneg fun _ _ => blockWeight_nonneg _ _ _ _ _
  rw [← whole] at bound ⊢
  generalize ∑ a ∈ range 32, blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a 0) = X at *
  generalize ∑ a ∈ range 32, blockWeight (score Q K (32 * i + line)) first block.keys m (keyOf a 1) = Y at *
  have near : |(x : ℝ) + y - (X + Y)| ≤ 131 / 100000 * (X + Y) + 2 / 10 ^ 12 := by
    rw [show (x : ℝ) + y - (X + Y) = (x - X) + (y - Y) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have size : |(x : ℝ) + y| ≤ 1002 / 1000 * (X + Y) + 2 / 10 ^ 12 := by
    have := abs_sub_abs_le_abs_sub ((x : ℝ) + y) (X + Y)
    rw [abs_of_nonneg (add_nonneg x0 y0)] at this
    linarith
  have small : |x + y| ≤ 99 := by
    have : |((x + y : ℚ) : ℝ)| ≤ 99 := by push_cast; norm_num at size ⊢; linarith
    exact_mod_cast this
  obtain ⟨s, number, rounded⟩ := (operation_error_expected target _ _ _ _ _ _ nx ny ny).1
    (noOverflow_of_real (small.trans (by norm_num)))
  have rounded : |(s : ℝ) - (x + y)| ≤ 1 / 10 ^ 7 * |(x : ℝ) + y| := by
    have := cast_close rounded
    push_cast at this
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
  have := abs_sub_le (s : ℝ) (x + y) (X + Y)
  have := abs_sub_abs_le_abs_sub (s : ℝ) (x + y)
  refine ⟨s, number, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-! ### The factor of the accumulators -/

theorem decay_value (accurate : Approximate (device target)) {lane : Fin 64} {old : WithBot ℚ} {m : ℚ}
    (before : Level (G.value env block.before lane) old)
    (top : F32.number? (G.value env block.top lane) = some m) (le : old ≤ m)
    (oldBest : Best (score Q K (32 * i + line)) (· < first) old)
    (best : Best (score Q K (32 * i + line)) (· < first + block.keys) m) :
    ∃ a : ℚ, F32.number? (G.value env block.decay lane) = some a ∧ Decays m old a ∧ |(a : ℝ)| ≤ 2 := by
  have ok := row.parts.2.2.2.2.2.1
  unfold Block.massOk at ok
  simp only [Bool.and_eq_true] at ok
  rw [Graph.matches_sound row.wf env _ _ ok.2.2.1, power_eval (row.mask_open top)]
  simp only [Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
  have less := negate_number (target := target) top
  cases old with
  | bot => exact ⟨0, hidden_weight accurate before less, rfl, by norm_num⟩
  | coe x =>
    have le : x ≤ m := WithBot.coe_le_coe.mp le
    have le' : (x : ℝ) ≤ m := by exact_mod_cast le
    have mSize := best_size row.wave.sizeQ row.sizeK best
    have xSize := best_size row.wave.sizeQ row.sizeK oldBest
    have size : |(x : ℝ) - m| ≤ 8162 / 10 := by
      rw [abs_le] at *
      constructor <;> linarith [mSize.1, mSize.2, xSize.1, xSize.2]
    have size' : |x + -m| ≤ 817 := by
      have : |((x + -m : ℚ) : ℝ)| ≤ 817 := by
        push_cast
        rw [← sub_eq_add_neg]
        linarith
      exact_mod_cast this
    obtain ⟨d, found, rounded⟩ := (operation_error_expected target _ _ _ _ _ _ before less less).1
      (noOverflow_of_real (size'.trans (by norm_num)))
    have rounded := rounding_small (rounded.trans (le_add_of_nonneg_right (by norm_num [eta32])))
      (size'.trans (by norm_num))
    push_cast at rounded
    rw [← sub_eq_add_neg] at rounded
    obtain ⟨p, number, error⟩ := power_near accurate found rounded (by norm_num) (by linarith) (by linarith)
    have most : Real.exp ((x : ℝ) - m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have positive := Real.exp_pos ((x : ℝ) - m)
    have tiny : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 30 := by norm_num
    have error : |(p : ℝ) - Real.exp ((x : ℝ) - m)| ≤ 27 / 100000 * Real.exp ((x : ℝ) - m) + 1 / 10 ^ 30 :=
      error.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) positive.le) tiny)
    refine ⟨p, number, ⟨le', error⟩, ?_⟩
    have := abs_sub_abs_le_abs_sub (p : ℝ) (Real.exp ((x : ℝ) - m))
    rw [abs_of_pos positive] at this
    norm_num at error
    linarith

end Row

/-! ### The state between two blocks -/

/-- After `blocks` blocks with `n` keys, both lanes of a row hold the largest score, the sum of the weights and
their share of the weighted sums of the values. Register `g` of group `k` belongs to column
`32 * k + 8 * (g / 4) + 4 * (lane / 32) + g % 4`. -/
structure State (G : Graph) (env : Env) (S : ℕ → ℝ) (V : Rows) (line blocks n : ℕ) (top massId : Id)
    (sums : List Id) (m : WithBot ℚ) : Prop where
  best : Best S (· < n) m
  top : ∀ lane : Fin 64, lane.val % 32 = line → Level (G.value env top lane) m
  mass : ∀ lane : Fin 64, lane.val % 32 = line →
    ∃ l : ℚ, F32.number? (G.value env massId lane) = some l ∧ MassNear S blocks n m l
  sums : ∀ lane : Fin 64, lane.val % 32 = line → ∀ k < 4, ∀ g < 16,
    ∃ s : ℚ, F32.number? (G.value env (nth sums (16 * k + g)) lane) = some s ∧
      ColumnNear S (fun key => V key (32 * k + (8 * (g / 4) + 4 * (lane / 32) + g % 4))) blocks n m s

theorem MassNear.size {S : ℕ → ℝ} {blocks n : ℕ} {m : WithBot ℚ} {l : ℚ} (few : blocks < 32) (small : n ≤ 2048)
    (best : Best S (· < n) m) (near : MassNear S blocks n m l) : |(l : ℝ)| ≤ 3000 := by
  cases m with
  | bot => exact le_trans near (by norm_num)
  | coe m =>
    change |(l : ℝ) - mass S m (range n)| ≤ _ at near
    have most := mass_le best
    have positive := mass_nonneg S m (range n)
    have small : (n : ℝ) ≤ 2048 := by exact_mod_cast small
    have few : (blocks : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ few
    have : massError blocks * mass S m (range n) ≤ 1 / 10 * mass S m (range n) :=
      mul_le_mul_of_nonneg_right (by unfold massError; linarith) positive
    have := abs_sub_abs_le_abs_sub (l : ℝ) (mass S m (range n))
    rw [abs_of_nonneg positive] at this
    linarith

theorem ColumnNear.size {S v : ℕ → ℝ} {blocks n : ℕ} {m : WithBot ℚ} {l : ℚ} (few : blocks < 32) (small : n ≤ 2048)
    (sizes : ∀ key, |v key| ≤ 6) (best : Best S (· < n) m) (near : ColumnNear S v blocks n m l) :
    |(l : ℝ)| ≤ 15000 := by
  cases m with
  | bot => exact le_trans near (by norm_num)
  | coe m =>
    change |(l : ℝ) - column S v m (range n)| ≤ _ at near
    have most := mass_le best
    have bound := columnSize_le (score := S) sizes m (range n)
    have inner := column_le S v m (range n)
    have positive := columnSize_nonneg S v m (range n)
    have small : (n : ℝ) ≤ 2048 := by exact_mod_cast small
    have few : (blocks : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ few
    have : columnError blocks * columnSize S v m (range n) ≤ 1 / 10 * columnSize S v m (range n) :=
      mul_le_mul_of_nonneg_right (by unfold columnError; linarith) positive
    have floor : columnFloor blocks ≤ 1 := by unfold columnFloor; norm_num; linarith
    have := abs_sub_abs_le_abs_sub (l : ℝ) (column S v m (range n))
    linarith

namespace Row

variable (row : Row target shared block G env i Q K V first line)

include row

/-! ### Weighted sums of values -/

/-- The weight in one half of a packed register. -/
theorem p_factor (close : ChainClose (device target)) (accurate : Approximate (device target)) {s k : ℕ}
    (hs : s < 4) (hk : k < 16) {m : ℚ}
    (top : ∀ lane : Fin 64, lane.val % 32 = line → F32.number? (G.value env block.top lane) = some m)
    (best : Best (score Q K (32 * i + line)) (· < first + block.keys) m) :
    ∃ x : ℝ, IsCode (G.half env (block.packed.getD s []) line k) x ∧
      |x - blockWeight (score Q K (32 * i + line)) first block.keys m (stepKey s k)| ≤
        53 / 10000 * blockWeight (score Q K (32 * i + line)) first block.keys m (stepKey s k) + 2 ^ (-125 : ℤ) := by
  have lineSmall := row.lineSmall
  have r : k % 8 / 2 < 4 := by omega
  have ok := row.parts.2.2.2.2.2.2
  unfold Block.sumsOk at ok
  rw [Bool.and_eq_true] at ok
  have found := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok.1 s (List.mem_range.mpr hs))
    (k % 8 / 2) (List.mem_range.mpr r))
  set lane : Fin 64 := Fin.ofNat 64 (line + 32 * (k / 8)) with lane_eq
  have laneValue : lane.val = line + 32 * (k / 8) := lane_of lineSmall hk
  have here : lane.val % 32 = line := by omega
  have code : G.half env (block.packed.getD s []) line k =
      F32.toBf16 target (G.value env (nth block.weights (8 * s + k % 8)) lane) := by
    unfold Graph.half
    rw [Graph.value_of_get env row.wf found]
    simp only [List.map_cons, List.map_nil, Op.eval, LaneOp.eval, VOp2.eval]
    rcases Nat.mod_two_eq_zero_or_one (k % 8) with even | odd
    · rw [even, show 8 * s + 2 * (k % 8 / 2) = 8 * s + k % 8 by omega]
      exact low_append _ _
    · rw [odd, show 8 * s + 2 * (k % 8 / 2) + 1 = 8 * s + k % 8 by omega]
      exact high_append _ _
  obtain ⟨p, number, near⟩ := row.weight_value close accurate (a := 8 * s + k % 8) (by omega) here (top lane here) best
  rw [show lane.val / 32 = k / 8 by omega, ← stepKey_eq hk] at near
  have w_le := blockWeight_le best (stepKey s k)
  have w_pos := blockWeight_nonneg (score Q K (32 * i + line)) first block.keys m (stepKey s k)
  set w := blockWeight (score Q K (32 * i + line)) first block.keys m (stepKey s k)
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
  refine ⟨_, ⟨_, by rw [code]; exact value, rfl⟩, ?_⟩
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

/-- The products of the block, added to the scaled accumulator. -/
theorem product_value (close : ChainClose (device target)) (accurate : Approximate (device target))
    (transpose : BlockTranspose (device target)) {n g : ℕ} (hn : n < 4) (hg : g < 16) {m : ℚ}
    (top : ∀ lane : Fin 64, lane.val % 32 = line → F32.number? (G.value env block.top lane) = some m)
    (best : Best (score Q K (32 * i + line)) (· < first + block.keys) m) {lane : Fin 64}
    (here : lane.val % 32 = line) {b : ℚ}
    (start : F32.number? (G.value env (nth block.decayed (16 * n + g)) lane) = some b) (small : |(b : ℝ)| ≤ 100000) :
    ∃ r : ℚ, F32.number? (G.value env (nth block.sums (16 * n + g)) lane) = some r ∧
      |(r : ℝ) - (b + column (score Q K (32 * i + line))
          (fun key => V key (32 * n + (8 * (g / 4) + 4 * (lane / 32) + g % 4))) m (Ico first (first + block.keys)))| ≤
        54 / 10000 * columnSize (score Q K (32 * i + line))
          (fun key => V key (32 * n + (8 * (g / 4) + 4 * (lane / 32) + g % 4))) m (Ico first (first + block.keys)) +
          2 / 10 ^ 6 * |(b : ℝ)| + 1 / 10 ^ 20 := by
  have ok := row.parts.2.2.2.2.2.2
  unfold Block.sumsOk at ok
  rw [Bool.and_eq_true] at ok
  have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2 n (List.mem_range.mpr hn)) g (List.mem_range.mpr hg)
  rw [Bool.and_eq_true] at ok
  set c := 32 * n + (8 * (g / 4) + 4 * (lane.val / 32) + g % 4) with c_eq
  have rowEq : MfmaShape.m32x32x16.row g lane = 8 * (g / 4) + 4 * (lane.val / 32) + g % 4 := by
    simp only [MfmaShape.row, MfmaShape.side]
  rw [Graph.chain_sound row.wf env lane 4 _ ok.2, rowEq, here]
  choose! p code near using fun s (hs : s < 4) k (hk : k < 16) => row.p_factor close accurate hs hk top best
  set w : ℕ → ℝ := blockWeight (score Q K (32 * i + line)) first block.keys m with w_eq
  have wPos (key : ℕ) : 0 ≤ w key := blockWeight_nonneg _ _ _ _ _
  have wLe (key : ℕ) : w key ≤ 101 / 100 := blockWeight_le best _
  have vLe (key : ℕ) : |V (first + key) c| ≤ 6 := row.sizeV _ _
  have t1 : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
  have t2 : (2 : ℝ) ^ (-140 : ℤ) ≤ 2 ^ (-126 : ℤ) := by norm_num
  have t4 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 30 := by norm_num
  have tPos : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  rw [t1] at near
  have size : columnSize (score Q K (32 * i + line)) (fun key => V key c) m (Ico first (first + block.keys)) =
      ∑ s ∈ range 4, ∑ k ∈ range 16, |V (first + stepKey s k) c| * w (stepKey s k) := by
    rw [sum_stepKeys fun key => |V (first + key) c| * w key, columnSize,
      ← sum_seen (fun key => |V key c| * weight (score Q K (32 * i + line)) m key) row.parts.2.1]
    refine sum_congr rfl fun key _ => ?_
    simp only [w_eq, blockWeight, mul_ite, mul_zero]
  have exact_ : column (score Q K (32 * i + line)) (fun key => V key c) m (Ico first (first + block.keys)) =
      ∑ s ∈ range 4, ∑ k ∈ range 16, V (first + stepKey s k) c * w (stepKey s k) := by
    rw [sum_stepKeys fun key => V (first + key) c * w key, column,
      ← sum_seen (fun key => V key c * weight (score Q K (32 * i + line)) m key) row.parts.2.1]
    refine sum_congr rfl fun key _ => ?_
    simp only [w_eq, blockWeight, mul_ite, mul_zero]
  have nonneg := columnSize_nonneg (score Q K (32 * i + line)) (fun key => V key c) m (Ico first (first + block.keys))
  set S := columnSize (score Q K (32 * i + line)) (fun key => V key c) m (Ico first (first + block.keys))
  set C := column (score Q K (32 * i + line)) (fun key => V key c) m (Ico first (first + block.keys))
  have sizeLe : S ≤ 400 := by
    rw [size]
    refine (sum_le_sum fun s _ => sum_le_sum fun k _ =>
      mul_le_mul (vLe _) (wLe _) (wPos _) (by norm_num)).trans ?_
    norm_num
  obtain ⟨r, number, error⟩ := close 4
    (fun s k => G.half env (block.vRegs.getD (4 * n + s) []) (8 * (g / 4) + 4 * (lane.val / 32) + g % 4) k)
    (fun s k => G.half env (block.packed.getD s []) line k)
    (fun s k => V (first + stepKey s k) c) p (G.value env (nth block.decayed (16 * n + g)) lane) b
    (101 / 100 * S + 64 * (32 * 2 ^ (-126 : ℤ))) (by norm_num) start
    (fun s hs k hk => v_factor row.wf row.wave transpose row.parts.2.2.1 row.v hn hs (by omega) hk) code
    (by
      rw [size, mul_sum]
      have total : (64 : ℝ) * (32 * 2 ^ (-126 : ℤ)) =
          ∑ s ∈ range 4, ∑ k ∈ range 16, 32 * (2 : ℝ) ^ (-126 : ℤ) := by simp; ring
      rw [total, ← sum_add_distrib]
      refine sum_le_sum fun s hs => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      have w0 := wPos (stepKey s k)
      have w1 := wLe (stepKey s k)
      have v0 := abs_nonneg (V (first + stepKey s k) c)
      have v1 := vLe (stepKey s k)
      have pLe : |p s k| ≤ 10053 / 10000 * w (stepKey s k) + 2 * 2 ^ (-126 : ℤ) := by
        have := abs_sub_abs_le_abs_sub (p s k) (w (stepKey s k))
        have := near s (mem_range.mp hs) k (mem_range.mp hk)
        rw [abs_of_nonneg w0] at *
        linarith
      generalize (2 : ℝ) ^ (-126 : ℤ) = t at *
      generalize |V (first + stepKey s k) c| = v at *
      generalize w (stepKey s k) = u at *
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
  have moved : |∑ s ∈ range 4, ∑ k ∈ range 16, V (first + stepKey s k) c * p s k - C| ≤
      53 / 10000 * S + 64 * (12 * 2 ^ (-126 : ℤ)) := by
    have total : (64 : ℝ) * (12 * 2 ^ (-126 : ℤ)) =
        ∑ s ∈ range 4, ∑ k ∈ range 16, 12 * (2 : ℝ) ^ (-126 : ℤ) := by simp; ring
    rw [size, exact_, ← sum_sub_distrib, mul_sum, total, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [← mul_sub, abs_mul]
    have v1 := vLe (stepKey s k)
    have := mul_le_mul_of_nonneg_left (near s (mem_range.mp hs) k (mem_range.mp hk))
      (abs_nonneg (V (first + stepKey s k) c))
    have := mul_le_mul_of_nonneg_right v1 (show (0 : ℝ) ≤ 2 * 2 ^ (-126 : ℤ) by linarith)
    linarith
  generalize ∑ s ∈ range 4, ∑ k ∈ range 16, V (first + stepKey s k) c * p s k = P at *
  have split := abs_sub_le (r : ℝ) (b + P) (b + C)
  rw [show (b : ℝ) + P - (b + C) = P - C by ring] at split
  clear size exact_ near code t1
  generalize (2 : ℝ) ^ (-140 : ℤ) = u at *
  generalize (2 : ℝ) ^ (-126 : ℤ) = t at *
  norm_num at *
  linarith

/-! ### The step -/

/-- One more block, with any number of keys that the row sees. -/
theorem step (close : ChainClose (device target)) (accurate : Approximate (device target))
    (transpose : BlockTranspose (device target)) {blocks : ℕ} (few : blocks < 32) (small : first ≤ 2048)
    (some_ : 0 < first + block.keys) {old : WithBot ℚ}
    (state : State G env (score Q K (32 * i + line)) V line blocks first block.before block.massBefore
      block.sumsBefore old) :
    ∃ m : ℚ, State G env (score Q K (32 * i + line)) V line (blocks + 1) (first + block.keys) block.top block.mass
      block.sums m := by
  obtain ⟨x, top, best, le⟩ := row.top_best close state.top state.best
  cases x with
  | bot => exact absurd some_ (best 0)
  | coe m =>
    have top : ∀ lane : Fin 64, lane.val % 32 = line → F32.number? (G.value env block.top lane) = some m := top
    have massOk := row.parts.2.2.2.2.2.1
    unfold Block.massOk at massOk
    simp only [Bool.and_eq_true] at massOk
    refine ⟨m, best, top, fun lane here => ?_, fun lane here k hk g hg => ?_⟩
    · obtain ⟨l, nl, near⟩ := state.mass lane here
      obtain ⟨a, na, decay, aSize⟩ := row.decay_value accurate (state.top lane here) (top lane here) le state.best best
      obtain ⟨s, ns, added, sSize⟩ := row.block_mass close accurate top best here
      have lSize := near.size few small state.best
      have size : |l * a + s| ≤ 6100 := by
        have : |((l * a + s : ℚ) : ℝ)| ≤ 6100 := by
          push_cast
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          have := mul_le_mul lSize aSize (abs_nonneg _) (by norm_num)
          linarith
        exact_mod_cast this
      obtain ⟨l', number, rounded⟩ := (operation_error_expected target _ _ _ _ _ _ nl na ns).2.2
        (noOverflow_of_real (size.trans (by norm_num)))
      refine ⟨l', ?_, mass_step few small (Nat.le_add_right _ _) state.best best near decay added ?_⟩
      · rw [Graph.matches_sound row.wf env _ _ massOk.2.2.2]
        simp only [Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
        rw [lower_value env lane, upper_value env lane]
        exact number
      · have := cast_close rounded
        push_cast at this
        exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
          (by norm_num [eta32]))
    · obtain ⟨l, nl, near⟩ := state.sums lane here k hk g hg
      obtain ⟨a, na, decay, aSize⟩ := row.decay_value accurate (state.top lane here) (top lane here) le state.best best
      have sizes (key : ℕ) := row.sizeV key (32 * k + (8 * (g / 4) + 4 * (lane.val / 32) + g % 4))
      have lSize := near.size few small sizes state.best
      have product : |(l : ℝ) * a| ≤ 30000 := by
        rw [abs_mul]
        exact (mul_le_mul lSize aSize (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have product' : |l * a| ≤ 30000 := by exact_mod_cast product
      obtain ⟨b, nb, rounded⟩ := (operation_error_expected target _ _ _ _ _ _ nl na na).2.1
        (noOverflow_of_real (product'.trans (by norm_num)))
      have rounded : |(b : ℝ) - l * a| ≤ 1 / 10 ^ 7 * |(l : ℝ) * a| + 1 / 10 ^ 20 := by
        have := cast_close rounded
        push_cast at this
        exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
          (by norm_num [eta32]))
      have bSize : |(b : ℝ)| ≤ 100000 := by
        have := abs_sub_abs_le_abs_sub (b : ℝ) (l * a)
        norm_num at rounded this product ⊢
        linarith
      have ok := row.parts.2.2.2.2.2.2
      unfold Block.sumsOk at ok
      rw [Bool.and_eq_true] at ok
      have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2 k (List.mem_range.mpr hk)) g (List.mem_range.mpr hg)
      rw [Bool.and_eq_true] at ok
      have start : F32.number? (G.value env (nth block.decayed (16 * k + g)) lane) = some b := by
        rw [Graph.matches_sound row.wf env _ _ ok.1]
        exact nb
      obtain ⟨r, number, added⟩ := row.product_value close accurate transpose hk hg top best here start bSize
      exact ⟨r, number, column_step few small (Nat.le_add_right _ _) sizes state.best near decay rounded added⟩

end Row

end AMDGPU.Symbolic.Softmax
