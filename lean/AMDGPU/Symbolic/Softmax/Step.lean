import AMDGPU.Symbolic.Softmax.Scores

/-!
The induction step of a block-wise softmax. `State` says what the kernel holds after some blocks, and
`BlockRow.step` that one more block keeps it, whichever of its keys the row sees. A block with hidden keys is not a
special case, and neither is a row that has not seen a key yet.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {S : ℕ → ℝ} {V : Rows} {block : Block} {sees : ℕ → Bool} {first line : ℕ}

/-! ### Powers -/

/-- `-∞ * log₂ e` gives the weight 0. -/
theorem infinite_weight (accurate : Approximate (device target)) {d : Word} (low : F32.decode d = .inf true) :
    F32.number? ((device target).exp2 (F32.mul target log2e d)) = some 0 := by
  have product : F32.decode (F32.mul target log2e d) = .inf true := by
    rw [F32.mul_expected, low, decode_log2e]
    simp [F32.mulExpected]
  rw [mul_comm_of (by rw [product]; simp)]
  have weight := (exponential_special_expected target _ accurate _).1 low
  rw [exponential] at weight
  rw [F32.number?, weight]
  simp [F32.signed]

/-- `(-∞ - m) * log₂ e` gives the weight 0. -/
theorem hidden_weight (accurate : Approximate (device target)) {w a : Word} {x : ℚ} (low : Level w ⊥)
    (ha : F32.number? a = some x) :
    F32.number? ((device target).exp2 (F32.mul target log2e (F32.add target w a))) = some 0 := by
  obtain ⟨_, _, da, -⟩ := decode_of_number ha
  have low : F32.decode w = .inf true := low
  have sum : F32.decode (F32.add target w a) = .inf true := by
    rw [F32.add_expected, da, low]
    rfl
  exact infinite_weight accurate sum

/-- `-∞ * scale - m` in one instruction gives the weight 0 as well. -/
theorem hidden_fused (accurate : Approximate (device target)) {raw top : Id} {lane : Fin 64} {x : ℚ}
    (low : F32.decode (G.value env raw lane) = .inf true)
    (less : F32.number? (F32.negate target (G.value env top lane)) = some x) {difference : Term}
    (member : difference ∈ [.app3 (.lanes (.ffma target)) (.ref raw) scaleTerm (.app1 (.lanes (.neg target)) (.ref top)),
      .app3 (.lanes (.ffma target)) scaleTerm (.ref raw) (.app1 (.lanes (.neg target)) (.ref top))]) :
    F32.number? ((device target).exp2 (F32.mul target log2e (difference.eval env (G.value env) lane))) = some 0 := by
  obtain ⟨_, _, finite, -⟩ := decode_of_number less
  have scale : F32.decode (BitVec.ofNat 32 0x3db504f3) = .finite false (11863283 / 134217728) := by
    simp [F32.decode]; norm_num
  have sum : F32.decode (difference.eval env (G.value env) lane) = .inf true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp only [scaleTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil] <;>
      rw [F32.fma_expected, low, scale, finite] <;>
      norm_num [F32.fmaExpected, F32.fmaExpected.infPlus]
  exact infinite_weight accurate sum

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

theorem best_size (sizes : ∀ key, |S key| ≤ 408) {T : Finset ℕ} {m : ℚ} (best : Best S (· ∈ T) m) :
    |(m : ℝ)| ≤ 4081 / 10 := by
  obtain ⟨⟨key, -, near⟩, -⟩ := best
  have := sizes key
  have := abs_sub_abs_le_abs_sub (m : ℝ) (S key)
  norm_num [scoreError] at *
  linarith

/-- Every key belongs to one score register of one half of the lanes. -/
theorem sum_keys (groups : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range (16 * groups), f (keyOf a 0) + ∑ a ∈ range (16 * groups), f (keyOf a 1) =
      ∑ key ∈ range (32 * groups), f key := by
  have both : ∑ t ∈ range 2, ∑ a ∈ range (16 * groups), f (keyOf a t) = ∑ key ∈ range (32 * groups), f key := by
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

theorem list_eq_nth {list : List Id} {n : ℕ} (length : list.length = n) : list = (List.range n).map (nth list) := by
  subst length
  refine List.ext_getElem (by simp) fun k h _ => ?_
  simp [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem sum_list (f : ℕ → ℚ) (n : ℕ) : ∑ a ∈ range n, f a = ((List.range n).map f).sum := by
  rw [Finset.sum, range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]

namespace BlockRow

variable (row : BlockRow target block G env S V sees first line)

include row

/-! ### Weights -/

omit row in
theorem mask_shows (wf : G.Wf) {best mask : Id} (ok : isOne G (maskTerms best) mask = true) {lane : Fin 64} {m : ℚ}
    (top : F32.number? (G.value env best lane) = some m) : G.value env mask lane = 0 := by
  obtain ⟨term, member, value⟩ := isOne_sound wf env ok
  have forward := equal_bottom top
  have backward : F32.equal (G.value env best lane) bottom = false := by
    obtain ⟨_, _, decoded, -⟩ := decode_of_number top
    simp [F32.equal, F32.less, decoded, decode_bottom, F32.lessValue]
  rw [value]
  simp only [maskTerms, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    simp only [negInfTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, VCmp.eval]
  · rw [show F32.equal (BitVec.ofNat 32 0xff800000) (G.value env best lane) = false from forward]
    rfl
  · rw [show F32.equal (G.value env best lane) (BitVec.ofNat 32 0xff800000) = false from backward]
    rfl

theorem mask_open {lane : Fin 64} {m : ℚ} (top : F32.number? (G.value env block.top lane) = some m) :
    G.value env block.mask lane = 0 := by
  have ok := row.parts.2.2.2.1
  unfold Block.leavesOk at ok
  simp only [Bool.and_eq_true] at ok
  exact mask_shows row.wf ok.2.2 top

omit row in
theorem power_eval {mask : Id} {difference : Term} {lane : Fin 64} (open_ : G.value env mask lane = 0) :
    (powerTerm target mask difference).eval env (G.value env) lane =
      (device target).exp2 (F32.mul target log2e (difference.eval env (G.value env) lane)) := by
  simp only [powerTerm, negInfTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, open_, ite_true]
  rfl

omit row in
theorem mask_hides (wf : G.Wf) {best mask : Id} (ok : isOne G (maskTerms best) mask = true) {lane : Fin 64}
    (top : Level (G.value env best lane) ⊥) : G.value env mask lane = 1 := by
  obtain ⟨term, member, value⟩ := isOne_sound wf env ok
  have top : F32.decode (G.value env best lane) = .inf true := top
  have low : F32.decode (BitVec.ofNat 32 0xff800000) = .inf true := decode_bottom
  rw [value]
  simp only [maskTerms, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    simp [negInfTerm, Term.eval, Op.eval, LaneOp.eval, VCmp.eval, F32.equal, F32.less, F32.isNaN, flag, top, low, F32.lessValue]

/-- The mask of a row that has not seen a key. -/
theorem mask_closed {lane : Fin 64} (top : Level (G.value env block.top lane) ⊥) : G.value env block.mask lane = 1 := by
  have ok := row.parts.2.2.2.1
  unfold Block.leavesOk at ok
  simp only [Bool.and_eq_true] at ok
  exact mask_hides row.wf ok.2.2 top

omit row in
theorem power_closed (accurate : Approximate (device target)) {mask : Id} {difference : Term} {lane : Fin 64}
    (closed : G.value env mask lane = 1) :
    F32.number? ((powerTerm target mask difference).eval env (G.value env) lane) = some 0 := by
  simp only [powerTerm, negInfTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, closed]
  rw [ite_eq_right (by decide)]
  change F32.number? ((device target).exp2 (BitVec.ofNat 32 0xff800000)) = _
  rw [show (device target).exp2 (BitVec.ofNat 32 0xff800000) = 0 from accurate.exp_examples.1]
  simp [F32.number?, F32.decode, F32.signed]

theorem weight_value (accurate : Approximate (device target)) {a : ℕ}
    (ha : a < 16 * block.groups) {lane : Fin 64} (here : lane.val % 32 = line) {m : ℚ}
    (top : F32.number? (G.value env block.top lane) = some m)
    (best : Best S (· ∈ seenKeys sees (first + block.size)) m) :
    ∃ p : ℚ, F32.number? (G.value env (nth block.weights a) lane) = some p ∧
      |(p : ℝ) - blockWeight S sees first m (keyOf a (lane / 32))| ≤
        13 / 10000 * blockWeight S sees first m (keyOf a (lane / 32)) +
          2 ^ (-126 : ℤ) := by
  have ok := row.parts.2.2.2.2.1
  unfold Block.weightsOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨term, member, value⟩ := isOne_sound row.wf env (List.all_eq_true.mp ok.1 a (List.mem_range.mpr ha))
  obtain ⟨difference, member', rfl⟩ := List.mem_map.mp member
  replace member := member'
  rw [value, power_eval (row.mask_open top)]
  have scored := row.parts.2.2.1 a ha
  unfold Block.scoreOk at scored
  rw [Bool.and_eq_true] at scored
  have less := negate_number (target := target) top
  have entry := row.entry_value ha here scored.1
  have mSize := best_size row.sizeS best
  have xSize := row.sizeS (first + keyOf a (lane / 32))
  unfold blockWeight
  split at entry
  · rename_i sees_
    rw [ite_eq_left sees_]
    have below := best.2 (first + keyOf a (lane / 32)) (mem_seenKeys.mpr
      ⟨Nat.add_lt_add_left (keyOf_lt ha (by omega)) _, sees_⟩)
    set x := S (first + keyOf a (lane / 32)) with x_eq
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
      · obtain ⟨raw, kind, member⟩ : ∃ raw, (block.score a).raw? = some raw ∧
            difference ∈ [.app3 (.lanes (.ffma target)) (.ref raw) scaleTerm (.app1 (.lanes (.neg target)) (.ref block.top)),
              .app3 (.lanes (.ffma target)) scaleTerm (.ref raw) (.app1 (.lanes (.neg target)) (.ref block.top))] := by
          cases kind : block.score a with
          | seen raw | started raw => rw [kind] at member; exact ⟨raw, rfl, member⟩
          | gated | hidden => rw [kind] at member; cases member
        obtain ⟨r, number, near⟩ := row.raw a ha raw kind lane here sees_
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
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨0, hidden_weight accurate entry less, by simp⟩
    · cases kind : block.score a with
      | seen raw =>
        exfalso
        exact unseen (row.full a ha raw kind _ (by omega))
      | started raw =>
        rw [kind] at member
        exact ⟨0, hidden_fused accurate (row.closed a ha raw kind lane here (Bool.eq_false_iff.mpr unseen)) less member, by simp⟩
      | gated | hidden => rw [kind] at member; cases member

/-! ### The sum of the weights -/

/-- Each weight of the block is near its exact value, also in a row without a key so far, where all of them are 0. -/
theorem weights_near (accurate : Approximate (device target)) {x : WithBot ℚ}
    (top : ∀ lane : Fin 64, lane.val % 32 = line → Level (G.value env block.top lane) x)
    (best : Best S (· ∈ seenKeys sees (first + block.size)) x) :
    ∃ m : ℚ, (∀ y : ℚ, x = (y : WithBot ℚ) → m = y) ∧ WeightsNear block G env S sees first line m ∧ Light S sees first block.size m := by
  cases x with
  | coe m =>
    exact ⟨m, fun y same => WithBot.coe_inj.mp same, fun a ha lane here => row.weight_value accurate ha here (top lane here) best,
      light_of_best best⟩
  | bot =>
    have unseen (key : ℕ) (small : key < block.size) : blockWeight S sees first 0 key = 0 :=
      ite_eq_right fun seen => best (first + key) (mem_seenKeys.mpr ⟨by omega, seen⟩)
    refine ⟨0, (fun y same => by cases same), fun a ha lane here => ⟨0, ?_, ?_⟩, fun key small => by rw [unseen key small]; norm_num⟩
    · have ok := row.parts.2.2.2.2.1
      unfold Block.weightsOk at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨term, member, value⟩ := isOne_sound row.wf env (List.all_eq_true.mp ok.1 a (List.mem_range.mpr ha))
      obtain ⟨difference, -, rfl⟩ := List.mem_map.mp member
      rw [value]
      exact power_closed accurate (row.mask_closed (top lane here))
    · rw [unseen _ (keyOf_lt ha (by omega))]
      norm_num

theorem own_mass {lane : Fin 64} (here : lane.val % 32 = line) {m : ℚ} (weights : WeightsNear block G env S sees first line m)
    (light : Light S sees first block.size m) :
    ∃ s : ℚ, F32.number? (G.value env block.ownMass lane) = some s ∧
      |(s : ℝ) - ∑ a ∈ range (16 * block.groups), blockWeight S sees first m (keyOf a (lane / 32))| ≤
        131 / 100000 * ∑ a ∈ range (16 * block.groups),
          blockWeight S sees first m (keyOf a (lane / 32)) + 1 / 10 ^ 12 := by
  set w : ℕ → ℝ := fun a => blockWeight S sees first m (keyOf a (lane / 32)) with w_eq
  have positive (a : ℕ) : 0 ≤ w a := blockWeight_nonneg _ _ _ _ _
  choose! p found near using fun a (ha : a < 16 * block.groups) => weights a ha lane here
  have ok := row.parts.2.2.2.2.1
  unfold Block.weightsOk at ok
  simp only [Bool.and_eq_true] at ok
  have perm := List.isPerm_iff.mp ok.2.1
  let number (leaf : Id) : ℚ := (F32.number? (G.value env leaf lane)).getD 0
  have named (a : ℕ) (ha : a < 16 * block.groups) : number (nth block.weights a) = p a := by simp [number, found a ha]
  have listed := list_eq_nth row.parts.1
  have groups : (block.groups : ℝ) ≤ 4 := by rcases row.groups_eq with h | h <;> rw [h] <;> norm_num
  have few : ((16 * block.groups : ℕ) : ℝ) ≤ 64 := by push_cast; linarith
  have sums (f : ℚ → ℚ) : ((G.addends target 8 block.ownMass).map fun leaf => f (number leaf)).sum =
      ∑ a ∈ range (16 * block.groups), f (p a) := by
    rw [(perm.map _).sum_eq, listed, List.map_map, sum_list]
    refine congrArg List.sum (List.map_congr_left fun a member => ?_)
    simp only [Function.comp_apply]
    rw [named a (List.mem_range.mp member)]
  have magnitude (a : ℕ) (ha : a < 16 * block.groups) : |(p a : ℝ)| ≤ 10013 / 10000 * w a + 2 ^ (-126 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (p a : ℝ) (w a)
    have := near a ha
    rw [abs_of_nonneg (positive a)] at *
    linarith
  have total : ((∑ a ∈ range (16 * block.groups), |p a| : ℚ) : ℝ) ≤ 10013 / 10000 * ∑ a ∈ range (16 * block.groups), w a + 64 * 2 ^ (-126 : ℤ) := by
    push_cast
    refine (sum_le_sum fun a ha => magnitude a (mem_range.mp ha)).trans (?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right few (by positivity))
  have small : ∑ a ∈ range (16 * block.groups), w a ≤ 65 := by
    refine (sum_le_sum fun a ha => light _ (keyOf_lt (mem_range.mp ha) (by omega))).trans ?_
    simp
    linarith
  have bounded : ∑ a ∈ range (16 * block.groups), |p a| ≤ 100 := by
    have : ((∑ a ∈ range (16 * block.groups), |p a| : ℚ) : ℝ) ≤ 100 := by
      refine total.trans ?_
      have : (64 : ℝ) * 2 ^ (-126 : ℤ) ≤ 1 := by norm_num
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
  have error : |(s : ℝ) - ∑ a ∈ range (16 * block.groups), (p a : ℝ)| ≤
      5 / 10000000 * ((∑ a ∈ range (16 * block.groups), |p a| : ℚ) : ℝ) + 1 / 10 ^ 13 := by
    have := cast_close (error.trans (add_le_add
      (mul_le_mul_of_nonneg_right growth (sum_nonneg fun _ _ => abs_nonneg _)) tail))
    push_cast at this ⊢
    exact this
  have each : |∑ a ∈ range (16 * block.groups), (p a : ℝ) - ∑ a ∈ range (16 * block.groups), w a| ≤
      13 / 10000 * ∑ a ∈ range (16 * block.groups), w a + 64 * 2 ^ (-126 : ℤ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => near a (mem_range.mp ha)).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right few (by positivity))
  have split := abs_sub_le (s : ℝ) (∑ a ∈ range (16 * block.groups), (p a : ℝ)) (∑ a ∈ range (16 * block.groups), w a)
  have nonneg : 0 ≤ ∑ a ∈ range (16 * block.groups), w a := sum_nonneg fun a _ => positive a
  have tiny : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 20 := by norm_num
  norm_num at *
  linarith

/-- The sum of the weights of the block, which both lanes of a row compute. -/
theorem block_mass {m : ℚ} (weights : WeightsNear block G env S sees first line m)
    (light : Light S sees first block.size m) {lane : Fin 64}
    (here : lane.val % 32 = line) {a b : Word}
    (order : a = G.value env block.ownMass (lowerLane lane) ∧ b = G.value env block.ownMass (upperLane lane) ∨
      a = G.value env block.ownMass (upperLane lane) ∧ b = G.value env block.ownMass (lowerLane lane)) :
    ∃ s : ℚ, F32.number? (F32.add target a b) = some s ∧
      |(s : ℝ) - mass S m (blockKeys sees first block.size)| ≤
        132 / 100000 * mass S m (blockKeys sees first block.size) + 1 / 10 ^ 9 ∧
      |(s : ℝ)| ≤ 140 := by
  have lowRow : (lowerLane lane).val % 32 = line := by rw [lowerLane_val]; omega
  have highRow : (upperLane lane).val % 32 = line := by rw [upperLane_val]; omega
  have lowHalf : (lowerLane lane).val / 32 = 0 := by rw [lowerLane_val]; omega
  have highHalf : (upperLane lane).val / 32 = 1 := by rw [upperLane_val]; omega
  obtain ⟨x, nx, cx⟩ := row.own_mass lowRow weights light
  obtain ⟨y, ny, cy⟩ := row.own_mass highRow weights light
  rw [lowHalf] at cx
  rw [highHalf] at cy
  have whole := (sum_keys block.groups (blockWeight S sees first m)).trans
    (sum_seen (sees := sees) (size := block.size) (first := first) (weight S m))
  change _ = mass S m (blockKeys sees first block.size) at whole
  have bound : mass S m (blockKeys sees first block.size) ≤ 130 := by
    rw [← whole, sum_keys]
    refine (sum_le_sum fun key member => light key (mem_range.mp member)).trans ?_
    have : (block.groups : ℝ) ≤ 4 := by rcases row.groups_eq with h | h <;> rw [h] <;> norm_num
    simp [Block.size]
    linarith
  have x0 : 0 ≤ ∑ a ∈ range (16 * block.groups), blockWeight S sees first m (keyOf a 0) :=
    sum_nonneg fun _ _ => blockWeight_nonneg _ _ _ _ _
  have y0 : 0 ≤ ∑ a ∈ range (16 * block.groups), blockWeight S sees first m (keyOf a 1) :=
    sum_nonneg fun _ _ => blockWeight_nonneg _ _ _ _ _
  rw [← whole] at bound ⊢
  generalize ∑ a ∈ range (16 * block.groups), blockWeight S sees first m (keyOf a 0) = X at *
  generalize ∑ a ∈ range (16 * block.groups), blockWeight S sees first m (keyOf a 1) = Y at *
  have near : |(x : ℝ) + y - (X + Y)| ≤ 131 / 100000 * (X + Y) + 2 / 10 ^ 12 := by
    rw [show (x : ℝ) + y - (X + Y) = (x - X) + (y - Y) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have size : |(x : ℝ) + y| ≤ 1002 / 1000 * (X + Y) + 2 / 10 ^ 12 := by
    have := abs_sub_abs_le_abs_sub ((x : ℝ) + y) (X + Y)
    rw [abs_of_nonneg (add_nonneg x0 y0)] at this
    linarith
  have small : |x + y| ≤ 135 := by
    have : |((x + y : ℚ) : ℝ)| ≤ 135 := by push_cast; norm_num at size ⊢; linarith
    exact_mod_cast this
  have sum : ∃ s, F32.number? (F32.add target a b) = some s ∧ |s - (x + y)| ≤ unit32 * |x + y| := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (operation_error_expected target _ _ _ _ _ _ nx ny ny).1 (noOverflow_of_real (small.trans (by norm_num)))
    · rw [add_comm x y] at small ⊢
      exact (operation_error_expected target _ _ _ _ _ _ ny nx nx).1 (noOverflow_of_real (small.trans (by norm_num)))
  obtain ⟨s, number, rounded⟩ := sum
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
    (oldBest : Best S (· ∈ seenKeys sees first) old)
    (best : Best S (· ∈ seenKeys sees (first + block.size)) m) :
    ∃ a : ℚ, F32.number? (G.value env block.decay lane) = some a ∧ Decays m old a ∧ |(a : ℝ)| ≤ 2 := by
  have ok := row.parts.2.2.2.2.1
  unfold Block.weightsOk at ok
  simp only [Bool.and_eq_true] at ok
  rw [Graph.matches_sound row.wf env _ _ ok.2.2, power_eval (row.mask_open top)]
  simp only [Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
  have less := negate_number (target := target) top
  cases old with
  | bot => exact ⟨0, hidden_weight accurate before less, rfl, by norm_num⟩
  | coe x =>
    have le : x ≤ m := WithBot.coe_le_coe.mp le
    have le' : (x : ℝ) ≤ m := by exact_mod_cast le
    have mSize := best_size row.sizeS best
    have xSize := best_size row.sizeS oldBest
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

end BlockRow

/-! ### The state between two blocks -/

/-- After `blocks` blocks with the seen keys `T`, both lanes of a row hold the largest score, the sum of the weights and
their share of the weighted sums of the values. Register `g` of group `k` belongs to column
`32 * k + 8 * (g / 4) + 4 * (lane / 32) + g % 4`. -/
structure State (G : Graph) (env : Env) (S : ℕ → ℝ) (V : Rows) (line blocks : ℕ) (T : Finset ℕ) (top massId : Id)
    (sums : List Id) (m : WithBot ℚ) : Prop where
  best : Best S (· ∈ T) m
  top : ∀ lane : Fin 64, lane.val % 32 = line → Level (G.value env top lane) m
  mass : ∀ lane : Fin 64, lane.val % 32 = line →
    ∃ l : ℚ, F32.number? (G.value env massId lane) = some l ∧ MassNear S blocks T m l
  sums : ∀ lane : Fin 64, lane.val % 32 = line → ∀ k < 4, ∀ g < 16,
    ∃ s : ℚ, F32.number? (G.value env (nth sums (16 * k + g)) lane) = some s ∧
      ColumnNear S (fun key => V key (32 * k + (8 * (g / 4) + 4 * (lane / 32) + g % 4))) blocks T m s

theorem MassNear.size {S : ℕ → ℝ} {blocks : ℕ} {T : Finset ℕ} {m : WithBot ℚ} {l : ℚ} (few : blocks < 32) (small : T.card ≤ 2048)
    (best : Best S (· ∈ T) m) (near : MassNear S blocks T m l) : |(l : ℝ)| ≤ 3000 := by
  cases m with
  | bot => exact le_trans near (by norm_num)
  | coe m =>
    change |(l : ℝ) - mass S m T| ≤ _ at near
    have most := mass_le best
    have positive := mass_nonneg S m T
    have small : (T.card : ℝ) ≤ 2048 := by exact_mod_cast small
    have few : (blocks : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ few
    have : massError blocks * mass S m T ≤ 1 / 10 * mass S m T :=
      mul_le_mul_of_nonneg_right (by unfold massError; linarith) positive
    have := abs_sub_abs_le_abs_sub (l : ℝ) (mass S m T)
    rw [abs_of_nonneg positive] at this
    linarith

theorem ColumnNear.size {S v : ℕ → ℝ} {blocks : ℕ} {T : Finset ℕ} {m : WithBot ℚ} {l : ℚ} (few : blocks < 32) (small : T.card ≤ 2048)
    (sizes : ∀ key, |v key| ≤ 6) (best : Best S (· ∈ T) m) (near : ColumnNear S v blocks T m l) :
    |(l : ℝ)| ≤ 15000 := by
  cases m with
  | bot => exact le_trans near (by norm_num)
  | coe m =>
    change |(l : ℝ) - column S v m T| ≤ _ at near
    have most := mass_le best
    have bound := columnSize_le (score := S) sizes m T
    have inner := column_le S v m T
    have positive := columnSize_nonneg S v m T
    have small : (T.card : ℝ) ≤ 2048 := by exact_mod_cast small
    have few : (blocks : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ few
    have : columnError blocks * columnSize S v m T ≤ 1 / 10 * columnSize S v m T :=
      mul_le_mul_of_nonneg_right (by unfold columnError; linarith) positive
    have floor : columnFloor blocks ≤ 1 := by unfold columnFloor; norm_num; linarith
    have := abs_sub_abs_le_abs_sub (l : ℝ) (column S v m T)
    linarith

namespace BlockRow

variable (row : BlockRow target block G env S V sees first line)

include row

/-! ### The step -/

/-- One more block, whichever of its keys the row sees. -/
theorem step (accurate : Approximate (device target)) {blocks : ℕ} (few : blocks < 32)
    (small : (seenKeys sees first).card ≤ 2048) {old : WithBot ℚ}
    (state : State G env S V line blocks (seenKeys sees first) block.before block.massBefore block.sumsBefore old) :
    ∃ m, State G env S V line (blocks + 1) (seenKeys sees (first + block.size)) block.top block.mass block.sums m := by
  obtain ⟨x, top, best, le⟩ := row.top_best state.top state.best
  obtain ⟨m, known, weights, light⟩ := row.weights_near accurate top best
  have factor {lane : Fin 64} (here : lane.val % 32 = line) :
      ∃ a : ℚ, F32.number? (G.value env block.decay lane) = some a ∧ Decays m old a ∧ |(a : ℝ)| ≤ 2 ∧ (x = ⊥ → a = 0) := by
    cases x with
    | coe y =>
      obtain rfl := known y rfl
      obtain ⟨a, na, decay, size⟩ := row.decay_value accurate (state.top lane here) (top lane here) le state.best best
      exact ⟨a, na, decay, size, fun h => by cases h⟩
    | bot =>
      obtain rfl := le_bot_iff.mp le
      have ok := row.parts.2.2.2.2.1
      unfold Block.weightsOk at ok
      simp only [Bool.and_eq_true] at ok
      refine ⟨0, ?_, rfl, by norm_num, fun _ => rfl⟩
      rw [Graph.matches_sound row.wf env _ _ ok.2.2]
      exact power_closed accurate (row.mask_closed (top lane here))
  have nothing (h : x = ⊥) : blockKeys sees first block.size = ∅ := by
    subst h
    refine Finset.eq_empty_of_forall_notMem fun key member => best key ?_
    rw [seenKeys_add]
    exact Finset.mem_union_right _ member
  refine ⟨x, best, top, fun lane here => ?_, fun lane here k hk g hg => ?_⟩
  · obtain ⟨l, nl, near⟩ := state.mass lane here
    obtain ⟨a, na, decay, aSize, zero⟩ := factor here
    obtain ⟨u, v, value, order⟩ := row.massValue lane here
    obtain ⟨s, ns, added, sSize⟩ := row.block_mass weights light here order
    have lSize := near.size few small state.best
    have size : |l * a + s| ≤ 6200 := by
      have : |((l * a + s : ℚ) : ℝ)| ≤ 6200 := by
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul lSize aSize (abs_nonneg _) (by norm_num)
        linarith
      exact_mod_cast this
    obtain ⟨l', number, rounded⟩ := (operation_error_expected target _ _ _ _ _ _ nl na ns).2.2
      (noOverflow_of_real (size.trans (by norm_num)))
    have rounded : |(l' : ℝ) - (l * a + s)| ≤ 1 / 10 ^ 7 * |(l * a + s : ℝ)| + 1 / 10 ^ 12 := by
      have := cast_close rounded
      push_cast at this
      exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
        (by norm_num [eta32]))
    refine ⟨l', value.trans number, ?_⟩
    cases x with
    | coe y =>
      obtain rfl := known y rfl
      rw [seenKeys_add] at best ⊢
      exact mass_step few small seenKeys_apart state.best best near decay added rounded
    | bot =>
      rw [nothing rfl] at added
      rw [zero rfl] at rounded
      simp only [mass, Finset.sum_empty, sub_zero, mul_zero, zero_add, Rat.cast_zero] at added rounded
      change |(l' : ℝ)| ≤ 1
      have := abs_sub_abs_le_abs_sub (l' : ℝ) s
      norm_num at *
      linarith
  · obtain ⟨l, nl, near⟩ := state.sums lane here k hk g hg
    obtain ⟨a, na, decay, aSize, zero⟩ := factor here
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
    have ok := List.all_eq_true.mp (List.all_eq_true.mp row.parts.2.2.2.2.2 k (List.mem_range.mpr hk)) g
      (List.mem_range.mpr hg)
    have start : F32.number? (G.value env (nth block.decayed (16 * k + g)) lane) = some b := by
      rw [Graph.matches_sound row.wf env _ _ ok]
      exact nb
    obtain ⟨r, number, added⟩ := row.products k hk g hg m light weights lane here b start bSize
    refine ⟨r, number, ?_⟩
    cases x with
    | coe y =>
      obtain rfl := known y rfl
      rw [seenKeys_add] at best ⊢
      exact column_step few small seenKeys_apart sizes state.best near decay rounded added
    | bot =>
      rw [nothing rfl] at added
      rw [zero rfl] at rounded
      simp only [column, columnSize, Finset.sum_empty, sub_zero, mul_zero, zero_add, add_zero, Rat.cast_zero, abs_zero]
        at added rounded
      change |(r : ℝ)| ≤ 1 / 10 ^ 12
      have := abs_sub_abs_le_abs_sub (r : ℝ) b
      norm_num at *
      linarith

end BlockRow

end AMDGPU.Symbolic.Softmax
