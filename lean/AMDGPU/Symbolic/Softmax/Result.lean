import AMDGPU.Symbolic.Softmax.Finish

/-!
What a wave computes for each of its rows: the weighted means of the values as bf16 numbers, and the logarithm
of the sum of the weights. The bounds hold for up to 32 blocks and 2048 keys.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {S : ℕ → ℝ} {V : Rows} {loop : BlockLoop} {sees : ℕ → ℕ} {line : ℕ}

/-- A row of a wave with the exact scores and the values of all blocks. The row
sees the first `sees k` keys of block `k`. -/
structure BlockLoop.Values (loop : BlockLoop) (target : AMDGPU.Target) (G : Graph) (env : Env) (S : ℕ → ℝ) (V : Rows)
    (sees : ℕ → ℕ) (line : ℕ) : Prop where
  wf : G.Wf
  ok : loop.valuesOk target G = true
  few : loop.blocks.length < 31
  small : seenBefore sees (loop.blocks.length + 1) ≤ 2048
  seen : 0 < sees 0
  rows : ∀ (prior rest : List Block) (block : Block), loop.all = prior ++ block :: rest →
    BlockRow target block G env S V (seenBefore sees prior.length) (sees prior.length) line

/-- What the kernel holds before each block. -/
theorem BlockLoop.Values.before (holds : loop.Values target G env S V sees line) (accurate : Approximate (device target))
    {prior rest : List Block} {block : Block} (split : loop.all = prior ++ block :: rest) :
    ∃ m, State G env S V line prior.length (seenBefore sees prior.length) block.before block.massBefore
      block.sumsBefore m := by
  have ok := holds.ok
  unfold BlockLoop.valuesOk at ok
  simp only [Bool.and_eq_true] at ok
  have length := congrArg List.length split
  simp only [BlockLoop.all, List.length_append, List.length_cons, List.length_nil] at length
  have less : seenBefore sees prior.length ≤ seenBefore sees (loop.blocks.length + 1) :=
    sum_le_sum_of_subset (range_mono (by omega))
  have few := holds.few
  have state := linked_state accurate prior sees 0 0 _ _ _ block rest (split ▸ ok.2.1) (by omega)
    (by have := holds.small; omega) (by have := holds.seen; omega)
    (fun before after block' equal => by rw [Nat.zero_add]; exact holds.rows before after block' (split.trans equal))
    ⟨⊥, start_state holds.wf ok.1 _⟩
  simpa only [Nat.zero_add] using state

/-- What the kernel holds after each block. The largest score is a number, because the row sees a key. -/
theorem BlockLoop.Values.after (holds : loop.Values target G env S V sees line) (accurate : Approximate (device target))
    {prior rest : List Block} {block : Block} (split : loop.all = prior ++ block :: rest) :
    ∃ m : ℚ, State G env S V line (prior.length + 1) (seenBefore sees (prior.length + 1)) block.top block.mass
      block.sums m := by
  obtain ⟨m, state⟩ := holds.before accurate split
  have length := congrArg List.length split
  simp only [BlockLoop.all, List.length_append, List.length_cons, List.length_nil] at length
  have less : seenBefore sees prior.length ≤ seenBefore sees (loop.blocks.length + 1) :=
    sum_le_sum_of_subset (range_mono (by omega))
  have few := holds.few
  have more : seenBefore sees (prior.length + 1) = seenBefore sees prior.length + sees prior.length :=
    sum_range_succ _ _
  have some_ : 0 < seenBefore sees (prior.length + 1) := by
    rw [seenBefore_succ]
    exact Nat.add_pos_left holds.seen _
  rw [more] at some_ ⊢
  exact (holds.rows prior rest block split).step accurate (by omega) (less.trans holds.small) some_ state

/-- The number of the largest score that the kernel subtracts, with the sums relative to it. -/
theorem BlockLoop.Values.final (holds : loop.Values target G env S V sees line) (accurate : Approximate (device target)) :
    ∃ m : ℚ, State G env S V line (loop.blocks.length + 1) (seenBefore sees (loop.blocks.length + 1)) loop.last.top
      loop.last.mass loop.last.sums m :=
  holds.after accurate (prior := loop.blocks) (rest := []) rfl

theorem BlockLoop.Values.last_row (holds : loop.Values target G env S V sees line) :
    BlockRow target loop.last G env S V (seenBefore sees loop.blocks.length) (sees loop.blocks.length) line :=
  holds.rows loop.blocks [] loop.last rfl

section

variable (holds : loop.Values target G env S V sees line) (accurate : Approximate (device target)) {m : ℚ}
  (state : State G env S V line (loop.blocks.length + 1) (seenBefore sees (loop.blocks.length + 1)) loop.last.top
    loop.last.mass loop.last.sums m)

include holds accurate state

/-- The sum of the weights that the kernel divides by. -/
theorem mass_near {lane : Fin 64} (here : lane.val % 32 = line) :
    ∃ l : ℚ, F32.number? (G.value env loop.last.mass lane) = some l ∧
      |(l : ℝ) - mass S m (range (seenBefore sees (loop.blocks.length + 1)))| ≤
        massError (loop.blocks.length + 1) * mass S m (range (seenBefore sees (loop.blocks.length + 1))) ∧
      massError (loop.blocks.length + 1) ≤ 12 / 1000 ∧
      99 / 100 ≤ mass S m (range (seenBefore sees (loop.blocks.length + 1))) ∧
      mass S m (range (seenBefore sees (loop.blocks.length + 1))) ≤ 2100 ∧
      (97 / 100 : ℚ) ≤ l ∧ l ≤ 2200 := by
  obtain ⟨l, number, near⟩ := state.mass lane here
  change |(l : ℝ) - mass _ m _| ≤ _ at near
  have few : (loop.blocks.length : ℝ) ≤ 30 := by exact_mod_cast Nat.le_of_lt_succ holds.few
  have small : (seenBefore sees (loop.blocks.length + 1) : ℝ) ≤ 2048 := by exact_mod_cast holds.small
  have least := mass_ge state.best
  have most := mass_le state.best
  have error : massError (loop.blocks.length + 1) ≤ 12 / 1000 := by unfold massError; push_cast; linarith
  have bound := near.trans (mul_le_mul_of_nonneg_right error (by linarith))
  refine ⟨l, number, near, error, least, by linarith, ?_, ?_⟩
  · have : ((97 / 100 : ℚ) : ℝ) ≤ l := by push_cast; linarith [(abs_le.mp bound).1]
    exact_mod_cast this
  · have : (l : ℝ) ≤ 2200 := by linarith [(abs_le.mp bound).2]
    exact_mod_cast this

/-- Column `g` of group `k`, divided and rounded to bf16, and the quotient is a number before it is rounded. -/
theorem rounded_quotient {k g : ℕ} (hk : k < 4) (hg : g < 16) {lane : Fin 64} (here : lane.val % 32 = line) {c : ℕ}
    (c_eq : c = 32 * k + (8 * (g / 4) + 4 * (lane / 32) + g % 4)) :
    F32.isNaN (F32.mul target (G.value env loop.factor lane) (G.value env (nth loop.last.sums (16 * k + g)) lane)) = false ∧
    ∃ b : ℚ, F32.number? (F32.ofBf16 (F32.toBf16 target (F32.mul target (G.value env loop.factor lane)
        (G.value env (nth loop.last.sums (16 * k + g)) lane)))) = some b ∧
      |(b : ℝ) - column S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1))) /
          mass S m (range (seenBefore sees (loop.blocks.length + 1)))| ≤
        5 / 100 * (columnSize S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1))) /
          mass S m (range (seenBefore sees (loop.blocks.length + 1)))) + 1 / 100000 := by
  have ok := holds.ok
  unfold BlockLoop.valuesOk at ok
  simp only [Bool.and_eq_true] at ok
  have row := holds.last_row
  obtain ⟨p, np, cp⟩ := state.sums lane here k hk g hg
  rw [← c_eq] at cp
  change |(p : ℝ) - column _ _ m _| ≤ _ at cp
  obtain ⟨l, nl, cl, error, ge, le, lLow, lHigh⟩ := mass_near holds accurate state here
  have sizes (key : ℕ) : |V key c| ≤ 6 := row.sizeV key c
  have PS := column_le S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1)))
  have SM := columnSize_le (score := S) sizes m (range (seenBefore sees (loop.blocks.length + 1)))
  have few : (loop.blocks.length : ℝ) ≤ 30 := by exact_mod_cast Nat.le_of_lt_succ holds.few
  have many : (0 : ℝ) ≤ loop.blocks.length := Nat.cast_nonneg _
  have error' : columnError (loop.blocks.length + 1) ≤ 19 / 1000 := by unfold columnError; push_cast; linarith
  have error0 : 0 ≤ columnError (loop.blocks.length + 1) := by unfold columnError; push_cast; linarith
  have error1 : 0 ≤ massError (loop.blocks.length + 1) := by unfold massError; push_cast; linarith
  have floor : columnFloor (loop.blocks.length + 1) ≤ 1 / 10 ^ 9 := by
    unfold columnFloor
    push_cast
    norm_num
    linarith
  have cp := cp.trans (add_le_add le_rfl floor)
  set M := mass S m (range (seenBefore sees (loop.blocks.length + 1)))
  set T := columnSize S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1)))
  set P := column S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1)))
  have lPos : 0 < l := by linarith
  obtain ⟨f, nf, cf⟩ := reciprocal_error_expected target accurate _ _ nl
    (by rw [abs_of_pos lPos]; exact le_trans (by norm_num) lLow) (by rw [abs_of_pos lPos]; exact lHigh.trans (by norm_num))
  rw [← factor_eq holds.wf ok.2.2.1 lane (row.mask_open (state.top lane here))] at nf
  have pReal : |(p : ℝ)| ≤ 15000 := by
    have := abs_sub_abs_le_abs_sub (p : ℝ) P
    have := mul_le_mul_of_nonneg_right error' ((abs_nonneg _).trans PS)
    norm_num at *
    linarith
  have pSize : |p| ≤ 15000 := by exact_mod_cast pReal
  have fSize : |f| ≤ 2 := by
    have inv : |1 / l| ≤ 104 / 100 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ lPos]
      linarith
    have := abs_sub_abs_le_abs_sub f (1 / l)
    have : divisionUnit * |1 / l| ≤ 1 / 100 := by
      refine (mul_le_mul_of_nonneg_left inv (by norm_num [divisionUnit])).trans ?_
      norm_num [divisionUnit]
    linarith
  have size : |f * p| ≤ 30000 := by
    rw [abs_mul]
    have := mul_le_mul fSize pSize (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨r, nr, cr⟩ := (operation_error_expected target _ _ _ _ _ _ nf np np).2.1
    (noOverflow_of_real (size.trans (by norm_num)))
  have rSize : |r| ≤ 30001 := by
    have := rounded_below cr size (e := 1) (by norm_num [unit32, eta32])
    have := abs_sub_abs_le_abs_sub r (f * p)
    linarith
  obtain ⟨nb, cb⟩ := to_bf16_error target nr (by rw [F32.bf16_maxFinite]; exact rSize.trans_lt (by norm_num))
  refine ⟨number_not_nan nr, _, nb, quotient_near (p := p) (l := l) (c := f) (r := r) PS SM ge error0 error' error1 error cp cl ?_ ?_ ?_⟩
  · have := cast_close cf
    push_cast at this
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num [divisionUnit]) (abs_nonneg _))
  · have := cast_close cr
    push_cast at this
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
      (by norm_num [eta32]))
  · have := cast_close cb
    push_cast at this
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [bf16Unit]) (abs_nonneg _))
      (by norm_num [bf16Eta]))

/-- Column `g` of group `k`, divided and rounded to bf16. -/
theorem rounded_value {k g : ℕ} (hk : k < 4) (hg : g < 16) {lane : Fin 64} (here : lane.val % 32 = line) {c : ℕ}
    (c_eq : c = 32 * k + (8 * (g / 4) + 4 * (lane / 32) + g % 4)) :
    ∃ b : ℚ, F32.number? (F32.ofBf16 (F32.toBf16 target (F32.mul target (G.value env loop.factor lane)
        (G.value env (nth loop.last.sums (16 * k + g)) lane)))) = some b ∧
      |(b : ℝ) - column S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1))) /
          mass S m (range (seenBefore sees (loop.blocks.length + 1)))| ≤
        5 / 100 * (columnSize S (fun key => V key c) m (range (seenBefore sees (loop.blocks.length + 1))) /
          mass S m (range (seenBefore sees (loop.blocks.length + 1)))) + 1 / 100000 :=
  (rounded_quotient holds accurate state hk hg here c_eq).2

/-- The logarithm of the sum of `e ^ score`. -/
theorem logSum_value {lane : Fin 64} (here : lane.val % 32 = line) :
    ∃ s : ℚ, F32.number? (G.value env loop.logSum lane) = some s ∧
      |(s : ℝ) - (m + Real.log (mass S m (range (seenBefore sees (loop.blocks.length + 1)))))| ≤ 2 / 100 := by
  have ok := holds.ok
  unfold BlockLoop.valuesOk at ok
  simp only [Bool.and_eq_true] at ok
  have row := holds.last_row
  have top : F32.number? (G.value env loop.last.top lane) = some m := state.top lane here
  have open_ := row.mask_open top
  have topSize : |(m : ℝ)| ≤ 410 := (best_size row.sizeS state.best).trans (by norm_num)
  obtain ⟨l, nl, cl, error, ge, le, lLow, lHigh⟩ := mass_near holds accurate state here
  have cl := cl.trans (mul_le_mul_of_nonneg_right error (by linarith))
  set M := mass S m (range (seenBefore sees (loop.blocks.length + 1)))
  have lSize : |l| ≤ 2200 := by rw [abs_of_nonneg (by linarith)]; exact lHigh
  have least : F32.number? (0x00800000 : Word) = some (2 ^ (-126 : ℤ)) := by
    simp [F32.number?, F32.decode, F32.signed]
    norm_num
  have normal : F32.less (G.value env loop.last.mass lane) 0x00800000 = false := by
    rw [less_number nl least, decide_eq_false_iff_not, not_lt]
    exact le_trans (by norm_num) lLow
  have value : ∃ x y, (x = log2e ∧ y = G.value env loop.last.top lane ∨ x = G.value env loop.last.top lane ∧ y = log2e) ∧
      G.value env loop.logSum lane = F32.mul target 0x3f317218 (F32.fma target x y (F32.add target
        ((device target).log2 (F32.ldexp target (G.value env loop.last.mass lane) 0)) (F32.negate target 0))) := by
    obtain ⟨term, member, found⟩ := isOne_sound holds.wf env ok.2.2.2
    simp only [logTerms, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    on_goal 1 => refine ⟨_, _, .inl ⟨rfl, rfl⟩, ?_⟩
    on_goal 2 => refine ⟨_, _, .inr ⟨rfl, rfl⟩, ?_⟩
    all_goals
      rw [found]
      simp only [logTerm, smallMass, negInfTerm, Term.eval, Op.eval, LaneOp.eval, VCmp.eval, List.map_cons, List.map_nil,
        open_]
      rw [show (BitVec.ofNat 32 0x00800000) = (0x00800000 : Word) from rfl, normal]
      rfl
  obtain ⟨x, y, factors, value⟩ := value
  obtain ⟨l', nl', cl'⟩ := ldexp_zero (target := target) nl (lSize.trans (by norm_num))
  have moved := rounded_below cl' lSize (e := 14 / 100000) (by norm_num [unit32, eta32])
  have near : |(l' : ℝ) - M| ≤ 121 / 10000 * M := by
    have := cast_close cl'
    push_cast at this
    have unit : (unit32 : ℝ) * |(l : ℝ)| + eta32 ≤ 1 / 10 ^ 7 * |(l : ℝ)| + 1 / 10 ^ 10 :=
      add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _)) (by norm_num [eta32])
    have size := abs_sub_abs_le_abs_sub (l : ℝ) M
    rw [abs_of_nonneg (show (0 : ℝ) ≤ M by linarith)] at size
    have := abs_sub_le (l' : ℝ) l M
    norm_num at *
    linarith
  have low' : 2 ^ (-126 : ℤ) ≤ l' := by
    have := (abs_le.mp moved).1
    exact le_trans (by norm_num) (show (96 / 100 : ℚ) ≤ l' by linarith)
  obtain ⟨g, ng, cg⟩ := (log_expected _ accurate _ _ nl').1 low'
  have cg : |(g : ℝ) - Real.logb 2 l'| ≤ 1 / 10 ^ 6 * |Real.logb 2 l'| + 1 / 10 ^ 10 :=
    cg.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [ulpRelative]) (abs_nonneg _))
      (by norm_num [flushAbsolute]))
  -- the sizes that rule out an overflow follow from the same bounds with exact later operations
  have gSize := (logarithm_near (h := g) (r := 12102203 / 2 ^ 23 * m + g)
    (s := 11629080 / 2 ^ 24 * (12102203 / 2 ^ 23 * m + g)) ge le topSize near cg
    (by simp; positivity) (by simp; positivity) (by simp; positivity)).2.1
  have gSize : |g + -0| ≤ 14 := by rw [neg_zero, add_zero]; exact_mod_cast gSize
  obtain ⟨h, nh, ch⟩ := (operation_error_expected target _ _ _ _ _ _ ng (negate_number (target := target) zero_number)
    zero_number).1 (noOverflow_of_real (gSize.trans (by norm_num)))
  have ch : |(h : ℝ) - g| ≤ 1 / 10 ^ 6 * |(g : ℝ)| + 1 / 10 ^ 10 := by
    rw [neg_zero, add_zero] at ch
    have := cast_close ch
    push_cast at this
    refine this.trans ((mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by norm_num)))
  have zSize := (logarithm_near (r := 12102203 / 2 ^ 23 * m + h)
    (s := 11629080 / 2 ^ 24 * (12102203 / 2 ^ 23 * m + h)) ge le topSize near cg ch
    (by simp; positivity) (by simp; positivity)).2.2.2.1
  have zSize : |12102203 / 2 ^ 23 * m + h| ≤ (700 : ℚ) := (Rat.cast_le (K := ℝ)).mp (by push_cast; exact zSize)
  have range := noOverflow_of_real (zSize.trans (show (700 : ℚ) ≤ _ by norm_num))
  have fused : ∃ r : ℚ, F32.number? (F32.fma target x y (F32.add target ((device target).log2 (F32.ldexp target
      (G.value env loop.last.mass lane) 0)) (F32.negate target 0))) = some r ∧
      |r - (12102203 / 2 ^ 23 * m + h)| ≤ unit32 * |12102203 / 2 ^ 23 * m + h| + eta32 := by
    rcases factors with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (operation_error_expected target _ _ _ _ _ _ log2e_expected.1 top nh).2.2 range
    · have := (operation_error_expected target _ _ _ _ _ _ top log2e_expected.1 nh).2.2 (by rw [mul_comm]; exact range)
      rwa [mul_comm (m : ℚ)] at this
  obtain ⟨r, nr, cr⟩ := fused
  have cr : |(r : ℝ) - (12102203 / 2 ^ 23 * m + h)| ≤ 1 / 10 ^ 7 * |12102203 / 2 ^ 23 * (m : ℝ) + h| + 1 / 10 ^ 10 := by
    have := cast_close cr
    push_cast at this
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
      (by norm_num [eta32]))
  have wSize := (logarithm_near (s := 11629080 / 2 ^ 24 * r) ge le topSize near cg ch cr
    (by simp; positivity)).2.2.2.2
  obtain ⟨s, ns, cs⟩ := (operation_error_expected target _ _ _ _ _ _ ln2_number nr zero_number).2.1
    (noOverflow_of_real (le_trans ((Rat.cast_le (K := ℝ)).mp (by push_cast; exact wSize)) (show (700 : ℚ) ≤ _ by norm_num)))
  have cs : |(s : ℝ) - 11629080 / 2 ^ 24 * r| ≤ 1 / 10 ^ 7 * |11629080 / 2 ^ 24 * (r : ℝ)| + 1 / 10 ^ 10 := by
    have := cast_close cs
    push_cast at this
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [unit32]) (abs_nonneg _))
      (by norm_num [eta32]))
  exact ⟨s, by rw [value]; exact ns, (logarithm_near ge le topSize near cg ch cr cs).1⟩

end

/-! ### The words that are stored -/

/-- The weighted mean and its magnitude, written without the number that the kernel subtracts. -/
def mean (S value : ℕ → ℝ) (n : ℕ) : ℝ := ∑ key ∈ range n, Real.exp (S key) / (∑ k ∈ range n, Real.exp (S k)) * value key
def meanSize (S value : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ key ∈ range n, Real.exp (S key) / (∑ k ∈ range n, Real.exp (S k)) * |value key|

theorem mass_eq (S : ℕ → ℝ) (m : ℚ) (n : ℕ) :
    mass S m (range n) = (∑ key ∈ range n, Real.exp (S key)) * Real.exp (-m) := by
  rw [mass, sum_mul]
  exact sum_congr rfl fun key _ => by rw [weight, sub_eq_add_neg, Real.exp_add]

theorem weight_ratio (S : ℕ → ℝ) (m : ℚ) (n key : ℕ) :
    weight S m key / mass S m (range n) = Real.exp (S key) / ∑ k ∈ range n, Real.exp (S k) := by
  rw [mass_eq, weight, sub_eq_add_neg, Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem column_eq (S value : ℕ → ℝ) (m : ℚ) (n : ℕ) :
    column S value m (range n) / mass S m (range n) = mean S value n := by
  rw [column, mean, sum_div]
  exact sum_congr rfl fun key _ => by rw [mul_div_assoc, weight_ratio, mul_comm]

theorem columnSize_eq (S value : ℕ → ℝ) (m : ℚ) (n : ℕ) :
    columnSize S value m (range n) / mass S m (range n) = meanSize S value n := by
  rw [columnSize, meanSize, sum_div]
  exact sum_congr rfl fun key _ => by rw [mul_div_assoc, weight_ratio, mul_comm]

theorem logSum_eq (S : ℕ → ℝ) (m : ℚ) {n : ℕ} (positive : 0 < n) :
    m + Real.log (mass S m (range n)) = Real.log (∑ key ∈ range n, Real.exp (S key)) := by
  have : 0 < ∑ key ∈ range n, Real.exp (S key) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_range.mpr positive⟩
  rw [mass_eq, Real.log_mul this.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem BlockLoop.Values.logSum {lane : Fin 64} (holds : loop.Values target G env S V sees (lane % 32))
    (accurate : Approximate (device target)) :
    ∃ s : ℚ, F32.number? (G.value env loop.logSum lane) = some s ∧
      |(s : ℝ) - Real.log (∑ key ∈ range (seenBefore sees (loop.blocks.length + 1)), Real.exp (S key))| ≤
        2 / 100 := by
  obtain ⟨m, state⟩ := holds.final accurate
  obtain ⟨s, number, near⟩ := Softmax.logSum_value holds accurate state rfl
  rw [logSum_eq] at near
  · exact ⟨s, number, near⟩
  · rw [seenBefore_succ]
    exact Nat.add_pos_left holds.seen _

/-! ### gfx950 -/

section

variable {loop : Loop} {i : ℕ} {Q K : Rows}

theorem pair_value (env : Env) (lane : Fin 64) (factor : Id) (sums : List Id) (g : ℕ) {e : ℕ} (two : e < 2) :
    ((pairTerm target factor sums g).eval env (G.value env) lane).extractLsb' (16 * e) 16 =
      F32.toBf16 target (F32.mul target (G.value env factor lane) (G.value env (nth sums (g + e)) lane)) := by
  simp only [pairTerm, Term.eval, Op.eval, LaneOp.eval, VOp2.eval, List.map_cons, List.map_nil]
  interval_cases e
  · exact low_append _ _
  · exact high_append _ _

/-- Which lane computed half `e` of word `j` of store `k`, and in which register. -/
theorem output_half (wf : G.Wf) (ok : loop.ok target G = true) (env : Env) (lane : Fin 64) {k j e : ℕ} (hk : k < 8)
    (hj : j < 4) (he : e < 2) :
    ∃ from_ : Fin 64, from_.val = lane % 32 + 32 * (j / 2) ∧
      (G.value env (nth loop.outputs (4 * k + j)) lane).extractLsb' (16 * e) 16 = F32.toBf16 target (F32.mul target
        (G.value env loop.factor from_)
          (G.value env (nth loop.last.sums (8 * k + (4 * (lane / 32) + 2 * (j % 2)) + e)) from_)) := by
  unfold Loop.ok at ok
  simp only [Bool.and_eq_true] at ok
  have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2.2.2 k (List.mem_range.mpr hk)) j (List.mem_range.mpr hj)
  rw [Graph.matches_sound wf env _ _ ok]
  by_cases first : lane.val < 32 <;> by_cases low : j < 2 <;>
    simp only [outputTerm, low, ite_true, ite_false, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil,
      show BitVec.ofNat 32 32 = (32 : Word) from rfl, low_flag, first, show ((1 : Word) = 0) = False by decide]
  · refine ⟨lane, by omega, ?_⟩
    rw [show lane.val / 32 = 0 by omega, Nat.mul_zero, Nat.zero_add]
    exact pair_value env _ _ _ _ he
  · refine ⟨Fin.ofNat 64 (lane + 32), ?_, (pair_value env _ _ _ _ he).trans ?_⟩
    · simp; omega
    · rw [show lane.val / 32 = 0 by omega, Nat.mul_zero, Nat.zero_add]
  · refine ⟨Fin.ofNat 64 (lane + 32), ?_, (pair_value env _ _ _ _ he).trans ?_⟩
    · simp; omega
    · rw [show lane.val / 32 = 1 by omega]
  · refine ⟨lane, by omega, ?_⟩
    rw [show lane.val / 32 = 1 by omega]
    exact pair_value env _ _ _ _ he

/-- A row of a wave with the keys and values of all blocks. -/
structure Loop.Holds (loop : Loop) (target : AMDGPU.Target) (G : Graph) (env : Env) (i : ℕ) (Q K V : Rows)
    (line : ℕ) : Prop where
  wf : G.Wf
  ok : loop.ok target G = true
  few : loop.blocks.length < 31
  small : keysOf loop.all ≤ 2048
  seen : ∀ block ∈ loop.all, 0 < block.keys
  rows : ∀ (prior rest : List Block) (block : Block), loop.all = prior ++ block :: rest →
    Row target loop.shared block G env i Q K V (keysOf prior) block.keys line

/-- The number of keys of block `k`. -/
def Loop.keysAt (loop : Loop) (k : ℕ) : ℕ := (loop.all.getD k loop.last).keys

theorem Loop.keysAt_split {prior rest : List Block} {block : Block} (split : loop.all = prior ++ block :: rest) :
    loop.keysAt prior.length = block.keys := by
  rw [Loop.keysAt, split, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem Loop.seen_keysAt : ∀ (prior rest : List Block), loop.all = prior ++ rest →
    seenBefore loop.keysAt prior.length = keysOf prior := fun prior => by
  induction prior using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton prior block ih =>
    intro rest split
    have split : loop.all = prior ++ block :: rest := by simpa using split
    rw [List.length_append, List.length_singleton, seenBefore, sum_range_succ, ← seenBefore, ih _ split,
      Loop.keysAt_split split]
    simp [keysOf]

theorem Loop.Holds.values (holds : loop.Holds target G env i Q K V line) (close : ChainClose (device target))
    (transpose : BlockTranspose (device target)) :
    loop.Values target G env (score Q K (32 * i + line)) V loop.keysAt line where
  wf := holds.wf
  ok := by
    have ok := holds.ok
    unfold Loop.ok at ok
    exact (Bool.and_eq_true_iff.mp ok).1
  few := holds.few
  small := by
    have total := Loop.seen_keysAt (loop := loop) loop.all [] (by simp)
    rw [show loop.all.length = loop.blocks.length + 1 by simp [BlockLoop.all]] at total
    exact total ▸ holds.small
  seen := by
    have member : loop.all.getD 0 loop.last ∈ loop.all := by
      cases blocks : loop.blocks <;> simp [BlockLoop.all, blocks]
    exact holds.seen _ member
  rows prior rest block equal := by
    rw [Loop.seen_keysAt prior _ equal, Loop.keysAt_split equal]
    exact (holds.rows prior rest block equal).values close transpose

theorem Loop.Holds.total (holds : loop.Holds target G env i Q K V line) :
    seenBefore loop.keysAt (loop.blocks.length + 1) = keysOf loop.all := by
  have total := Loop.seen_keysAt (loop := loop) loop.all [] (by simp)
  rwa [show loop.all.length = loop.blocks.length + 1 by simp [BlockLoop.all]] at total

/-- The bf16 number in half `e` of word `j` of store `k`: column `8 * (2 * k + lane / 32) + 2 * j + e`. -/
theorem Loop.output_value {lane : Fin 64} (holds : loop.Holds target G env i Q K V (lane % 32))
    (close : ChainClose (device target)) (accurate : Approximate (device target))
    (transpose : BlockTranspose (device target)) {k j e c : ℕ} (hk : k < 8) (hj : j < 4) (he : e < 2)
    (c_eq : c = 8 * (2 * k + lane / 32) + 2 * j + e) :
    ∃ b : ℚ, F32.number? (F32.ofBf16 ((G.value env (nth loop.outputs (4 * k + j)) lane).extractLsb' (16 * e) 16)) =
        some b ∧
      |(b : ℝ) - mean (score Q K (32 * i + lane % 32)) (fun key => V key c) (keysOf loop.all)| ≤
        5 / 100 * meanSize (score Q K (32 * i + lane % 32)) (fun key => V key c) (keysOf loop.all) + 1 / 100000 := by
  obtain ⟨m, state⟩ := (holds.values close transpose).final accurate
  obtain ⟨from_, at_, word⟩ := output_half holds.wf holds.ok env lane hk hj he
  obtain ⟨b, number, near⟩ := rounded_value (holds.values close transpose) accurate state (k := k / 2)
    (g := 8 * (k % 2) + (4 * (lane / 32) + 2 * (j % 2)) + e) (by omega) (by omega) (lane := from_) (by omega) (c := c)
    (by omega)
  rw [show 16 * (k / 2) + (8 * (k % 2) + (4 * (lane.val / 32) + 2 * (j % 2)) + e) =
    8 * k + (4 * (lane.val / 32) + 2 * (j % 2)) + e by omega, ← word] at number
  rw [column_eq, columnSize_eq, holds.total] at near
  exact ⟨b, number, near⟩

theorem Loop.logSum_value {lane : Fin 64} (holds : loop.Holds target G env i Q K V (lane % 32))
    (close : ChainClose (device target)) (accurate : Approximate (device target))
    (transpose : BlockTranspose (device target)) :
    ∃ s : ℚ, F32.number? (G.value env loop.logSum lane) = some s ∧
      |(s : ℝ) - Real.log (∑ key ∈ range (keysOf loop.all), Real.exp (score Q K (32 * i + lane % 32) key))| ≤
        2 / 100 :=
  holds.total ▸ (holds.values close transpose).logSum accurate

end

end AMDGPU.Symbolic.Softmax
