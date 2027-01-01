import AMDGPU.Symbolic.Softmax.NarrowLoop

/-!
The words that a gfx942 softmax stores: two neighbouring columns, divided by the sum of the weights and packed by
integer instructions, and the logarithm of that sum.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

/-- Column `g` of a group before it is rounded to bf16. The order of the operands differs between code objects. -/
def shareTerm (target : AMDGPU.Target) (loop : BlockLoop) (swapped : Bool) (g : ℕ) : Term :=
  if swapped then .app2 (.lanes (.fmul target)) (.ref (nth loop.last.sums g)) (.ref loop.factor)
  else .app2 (.lanes (.fmul target)) (.ref loop.factor) (.ref (nth loop.last.sums g))

/-- Word `w` of `outputs` packs the columns `2 * w` and `2 * w + 1`. -/
def NarrowLoop.outputsOk (loop : NarrowLoop) (target : AMDGPU.Target) (G : Graph) (swapped : Bool) (outputs : List Id) : Bool :=
  (List.range 32).all fun w =>
    G.matches (packHalvesTerm (shareTerm target loop.toBlockLoop swapped (2 * w))
      (shareTerm target loop.toBlockLoop swapped (2 * w + 1))) (nth outputs w)

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {loop : NarrowLoop} {sees : ℕ → Bool}

theorem quotient_eval (swapped : Bool) (g : ℕ) (lane : Fin 64)
    (number : F32.isNaN (F32.mul target (G.value env loop.factor lane) (G.value env (nth loop.last.sums g) lane)) = false) :
    (shareTerm target loop.toBlockLoop swapped g).eval env (G.value env) lane =
      F32.mul target (G.value env loop.factor lane) (G.value env (nth loop.last.sums g) lane) := by
  cases swapped
  · simp only [shareTerm, Bool.false_eq_true, ite_false, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
  · simp only [shareTerm, ite_true, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
    exact (mul_comm_of (by simpa [F32.isNaN] using number)).symm

/-- Half `e` of word `8 * n + g` of a lane is column `32 * n + 8 * (g / 2) + 4 * (lane / 32) + 2 * (g % 2) + e` of the
weighted mean of the values that row `32 * i + lane % 32` sees. -/
theorem NarrowLoop.output_value {swapped : Bool} {outputs : List Id} (ok : loop.outputsOk target G swapped outputs = true) {lane : Fin 64}
    (holds : loop.Holds target G env i Q K V sees (lane % 32)) (close : ChainCloseBy (device target) 8)
    (hides : ChainHides (device target) 8) (accurate : Approximate (device target))
    (some_ : (seenKeys sees loop.reach).Nonempty) {n g e c : ℕ} (hn : n < 4)
    (hg : g < 8) (he : e < 2) (c_eq : c = 32 * n + 8 * (g / 2) + 4 * (lane / 32) + 2 * (g % 2) + e) :
    ∃ b : ℚ, F32.number? (F32.ofBf16 ((G.value env (nth outputs (8 * n + g)) lane).extractLsb' (16 * e) 16)) = some b ∧
      |(b : ℝ) - mean (score Q K (32 * i + lane % 32)) (fun key => V key c) (seenKeys sees loop.reach)| ≤
        5 / 100 * meanSize (score Q K (32 * i + lane % 32)) (fun key => V key c)
          (seenKeys sees loop.reach) + 1 / 100000 := by
  have values := holds.values close hides
  obtain ⟨m, state⟩ := values.final accurate some_
  have packed := List.all_eq_true.mp ok (8 * n + g) (List.mem_range.mpr (by omega))
  have number (s : ℕ) (hs : s < 2) :=
    rounded_quotient values accurate state (k := n) (g := 2 * g + s) hn (by omega) (lane := lane) rfl rfl
  have place (s : ℕ) : 16 * n + (2 * g + s) = 2 * (8 * n + g) + s := by omega
  simp only [place] at number
  have value := congrFun (Graph.matches_sound holds.wf env _ _ packed) lane
  have first := quotient_eval (loop := loop) swapped _ lane (number 0 (by decide)).1
  have second := quotient_eval (loop := loop) swapped _ lane (number 1 (by decide)).1
  rw [Nat.add_zero] at first
  have both := pack_halves_value env (G.value env) (shareTerm target loop.toBlockLoop swapped (2 * (8 * n + g)))
    (shareTerm target loop.toBlockLoop swapped (2 * (8 * n + g) + 1)) lane target
    (by rw [first]; exact (number 0 (by decide)).1) (by rw [second]; exact (number 1 (by decide)).1)
  rw [first, second] at both
  obtain ⟨-, b, found, near⟩ := number e he
  rw [column_eq, columnSize_eq] at near
  refine ⟨b, ?_, ?_⟩
  · rw [value, both, ← found]
    interval_cases e
    · exact congrArg (fun half => F32.number? (F32.ofBf16 half)) (low_append _ _)
    · exact congrArg (fun half => F32.number? (F32.ofBf16 half)) (high_append _ _)
  · rwa [show 32 * n + (8 * ((2 * g + e) / 4) + 4 * (lane.val / 32) + (2 * g + e) % 4) = c by omega] at near

/-- The logarithm of the sum of `e ^ score`. -/
theorem NarrowLoop.logSum_value {lane : Fin 64} (holds : loop.Holds target G env i Q K V sees (lane % 32))
    (close : ChainCloseBy (device target) 8) (hides : ChainHides (device target) 8)
    (accurate : Approximate (device target)) (some_ : (seenKeys sees loop.reach).Nonempty) :
    ∃ s : ℚ, F32.number? (G.value env loop.logSum lane) = some s ∧
      |(s : ℝ) - Real.log (∑ key ∈ seenKeys sees loop.reach,
        Real.exp (score Q K (32 * i + lane % 32) key))| ≤ 2 / 100 :=
  (holds.values close hides).logSum accurate some_

end AMDGPU.Symbolic.Softmax
