import AMDGPU.Symbolic.Softmax.Narrow

/-!
A whole softmax on gfx942, and the proof that the numbers which both lanes of a row combine in a different order
are no NaN. `Graph.agreeNumbers` then shows that both lanes hold the same bits, so the double store of the
logarithms to LDS is no conflict.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Reconstruct.Numerics

/-- The nodes of a whole softmax on gfx942. -/
structure NarrowLoop extends BlockLoop where
  shared : NarrowShared

namespace NarrowLoop

def ok (loop : NarrowLoop) (target : AMDGPU.Target) (G : Graph) : Bool :=
  loop.valuesOk target G && (loop.shared.ok G && loop.all.all fun block => block.narrowOk target G loop.shared)

theorem ok_of_parts {loop : NarrowLoop} {target : AMDGPU.Target} {G : Graph} (values : loop.valuesOk target G = true)
    (shared : loop.shared.ok G = true)
    (blocks : (loop.all.all fun block => block.narrowOk target G loop.shared) = true) : loop.ok target G = true := by
  unfold ok
  simp only [values, shared, blocks, Bool.and_self]

/-- The operand `k` of a node. -/
def operandOf (G : Graph) (id : Id) (k : ℕ) : Id :=
  match G.get id with
  | some node => node.args.getD k 0
  | none => 0

/-- The numbers of a block that both lanes of a row combine: the maxima and the two partial sums. -/
def combined (G : Graph) (block : Block) : List Id :=
  [block.before, block.own, operandOf G block.top 2, block.top, operandOf G block.mass 2]

def numbersOk (loop : NarrowLoop) (G : Graph) (numbers : List Id) : Bool :=
  numbers.all fun id => loop.all.any fun block => (combined G block).contains id

end NarrowLoop

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {loop : NarrowLoop} {sees : ℕ → ℕ}
  {line : ℕ}

/-- A row of a wave with the keys and values of all blocks. The row sees the first `sees k` keys of block `k`. -/
structure NarrowLoop.Holds (loop : NarrowLoop) (target : AMDGPU.Target) (G : Graph) (env : Env) (i : ℕ) (Q K V : Rows)
    (sees : ℕ → ℕ) (line : ℕ) : Prop where
  wf : G.Wf
  ok : loop.ok target G = true
  few : loop.blocks.length < 31
  small : seenBefore sees (loop.blocks.length + 1) ≤ 2048
  seen : 0 < sees 0
  rows : ∀ (prior rest : List Block) (block : Block), loop.all = prior ++ block :: rest →
    NarrowRow target loop.shared block G env i Q K V (seenBefore sees prior.length) (sees prior.length) line

theorem NarrowLoop.Holds.values (holds : loop.Holds target G env i Q K V sees line)
    (close : ChainCloseBy (device target) 8) (hides : ChainHides (device target) 8) :
    loop.Values target G env (score Q K (32 * i + line)) V sees line where
  wf := holds.wf
  ok := by
    have ok := holds.ok
    unfold NarrowLoop.ok at ok
    exact (Bool.and_eq_true_iff.mp ok).1
  few := holds.few
  small := holds.small
  seen := holds.seen
  rows prior rest block equal := (holds.rows prior rest block equal).values close hides

/-- A register with a number or `-∞` is no NaN. -/
theorem level_not_nan {word : Word} {x : WithBot ℚ} (h : Level word x) : F32.isNaN word = false := by
  cases x with
  | bot =>
    have h : F32.decode word = .inf true := h
    simp [F32.isNaN, h]
  | coe x => exact number_not_nan h

theorem otherLane_row (lane : Fin 64) : (otherLane lane).val % 32 = lane.val % 32 := by
  simp only [otherLane, Fin.ofNat, Fin.val_mk]
  omega

/-- The combined numbers of one block in one lane. -/
theorem combined_not_nan {lane : Fin 64} (holds : loop.Holds target G env i Q K V sees (lane % 32))
    (close : ChainCloseBy (device target) 8) (hides : ChainHides (device target) 8) (accurate : Approximate (device target)) {prior rest : List Block}
    {block : Block} (split : loop.all = prior ++ block :: rest) :
    ∀ id ∈ NarrowLoop.combined G block, F32.isNaN (G.value env id lane) = false := by
  have values := holds.values close hides
  have row := holds.rows prior rest block split
  have abstract_ := values.rows prior rest block split
  obtain ⟨old, before⟩ := values.before accurate split
  obtain ⟨m, after⟩ := values.after accurate split
  have here : lane.val % 32 = lane.val % 32 := rfl
  intro id member
  simp only [NarrowLoop.combined, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact level_not_nan (before.top lane here)
  · obtain ⟨_, level, -⟩ := abstract_.own_best here
    exact level_not_nan level
  · have ok := row.parts.2.2.2.1
    unfold Block.narrowTopOk at ok
    split at ok
    · rename_i target' a b c found
      simp only [Bool.and_eq_true] at ok
      rw [NarrowLoop.operandOf, found]
      change F32.isNaN (G.value env c lane) = false
      rw [crossOk_value row.wf row.wave ok.2.2.2 lane]
      obtain ⟨_, level, -⟩ := abstract_.own_best (lane := otherLane lane) (otherLane_row lane)
      exact level_not_nan level
    · cases ok
  · exact level_not_nan (after.top lane here)
  · have ok := row.parts.2.2.2.2.1
    unfold Block.narrowMassOk at ok
    split at ok
    · rename_i target' a b sum found
      simp only [Bool.and_eq_true] at ok
      obtain ⟨-, -, -, ok⟩ := ok
      rw [NarrowLoop.operandOf, found]
      change F32.isNaN (G.value env sum lane) = false
      split at ok
      · rename_i target'' x y inner
        simp only [Bool.and_eq_true] at ok
        cases of_decide_eq_true ok.1
        cases Nat.eq_of_beq_eq_true ok.2.1
        have order : G.value env block.ownMass lane = G.value env block.ownMass (lowerLane lane) ∧
            G.value env y lane = G.value env block.ownMass (upperLane lane) ∨
            G.value env block.ownMass lane = G.value env block.ownMass (upperLane lane) ∧
            G.value env y lane = G.value env block.ownMass (lowerLane lane) := by
          rw [crossOk_value row.wf row.wave ok.2.2 lane]
          rcases halves_of_row lane with ⟨own, other⟩ | ⟨own, other⟩
          · exact .inl ⟨by rw [← own], by rw [other]⟩
          · exact .inr ⟨by rw [← own], by rw [other]⟩
        have best := after.best
        rw [show seenBefore sees (prior.length + 1) = seenBefore sees prior.length + sees prior.length from
          sum_range_succ _ _] at best
        obtain ⟨_, number, -⟩ := abstract_.block_mass accurate after.top best here order
        rw [Graph.value_of_get env row.wf inner]
        exact number_not_nan number
      · cases ok
    · cases ok

/-- If every row of a wave has its keys and values, no listed node is a NaN. -/
theorem NarrowLoop.numbers_sound (close : ChainCloseBy (device target) 8) (hides : ChainHides (device target) 8)
    (accurate : Approximate (device target))
    {numbers : List Id} (ok : loop.numbersOk G numbers = true)
    (holds : ∀ line < 32, ∃ Q K V sees, loop.Holds target G env i Q K V sees line) : G.Numbers numbers env := by
  intro id member lane
  obtain ⟨block, there, listed⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok id member)
  obtain ⟨prior, rest, split⟩ := List.append_of_mem there
  obtain ⟨Q, K, V, sees, holds⟩ := holds (lane % 32) (Nat.mod_lt _ (by decide))
  exact combined_not_nan holds close hides accurate split id (by simpa using listed)

end AMDGPU.Symbolic.Softmax
