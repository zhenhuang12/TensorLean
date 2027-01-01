import AMDGPU.AITER.AttnFwdShared.Entry
import AMDGPU.AITER.AttnFwdShared.Result
import AMDGPU.AITER.AttnFwdShared.SampleLaunch

/-!
From the values of the stored nodes to the contract. `RowsRight` says how close the numbers that each
workgroup stores are to the specified ones. Everything else that `Verified` states is proved here for every
object.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run Spec Spec.Numerics

set_option maxRecDepth 100000

/-- The number with this code of `format` is within `bound` of `y`. -/
def CodeNear (format : FloatFormat) (code : ℕ) (y bound : ℝ) : Prop :=
  ∃ x : ℚ, floatValue format code = some (ExtReal.ofReal x) ∧ |(x : ℝ) - y| ≤ bound

/-- What the four waves of the workgroup of batch `b`, head `h` and a tile store. Half `e` of word
`j` of store `k` is column `columnOf width k j lane + e` of row `32 * i + lane % 32` of the tile. -/
structure RowsRight (run : Run) (tile : ℕ) {share : Sharing} {queries keys B : ℕ} (input : Input share queries keys B) (b : Fin B) (h : Fin 2) (envs : Fin 4 → Env) : Prop where
  output : ∀ (i : Fin 4) (lane : Fin 64) (row : Fin queries) (column : Fin 128) (k j e : ℕ), k < run.stores → j < run.nodes.width → e < 2 →
    row.val = 128 * tile + (32 * i + lane % 32) → column.val = columnOf run.nodes.width k j lane + e →
    CodeNear .bf16 ((run.graph.value (envs i) (run.oWord k j) lane).toNat / 65536 ^ e % 65536) (rowOutput input b row h column)
      (5 / 100 * |rowMagnitude input b row h column| + 1 / 100000)
  sum : ∀ (i : Fin 4) (lane : Fin 64) (row : Fin queries), i.val ≤ 1 → row.val = 128 * tile + (64 * i + lane) →
    CodeNear .fp32 (run.graph.value (envs i) run.nodes.sum.2 lane).toNat (Real.log (rowSum input b row h))
      (2 / 100 + 13 / 10000000 * |Real.log (rowSum input b row h)|)

theorem half_of_word (memory : Memory) (address : ℕ) {e : ℕ} (two : e < 2) :
    loadNat memory (address + 2 * e) 2 = (memory.read address).toNat / 65536 ^ e % 65536 := by
  rw [← Contract.loadNat_word]
  have b0 := (memory address).isLt
  have b1 := (memory (address + 1)).isLt
  have b2 := (memory (address + 2)).isLt
  have b3 := (memory (address + 3)).isLt
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · simp only [loadNat, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero, pow_zero, Nat.div_one]
    omega
  · simp only [loadNat, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero, Nat.mul_one, pow_one,
      Nat.add_assoc, Nat.reduceAdd]
    omega

section

variable {object : Object} {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
  {launch : Launch L.Group 4} (facts : object.Facts) (someKeys : 0 < object.keys)
  (launched : Launched L before object.queries object.keys B input)
  (place : Placement L before object.share object.queries object.keys object.divide B) (ready : Prepared object L before launch)

include facts someKeys launched place ready

attribute [local irreducible] cell lseCell stride pointer Run.oWord in
/-- The stores of the grid put right numbers in the cells of the outputs. -/
theorem exits_of_rows (rows : ∀ (g : L.Group) (b : Fin B) (h : Fin 2), g.2.2.val = b → g.1.val = h →
      RowsRight (object.runOf g) g.2.1 input b h (object.env launch g)) :
    ExitHolds ℝ (spec (𝕜 := ℝ) B object.share.keyHeads object.share.group 128 object.queries object.keys)
      (bindingOf (dense object.share object.queries object.keys object.divide)) L () input
      (landed (object.stores launch).global launch.global) := by
  have one := oneGlobal facts launched place ready
  refine exits_of someKeys launched ?_ ?_
  · rintro ⟨b, row, h, column⟩
    let g : L.Group := (⟨h, by rw [launched.gridX]; exact h.isLt⟩, ⟨row / 128, by rw [launched.gridY]; omega⟩,
      ⟨b, by rw [launched.gridZ]; exact b.isLt⟩)
    let i : Fin 4 := ⟨row % 128 / 32, by omega⟩
    have run := runs_facts facts launched g
    obtain ⟨k, kSmall, j, jSmall, lane, laneSmall, line, columnEq⟩ :=
      columnOf_store run.width column (row % 32) column.isLt (Nat.mod_lt _ (by decide))
    let lane : Fin 64 := ⟨lane, laneSmall⟩
    change columnOf _ k j lane.val + column.val % 2 = column.val at columnEq
    have rowEq : 128 * g.2.1.val + (32 * i.val + lane.val % 32) = row := by simp only [g, i, lane, line]; omega
    have there := ids launched place g
    obtain ⟨address, at_, stored⟩ := output_stored (i := i) run launched place (ready.2 g i) there.2.1 there.2.2 there.1
      kSmall jSmall lane (by omega)
    have word := landed_word one launch.global (i := (g, i)) stored
    have right := (rows g b h rfl rfl).output i lane row column k j (column % 2)
      kSmall jSmall (Nat.mod_lt _ (by decide)) rowEq.symm columnEq.symm
    have cellEq : oCell L (b, row, h, column) = (address + 2 * (column.val % 2) : ℕ) := by
      rw [Nat.cast_add, at_, rowEq]
      unfold oCell cell
      have : (column.val : ℤ) = columnOf (object.runOf g).nodes.width k j lane + column.val % 2 := by exact_mod_cast columnEq.symm
      rw [show g.2.2.val = b.val from rfl, show g.1.val = h.val from rfl]
      push_cast
      linear_combination 2 * this
    obtain ⟨x, value, close⟩ := right
    refine ⟨by rw [cellEq]; exact Int.natCast_nonneg _, x, ?_, close⟩
    rw [cellEq, Int.toNat_natCast, half_of_word _ _ (by omega), word]
    exact value
  · rintro ⟨b, h, row⟩
    let g : L.Group := (⟨h, by rw [launched.gridX]; exact h.isLt⟩, ⟨row / 128, by rw [launched.gridY]; omega⟩,
      ⟨b, by rw [launched.gridZ]; exact b.isLt⟩)
    let i : Fin 4 := ⟨row % 128 / 64, by omega⟩
    let lane : Fin 64 := ⟨row % 64, by omega⟩
    have rowEq : 128 * g.2.1.val + (64 * i.val + lane.val) = row := by simp only [g, i, lane]; omega
    have there := ids launched place g
    obtain ⟨address, at_, stored⟩ := sum_stored (i := i) (runs_facts facts launched g) launched place (ready.2 g i) there.2.1 there.2.2 there.1
      (by simp only [i]; omega) lane (by omega)
    have word := landed_word one launch.global (i := (g, i)) stored
    have cellEq : lCell L (b, h, row) = address := by
      rw [at_, rowEq, lCell]
    obtain ⟨x, value, close⟩ := (rows g b h rfl rfl).sum i lane row (by simp only [i]; omega) rowEq.symm
    refine ⟨by rw [cellEq]; exact Int.natCast_nonneg _, x, ?_, close⟩
    rw [cellEq, Int.toNat_natCast, Contract.loadNat_word, word]
    exact value

end

/-- The numbers that the workgroups store are right on every launch that the build serves. -/
def Object.RowsHold (object : Object) : Prop :=
  ∀ {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
    {launch : Launch L.Group 4}, Launched L before object.queries object.keys B input →
    Placement L before object.share object.queries object.keys object.divide B → Prepared object L before launch →
    ∀ (g : L.Group) (b : Fin B) (h : Fin 2), g.2.2.val = b → g.1.val = h →
      RowsRight (object.runOf g) g.2.1 input b h (object.env launch g)

section

variable {object : Object} (facts : object.Facts) (lds : object.LdsHolds)

include facts lds

/-- The contract holds if the stored numbers are right. -/
theorem Object.verified (someQueries : 0 < object.queries) (fewQueries : object.queries ≤ 1024)
    (someKeys : 0 < object.keys) (fewKeys : object.keys ≤ 1024) (rows : object.RowsHold) :
    object.spec.Verified ℝ object.target (Decode.program object.entries) 0 where
  supported := Build.supported_expected _ ℝ
  satisfiable := ⟨_, _, Sample.admitted someQueries fewQueries someKeys fewKeys⟩
  correct _ L before pre _ start starts := by
    obtain ⟨after, bound, correct, frame, launch, ready, rfl⟩ := object.runs facts lds pre start starts
    obtain ⟨length, outside, unspaced⟩ := facts.spaced
    refine Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ shared => shared) (fun _ _ _ joined => joined.elim) (fun _ holds => holds)
      (Machine.meets_correct_expected _ _ _ _ _ _ _ _ outside unspaced ⟨_, bound, correct, ?_, frame⟩)
    rintro ⟨B, Hk, G, D, Lq, Lk⟩ state input holds
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of holds
    have here := launched holds
    have place := placement pre holds
    exact exits_of_rows facts someKeys here place ready (rows here place ready)

/-! ### Without the numbers -/

variable {firmware : Firmware} {L : Dispatch} {before : Memory} (pre : object.spec.pre ℝ L before) {waves : ℕ}
  {start : Machine L.Group waves} (starts : L.Starts abi firmware 0 before start)

include pre starts

theorem Object.data_race_free : ∀ m, Machine.Reachable (Decode.program object.entries) start m → ¬m.Race := by
  obtain ⟨_, _, correct, -⟩ := object.runs facts lds pre start starts
  exact correct.no_race

theorem Object.fault_free : ∀ m, Machine.Reachable (Decode.program object.entries) start m →
    ∀ g i, ¬(m.wave g i).Faulty (Decode.program object.entries) (object.spec.access ℝ L before) := by
  obtain ⟨_, _, correct, -⟩ := object.runs facts lds pre start starts
  exact correct.no_fault

/-- Every execution has at most `bound` steps, and one that has not ended can take another. -/
theorem Object.terminates : ∃ bound, (∀ (run : ℕ → Machine L.Group waves) (steps : ℕ), run 0 = start →
      (∀ k < steps, (run k).Step (Decode.program object.entries) (run (k + 1))) → steps ≤ bound) ∧
    ∀ m, Machine.Reachable (Decode.program object.entries) start m → ¬m.Finished →
      ∃ m', m.Step (Decode.program object.entries) m' := by
  obtain ⟨_, bound, correct, -⟩ := object.runs facts lds pre start starts
  exact ⟨bound, correct.terminates, correct.progress⟩

theorem Object.frame : ∀ m, Machine.Reachable (Decode.program object.entries) start m → m.Finished →
    object.spec.frame ℝ L before m.global := by
  obtain ⟨_, _, correct, frame, -⟩ := object.runs facts lds pre start starts
  intro m reached finished
  rw [correct.result m reached finished]
  exact frame

end

end AMDGPU.AITER.AttnFwdShared
