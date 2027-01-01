import AMDGPU.AITER.AttnFwdShared.Entry
import AMDGPU.AITER.AttnFwdShared.Result
import AMDGPU.AITER.AttnFwdShared.SampleLaunch
import AMDGPU.Symbolic.MetaTheory.Products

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
`j` of store `k` is column `columnOf rowwise width k j lane + e` of row
`storedRow rowwise k i lane` of the tile. Nothing is said of the log-sum-exp of a query that sees no key. -/
structure RowsRight (sees : ℕ → ℕ → Bool) (run : Run) (tile : ℕ) {share : Sharing} {queries keys B : ℕ} (input : Input share queries keys B) (b : Fin B) (h : Fin 2) (envs : Fin 4 → Env) : Prop where
  output : ∀ (i : Fin 4) (lane : Fin 64) (row : Fin queries) (column : Fin 128) (k j e : ℕ), k < run.stores → j < run.nodes.width → e < 2 →
    row.val = 128 * tile + storedRow run.nodes.rowwise k i lane → column.val = columnOf run.nodes.rowwise run.nodes.width k j lane + e →
    CodeNear .bf16 ((run.graph.value (envs i) (run.oWord k j) lane).toNat / 65536 ^ e % 65536) (rowOutput sees input b row h column)
      (5 / 100 * |rowMagnitude sees input b row h column| + 1 / 100000)
  sum : ∀ (i : Fin 4) (lane : Fin 64) (row : Fin queries), i.val ≤ 1 → row.val = 128 * tile + (64 * i + lane) →
    (∃ key : Fin keys, sees row key = true) →
    CodeNear .fp32 (run.graph.value (envs i) run.nodes.sum.2 lane).toNat (Real.log (rowSum sees input b row h))
      (2 / 100 + 13 / 10000000 * |Real.log (rowSum sees input b row h)|)

/-- A tile of queries that see no key, for which the kernel stores the output 0. -/
structure Blind (run : Run) (sees : ℕ → ℕ → Bool) (queries keys tile : ℕ) : Prop where
  zeros : ((List.range run.stores).all fun k => (List.range run.nodes.width).all fun j =>
    run.graph.matches (.app0 (.const 0)) (run.oWord k j)) = true
  unseen : ((List.range 128).all fun row => queries.ble (128 * tile + row) ||
    (List.range keys).all fun key => !sees (128 * tile + row) key) = true

theorem Blind.none {run : Run} {sees : ℕ → ℕ → Bool} {queries keys tile : ℕ} (blind : Blind run sees queries keys tile)
    (row : Fin queries) {r : ℕ} (small : r < 128) (at_ : row.val = 128 * tile + r) (key : Fin keys) :
    ¬sees row key = true := by
  have here := List.all_eq_true.mp blind.unseen r (List.mem_range.mpr small)
  have real : queries.ble (128 * tile + r) = false :=
    Bool.eq_false_iff.mpr fun h => Nat.not_le_of_lt (at_ ▸ row.isLt) (Nat.le_of_ble_eq_true h)
  rw [real, Bool.false_or, ← at_] at here
  simpa using List.all_eq_true.mp here key (List.mem_range.mpr key.isLt)

/-- The mean over no keys is 0. -/
theorem Blind.rows {run : Run} {sees : ℕ → ℕ → Bool} {tile : ℕ} {share : Sharing} {queries keys B : ℕ}
    (blind : Blind run sees queries keys tile) (wf : run.graph.Wf)
    (shape : run.nodes.width = 2 ∧ run.nodes.rowwise = false ∨ run.nodes.width = 4) (input : Input share queries keys B) (b : Fin B)
    (h : Fin 2) (envs : Fin 4 → Env) : RowsRight sees run tile input b h envs := by
  constructor
  · intro i lane row column k j e hk hj _ rowEq _
    have none := blind.none row (storedRow_small shape hk i.isLt lane.isLt) rowEq
    have output : rowOutput sees input b row h column = 0 :=
      Finset.sum_eq_zero fun key _ => by rw [rowMass, ite_eq_right (none key), zero_div, zero_mul]
    have zero := List.all_eq_true.mp (List.all_eq_true.mp blind.zeros k (List.mem_range.mpr hk)) j (List.mem_range.mpr hj)
    refine ⟨0, ?_, ?_⟩
    · rw [Graph.matches_sound wf _ _ _ zero]
      change floatValue .bf16 (0 / 65536 ^ e % 65536) = _
      rw [Nat.zero_div, Nat.zero_mod]
      decide +kernel
    · rw [output, Rat.cast_zero, sub_zero, abs_zero]
      positivity
  · intro i lane row first rowEq ⟨key, seen⟩
    exact absurd seen (blind.none row (by omega) rowEq key)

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

variable {object : Object} {sees : ℕ → ℕ → Bool} {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
  {launch : Launch L.Group 4} (facts : object.Facts)
  (launched : Launched L before object.queries object.keys B input)
  (place : Placement L before object.share object.queries object.keys object.divide B) (ready : Prepared object L before launch)

include facts launched place ready

attribute [local irreducible] cell lseCell stride pointer Run.oWord in
/-- The stores of the grid put right numbers in the cells of the outputs, but for the log-sum-exp of a query that sees no
key. -/
theorem cells_of_rows (rows : ∀ (g : L.Group) (b : Fin B) (h : Fin 2), g.2.2.val = b → g.1.val = h →
      RowsRight sees (object.runOf g) g.2.1 input b h (object.env launch g)) :
    (∀ x : Place 2 object.queries B, Near .bf16 2 (landed (object.stores launch).global launch.global) (oCell L x)
      (rowOutput sees input x.1 x.2.1 x.2.2.1 x.2.2.2)
      (5 / 100 * |rowMagnitude sees input x.1 x.2.1 x.2.2.1 x.2.2.2| + 1 / 100000)) ∧
    ∀ x : Row object.queries B, (∃ key : Fin object.keys, sees x.2.2 key = true) → Near .fp32 4 (landed (object.stores launch).global launch.global) (lCell L x)
      (Real.log (rowSum sees input x.1 x.2.2 x.2.1))
      (2 / 100 + 13 / 10000000 * |Real.log (rowSum sees input x.1 x.2.2 x.2.1)|) := by
  have one := oneGlobal facts launched place ready (history := object.settled launch)
  refine ⟨?_, ?_⟩
  · rintro ⟨b, row, h, column⟩
    let g : L.Group := (⟨h, by rw [launched.gridX]; exact h.isLt⟩, ⟨row / 128, by rw [launched.gridY]; omega⟩,
      ⟨b, by rw [launched.gridZ]; exact b.isLt⟩)
    have run := runs_facts facts launched g
    obtain ⟨i, iSmall, k, kSmall, j, jSmall, lane, laneSmall, line, columnEq⟩ :=
      spot_store run.width (row % 128) column (Nat.mod_lt _ (by decide)) column.isLt
    let i : Fin 4 := ⟨i, iSmall⟩
    let lane : Fin 64 := ⟨lane, laneSmall⟩
    change columnOf _ _ k j lane.val + column.val % 2 = column.val at columnEq
    have rowEq : 128 * g.2.1.val + storedRow (object.runOf g).nodes.rowwise k i lane = row := by
      simp only [i, lane, line, g]; omega
    have there := ids launched place g
    obtain ⟨address, at_, stored⟩ := output_stored (i := i) run launched place (ready.2 g i) there.2.1 there.2.2 there.1
      kSmall jSmall lane (by omega)
    have word := landed_word one launch.global (i := (g, i)) stored
    have right := (rows g b h rfl rfl).output i lane row column k j (column % 2)
      kSmall jSmall (Nat.mod_lt _ (by decide)) rowEq.symm columnEq.symm
    have cellEq : oCell L (b, row, h, column) = (address + 2 * (column.val % 2) : ℕ) := by
      rw [Nat.cast_add, at_, rowEq]
      unfold oCell cell
      have : (column.val : ℤ) = columnOf (object.runOf g).nodes.rowwise (object.runOf g).nodes.width k j lane + column.val % 2 := by exact_mod_cast columnEq.symm
      rw [show g.2.2.val = b.val from rfl, show g.1.val = h.val from rfl]
      push_cast
      linear_combination 2 * this
    obtain ⟨x, value, close⟩ := right
    refine ⟨by rw [cellEq]; exact Int.natCast_nonneg _, x, ?_, close⟩
    rw [cellEq, Int.toNat_natCast, half_of_word _ _ (by omega), word]
    exact value
  · rintro ⟨b, h, row⟩ some_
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
    obtain ⟨x, value, close⟩ := (rows g b h rfl rfl).sum i lane row (by simp only [i]; omega) rowEq.symm some_
    refine ⟨by rw [cellEq]; exact Int.natCast_nonneg _, x, ?_, close⟩
    rw [cellEq, Int.toNat_natCast, Contract.loadNat_word, word]
    exact value

end

/-- The numbers that the workgroups store are right on every launch that the build serves. -/
def Object.RowsHold (object : Object) (sees : ℕ → ℕ → Bool) : Prop :=
  ∀ {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
    {launch : Launch L.Group 4}, Launched L before object.queries object.keys B input →
    Placement L before object.share object.queries object.keys object.divide B → Prepared object L before launch →
    ∀ (g : L.Group) (b : Fin B) (h : Fin 2), g.2.2.val = b → g.1.val = h →
      RowsRight sees (object.runOf g) g.2.1 input b h (object.env launch g)

section

variable {object : Object} (facts : object.Facts) (lds : object.LdsHolds)

include facts lds

/-- The contract holds if the stored numbers are right. -/
theorem Object.verified (someQueries : 0 < object.queries) (fewQueries : object.queries ≤ 1024)
    (someKeys : 0 < object.keys) (fewKeys : object.keys ≤ 1024) (rows : object.RowsHold (allKeys object.keys)) :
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
    obtain ⟨outputs, sums⟩ := cells_of_rows facts here place ready (rows here place ready)
    exact exits_of someKeys here outputs fun x => sums x ⟨⟨0, someKeys⟩, allKeys_sees _ _⟩

end

end AMDGPU.AITER.AttnFwdShared
