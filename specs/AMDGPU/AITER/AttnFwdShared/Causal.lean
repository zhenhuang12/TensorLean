import AMDGPU.AITER.AttnFwdCausalProof
import AMDGPU.AITER.AttnFwdShared.Histories
import AMDGPU.AITER.AttnFwdShared.SampleLaunch
import AMDGPU.Symbolic.MetaTheory.Products

/-!
Kernel objects with a causal mask. `Object` says nothing of the mask, so the results about faults, races, termination
and the frame hold for them too. If the first tile sees no key and stores the constant 0 as its log-sum-exp, every
launch ends with a wrong log-sum-exp.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd AMDGPU.Shared.Flash2 Spec Spec.Numerics

set_option maxRecDepth 100000

/-- What a causal object is specified to do. -/
abbrev Object.causalSpec (object : Object) (privateBytes : ℕ) : MemSpec :=
  Causal.memSpec (dense object.share object.queries object.keys object.divide) privateBytes ℝ

theorem causal_admitted {share : Sharing} {queries keys : ℕ} {divide : Bool} (privateBytes : ℕ) (someQueries : 0 < queries)
    (fewQueries : queries ≤ 1024) (someKeys : 0 < keys) (fewKeys : keys ≤ 1024) :
    (Causal.memSpec (dense share queries keys divide) privateBytes ℝ).pre ℝ (Sample.dispatch queries) Sample.memory :=
  (Causal.dense_expected _ _ _ _).1.mpr (Sample.admitted someQueries fewQueries someKeys fewKeys)

section

variable {object : Object} {privateBytes : ℕ} {firmware : Firmware} {L : Dispatch} {before : Memory}
  (facts : object.Facts) (once : object.StoresOnce) (pre : (object.causalSpec privateBytes).pre ℝ L before) {waves : ℕ}
  {start : Machine L.Group waves} (starts : L.Starts (object.causalSpec privateBytes).abi firmware 0 before start)

include facts once pre starts

theorem Object.causal_race_free : ∀ m, Machine.Reachable (Decode.program object.entries) start m → ¬m.Race :=
  object.data_race_free facts once ((Causal.dense_expected _ _ L before).1.mp pre)
    ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts)

theorem Object.causal_fault_free : ∀ m, Machine.Reachable (Decode.program object.entries) start m →
    ∀ g i, ¬(m.wave g i).Faulty (Decode.program object.entries) ((object.causalSpec privateBytes).access ℝ L before) :=
  (Causal.dense_expected _ privateBytes L before).2.1 ▸
    object.fault_free facts once ((Causal.dense_expected _ _ L before).1.mp pre)
      ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts)

/-- Every execution has at most `bound` steps, and one that has not ended can take another. -/
theorem Object.causal_terminates : ∃ bound, (∀ (run : ℕ → Machine L.Group waves) (steps : ℕ), run 0 = start →
      (∀ k < steps, (run k).Step (Decode.program object.entries) (run (k + 1))) → steps ≤ bound) ∧
    ∀ m, Machine.Reachable (Decode.program object.entries) start m → ¬m.Finished →
      ∃ m', m.Step (Decode.program object.entries) m' :=
  object.terminates facts once ((Causal.dense_expected _ _ L before).1.mp pre)
    ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts)

theorem Object.causal_frame : ∀ m, Machine.Reachable (Decode.program object.entries) start m → m.Finished →
    ∀ memory, m.Leaves memory → (object.causalSpec privateBytes).frame ℝ L before memory :=
  fun m reached finished memory left => ((Causal.dense_expected _ _ L before).2.2 _).mpr
    (object.frame facts once ((Causal.dense_expected _ _ L before).1.mp pre)
      ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts) m reached finished memory left)

end

/-! ### Tiles without a visible key -/

/-- A query that sees no key has the log-sum-exp `+∞`. -/
theorem causal_top {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) (b : Fin B) (h : Fin (Hk * G)) (i : Fin Lq)
    (none : ∀ j, ¬Sees (input.problem b) i j) : ((Causal.spec B Hk G D Lq Lk).f_math () input).softmax_lse b h i = ⊤ :=
  (forward_expected B Hk G D (fun _ => Lq) (fun _ => Lk) input b i h).2.trans (ite_eq_right (not_exists.mpr none))

/-- The word 0 is the number 0. -/
theorem read_zero {memory : Memory} {address : ℕ} (zero : memory.read address = 0) :
    read (𝕜 := ℝ) memory address (.float .fp32) = some (.real (.ofReal 0)) := by
  refine (read_float_eq floatWidth_fp32 _ _ _).mpr ⟨Int.natCast_nonneg _, .ofReal 0, ?_, ?_⟩
  · rw [Int.toNat_natCast]
    change floatValue .fp32 (loadNat memory address 4) = _
    rw [Contract.loadNat_word, zero]
    decide +kernel
  · change ExtReal.ofReal ((0 : ℚ) : ℝ) = _
    rw [Rat.cast_zero]

/-- A stored 0 is not `+∞`. -/
theorem not_top {ι : Type} [Fintype ι] {atol rtol : ℚ} {stored exact scale : ι → Option (SrcValue ℝ)}
    {format : ι → Option FloatFormat} (holds : ToleranceHolds (some (.allclose atol rtol)) stored exact scale format) {i : ι}
    (zero : stored i = some (.real (.ofReal 0))) (top : exact i = some (.real (WithBot.some ⊤))) : False := by
  have same := holds.1 i
  simp only [zero, top, Option.bind_some, SrcValue.toReal?, ExtReal.toReal?] at same
  have equal : (some (SrcValue.real (ExtReal.ofReal 0)) : Option (SrcValue ℝ)) = some (.real (WithBot.some ⊤)) := by
    simpa [SrcValue.Same] using same
  cases equal

section

variable {object : Object} (facts : object.Facts) (zero : (object.run 0).graph.matches (.app0 (.const 0)) (object.run 0).nodes.sum.2 = true)

include facts zero

/-- The first tile leaves 0 in the cells of its log-sum-exp. -/
theorem zeros_kept {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
    {launch : Launch L.Group 4} {history : L.Group → ℕ → Memory}
    (launched : Launched L before object.queries object.keys B input)
    (place : Placement L before object.share object.queries object.keys object.divide B) (ready : Prepared object L before launch)
    {b h i : ℕ} (batch : b < L.groups.z) (head : h < 2) (row : i < 128) (few : i < object.queries) :
    ∃ address : ℕ, (address : ℤ) = lseCell L b h i ∧
      (landed (object.storesUnder launch history).global launch.global).read address = 0 := by
  let g : L.Group := (⟨h, by rw [launched.gridX]; exact head⟩, ⟨0, by rw [launched.gridY]; omega⟩, ⟨b, batch⟩)
  let wave : Fin 4 := ⟨i / 64, by omega⟩
  let lane : Fin 64 := ⟨i % 64, Nat.mod_lt _ (by decide)⟩
  have rowEq : 128 * g.2.1.val + (64 * wave.val + lane.val) = i := by simp only [g, wave, lane]; omega
  obtain ⟨two, inside, small⟩ := ids launched place g
  obtain ⟨address, at_, stored⟩ := sum_stored (i := wave) (runs_facts facts launched g) launched place
    (ready.under g (history g) wave) inside small two (by simp only [wave]; omega) lane (by omega)
  refine ⟨address, by rw [at_, rowEq], ?_⟩
  refine (landed_word (oneGlobal facts launched place ready (history := history)) launch.global (i := (g, wave)) stored).trans ?_
  exact congrFun (Graph.matches_sound (runs_facts facts launched g).ends.wf (historyEnv launch g wave (history g)) _ _ zero) lane

theorem Object.stores_zero (once : object.StoresOnce) (privateBytes : ℕ) (few : 128 + object.keys ≤ object.queries) :
    Causal.StoresZero (dense object.share object.queries object.keys object.divide) privateBytes 128
      (Decode.program object.entries) 0 := by
  refine ⟨by decide, fun firmware L before pre => ?_⟩
  have densePre := (Causal.dense_expected _ _ L before).1.mp pre
  have blind {sizes : Sizes} {state input} (holds : (object.causalSpec privateBytes).Holds ℝ L before sizes state input)
      (b : Fin sizes.batch) (i : Fin sizes.queries) (small : i.val < 128) (j : Fin sizes.keys) : ¬Sees (input.problem b) i j := by
    obtain ⟨-, -, -, queries, keys⟩ := sizes_of (Causal.holds_dense _ holds)
    intro sees
    have := ((Causal.mask_expected _ _ L before sizes state input holds).2.2 b i j).mp sees
    have : (sizes.queries : ℤ) = object.queries := by exact_mod_cast queries
    have : (sizes.keys : ℤ) = object.keys := by exact_mod_cast keys
    omega
  have sizes_pos {sizes : Sizes} {state input} (holds : (object.causalSpec privateBytes).Holds ℝ L before sizes state input) :
      0 < sizes.batch ∧ 0 < sizes.keyHeads * sizes.group ∧ 0 < sizes.queries ∧ sizes.batch = L.groups.z := by
    obtain ⟨B, Hk, G, D, Lq, Lk⟩ := sizes
    have dense := Causal.holds_dense _ holds
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of dense
    have gridZ : L.groups.z = B := (launched dense).gridZ
    have some : 0 < L.groups.z := (densePre.legal.groups .z).1
    exact ⟨gridZ ▸ some, by rw [object.share.heads]; decide, by change 0 < object.queries; omega, gridZ.symm⟩
  refine ⟨fun sizes state input holds => ?_, fun waves start starts => ?_⟩
  · obtain ⟨batch, heads, rows, -⟩ := sizes_pos holds
    exact ⟨⟨⟨0, batch⟩, ⟨0, by omega⟩, blind holds _ _ (show 0 < 128 by decide)⟩, batch, heads,
      fun b h i small => causal_top input b h i (blind holds b i small)⟩
  have meets := object.meets_result facts once densePre start
    ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts)
    (result := fun after => ∀ b h i : ℕ, b < L.groups.z → h < 2 → i < 128 → ∃ address : ℕ,
      (address : ℤ) = lseCell L b h i ∧ after.read address = 0)
    fun launched place ready b h i batch head row => zeros_kept facts zero launched place ready batch head row (by omega)
  obtain ⟨-, ends, -⟩ := Machine.meets_expected _ _ _ _ _ _ _ _ _ meets
  have cells {m} (reached : Machine.Reachable (Decode.program object.entries) start m) (finished : m.Finished) {memory}
      (left : m.Leaves memory) {sizes : Sizes}
      {state input} (holds : (object.causalSpec privateBytes).Holds ℝ L before sizes state input) (b : Fin sizes.batch)
      (h : Fin (sizes.keyHeads * sizes.group)) (i : Fin sizes.queries) (small : i.val < 128) :
      ∃ address : ℕ, (address : ℤ) = lseCell L b.val h.val i.val ∧ memory.read address = 0 := by
    obtain ⟨-, -, -, same⟩ := sizes_pos holds
    obtain ⟨keyHeads, group, -⟩ := sizes_of (Causal.holds_dense _ holds)
    have two : sizes.keyHeads * sizes.group = 2 := by rw [keyHeads, group, object.share.heads]
    exact Machine.meets_leaves_expected _ _ _ _ _ _ _ _ _ meets m reached finished memory left b h i (same ▸ b.isLt) (two ▸ h.isLt) small
  have cell {memory : Memory} (b h i : ℤ) : eval (𝕜 := ℝ) (.ofVars (Causal.vars (dense object.share object.queries object.keys object.divide))) L memory
      (.add (.var "LSE") (.add (.add (.mul (.lit b) (.var "stride_lse_z")) (.mul (.lit h) (.var "stride_lse_h")))
        (.mul (.lit i) (.var "stride_lse_m")))) = some (.pointer (lseCell L b h i) (.float .fp32)) :=
    (Causal.eval_same (Causal.agree _) _ rfl).trans (eval_lse b h i)
  refine ⟨ends, fun m reached finished memory left => ⟨fun sizes state input holds b h i small => ?_, fun post => ?_⟩⟩
  · obtain ⟨address, at_, read⟩ := cells reached finished left holds b h i small
    exact ⟨address, (cell _ _ _).trans (by rw [at_]), read⟩
  · obtain ⟨sizes, ⟨⟩, input, holds⟩ := pre.holds
    obtain ⟨batch, heads, rows, -⟩ := sizes_pos holds
    let b : Fin sizes.batch := ⟨0, batch⟩
    let h : Fin (sizes.keyHeads * sizes.group) := ⟨0, heads⟩
    let i : Fin sizes.queries := ⟨0, by omega⟩
    obtain ⟨address, at_, read⟩ := cells reached finished left holds b h i (show 0 < 128 by decide)
    have right := post sizes () input holds
      (((Causal.spec (𝕜 := ℝ) sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys).Layout.get rfl).outputs[1]'(show 1 < 2 by decide))
      (List.mem_filter.mpr ⟨List.getElem_mem _, rfl⟩)
    have top := causal_top input b h i (blind holds b i (show 0 < 128 by decide))
    refine not_top right (i := (⟨b, h, i, ()⟩ : (_ : Fin sizes.batch) × (_ : Fin (sizes.keyHeads * sizes.group)) ×
      (_ : Fin sizes.queries) × Unit)) ((congrArg (deref memory) (cell (memory := memory) b.val h.val i.val)).trans ?_) ?_
    · rw [← at_]
      exact read_zero read
    · exact (srcValue_upperExtendedReal _).trans (congrArg (fun y : WithTop ℝ => some (SrcValue.real (WithBot.some y))) top)

end

/-- A program that stores 0 for a query without a visible key does not meet the contract on any target. -/
theorem not_verified {build : Build} {privateBytes zeros : ℕ} {program : Program} {entry : ℕ}
    (wrong : Causal.StoresZero build privateBytes zeros program entry) (target : Target) :
    ¬(Causal.memSpec build privateBytes ℝ).Verified ℝ target program entry := by
  intro verified
  obtain ⟨L, before, pre⟩ := verified.satisfiable
  have starts := Contract.starts_launchState (firmware := .plain) entry before (fun _ => 0) pre.legal
  obtain ⟨⟨m, reached, finished⟩, each⟩ := (wrong.2 .plain L before pre).2 _ _ starts
  have meets := verified.correct .plain L before pre _ _ starts
  obtain ⟨_, -, correct⟩ := meets
  exact (each m reached finished _ m.leaves_global).2 (correct.result m reached finished).1

end AMDGPU.AITER.AttnFwdShared
