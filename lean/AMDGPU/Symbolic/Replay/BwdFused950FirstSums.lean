import AMDGPU.Symbolic.MetaTheory.GradientRuns
import AMDGPU.Symbolic.Replay.BwdFused950First
import AMDGPU.Symbolic.Replay.BwdFused950Passes

/-!
What the first loop of the fused backward kernel of gfx950 adds up: after pass `p` the registers hold the parts of `DV`
and `DK` from the first `64 * p` queries.
-/

noncomputable section

namespace AMDGPU.Symbolic.Replay.Loops950

open Finset Reconstruct.Numerics Gradients

set_option maxRecDepth 1000000

/-! ### A run of a workgroup -/

/-- The four waves of a workgroup issue a run together. `atoms` are those of the address forms. -/
structure RunsIn (P : Problem) (heads : Fin 4 → Heads) (names : List (Id × ℕ)) (run : SymPoint × List Event)
    (envs : Fin 4 → Env) (atoms : Fin 4 → ℕ → Word) (first : ℕ) (lds : ℕ → Memory) : Prop where
  located : ∀ wave, Located (heads wave) names (atoms wave) (envs wave) run
  launch : ∀ wave, ∃ scalars global named, Separation.launchAtoms scalars global named = atoms wave
  tensors : ∀ wave, TensorsHold setting (atoms wave)
  memory : ∀ wave, P.InMemory setting (atoms wave) (envs wave).global
  together : Together run.1.regs.graph run.2 envs first lds
  queries : ∀ wave, (atoms wave 179).toNat = P.queries
  keys : ∀ wave, (atoms wave 180).toNat = P.keys
  multiple : P.keys % 16 = 0

/-- The tables of a run in numbers. -/
structure Tabled (heads : Fin 4 → Heads) (names : List (Id × ℕ)) (run : SymPoint × List Event) (tables : List NodeTable)
    (blocks : ℕ → ℕ) : Prop where
  wf : run.1.regs.graph.Wf
  shown : ∀ wave, shownAt tables heads names run blocks wave = true
  tags : (tables.all fun table => table.loads.all fun entry => entry.2.tensor.blt 9) = true

theorem tableAt_tags {tables : List NodeTable} (tags : (tables.all fun table => table.loads.all fun entry =>
    entry.2.tensor.blt 9) = true) (wave : Fin 4) : ∀ entry ∈ (tableAt tables wave).loads, entry.2.tensor < 9 := by
  intro entry listed
  unfold tableAt at listed
  rw [List.getD_eq_getElem?_getD] at listed
  cases found : tables[wave.val]? with
  | none => rw [found] at listed; cases listed
  | some table =>
    rw [found] at listed
    exact Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tags _ (List.mem_of_getElem? found)) entry listed)

section

variable {P : Problem} {heads : Fin 4 → Heads} {names : List (Id × ℕ)} {run : SymPoint × List Event}
    {envs : Fin 4 → Env}
  {atoms : Fin 4 → ℕ → Word} {first : ℕ} {lds : ℕ → Memory} {tables : List NodeTable} {blocks : ℕ → ℕ}

theorem RunsIn.right (runs : RunsIn P heads names run envs atoms first lds)
    (tabled : Tabled heads names run tables blocks)
    (wave : Fin 4) : (tableAt tables wave).Right run.1.regs.graph (envs wave) :=
  NodeTable.shown_right (runs.located wave).1 (tabled.shown wave)

/-- The rows of `tag` that a run loads belong to block `block tag`. -/
structure InBlocks (atoms : Fin 4 → ℕ → Word) (blocks block : ℕ → ℕ) : Prop where
  same : ∀ wave tag, (atoms wave (blocks tag)).toNat = block tag
  few : ∀ tag, block tag ≤ 2 ^ 12

variable {block : ℕ → ℕ}

theorem RunsIn.element (runs : RunsIn P heads names run envs atoms first lds)
    (tabled : Tabled heads names run tables blocks)
    (inBlocks : InBlocks atoms blocks block) (wave : Fin 4) {tag : ℕ} (small : tag < 4) :
    ∀ entry ∈ (tableAt tables wave).loads, entry.2.tensor = tag → ∀ lane : Fin 64, ∀ half < 2,
      IsCode (run.1.regs.graph.halfOf (envs wave) entry.1 lane half) (P.element tag
        (64 * block tag + Lanes.lane entry.2.digit lane)
            ((Lanes.lane entry.2.column lane + entry.2.delta) / 2 + half)) := by
  intro entry listed same lane half two
  subst same
  obtain ⟨scalars, global, named, eq⟩ := runs.launch wave
  have few := inBlocks.few entry.2.tensor
  have at_ := inBlocks.same wave entry.2.tensor
  have here := NodeTable.shown_element tabled.wf (runs.located wave).1 eq (runs.tensors wave) (tabled.shown wave)
    (runs.memory wave) listed small (by omega) lane two
  rwa [at_] at here

theorem RunsIn.number (runs : RunsIn P heads names run envs atoms first lds)
    (tabled : Tabled heads names run tables blocks)
    (inBlocks : InBlocks atoms blocks block) (wave : Fin 4) {tag : ℕ} (kind : tag = 7 ∨ tag = 8) :
    ∀ entry ∈ (tableAt tables wave).loads, entry.2.tensor = tag → ∀ lane : Fin 64,
      F32.number? (run.1.regs.graph.value (envs wave) entry.1 lane) = some (P.number tag
        (64 * block tag + (Lanes.lane entry.2.column lane + entry.2.delta) / 4)) := by
  intro entry listed same lane
  subst same
  obtain ⟨scalars, global, named, eq⟩ := runs.launch wave
  have few := inBlocks.few entry.2.tensor
  have at_ := inBlocks.same wave entry.2.tensor
  have here := NodeTable.shown_number tabled.wf (runs.located wave).1 eq (runs.tensors wave) (tabled.shown wave)
    (runs.memory wave) listed kind (by omega) lane
  rwa [at_] at here

/-- The registers of a run hold rows of the tensors. -/
def HoldsRows (P : Problem) (block : ℕ → ℕ) (held : List (VReg × ℕ × ℕ)) (env : Env) (wave : ℕ) : Prop :=
  ∀ entry ∈ held, ∀ lane : Fin 64, ∀ half < 2, IsCode (((env.regs.vgpr entry.1)[lane]).extractLsb' (16 * half) 16)
    (P.element entry.2.1 (64 * block entry.2.1 + rightRow wave lane)
      (16 * (entry.2.2 / 4) + 8 * (lane.val / 32) + 2 * (entry.2.2 % 4) + half))

/-- The rows of a pass. -/
def rowsIn (P : Problem) (block : ℕ → ℕ) (seen : ℕ → Prop) (weight gradient size : ℕ → ℕ → ℝ) : PassRows :=
  ⟨fun tag row => P.element tag (64 * block tag + row), seen, weight, gradient, size⟩

variable {seen : ℕ → Prop} {weight gradient size : ℕ → ℕ → ℝ} {plan : RunPlan}

theorem RunsIn.sourced (runs : RunsIn P heads names run envs atoms first lds)
    (tabled : Tabled heads names run tables blocks)
    (inBlocks : InBlocks atoms blocks block)
        (named : plan.weights.all (fun entry => entry.2.1.beq 9 || entry.2.1.beq 10) = true)
    (held : ∀ wave : Fin 4, HoldsRows P block plan.held (envs wave) wave) {tag : ℕ} (small : tag < 4) (wave : Fin 4) :
    Sourced run.1.regs.graph (envs wave) (tableAt tables wave) plan wave
        (rowsIn P block seen weight gradient size).meaning
      tag where
  loads entry listed same lane half two :=
    (PassRows.meaning_element (by omega)).mpr (runs.element tabled inBlocks wave small entry listed same lane half two)
  held entry listed same lane half two := by
    subst same
    exact (PassRows.meaning_element (by omega)).mpr (held wave entry listed lane half two)
  weights entry listed same := by
    have here := List.all_eq_true.mp named entry listed
    rw [Bool.or_eq_true] at here
    rcases here with nine | ten
    · have := Nat.eq_of_beq_eq_true nine
      omega
    · have := Nat.eq_of_beq_eq_true ten
      omega

/-- Weights and gradients come from no load and no held register. -/
theorem sourced_weights {means : Meaning} {tag : ℕ} (large : 9 ≤ tag) {G : Graph} {env : Env} {wave : Fin 4}
    (tags : (tables.all fun table => table.loads.all fun entry => entry.2.tensor.blt 9) = true)
    (held : plan.held.all (fun entry => entry.2.1.blt 9) = true)
    (weights : ∀ entry ∈ plan.weights, entry.2.1 = tag → ∀ lane : Fin 64,
      means tag (leftRow entry.2.2 lane) (rightRow wave lane) (F32.toBf16 .gfx950 (G.value env entry.1 lane))) :
    Sourced G env (tableAt tables wave) plan wave means tag where
  loads entry listed same := by
    have := tableAt_tags tags wave entry listed
    omega
  held entry listed same := by
    have := Nat.blt_eq.mp (List.all_eq_true.mp held entry listed)
    omega
  weights := weights

/-- A product of rows that starts from 0. -/
theorem RunsIn.dot (runs : RunsIn P heads names run envs atoms first lds)
    (tabled : Tabled heads names run tables blocks)
    (checks : plan.Checks run.1.regs.graph run.2 (tableAt tables)) (range : P.InRange)
    (transpose : BlockTranspose (device .gfx950)) (aligned : AlignedDot (device .gfx950)) {products : List Product}
    {left right : ℕ} (leftSmall : left < 4) (rightSmall : right < 4)
    (sourced : ∀ tag < 4, ∀ wave : Fin 4, Sourced run.1.regs.graph (envs wave) (tableAt tables wave) plan wave
      (rowsIn P block seen weight gradient size).meaning tag)
    (two : products.length = 2) (chained : products.all (·.chained run.1.regs.graph 8) = true)
    (cleared : products.all (·.cleared run.1.regs.graph) = true) {wave : Fin 4}
    (fits : ∀ group < 2, (products.getD group ⟨0, [], []⟩).fits run.1.regs.graph (tableAt tables wave) plan.factors
        wave 8
      (dotLeft left group) (dotRight right wave) = true) {position : ℕ} (small : position < 32) (lane : Fin 64) :
    Near (run.1.regs.graph.value (envs wave) (dotAt products position) lane)
      (scoreSum (P.element left (64 * block left + leftRow position lane))
          (P.element right (64 * block right + rightRow wave lane)))
      (scoreError (scoreSize (P.element left (64 * block left + leftRow position lane))
        (P.element right (64 * block right + rightRow wave lane)))) := by
  have right_ := runs.right tabled
  have listed : products.getD (position / 16) ⟨0, [], []⟩ ∈ products := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have near := Product.dot_near (rows := rowsIn P block seen weight gradient size) (checks.checked right_ wave)
      transpose aligned
    (by omega) (by omega) (by omega)
    (List.all_eq_true.mp chained _ listed) (Product.cleared_sound checks.wf (List.all_eq_true.mp cleared _ listed))
    (fits (position / 16) (by omega)) (checks.supplied transpose right_ runs.together (sourced left leftSmall) wave)
    (checks.supplied transpose right_ runs.together (sourced right rightSmall) wave)
        (fun tag _ i d => range.small tag _ d)
    (r := position % 16) (Nat.mod_lt _ (by decide)) lane
  rw [show 16 * (position / 16) + position % 16 = position by omega] at near
  exact near

end

/-! ### The first loop -/

/-- The blocks of the tensors in pass `pass` of the first loop. -/
def blockIn₁ (pass y tag : ℕ) : ℕ := bif [tagQ, tagO, tagM, tagDelta].contains tag then pass else y

/-- What the registers hold at the head of pass `pass`, in the workgroup of block `y` of keys. -/
structure First (P : Problem) (y : ℕ) (envs : Fin 4 → Env) (pass : ℕ) : Prop where
  held : ∀ wave : Fin 4, HoldsRows P (fun _ => y) heldFirst (envs wave) wave
  scale : ∀ wave, F32.number? ((envs wave).regs.sgpr 8) = some P.scale
  values : ∀ wave : Fin 4, SumsAt (envs wave) wave [34, 50] (P.element 3) (fun i c => P.weight i (64 * y + c))
    (fun i c => P.weight i (64 * y + c)) (fun c => 64 * y + c < P.keys) pass
  keys : ∀ wave : Fin 4, SumsAt (envs wave) wave [18, 2] (P.element 0) (fun i c => P.gradient i (64 * y + c))
    (fun i c => P.size i (64 * y + c)) (fun c => 64 * y + c < P.keys) pass

theorem heldFirst_tags : ∀ entry ∈ heldFirst, (entry.2.1 = 1 ∨ entry.2.1 = 2) ∧ entry.2.2 < 32 := by decide

theorem again₁_tabled : Tabled head₁Table [] again₁ again₁Tables blocks₁ where
  wf := (Timeline.run_formed again₁_ran).1
  shown := again₁_shown
  tags := by kernel_rfl

theorem enter_tabled : Tabled (fun wave => atLaunch wave) enterNames enter enterTables ownBlock where
  wf := (Timeline.run_formed enter_ran).1
  shown := enter_shown
  tags := by kernel_rfl

theorem again₁_checks : firstPlan.Checks again₁.1.regs.graph again₁.2 (tableAt again₁Tables) :=
  ⟨again₁_tabled.wf, firstPlan_tidy, again₁_tidy, again₁_tiles⟩
theorem enter_checks : enterPlan.Checks enter.1.regs.graph enter.2 (tableAt enterTables) :=
  ⟨enter_tabled.wf, enterPlan_tidy, enter_tidy, enter_tiles⟩

theorem firstPlan_named : firstPlan.weights.all (fun entry => entry.2.1.beq 9 || entry.2.1.beq 10) = true := by
    kernel_rfl
theorem firstPlan_apart : firstPlan.held.all (fun entry => entry.2.1.blt 9) = true := by kernel_rfl
theorem enterPlan_named : enterPlan.weights.all (fun entry => entry.2.1.beq 9 || entry.2.1.beq 10) = true := by
    kernel_rfl
theorem positions_small : ∀ entry ∈ positions tagP weightNodes ++ positions tagS gradientNodes₁, entry.2.2 < 32 := by
    decide
theorem weights_tag : ∀ entry ∈ positions tagP weightNodes, entry.2.1 = 9 := by decide
theorem gradients_tag : ∀ entry ∈ positions tagS gradientNodes₁, entry.2.1 = 10 := by decide

/-- A check for both halves of the columns. -/
theorem both_halves {P : ℕ → Prop} (zero : P 0) (one : P 1) : ∀ upper < 2, P upper
  | 0, _ => zero
  | 1, _ => one

section

variable {P : Problem} {y : ℕ} {envs : Fin 4 → Env} {atoms : Fin 4 → ℕ → Word} {interval : ℕ} {lds : ℕ → Memory}
  (range : P.InRange) (accurate : Approximate (device .gfx950)) (aligned : AlignedDot (device .gfx950))
  (transpose : BlockTranspose (device .gfx950))

include range transpose in
theorem First.start (scale : ∀ wave, F32.number? ((envs wave).regs.sgpr 8) = some P.scale)
    (runs : RunsIn P (fun wave => atLaunch wave) enterNames enter envs atoms interval lds)
    (inBlocks : InBlocks atoms ownBlock fun _ => y) : First P y (fun wave => enter.1.after (envs wave)) 0 := by
  have right := runs.right enter_tabled
  have wf := enter_tabled.wf
  have sourced (tag : ℕ) (small : tag < 4) (wave : Fin 4) := runs.sourced (plan := enterPlan) (seen := fun _ => True)
    (weight := 0) (gradient := 0) (size := 0) enter_tabled inBlocks enterPlan_named
    (fun wave entry listed => by rw [enterPlan_held] at listed; cases listed) small wave
  have clear (wave : Fin 4) := SymRegs.clears_sound wf (right wave) (enter_clears wave)
  have zero {first : List VReg} (inside : ∀ upper < 2, ∀ r < 16, first.getD upper 0 + r ∈ sumRegisters₁) (wave : Fin 4)
      {x w z : ℕ → ℕ → ℝ} {seen : ℕ → Prop} : SumsAt (enter.1.after (envs wave)) wave first x w z seen 0 :=
    SumsAt.zero fun upper two r small lane => clear wave _ (inside upper two r small) lane
  refine ⟨fun wave entry listed lane half two => ?_, fun wave => ?_, fun wave => zero (first := [34, 50]) (by decide)
      wave,
    fun wave => zero (first := [18, 2]) (by decide) wave⟩
  · obtain ⟨kind, -⟩ := heldFirst_tags entry listed
    have small : entry.2.1 < 4 := by omega
    have here := SymRegs.gives_sound wf (right wave) (enter_checks.tidy_supply wave rfl (.inr rfl)) transpose
        (enter_gives wave)
      (enter_checks.supplied transpose right runs.together (sourced entry.2.1 small) wave)
      (fun entry listed => (heldFirst_tags entry listed).2) entry listed rfl lane half two
    exact (PassRows.meaning_element (by omega)).mp here
  · rw [SymRegs.keepsScalar_sound wf enter_scale]
    exact scale wave

include range accurate aligned transpose in
theorem First.step {pass : ℕ} (first : First P y envs pass) (early : pass < 2048) (inGrid : y ≤ 2 ^ 12)
    (runs : RunsIn P head₁Table [] again₁ envs atoms interval lds) (atPass : ∀ wave, (atoms wave 240).toNat = pass)
    (atBlock : ∀ wave, (atoms wave 17).toNat = y) : First P y (fun wave => again₁.1.after (envs wave)) (pass + 1) := by
  have right := runs.right again₁_tabled
  have wf := again₁_tabled.wf
  have inBlocks : InBlocks atoms blocks₁ (blockIn₁ pass y) := by
    refine ⟨fun wave tag => ?_, fun tag => ?_⟩
    · unfold blocks₁ blocksAt blockIn₁
      cases [tagQ, tagO, tagM, tagDelta].contains tag
      · exact atBlock wave
      · exact atPass wave
    · unfold blockIn₁
      cases [tagQ, tagO, tagM, tagDelta].contains tag
      · exact inGrid
      · exact early.le.trans (by norm_num)
  set rows := rowsIn P (blockIn₁ pass y) (fun c => 64 * y + c < P.keys)
      (fun i c => P.weight (64 * pass + i) (64 * y + c))
    (fun i c => P.gradient (64 * pass + i) (64 * y + c)) (fun i c => P.size (64 * pass + i) (64 * y + c)) with rows_eq
  have held (wave : Fin 4) : HoldsRows P (blockIn₁ pass y) firstPlan.held (envs wave) wave := by
    rw [firstPlan_held]
    intro entry listed lane half two
    have here := first.held wave entry listed lane half two
    have same : blockIn₁ pass y entry.2.1 = y := by
      rcases (heldFirst_tags entry listed).1 with one | other
      · rw [one]; rfl
      · rw [other]; rfl
    rw [same]
    exact here
  have elements (tag : ℕ) (small : tag < 4) (wave : Fin 4) : Sourced again₁.1.regs.graph (envs wave)
      (tableAt again₁Tables wave) firstPlan wave rows.meaning tag :=
    runs.sourced again₁_tabled inBlocks firstPlan_named held small wave
  have scores (wave : Fin 4) {position : ℕ} (small : position < 32) (lane : Fin 64) :=
    runs.dot (seen := rows.seen) (weight := rows.weight) (gradient := rows.gradient) (size := rows.size) again₁_tabled
        again₁_checks
      range transpose aligned (left := tagQ) (right := tagK) (by decide) (by decide) elements rfl scores₁_chained
          scores₁_cleared
      (both_halves (scores₁_fits_0 wave) (scores₁_fits_1 wave)) small lane
  have outputs (wave : Fin 4) {position : ℕ} (small : position < 32) (lane : Fin 64) :=
    runs.dot (seen := rows.seen) (weight := rows.weight) (gradient := rows.gradient) (size := rows.size) again₁_tabled
        again₁_checks
      range transpose aligned (left := tagO) (right := tagV) (by decide) (by decide) elements rfl outputs₁_chained
          outputs₁_cleared
      (both_halves (outputs₁_fits_0 wave) (outputs₁_fits_1 wave)) small lane
  have hold (wave : Fin 4) : (scoring₁ wave).Hold again₁.1.regs.graph (envs wave) (fun i => P.number 7 (64 * pass + i))
      (fun i => P.number 8 (64 * pass + i)) := {
    right := right wave
    never := fun _ none => by cases none
    loads := fun entry listed lane =>
        ⟨fun same => runs.number again₁_tabled inBlocks wave (.inl rfl) entry listed same lane,
      fun same => runs.number again₁_tabled inBlocks wave (.inr rfl) entry listed same lane⟩
    held := fun _ none => by cases none }
  have weighted (wave : Fin 4) {position : ℕ} (small : position < 32) (lane : Fin 64) {id : Id}
      (fits : weightAt₁ wave position id = true) (seen : 64 * y + rightRow wave lane < P.keys) :
      Near (again₁.1.regs.graph.value (envs wave) id lane)
          (P.weight (64 * pass + leftRow position lane) (64 * y + rightRow wave lane))
        (12 / 1000 * P.weight (64 * pass + leftRow position lane) (64 * y + rightRow wave lane) + 2 ^ (-126 : ℤ)) :=
    range.weight_near accurate seen (first.scale wave) (scores wave small lane)
        (Graph.weightFits_sound wf (hold wave) fits lane)
  have weights (wave : Fin 4) : Sourced again₁.1.regs.graph (envs wave) (tableAt again₁Tables wave) firstPlan wave
      rows.meaning 9 := by
    refine sourced_weights (by decide) again₁_tabled.tags firstPlan_apart fun entry listed same lane seen => ?_
    rw [firstPlan_weights] at listed
    have small := positions_small entry listed
    rcases List.mem_append.mp listed with mine | other
    · exact range.weight_rounded seen
          (weighted wave small lane (List.all_eq_true.mp (again₁_weights wave) entry mine) seen)
    · have := gradients_tag entry other
      omega
  have gradients (wave : Fin 4) : Sourced again₁.1.regs.graph (envs wave) (tableAt again₁Tables wave) firstPlan wave
      rows.meaning 10 := by
    refine sourced_weights (by decide) again₁_tabled.tags firstPlan_apart fun entry listed same lane seen => ?_
    rw [firstPlan_weights] at listed
    have small := positions_small entry listed
    rcases List.mem_append.mp listed with other | mine
    · have := weights_tag entry other
      omega
    · obtain ⟨weight, fits, bits, number, value⟩ := Graph.gradientFits_sound wf (hold wave)
        (List.all_eq_true.mp (again₁_gradients wave) entry mine) lane
      rw [value]
      exact range.gradient_rounded seen
          (range.gradient_near seen (weighted wave small lane fits seen) (outputs wave small lane) number)
  have supplied {tag : ℕ}
      (sourced : ∀ wave : Fin 4, Sourced again₁.1.regs.graph (envs wave) (tableAt again₁Tables wave) firstPlan
      wave rows.meaning tag) (wave : Fin 4) := again₁_checks.supplied transpose right runs.together sourced wave
  have checked := again₁_checks.checked right
  have close := chainClose_of_aligned aligned
  have keeps (wave : Fin 4) := SymRegs.keeps_sound (env := envs wave) wf again₁_keeps
  refine ⟨fun wave entry listed lane half two => ?_, fun wave => ?_, fun wave => ?_, fun wave => ?_⟩
  · rw [keeps wave _ (List.mem_map_of_mem listed)]
    exact first.held wave entry listed lane half two
  · rw [SymRegs.keepsScalar_sound wf again₁_scale]
    exact first.scale wave
  · refine SumsAt.step (rows := rows) wave.isLt (checked wave) transpose close (left := tagO) (tag := tagP)
        (by decide) (by decide) rfl rfl
      valueSums_chained valueSums_adds (both_halves (valueSums_fits_0 wave) (valueSums_fits_1 wave)) (fun _ _ => rfl)
      (fun row column half means seen => means seen) (supplied (elements tagO (by decide)) wave) (supplied weights wave)
      (fun tag _ i d => range.small tag _ d) (range.small 3) (fun i c _ => (abs_of_nonneg (Problem.weight_pos _ _)).le)
      (fun i c seen => (range.weight _ _ seen).trans (by norm_num)) early (first.values wave)
  · refine SumsAt.step (rows := rows) wave.isLt (checked wave) transpose close (left := tagQ) (tag := tagS)
        (by decide) (by decide) rfl rfl
      keySums_chained keySums_adds (both_halves (keySums_fits_0 wave) (keySums_fits_1 wave)) (fun _ _ => rfl)
      (fun row column half means seen => means seen) (supplied (elements tagQ (by decide)) wave)
          (supplied gradients wave)
      (fun tag _ i d => range.small tag _ d) (range.small 0) (fun i c _ => Problem.abs_gradient _ _)
      (fun i c seen => (range.size_small seen).trans (by norm_num)) early (first.keys wave)

end

end AMDGPU.Symbolic.Replay.Loops950
