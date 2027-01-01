import AMDGPU.Symbolic.Replay.BwdFused950FirstSums
import AMDGPU.Symbolic.Replay.BwdFused950Second

/-!
What the second loop of the fused backward kernel of gfx950 adds up: after pass `p` the registers hold the part of `DQ`
from the first `64 * p` keys. Keys behind the end of the sequence add 0.
-/

noncomputable section

namespace AMDGPU.Symbolic.Replay.Loops950

open Finset Reconstruct.Numerics Gradients

set_option maxRecDepth 1000000

/-- The blocks of the tensors in pass `pass` of the second loop. -/
def blockIn₂ (pass y tag : ℕ) : ℕ := bif [tagK, tagV].contains tag then pass else y

/-- The gradient of the score of key `j` and query `i`, or 0 behind the last key. -/
def hiddenGradient (P : Problem) (j i : ℕ) : ℝ := if j < P.keys then P.gradient i j else 0
def hiddenSize (P : Problem) (j i : ℕ) : ℝ := if j < P.keys then P.size i j else 0

theorem hidden_le (P : Problem) (j i : ℕ) : |hiddenGradient P j i| ≤ hiddenSize P j i := by
  unfold hiddenGradient hiddenSize
  split
  · exact Problem.abs_gradient _ _
  · simp

/-- What the registers hold at the head of pass `pass`, in the workgroup of block `y` of queries. -/
structure Second (P : Problem) (y : ℕ) (envs : Fin 4 → Env) (pass : ℕ) : Prop where
  held : ∀ wave : Fin 4, HoldsRows P (fun _ => y) heldSecond (envs wave) wave
  numbers : ∀ wave : Fin 4, ∀ entry ∈ heldQueries wave, ∀ lane : Fin 64,
    F32.number? ((envs wave).regs.vgpr entry.1)[lane] = some (P.number entry.2.1 (64 * y + rightRow entry.2.2 lane))
  scale : ∀ wave, F32.number? ((envs wave).regs.sgpr 8) = some P.scale
  infinite : ∀ wave, ∀ lane : Fin 64, (maskOf ((envs wave).regs.sgpr 2) ((envs wave).regs.sgpr 3))[lane] = false
  inside : ∀ wave : Fin 4, ∀ lane : Fin 64, (maskOf ((envs wave).regs.sgpr 106) ((envs wave).regs.sgpr 107))[lane] =
    decide (64 * y + rightRow wave lane < P.queries)
  queries : ∀ wave : Fin 4, SumsAt (envs wave) wave [0, 16] (P.element 1) (fun j c => hiddenGradient P j (64 * y + c))
    (fun j c => hiddenSize P j (64 * y + c)) (fun c => 64 * y + c < P.queries) pass

theorem heldSecond_tags : ∀ entry ∈ heldSecond, (entry.2.1 = 0 ∨ entry.2.1 = 3) ∧ entry.2.2 < 32 := by decide
theorem heldQueries_tags (wave : Fin 4) : ∀ entry ∈ heldQueries wave, (entry.2.1 = 7 ∨ entry.2.1 = 8) ∧ entry.2.2 =
    wave := by
  simp [heldQueries, tagM, tagDelta]
theorem positions₂_small : ∀ entry ∈ positions tagS gradientNodes₂, entry.2.2 < 32 := by decide

theorem again₂_tabled : Tabled head₂Table [] again₂ again₂Tables blocks₂ where
  wf := (Timeline.run_formed again₂_ran).1
  shown := again₂_shown
  tags := by kernel_rfl
theorem between_tabled : Tabled middleTable betweenNames between betweenTables ownBlock where
  wf := (Timeline.run_formed between_ran).1
  shown := between_shown
  tags := by kernel_rfl
theorem queriesOnly_tabled : Tabled (fun wave => atLaunch wave) queriesNames queriesOnly queriesOnlyTables ownBlock
    where
  wf := (Timeline.run_formed queriesOnly_ran).1
  shown := queriesOnly_shown
  tags := by kernel_rfl

theorem again₂_checks : secondPlan.Checks again₂.1.regs.graph again₂.2 (tableAt again₂Tables) :=
  ⟨again₂_tabled.wf, secondPlan_tidy, again₂_tidy, again₂_tiles⟩
theorem between_checks : betweenPlan.Checks between.1.regs.graph between.2 (tableAt betweenTables) :=
  ⟨between_tabled.wf, betweenPlan_tidy, between_tidy, between_tiles⟩
theorem queriesOnly_checks : queriesPlan.Checks queriesOnly.1.regs.graph queriesOnly.2 (tableAt queriesOnlyTables) :=
  ⟨queriesOnly_tabled.wf, queriesPlan_tidy, queriesOnly_tidy, queriesOnly_tiles⟩

theorem secondPlan_named : secondPlan.weights.all (fun entry => entry.2.1.beq 9 || entry.2.1.beq 10) = true := by
    kernel_rfl
theorem secondPlan_apart : secondPlan.held.all (fun entry => entry.2.1.blt 9) = true := by kernel_rfl

section

variable {P : Problem} {y : ℕ} {envs : Fin 4 → Env} {atoms : Fin 4 → ℕ → Word} {interval : ℕ} {lds : ℕ → Memory}

/-- What the checks say of a run that leads to the second loop. -/
structure Enters (heads : Fin 4 → Heads) (names : List (Id × ℕ)) (run : SymPoint × List Event) (tables : List NodeTable)
    (plan : RunPlan) : Prop where
  tabled : Tabled heads names run tables ownBlock
  checks : plan.Checks run.1.regs.graph run.2 (tableAt tables)
  none : plan.held = [] ∧ plan.weights = []
  gives : ∀ wave : Fin 4, run.1.regs.gives (tableAt tables wave) plan.factors wave heldSecond = true
  queries : ∀ wave : Fin 4, run.1.regs.givesQueries (tableAt tables wave) (heldQueries wave) = true
  clears : ∀ wave : Fin 4, run.1.regs.clears (tableAt tables wave) (List.range 32) = true
  infinite : ∀ wave : Fin 4, run.1.regs.masksInfinite (tableAt tables wave) tagM (2, 3) = true
  inside : ∀ wave : Fin 4, run.1.regs.masksQueries (tableAt tables wave)
    ((heads wave).forms ⟨names, setting.short⟩ run.1.regs.graph) 17 179 wave (106, 107) = true
  scale : run.1.regs.keepsScalar 8 = true

theorem between_enters : Enters middleTable betweenNames between betweenTables betweenPlan :=
  ⟨between_tabled, between_checks, ⟨rfl, rfl⟩, between_gives, between_queries, between_clears, between_infinite,
    between_inside, between_scale⟩
theorem queriesOnly_enters : Enters (fun wave => atLaunch wave) queriesNames queriesOnly queriesOnlyTables
    queriesPlan :=
  ⟨queriesOnly_tabled, queriesOnly_checks, ⟨rfl, rfl⟩, queriesOnly_gives, queriesOnly_queries, queriesOnly_clears,
    queriesOnly_infinite, queriesOnly_inside, queriesOnly_scale⟩

theorem Second.start (range : P.InRange) (transpose : BlockTranspose (device .gfx950)) {heads : Fin 4 → Heads}
    {names : List (Id × ℕ)} {run : SymPoint × List Event} {tables : List NodeTable} {plan : RunPlan}
    (enters : Enters heads names run tables plan) (scale : ∀ wave, F32.number? ((envs wave).regs.sgpr 8) = some P.scale)
    (runs : RunsIn P heads names run envs atoms interval lds) (inBlocks : InBlocks atoms ownBlock fun _ => y) :
    Second P y (fun wave => run.1.after (envs wave)) 0 := by
  have right := runs.right enters.tabled
  have wf := enters.tabled.wf
  have sourced (tag : ℕ) (small : tag < 4) (wave : Fin 4) := runs.sourced (plan := plan) (seen := fun _ => True)
    (weight := 0) (gradient := 0) (size := 0) enters.tabled inBlocks (by rw [enters.none.2]; rfl)
    (fun wave entry listed => by rw [enters.none.1] at listed; cases listed) small wave
  have few := range.few
  have blockEq (wave : Fin 4) : (atoms wave 17).toNat = y := inBlocks.same wave 0
  have blockSmall : y ≤ 2 ^ 12 := inBlocks.few 0
  refine ⟨fun wave entry listed lane half two => ?_, fun wave entry listed lane => ?_, fun wave => ?_, fun wave lane
      => ?_,
    fun wave lane => ?_, fun wave => ?_⟩
  · obtain ⟨kind, -⟩ := heldSecond_tags entry listed
    have here := SymRegs.gives_sound wf (right wave) (enters.checks.tidy_supply wave rfl (.inr rfl)) transpose
        (enters.gives wave)
      (enters.checks.supplied transpose right runs.together (sourced entry.2.1 (by omega)) wave)
      (fun entry listed => (heldSecond_tags entry listed).2) entry listed rfl lane half two
    exact (PassRows.meaning_element (by omega)).mp here
  · obtain ⟨kind, -⟩ := heldQueries_tags wave entry listed
    exact SymRegs.givesQueries_sound wf (right wave) (enters.queries wave)
        (number := fun i => P.number entry.2.1 (64 * y + i))
      (runs.number enters.tabled inBlocks wave kind) entry listed rfl lane
  · rw [SymRegs.keepsScalar_sound wf enters.scale]
    exact scale wave
  · exact SymRegs.masksInfinite_sound wf (right wave) (enters.infinite wave)
      (fun entry listed same lane => ⟨_, runs.number enters.tabled inBlocks wave (.inl rfl) entry listed same lane⟩)
          lane
  · have here := SymRegs.masksQueries_sound wf (right wave) (runs.located wave).1 (enters.inside wave)
      (by rw [blockEq]; omega) (by rw [runs.queries]; omega) lane
    rw [blockEq, runs.queries] at here
    exact here
  · exact SumsAt.zero fun upper two r small lane => SymRegs.clears_sound wf (right wave) (enters.clears wave) _
      ((by decide : ∀ upper < 2, ∀ r < 16, [0, 16].getD upper 0 + r ∈ List.range 32) upper two r small) lane

variable (range : P.InRange) (accurate : Approximate (device .gfx950)) (aligned : AlignedDot (device .gfx950))
  (transpose : BlockTranspose (device .gfx950))

include range accurate aligned transpose in
theorem Second.step {pass : ℕ} (second : Second P y envs pass) (early : pass < 2048) (inGrid : y ≤ 2 ^ 12)
    (runs : RunsIn P head₂Table [] again₂ envs atoms interval lds) (atPass : ∀ wave, (atoms wave 241).toNat = pass)
    (atBlock : ∀ wave, (atoms wave 17).toNat = y) : Second P y (fun wave => again₂.1.after (envs wave)) (pass + 1) := by
  have right := runs.right again₂_tabled
  have wf := again₂_tabled.wf
  have inBlocks : InBlocks atoms blocks₂ (blockIn₂ pass y) := by
    refine ⟨fun wave tag => ?_, fun tag => ?_⟩
    · unfold blocks₂ blocksAt blockIn₂
      cases [tagK, tagV].contains tag
      · exact atBlock wave
      · exact atPass wave
    · unfold blockIn₂
      cases [tagK, tagV].contains tag
      · exact inGrid
      · exact early.le.trans (by norm_num)
  set rows := rowsIn P (blockIn₂ pass y) (fun c => 64 * y + c < P.queries) (fun _ _ => 0)
    (fun j c => hiddenGradient P (64 * pass + j) (64 * y + c)) (fun j c => hiddenSize P (64 * pass + j) (64 * y + c))
        with rows_eq
  have held (wave : Fin 4) : HoldsRows P (blockIn₂ pass y) secondPlan.held (envs wave) wave := by
    rw [secondPlan_held]
    intro entry listed lane half two
    have here := second.held wave entry listed lane half two
    have same : blockIn₂ pass y entry.2.1 = y := by
      rcases (heldSecond_tags entry listed).1 with zero | other
      · rw [zero]; rfl
      · rw [other]; rfl
    rw [same]
    exact here
  have elements (tag : ℕ) (small : tag < 4) (wave : Fin 4) : Sourced again₂.1.regs.graph (envs wave)
      (tableAt again₂Tables wave) secondPlan wave rows.meaning tag :=
    runs.sourced again₂_tabled inBlocks secondPlan_named held small wave
  have scores (wave : Fin 4) {position : ℕ} (small : position < 32) (lane : Fin 64) :=
    runs.dot (seen := rows.seen) (weight := rows.weight) (gradient := rows.gradient) (size := rows.size) again₂_tabled
        again₂_checks
      range transpose aligned (left := tagK) (right := tagQ) (by decide) (by decide) elements rfl scores₂_chained
          scores₂_cleared
      (both_halves (scores₂_fits_0 wave) (scores₂_fits_1 wave)) small lane
  have outputs (wave : Fin 4) {position : ℕ} (small : position < 32) (lane : Fin 64) :=
    runs.dot (seen := rows.seen) (weight := rows.weight) (gradient := rows.gradient) (size := rows.size) again₂_tabled
        again₂_checks
      range transpose aligned (left := tagV) (right := tagO) (by decide) (by decide) elements rfl outputs₂_chained
          outputs₂_cleared
      (both_halves (outputs₂_fits_0 wave) (outputs₂_fits_1 wave)) small lane
  have hold (wave : Fin 4) : (scoring₂ wave).Hold again₂.1.regs.graph (envs wave) (fun i => P.number 7 (64 * y + i))
      (fun i => P.number 8 (64 * y + i)) := {
    right := right wave
    never := fun pair found lane => by
      obtain rfl := Option.some.inj found
      exact second.infinite wave lane
    loads := fun entry listed lane =>
        ⟨fun same => runs.number again₂_tabled inBlocks wave (.inl rfl) entry listed same lane,
      fun same => runs.number again₂_tabled inBlocks wave (.inr rfl) entry listed same lane⟩
    held := fun entry listed lane => ⟨
      fun same => by
        have here := second.numbers wave entry listed lane
        rwa [show entry.2.1 = 7 from same] at here,
      fun same => by
        have here := second.numbers wave entry listed lane
        rwa [show entry.2.1 = 8 from same] at here⟩ }
  have few := range.few
  have gradients (wave : Fin 4) : Sourced again₂.1.regs.graph (envs wave) (tableAt again₂Tables wave) secondPlan wave
      rows.meaning 10 := by
    refine sourced_weights (by decide) again₂_tabled.tags secondPlan_apart fun entry listed same lane seen => ?_
    rw [secondPlan_weights] at listed
    have small := positions₂_small entry listed
    obtain ⟨weight, fits, bits, number, value⟩ := Graph.gradientFits_sound wf (hold wave)
      (List.all_eq_true.mp (again₂_gradients wave) entry listed) lane
    have masked := Graph.hiddenFits_sound wf (runs.located wave).1 (hold wave) fits lane
      ((second.inside wave lane).trans (decide_eq_true seen)) (by rw [atPass]; omega) (by rw [runs.keys]; omega)
      (by rw [runs.keys]; exact runs.multiple) (leftRow_small small lane)
    rw [atPass, runs.keys] at masked
    have score := scores wave small lane
    have output := outputs wave small lane
    rw [scoreSum_comm, scoreSize_comm] at score output
    rw [value]
    show Rounded _ (hiddenGradient P (64 * pass + leftRow entry.2.2 lane) (64 * y + rightRow wave lane))
      (hiddenSize P (64 * pass + leftRow entry.2.2 lane) (64 * y + rightRow wave lane))
    unfold hiddenGradient hiddenSize
    split at masked
    · rename_i below
      rw [ite_eq_left below, ite_eq_left below]
      exact range.gradient_rounded below (range.gradient_near below
        (range.weight_near accurate below (second.scale wave) score masked) output number)
    · rename_i above
      rw [ite_eq_right above, ite_eq_right above, masked]
      exact range.hidden_rounded output number
  have supplied {tag : ℕ}
      (sourced : ∀ wave : Fin 4, Sourced again₂.1.regs.graph (envs wave) (tableAt again₂Tables wave) secondPlan
      wave rows.meaning tag) (wave : Fin 4) := again₂_checks.supplied transpose right runs.together sourced wave
  have keeps (wave : Fin 4) := SymRegs.keeps_sound (env := envs wave) wf again₂_keeps
  have scalar (wave : Fin 4) {register : SReg} (listed : register ∈ [2, 3, 8, 106, 107]) :=
    SymRegs.keepsScalar_sound (env := envs wave) wf (List.all_eq_true.mp again₂_scalars register listed)
  refine ⟨fun wave entry listed lane half two => ?_, fun wave entry listed lane => ?_, fun wave => ?_, fun wave lane
      => ?_,
    fun wave lane => ?_, fun wave => ?_⟩
  · rw [keeps wave _ (List.mem_append_left _ (List.mem_map_of_mem listed))]
    exact second.held wave entry listed lane half two
  · rw [keeps wave _ (List.mem_append_right _ (by
      simp only [heldQueries, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> simp))]
    exact second.numbers wave entry listed lane
  · rw [scalar wave (by decide)]
    exact second.scale wave
  · rw [scalar wave (by decide), scalar wave (by decide)]
    exact second.infinite wave lane
  · rw [scalar wave (by decide), scalar wave (by decide)]
    exact second.inside wave lane
  · refine SumsAt.step (rows := rows) wave.isLt (again₂_checks.checked right wave) transpose
        (chainClose_of_aligned aligned)
      (left := tagK) (tag := tagS) (by decide) (by decide) rfl rfl
      querySums_chained querySums_adds (both_halves (querySums_fits_0 wave) (querySums_fits_1 wave)) (fun _ _ => rfl)
      (fun row column half means seen => means seen) (supplied (elements tagK (by decide)) wave)
          (supplied gradients wave)
      (fun tag _ i d => range.small tag _ d) (range.small 1) (fun i c _ => hidden_le P _ _)
      (fun i c _ => ?_) early (second.queries wave)
    unfold hiddenSize
    split
    · rename_i below
      exact (range.size_small below).trans (by norm_num)
    · positivity

end

end AMDGPU.Symbolic.Replay.Loops950
