import AMDGPU.AITER.AttnFwdShared.Entry
import AMDGPU.Symbolic.MetaTheory.LoadedEntry

/-!
What holds whatever word remains where two lanes of a wave store the same log-sum-exp to one address of LDS. Faults,
races, termination and the frame need no fact about the calculated values, and so none about the device.
-/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd

set_option maxRecDepth 1000000

/-- In every tile no two stores of an interval name the same word of LDS. -/
def Object.StoresOnce (object : Object) : Prop :=
  ∀ tile < (object.queries + 127) / 128, ((object.run tile).tables tile).onceOk (object.run tile).events = true

variable {object : Object} {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
  {launch : Launch L.Group 4}

section

variable (facts : object.Facts) (once : object.StoresOnce)
  (launched : Launched L before object.queries object.keys B input)
  (place : Placement L before object.share object.queries object.keys object.divide B)
  (ready : Prepared object L before launch)

include facts launched ready

include once in
theorem histories (g : L.Group) {access : Access} (size : access.ldsBytes = 32768) :
    ((object.runOf g).tables g.2.1).Histories (object.runOf g).graph (object.runOf g).events launch access g := by
  have run := runs_facts facts launched g
  obtain ⟨bounds, time⟩ := run.ends.time
  exact LdsTables.check_histories run.ends.wf time run.lds (once _ (lt_of_lt_of_eq g.2.1.isLt launched.gridY)) launch
    size fun lds i => bare_holds (ready.under g lds i)

include once place in
theorem mixed_facts : MixedGroupFacts launch (object.spec.access ℝ L before) (fun g => (object.runOf g).graph)
    fun g => (object.runOf g).events where
  words g := (histories facts once launched ready g (access := object.spec.access ℝ L before) rfl).words
  owner g := (histories facts once launched ready g (access := object.spec.access ℝ L before) rfl).owner
  once g := (histories facts once launched ready g (access := object.spec.access ℝ L before) rfl).once
  oneGlobal c := oneGlobal facts launched place ready (history := c.1)
  safe c g i := safe_of_covered facts launched place ready g i
    ((histories facts once launched ready g (access := object.spec.access ℝ L before) rfl).safe (c.1 g) _ rfl i)
  waited g pc interval older ops member := by
    have kind := List.all_eq_true.mp (runs_facts facts launched g).classified _ member
    simp [LdsTables.covers, Run.argumentOk, Run.loadOk, Run.storeOk, Run.outputIs, Run.sumIs, Run.isDecided] at kind

end

theorem prologue_arguments_load : Checked.loadsArguments 64 14 168 prologue.1 prologue.2 = true := by kernel_rfl

/-- From every launch state, on both firmwares and in every interleaving, the kernel has its wait states, is free of
faults and races, ends in a bounded number of steps and leaves a memory with every property that what its workgroups
store has under each history of LDS. -/
theorem Object.meets_result (facts : object.Facts) (once : object.StoresOnce) {firmware : Firmware} {L : Dispatch}
    {before : Memory} (pre : object.spec.pre ℝ L before) {waves : ℕ} (start : Machine L.Group waves)
    (starts : L.Starts abi firmware 0 before start) {result : Memory → Prop}
    (kept : ∀ {B : ℕ} {input : Input object.share object.queries object.keys B} {launch : Launch L.Group 4}
      {history : L.Group → ℕ → Memory}, Launched L before object.queries object.keys B input →
      Placement L before object.share object.queries object.keys object.divide B → Prepared object L before launch →
      result (landed (object.storesUnder launch history).global launch.global)) :
    start.Meets object.target (Decode.program object.entries) (object.spec.access ℝ L before) (fun _ => False) result := by
  obtain ⟨B, input, holds⟩ := launch_of_pre pre
  have launched := AttnFwdShared.launched holds
  have place := placement pre holds
  obtain rfl : waves = 4 := by
    rw [starts.count, Dispatch.waves, place.groupSize]
    rfl
  have wave := starts.wave
  have enters : ∃ launch : Launch L.Group 4, Prepared object L before launch ∧ start.global = launch.global ∧
      start.lds = launch.lds ∧ ∀ c : GroupHistory launch (fun g => (object.runOf g).graph) fun g => (object.runOf g).events,
        EnteredWith (groupHistoryPlan launch (fun g => (object.runOf g).graph) (fun g => (object.runOf g).events) c.1) mixedCells
          (Decode.program object.entries) (object.spec.access ℝ L before) start launch 64 known 100 := by
    cases firmware
    · have fresh (g : L.Group) (i : Fin 4) := fresh_of place (wave g i)
      have ready := plain_prepared place starts.global wave
      refine ⟨_, ready, rfl, rfl, fun c => Checked.loaded_enters facts.code_of facts.entry prologue_arguments_load
        (fun g i => ?_) (fun g i => ⟨(fresh g i).base, ?_, place.readKernarg⟩) (fun g i => (fresh g i).exec) rfl
        (fun g => (c.2 g).start) fun g byte inside => ?_⟩
      · have pc : (start.wave g i).pc = 0 := (wave g i).fresh.1
        exact pc ▸ wave_fresh (wave g i)
      · have := place.legal.aligned
        change L.kernargBase % 8 = 0 at this
        omega
      · have free := kernarg_unwritten facts launched place ready (history := c.1) inside
        exact ⟨writer_free free, landed_frame _ free⟩
    · refine ⟨_, preloading_prepared place starts.global wave, rfl, rfl, fun c => Checked.preloaded_enters (fun g i => ?_)
        (fun g i => (fresh_of place (wave g i)).exec) 100⟩
      have pc : (start.wave g i).pc = 64 := (wave g i).fresh.1
      exact pc ▸ wave_fresh (wave g i)
  obtain ⟨launch, ready, global, lds, enter⟩ := enters
  have mixed := mixed_facts facts once launched place ready
  have ends (g : L.Group) := (runs_facts facts launched g).ends
  obtain ⟨steps, path, short, family⟩ := mixed_group_choices (last := fun g => (object.runOf g).last)
    facts.code_of ends mixed global lds starts.coherent enter
  have : Nonempty (GroupHistory launch (fun g => (object.runOf g).graph) fun g => (object.runOf g).events) :=
    group_history_nonempty (fun g => (ends g).wf) (fun g => (ends g).time) mixed.words
  obtain ⟨length, outside, unspaced⟩ := facts.spaced
  refine Machine.meets_plans_expected _ _ _ _ _ _ _ _ _ _ _ _ _ _ outside unspaced short family (fun _ _ => rfl)
    (fun _ _ _ _ _ joint => nomatch joint) fun c => kept launched place ready (history := c.1)

/-- The kernel changes only bytes of the outputs. -/
theorem Object.meets_frame (facts : object.Facts) (once : object.StoresOnce) {firmware : Firmware} {L : Dispatch}
    {before : Memory} (pre : object.spec.pre ℝ L before) {waves : ℕ} (start : Machine L.Group waves)
    (starts : L.Starts abi firmware 0 before start) :
    start.Meets object.target (Decode.program object.entries) (object.spec.access ℝ L before) (fun _ => False)
      (object.spec.frame ℝ L before) :=
  object.meets_result facts once pre start starts fun launched place ready => frame_kept facts launched place ready

section

variable (facts : object.Facts) (once : object.StoresOnce) {firmware : Firmware} (pre : object.spec.pre ℝ L before)
  {waves : ℕ} {start : Machine L.Group waves} (starts : L.Starts abi firmware 0 before start)

include facts once pre starts

theorem Object.data_race_free : ∀ m, Machine.Reachable (Decode.program object.entries) start m → ¬m.Race :=
  fun m reached => ((Machine.meets_expected _ _ _ _ _ _ _ _ _ (object.meets_frame facts once pre start starts)).2.2 m
    reached).2.2.1 (fun _ => id) fun _ _ _ => id

theorem Object.fault_free : ∀ m, Machine.Reachable (Decode.program object.entries) start m →
    ∀ g i, ¬(m.wave g i).Faulty (Decode.program object.entries) (object.spec.access ℝ L before) :=
  fun m reached => ((Machine.meets_expected _ _ _ _ _ _ _ _ _ (object.meets_frame facts once pre start starts)).2.2 m
    reached).1

/-- Every execution has at most `bound` steps, and one that has not ended can take another. -/
theorem Object.terminates : ∃ bound, (∀ (run : ℕ → Machine L.Group waves) (steps : ℕ), run 0 = start →
      (∀ k < steps, (run k).Step (Decode.program object.entries) (run (k + 1))) → steps ≤ bound) ∧
    ∀ m, Machine.Reachable (Decode.program object.entries) start m → ¬m.Finished →
      ∃ m', m.Step (Decode.program object.entries) m' := by
  obtain ⟨bound, -, correct⟩ := object.meets_frame facts once pre start starts
  exact ⟨bound, correct.terminates, correct.progress⟩

theorem Object.frame : ∀ m, Machine.Reachable (Decode.program object.entries) start m → m.Finished →
    ∀ memory, m.Leaves memory → object.spec.frame ℝ L before memory := by
  obtain ⟨_, -, correct⟩ := object.meets_frame facts once pre start starts
  exact correct.leaves

end

end AMDGPU.AITER.AttnFwdShared
