import AMDGPU.AITER.BwdPreprocessLaunch
import AMDGPU.Reconstruct.Spacing

/-!
What a compiled `_bwd_preprocess` has to show of its own instructions, and the proof that this
implies `Correct`. A certificate supplies the instructions, the place of each reduced row in LDS and
register values. Interleavings, launch, frame and result are settled here for every target.
-/

namespace AMDGPU.AITER.BwdPreprocess.Common

open StraightLine Lowering Lowering.Contract Source

/-- Facts about one wave that runs `main` from a point where the arguments are loaded. -/
structure Compiled (target : Target) (words descriptor : List Nat) (entries : List (Option Step))
    (main : List Step) (rowOf : Nat → Nat) : Prop where
  abi : launchAbi descriptor 256 = .ok capturedAbi
  decoded : Decode.codeInMode target .standard words = .ok entries
  /-- Program counters, barrier intervals and register hazards from either entry. -/
  position : ∀ firmware, ∃ pc, Position.run (Decode.program entries)
    { pc := capturedAbi.firstPc 0 firmware } (before firmware ++ main) =
      some { pc, interval := 1, finished := true }
  executed : ∀ firmware, executed (Decode.program entries) words.length
    (capturedAbi.firstPc 0 firmware) = (before firmware ++ main).map (·.1)
  spaced : ∀ firmware, Instr.wellSpaced target ((before firmware ++ main).map (·.1)) = true
  ends : ∀ firmware, ((before firmware ++ main).map (·.1)).getLast? = some .endpgm
  /-- Every memory operation is valid under the plan. -/
  memory : ∀ {grid : Grid} {a : Args} {start : Machine grid.Group 8} {kernarg : BitVec 64}
    {g : grid.Group} {i : Fin 8} {x : Point}, Ready a kernarg start.global g i x →
    CapturedPre a grid kernarg start.global → ∀ n step, main[n]? = some step →
      MemoryValid (plan target rowOf a start) (access 256 a grid kernarg) g i
        (pointAt (plan target rowOf a start) g main x n) step
  /-- Some wave writes each byte of LDS before the barrier. -/
  shares : ∀ {grid : Grid} (a : Args) (start : Machine grid.Group 8) {kernarg : BitVec 64}
    (g : grid.Group) (byte : Nat), byte < 256 → ∃ i : Fin 8, ∀ x : Point,
      Ready a kernarg start.global g i x → ∃ n < main.length,
        (pointAt (plan target rowOf a start) g main x n).interval = 0 ∧
        (pointAt (plan target rowOf a start) g main x (n + 1)).interval = 1 ∧
        Plan.Covers (pointAt (plan target rowOf a start) g main x n).recent .lds byte
  /-- Wave 0 stores the active entries of its workgroup. -/
  stores : ∀ {grid : Grid} {a : Args} {start : Machine grid.Group 8} {kernarg : BitVec 64}
    {g : grid.Group} {x : Point}, Ready a kernarg start.global g 0 x →
    CapturedPre a grid kernarg start.global → ∀ t, a.Active t → groupOf t = g → ∀ byte,
      a.deltaAddress t ≤ byte → byte < a.deltaAddress t + 4 →
        Plan.Covers (pointAt (plan target rowOf a start) g main x main.length).issued .global byte

variable {target : Target} {words descriptor : List Nat} {entries : List (Option Step)}
  {main : List Step} {rowOf : Nat → Nat} {grid : Grid} {a : Args} {kernarg : BitVec 64}
  {start : Machine grid.Group 8} {firmware : Firmware}

/-- Every wave runs the prologue, if entered there, and then `main`. -/
noncomputable def path (target : Target) (main : List Step) (rowOf : Nat → Nat) (a : Args) (firmware : Firmware)
    (start : Machine grid.Group 8) : Plan.Path grid.Group 8 where
  point g i :=
    pointAt (plan target rowOf a start) g (before firmware ++ main) (launchPoint firmware start g i)
  length _ _ := (before firmware ++ main).length
  barriers _ := 1

/-- A point in `main`, seen from the launch. -/
theorem path_main (g : grid.Group) (i : Fin 8) (n : Nat) :
    (path target main rowOf a firmware start).point g i ((before firmware).length + n) =
      pointAt (plan target rowOf a start) g main (mainStart target rowOf a firmware start g i) n :=
  pointAt_append (plan target rowOf a start) g (before firmware) main (launchPoint firmware start g i) n

theorem steps_memory (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) (g : grid.Group) (i : Fin 8) (n : Nat)
    (step : Step) (found : (before firmware ++ main)[n]? = some step) :
    MemoryValid (plan target rowOf a start) (access 256 a grid kernarg) g i
      (pointAt (plan target rowOf a start) g (before firmware ++ main) (launchPoint firmware start g i) n)
      step := by
  have ready := main_ready (target := target) (rowOf := rowOf) starts pre g i
  by_cases early : n < (before firmware).length
  · rw [pointAt_append_left _ _ _ _ _ early.le]
    rw [List.getElem?_append_left early] at found
    cases firmware with
    | preloading => exact absurd early (Nat.not_lt_zero _)
    | plain =>
      have launch := launched starts g i
      exact prologue_memory (x := launchPoint .plain start g i) (n := n) (g := g) (i := i) pre
        launch.exec launch.kernarg_pointer found
  · rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at found
    have same := path_main (target := target) (main := main) (rowOf := rowOf) (a := a) (firmware := firmware)
      (start := start) g i
      (n - (before firmware).length)
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt early)] at same
    change MemoryValid _ _ _ _ ((path target main rowOf a firmware start).point g i n) step
    rw [same]
    exact compiled.memory ready pre _ _ found

theorem valid (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) :
    (plan target rowOf a start).Valid (Decode.program entries) (access 256 a grid kernarg) start
      (path target main rowOf a firmware start) := by
  obtain ⟨last, position⟩ := compiled.position firmware
  have run (g : grid.Group) (i : Fin 8) := run_sound (P := plan target rowOf a start) (g := g) (i := i)
    (x := launchPoint firmware start g i) position (steps_memory compiled starts pre g i)
  have final (g : grid.Group) (i : Fin 8) := (run g i).2
  have ready (g : grid.Group) (i : Fin 8) := main_ready (target := target) (rowOf := rowOf) starts pre g i
  exact {
    waves_start := fun g i => by
      have launch := launched starts g i
      have wave : ∀ w : Wave, w.pc = capturedAbi.firstPc 0 firmware → w.status = .running →
          w.vm = [] → w.lgkm = [] → w.flat = [] →
          w = { regs := w.regs, pc := capturedAbi.firstPc 0 firmware } := by
        rintro ⟨_, _, _, _, _, _⟩ rfl rfl rfl rfl rfl; rfl
      exact wave _ launch.pc launch.running launch.idle.1 launch.idle.2.1 launch.idle.2.2
    points_start := fun _ _ => rfl
    global_start := rfl
    lds_start := fun _ => rfl
    next := fun g i => (run g i).1
    finished := fun g i => congrArg Position.finished (final g i)
    barriers := fun g i => (congrArg Position.interval (final g i)).le
    stale_start := starts.coherent
    global_covered := fun byte _ => by
      by_cases written : Written a grid byte
      · obtain ⟨t, active, low, high⟩ := written
        refine .inr ⟨groupOf t, 0, ?_⟩
        have length : (path target main rowOf a firmware start).length (groupOf t) 0 =
            (before firmware).length + main.length := List.length_append
        rw [length, path_main]
        exact compiled.stores (ready _ 0) pre t active rfl byte low high
      · exact .inl (plan_unwritten written).2
    lds_covered := fun g interval lt byte => by
      have first : interval = 0 := Nat.lt_one_iff.mp lt
      subst first
      by_cases inside : byte < 256
      · obtain ⟨i, covers⟩ := compiled.shares a start (kernarg := kernarg) g byte inside
        obtain ⟨n, small, now, next, covered⟩ := covers _ (ready g i)
        refine .inr ⟨i, (before firmware).length + n, ?_, ?_, fun _ => ?_, ?_⟩
        · simp only [path, List.length_append]
          exact Nat.add_le_add_left small.le _
        · rw [path_main]; exact now
        · rw [Nat.add_assoc, path_main]; exact next
        · rw [path_main]; exact covered
      · refine .inl ?_
        show (plan target rowOf a start).ldsAt g 1 byte = _
        simp only [plan]
        rw [dite_eq_right inside] }

/-- The path of every wave holds the instructions of the list. -/
theorem lists (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) (g : grid.Group) (i : Fin 8) :
    (path target main rowOf a firmware start).Lists (Decode.program entries) g i
      ((before firmware ++ main).map (·.1)) := by
  obtain ⟨last, position⟩ := compiled.position firmware
  refine ⟨List.length_map _, fun n small => ?_⟩
  have small : n < (before firmware ++ main).length := by simpa using small
  have here := position_at (P := plan target rowOf a start) (g := g) (i := i)
    (x := launchPoint firmware start g i) position (steps_memory compiled starts pre g i) n
  have whole : (StraightLine.position (launchPoint firmware start g i)).run (Decode.program entries)
    (before firmware ++ main) = _ := position
  rw [← List.take_append_drop n (before firmware ++ main), Position.run_append, here,
    List.drop_eq_getElem_cons small, Option.bind_some, Position.run] at whole
  obtain ⟨_, step, -⟩ := Option.bind_eq_some_iff.mp whole
  unfold Position.step at step
  split at step
  case isFalse => cases step
  rename_i static
  have fetch : Decode.program entries ((path target main rowOf a firmware start).point g i n).pc =
    some (before firmware ++ main)[n] := static.2.1
  rw [fetch, List.getElem_map]
  rfl

theorem result (pre : CapturedPre a grid kernarg start.global) :
    IsResult target a grid start.global (plan target rowOf a start).globalEnd := by
  refine ⟨fun t active => ?_, fun byte unwritten => (plan_unwritten unwritten).2⟩
  rw [← rowValue_active target a start.global t active]
  exact read_of_bytes fun k lt => (plan_written pre active lt).2

/-- Wait states, no fault, no race, progress, termination, final values and frame, for either firmware
entry. -/
theorem Compiled.correct (compiled : Compiled target words descriptor entries main rowOf) :
    Correct target words descriptor capturedKernargs 8 256 := by
  refine ⟨entries, capturedAbi, compiled.decoded, compiled.abi, rfl, fun firmware => ?_⟩
  dsimp only
  rw [compiled.executed firmware]
  exact ⟨compiled.ends firmware, compiled.spaced firmware, fun _ _ _ _ starts pre =>
    ⟨_, _, ⟨fun g i => Plan.spacing_expected _ _ _ _ _ _ _ (valid compiled starts pre) g i _
      (lists compiled starts pre g i) _ (compiled.spaced firmware), (valid compiled starts pre).correct⟩,
      result pre⟩⟩

end AMDGPU.AITER.BwdPreprocess.Common
