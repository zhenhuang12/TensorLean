import AMDGPU.AITER.BwdPreprocessLaunch
import AMDGPU.Reconstruct.Outcome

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
  /-- The wait states hold between all instructions of the code, whatever path is taken. -/
  unspaced : Instr.unspaced target (Decode.program entries) entries.length = []
  ends : ∀ firmware, ((before firmware ++ main).map (·.1)).getLast? = some .endpgm
  /-- Every memory operation is valid under the plan. -/
  memory : ∀ {grid : Grid} {a : Args} {start : Machine grid.Group 8} {kernarg : BitVec 64}
    {held : Row grid → Word} {g : grid.Group} {i : Fin 8} {x : Point}, Ready a kernarg start.global g i x →
    CapturedPre a grid kernarg start.global → ∀ n step, main[n]? = some step →
      MemoryValidWith (plan held rowOf a start) mixedRows (access 256 a grid kernarg) g i
        (pointAt (plan held rowOf a start) g main x n) step
  /-- A store to LDS gives each row a word with its number, before the barrier. -/
  stored : ∀ {grid : Grid} {a : Args} {start : Machine grid.Group 8} {kernarg : BitVec 64}
    {held : Row grid → Word} {g : grid.Group} {i : Fin 8} {x : Point},
    Ready a kernarg start.global g i x → CapturedPre a grid kernarg start.global →
    ∀ n step, main[n]? = some step → storesLds step.1 = true → ∀ queue op,
      let y := pointAt (plan held rowOf a start) g main x n
      step.1.effect y.regs (y.pc + step.2) = .memory queue op →
        RowsStored target rowOf a start.global g y.interval op
  /-- Only one instruction stores to LDS. -/
  once : ∀ firmware, ∀ n < (before firmware ++ main).length,
    ((before firmware ++ main)[n]?.any fun step => storesLds step.1) = true →
      ((before firmware ++ main).take n).all (fun step => step.1.straight && !storesLds step.1) = true
  straight : main.all (·.1.straight) = true
  /-- Every row has its own word. -/
  sameRow : ∀ byte < 256, ∀ other < 256, byte / 4 = other / 4 → rowOf byte % 64 = rowOf other % 64
  apart : ∀ byte < 256, ∀ other < 256, rowOf byte % 64 = rowOf other % 64 → byte / 4 = other / 4
  /-- Some wave writes each byte of LDS before the barrier. -/
  shares : ∀ {grid : Grid} (a : Args) (start : Machine grid.Group 8) {kernarg : BitVec 64}
    (held : Row grid → Word)
    (g : grid.Group) (byte : Nat), byte < 256 → ∃ i : Fin 8, ∀ x : Point,
      Ready a kernarg start.global g i x → ∃ n < main.length,
        (pointAt (plan held rowOf a start) g main x n).interval = 0 ∧
        (pointAt (plan held rowOf a start) g main x (n + 1)).interval = 1 ∧
        Plan.Covers (pointAt (plan held rowOf a start) g main x n).recent .lds byte
  /-- Wave 0 stores the active entries of its workgroup. -/
  stores : ∀ {grid : Grid} {a : Args} {start : Machine grid.Group 8} {kernarg : BitVec 64}
    {held : Row grid → Word} {g : grid.Group} {x : Point}, Ready a kernarg start.global g 0 x →
    CapturedPre a grid kernarg start.global → ∀ t, a.Active t → groupOf t = g → ∀ byte,
      a.deltaAddress t ≤ byte → byte < a.deltaAddress t + 4 →
        Plan.Covers (pointAt (plan held rowOf a start) g main x main.length).issued .global byte

variable {target : Target} {words descriptor : List Nat} {entries : List (Option Step)}
  {main : List Step} {rowOf : Nat → Nat} {grid : Grid} {a : Args} {kernarg : BitVec 64}
  {start : Machine grid.Group 8} {firmware : Firmware} {held : Row grid → Word}

/-- An instruction that changes the barrier interval finds no operation outstanding. -/
theorem step_settled {Group : Type} {waves : Nat} {P : Plan Group waves} {g : Group} {program : Program} {x : Point}
    {step : Step} {s : Position} (h : (position x).step program step = some s) (changed : s.interval ≠ x.interval) :
    x.vm = [] ∧ x.lgkm = [] := by
  obtain ⟨instr, size⟩ := step
  unfold Position.step at h
  split at h
  case isFalse => cases h
  cases instr with
  | barrier =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i idle
    simpa [position] using idle
  | _ => cases h; exact absurd rfl changed

theorem run_settled {Group : Type} {waves : Nat} {P : Plan Group waves} {C : Cells Group waves} {program : Program}
    {access : Access} {g : Group} {i : Fin waves} {steps : List Step} {x : Point} {s : Position}
    (h : (position x).run program steps = some s)
    (memory : ∀ n step, steps[n]? = some step → MemoryValidWith P C access g i (pointAt P g steps x n) step) :
    ∀ n < steps.length, (pointAt P g steps x (n + 1)).interval ≠ (pointAt P g steps x n).interval →
      (pointAt P g steps x n).carried = [] := by
  induction steps generalizing x with
  | nil => exact fun _ less => absurd less (Nat.not_lt_zero _)
  | cons first rest ih =>
    simp only [Position.run] at h
    obtain ⟨s', one, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, same⟩ := step_sound_with one (memory 0 first rfl)
    intro n less changed
    cases n with
    | zero =>
      have ⟨vm, lgkm⟩ := step_settled (P := P) (g := g) one (same ▸ changed)
      change x.carried = []
      simp [Point.carried, vm, lgkm]
    | succ n =>
      rw [← same] at more
      exact ih more (fun n step found => memory (n + 1) step (by simpa using found)) n (by simpa using less) changed

/-- Every wave runs the prologue, if entered there, and then `main`. -/
noncomputable def path (held : Row grid → Word) (main : List Step) (rowOf : Nat → Nat) (a : Args) (firmware : Firmware)
    (start : Machine grid.Group 8) : Plan.Path grid.Group 8 where
  point g i :=
    pointAt (plan held rowOf a start) g (before firmware ++ main) (launchPoint firmware start g i)
  length _ _ := (before firmware ++ main).length
  barriers _ := 1

/-- A point in `main`, seen from the launch. -/
theorem path_main (g : grid.Group) (i : Fin 8) (n : Nat) :
    (path held main rowOf a firmware start).point g i ((before firmware).length + n) =
      pointAt (plan held rowOf a start) g main (mainStart held rowOf a firmware start g i) n :=
  pointAt_append (plan held rowOf a start) g (before firmware) main (launchPoint firmware start g i) n

theorem steps_memory (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) (g : grid.Group) (i : Fin 8) (n : Nat)
    (step : Step) (found : (before firmware ++ main)[n]? = some step) :
    MemoryValidWith (plan held rowOf a start) mixedRows (access 256 a grid kernarg) g i
      (pointAt (plan held rowOf a start) g (before firmware ++ main) (launchPoint firmware start g i) n)
      step := by
  have ready := main_ready (held := held) (rowOf := rowOf) starts pre g i
  by_cases early : n < (before firmware).length
  · rw [pointAt_append_left _ _ _ _ _ early.le]
    rw [List.getElem?_append_left early] at found
    cases firmware with
    | preloading => exact absurd early (Nat.not_lt_zero _)
    | plain =>
      have launch := launched starts g i
      exact (prologue_memory (x := launchPoint .plain start g i) (n := n) (g := g) (i := i) pre
        launch.exec launch.kernarg_pointer found).toWith
  · rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at found
    have same := path_main (held := held) (main := main) (rowOf := rowOf) (a := a) (firmware := firmware)
      (start := start) g i
      (n - (before firmware).length)
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt early)] at same
    change MemoryValidWith _ _ _ _ _ ((path held main rowOf a firmware start).point g i n) step
    rw [same]
    exact compiled.memory ready pre _ _ found

/-- The one instruction that stores to LDS, seen from the launch. -/
theorem lds_store (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) (g : grid.Group) (i : Fin 8) {n : Nat}
    {op : Pending} (less : n < (before firmware ++ main).length)
    (issued : ((path held main rowOf a firmware start).point g i (n + 1)).recent =
      op :: ((path held main rowOf a firmware start).point g i n).recent)
    (lds : ∃ byte, op.StoresAt .lds byte) :
    RowsStored target rowOf a start.global g
        ((path held main rowOf a firmware start).point g i n).interval op ∧ op.isLate = false ∧
      ∀ old ∈ ((path held main rowOf a firmware start).point g i n).recent,
        ∀ byte, ¬old.StoresAt .lds byte := by
  obtain ⟨step, queue, found, effect⟩ := issued_step issued
  have straight : step.1.straight = true := by
    have checked : ∀ firmware, (before firmware).all (·.1.straight) = true := by
      intro firmware; cases firmware <;> rfl
    rcases List.mem_append.mp (List.mem_of_getElem? found) with early | late
    · exact List.all_eq_true.mp (checked firmware) step early
    · exact List.all_eq_true.mp compiled.straight step late
  have store : storesLds step.1 = true := by
    by_contra quiet
    obtain ⟨byte, entry, member, -⟩ := lds
    rw [effect_stores_none straight (by simpa using quiet) effect] at member
    exact absurd member List.not_mem_nil
  have plain : op.isLate = false := by
    obtain ⟨instr, size⟩ := step
    cases instr with
    | dsWrite64 | dsWrite =>
      simp only [Instr.effect] at effect
      repeat' split at effect
      all_goals cases effect
      all_goals rfl
    | _ => cases store
  refine ⟨?_, plain, recent_stores_none rfl (compiled.once firmware n less (by simp [found, store]))⟩
  have late : (before firmware).length ≤ n := by
    by_contra early
    have quiet : ∀ firmware, (before firmware).all (fun step => !storesLds step.1) = true := by
      intro firmware; cases firmware <;> rfl
    rw [List.getElem?_append_left (Nat.lt_of_not_le early)] at found
    have := List.all_eq_true.mp (quiet firmware) step (List.mem_of_getElem? found)
    simp [store] at this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le late
  rw [List.getElem?_append_right late, Nat.add_sub_cancel_left] at found
  have same := path_main (held := held) (main := main) (rowOf := rowOf) (a := a)
    (firmware := firmware) (start := start) g i m
  change step.1.effect ((path held main rowOf a firmware start).point g i _).regs
    (((path held main rowOf a firmware start).point g i _).pc + _) = _ at effect
  rw [same] at effect ⊢
  exact compiled.stored (main_ready (held := held) (rowOf := rowOf) starts pre g i) pre m step found
    store queue op effect

theorem valid (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) :
    (plan held rowOf a start).ValidWith mixedRows (Decode.program entries) (access 256 a grid kernarg) start
      (path held main rowOf a firmware start) := by
  obtain ⟨last, position⟩ := compiled.position firmware
  have run (g : grid.Group) (i : Fin 8) := run_sound_with (P := plan held rowOf a start) (g := g) (i := i)
    (C := mixedRows) (x := launchPoint firmware start g i) position (steps_memory compiled starts pre g i)
  have final (g : grid.Group) (i : Fin 8) := (run g i).2
  have ready (g : grid.Group) (i : Fin 8) := main_ready (held := held) (rowOf := rowOf) starts pre g i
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
    reads_apart := fun _ _ _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩
    stores_apart := fun _ _ _ _ _ _ => rfl
    cells_apart := fun _ shared => absurd rfl shared
    cells_covered := fun _ shared => absurd rfl shared
    sums := fun _ _ _ sum => nomatch sum
    mixed_once := fun g i n less op issued byte _ stored old member =>
      (lds_store compiled starts pre g i less issued ⟨byte, stored⟩).2.2 old member byte
    mixed_lands := fun g i n less changed op carried => by
      rw [show ((path held main rowOf a firmware start).point g i n).carried = [] from
        run_settled position (steps_memory compiled starts pre g i) n less changed] at carried
      cases carried
    global_covered := fun byte _ => by
      by_cases written : Written a grid byte
      · obtain ⟨t, active, low, high⟩ := written
        refine .inr ⟨groupOf t, 0, ?_⟩
        have length : (path held main rowOf a firmware start).length (groupOf t) 0 =
            (before firmware).length + main.length := List.length_append
        rw [length, path_main]
        exact compiled.stores (ready _ 0) pre t active rfl byte low high
      · exact .inl (plan_unwritten written).2
    lds_covered := fun g interval lt byte => by
      have first : interval = 0 := Nat.lt_one_iff.mp lt
      subst first
      by_cases inside : byte < 256
      · obtain ⟨i, covers⟩ := compiled.shares a start (kernarg := kernarg) held g byte inside
        obtain ⟨n, small, now, next, covered⟩ := covers _ (ready g i)
        refine .inr ⟨i, (before firmware).length + n, ?_, ?_, fun _ => ?_, ?_⟩
        · simp only [path, List.length_append]
          exact Nat.add_le_add_left small.le _
        · rw [path_main]; exact now
        · rw [Nat.add_assoc, path_main]; exact next
        · rw [path_main]; exact covered
      · refine .inl ?_
        show (plan held rowOf a start).ldsAt g 1 byte = _
        simp only [plan]
        rw [dite_eq_right inside] }

/-- The words that LDS may hold for the rows of a launch. -/
abbrev Held (target : Target) (a : Args) (start : Machine grid.Group 8) : Type :=
  { held : Row grid → Word //
    ∀ t, F32.decode (held t) = F32.decode (rowValue target a start.global t) }

/-- Whatever order the lanes' words land in, some `held` describes the LDS they leave. -/
theorem choices (compiled : Compiled target words descriptor entries main rowOf)
    (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) :
    Plan.Choices (fun held : Held target a start => plan held.1 rowOf a start) (fun _ => mixedRows)
      (fun held => path held.1 main rowOf a firmware start) (Decode.program entries)
      (access 256 a grid kernarg) start where
  valid held := valid compiled starts pre
  adapts := by
    classical
    rintro ⟨held, holds⟩ g i n less op order issued ⟨byte, -, stored⟩ perm
    obtain ⟨⟨first, size, all⟩, plain, -⟩ := lds_store compiled starts pre g i less issued ⟨byte, stored⟩
    rw [Pending.puts_plain plain] at perm
    obtain ⟨pick, picks, puts⟩ := Plan.picks_expected op.size (op.stores .lds) order perm
      fun one inOne two inTwo low high => by
        have := (all one inOne).1; have := (all two inTwo).1; omega
    let Stored (t : Row grid) (entry : Nat × Word) : Prop := entry ∈ op.stores .lds ∧
      row g (rowOf entry.1 % 64) (Nat.mod_lt _ (by decide)) = t
    let after (t : Row grid) : Word :=
      if h : ∃ entry, Stored t entry then pick h.choose.1 else held t
    have row_eq {r s : Nat} {lr : r < 64} {ls : s < 64} (same : row g r lr = row g s ls) : r = s := by
      have : 64 * g.1.val + r = 64 * g.1.val + s := congrArg (fun t => t.query.val) same
      omega
    have after_stored {entry} (member : entry ∈ op.stores .lds) :
        after (row g (rowOf entry.1 % 64) (Nat.mod_lt _ (by decide))) = pick entry.1 := by
      have some : ∃ other, Stored (row g (rowOf entry.1 % 64) (Nat.mod_lt _ (by decide))) other :=
        ⟨entry, member, rfl⟩
      have chosen := some.choose_spec
      have := all _ member; have := all _ chosen.1
      have := compiled.apart some.choose.1 (by omega) entry.1 (by omega) (row_eq chosen.2)
      simp only [after, dite_eq_left some]
      congr 1
      omega
    have after_other {t} (none : ¬∃ entry, Stored t entry) : after t = held t := by
      simp only [after, dite_eq_right none]
    refine ⟨⟨after, fun t => ?_⟩, fun h interval other => ?_, ?_⟩
    · by_cases some : ∃ entry, Stored t entry
      · obtain ⟨entry, member, rfl⟩ := some
        rw [after_stored member]
        exact (all _ (picks entry member)).2.2
      · rw [after_other some]; exact holds t
    · cases interval with
      | zero => rfl
      | succ interval =>
        have other : h ≠ g := other.resolve_right (by rw [first]; omega)
        funext byte
        simp only [plan]
        split
        · congr 1
          refine after_other fun ⟨entry, _, same⟩ => other ?_
          have batch : g.2.1 = h.2.1 := congrArg Row.batch same
          have head : g.2.2 = h.2.2 := congrArg Row.head same
          have query : 64 * g.1.val + rowOf entry.1 % 64 = 64 * h.1.val + rowOf byte % 64 :=
            congrArg (fun t => t.query.val) same
          exact (Prod.ext (Fin.ext (by omega)) (Prod.ext batch head)).symm
        · rfl
    · rw [first]
      funext byte
      by_cases inside : ∃ entry ∈ op.stores .lds, entry.1 ≤ byte ∧ byte < entry.1 + 4
      · obtain ⟨entry, member, low, high⟩ := inside
        obtain ⟨aligned, bound, -⟩ := all entry member
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
        rw [puts _ entry member k (by omega)]
        simp only [plan]
        rw [dite_eq_left (by omega), show (entry.1 + k) % 4 = k by omega, ← after_stored member]
        congr 3
        have := compiled.sameRow (entry.1 + k) (by omega) entry.1 (by omega) (by omega)
        exact this
      · rw [Memory.put_apart _ _ _ _ fun entry member covers => inside ⟨entry, perm.subset member, by omega⟩]
        simp only [plan]
        split
        · congr 1
          refine after_other fun ⟨entry, member, same⟩ => inside ⟨entry, member, ?_⟩
          have := all entry member
          have := compiled.apart entry.1 (by omega) byte (by omega) (row_eq same)
          omega
        · rfl

theorem result (pre : CapturedPre a grid kernarg start.global) (held : Held target a start) :
    IsResult target a grid start.global (plan held.1 rowOf a start).globalEnd := by
  refine ⟨fun t active => ?_, fun byte unwritten => (plan_unwritten unwritten).2⟩
  rw [read_of_bytes fun k lt => (plan_written pre active lt).2]
  exact sameNumber_of_decode ((held.2 t).trans
    (congrArg _ (rowValue_active target a start.global t active)))

/-- Wait states, no fault, no race, progress, termination, final values and frame, for either firmware
entry. -/
theorem Compiled.correct (compiled : Compiled target words descriptor entries main rowOf) :
    Correct target words descriptor capturedKernargs 8 256 := by
  refine ⟨entries, capturedAbi, compiled.decoded, compiled.abi, rfl, fun firmware => ?_⟩
  dsimp only
  rw [compiled.executed firmware]
  refine ⟨compiled.ends firmware, compiled.spaced firmware, fun grid a kernarg start starts pre => ?_⟩
  haveI : Nonempty (Held target a start) := ⟨⟨rowValue target a start.global, fun _ => rfl⟩⟩
  exact Machine.meets_plans_expected _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ out => by simp [Decode.program, List.getElem?_eq_none out]) compiled.unspaced (fun _ _ _ => le_rfl) (choices compiled starts pre)
    (fun _ _ => rfl) (fun _ _ _ _ joint => (joint rfl).elim) (result pre)

end AMDGPU.AITER.BwdPreprocess.Common
