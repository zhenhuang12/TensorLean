import AMDGPU.Lowering.Instr.WalkSpec
import AMDGPU.Lowering.Instr.Spaced

/-! Proofs for walks and loops. -/

namespace AMDGPU.Lowering.Rows

open Instr (wellSpaced maxStates)

theorem Walk.append {program : Program} {w w' w'' : Wave} {first second : List Instr}
    (left : Walk program w first w') (right : Walk program w' second w'') :
    Walk program w (first ++ second) w'' := by
  induction left with
  | nil => exact right
  | cons fetch issue _ ih => exact .cons fetch issue (ih right)

theorem Run.walk {program : Program} {code : List Instr} {r r' : Regs} (run : Run code r r') {pc stop : Nat}
    (placed : PlacedAt program pc code stop) :
    ∀ w : Wave, w.status = .running → w.pc = pc → w.regs = r →
      Walk program w code { w with regs := r', pc := stop } := by
  induction run generalizing pc with
  | nil r =>
    rintro w - rfl rfl
    cases placed
    exact .nil w
  | cons effect _ ih =>
    rintro w running rfl rfl
    cases placed with
    | cons fetch rest => exact .cons fetch (.regs running fetch (effect _)) (ih rest _ running rfl rfl)

/-- A conditional branch only changes the program counter. -/
theorem walk_cbranch {program : Program} (w : Wave) {cond : Cond} {offset : Int} {size : Nat}
    (running : w.status = .running) (fetch : program w.pc = some (.cbranch cond offset, size)) :
    Walk program w [.cbranch cond offset]
      { w with pc := if cond.eval w.regs then ((w.pc + size : Nat) + offset).toNat else w.pc + size } :=
  .cons fetch (.regs (writes := []) running fetch rfl) (.nil _)

theorem walk_branch {program : Program} (w : Wave) {offset : Int} {size : Nat}
    (running : w.status = .running) (fetch : program w.pc = some (.branch offset, size)) :
    Walk program w [.branch offset] { w with pc := ((w.pc + size : Nat) + offset).toNat } :=
  .cons fetch (.regs (writes := []) running fetch rfl) (.nil _)

theorem walk_reachable_expected {Group : Type} [DecidableEq Group] {waves : Nat} :
    WalkReachableExpected Group waves := by
  intro program start m g i list w reachable walk
  generalize same : m.wave g i = first at walk
  induction walk generalizing m with
  | nil w => rw [← same, setWave_self]; exact reachable
  | cons fetch issue _ ih =>
    have step := reachable.step (Machine.Step.issue g i (same ▸ issue))
    have := ih _ step (setWave_wave ..)
    rwa [setWave_setWave] at this

/-- A branch is no vector instruction, so nothing has to wait after it. -/
theorem spaced_cbranch (target : Target) (cond : Cond) (offset : Int) (rest : List Instr) :
    wellSpaced target rest = true → wellSpaced target (.cbranch cond offset :: rest) = true := by
  intro spaced
  have free : ∀ second, Instr.requiredStates target (.cbranch cond offset) second = 0 := fun second => by
    cases second <;> rfl
  simp only [wellSpaced, Bool.and_eq_true]
  exact ⟨spacedAfter_of_le _ _ _ _ fun second _ => (free second).le, spaced⟩

theorem spaced_branch (target : Target) (offset : Int) (rest : List Instr) :
    wellSpaced target rest = true → wellSpaced target (.branch offset :: rest) = true := by
  intro spaced
  have free : ∀ second, Instr.requiredStates target (.branch offset) second = 0 := fun second => by
    cases second <;> rfl
  simp only [wellSpaced, Bool.and_eq_true]
  exact ⟨spacedAfter_of_le _ _ _ _ fun second _ => (free second).le, spaced⟩

/-- A loop whose turns may also issue memory operations. The list of a turn ends with idle states. -/
theorem walk_loop {program : Program} (target : Target) {top branch size : Nat} {offset : Int}
    (fetch : program branch = some (.cbranch .scc1 offset, size))
    (back : ((branch + size : Nat) + offset).toNat = top) (state : Nat → Wave → Prop)
    (free : ∀ n w pc, state n w → state n { w with pc })
    (turn : ∀ n w, state (n + 1) w → w.status = .running → w.pc = top →
      ∃ (list : List Instr) (w' : Wave), Walk program w (list ++ idle maxStates) w' ∧ w'.status = .running ∧
        w'.pc = branch ∧ state n w' ∧ (w'.regs.scc = true ↔ n ≠ 0) ∧ wellSpaced target list = true) :
    ∀ n w, state (n + 1) w → w.status = .running → w.pc = top →
      ∃ (list : List Instr) (w' : Wave), Walk program w list w' ∧ w'.status = .running ∧
        w'.pc = branch + size ∧ state 0 w' ∧ wellSpaced target list = true := by
  intro n
  induction n with
  | zero =>
    intro w holds running here
    obtain ⟨list, w', walked, running', at_, holds', scc, spaced⟩ := turn 0 w holds running here
    have off : w'.regs.scc = false := by simpa using scc
    have last := walk_cbranch (cond := .scc1) (offset := offset) (size := size) w' running' (at_ ▸ fetch)
    refine ⟨list ++ idle maxStates ++ [.cbranch .scc1 offset], { w' with pc := branch + size }, ?_, running', rfl,
      free _ _ _ holds', joined_expected target _ _ spaced (spaced_cbranch target .scc1 offset [] rfl)⟩
    simpa [Cond.eval, off, at_] using walked.append last
  | succ n ih =>
    intro w holds running here
    obtain ⟨list, w', walked, running', at_, holds', scc, spaced⟩ := turn (n + 1) w holds running here
    have on : w'.regs.scc = true := by simpa using scc
    have last := walk_cbranch (cond := .scc1) (offset := offset) (size := size) w' running' (at_ ▸ fetch)
    obtain ⟨rest, w'', walked', running'', done, holds'', spaced'⟩ :=
      ih { w' with pc := top } (free _ _ _ holds') running' rfl
    refine ⟨list ++ idle maxStates ++ (.cbranch .scc1 offset :: rest), w'', ?_, running'', done, holds'',
      joined_expected target _ _ spaced (spaced_cbranch target .scc1 offset rest spaced')⟩
    have again : Walk program w' [.cbranch .scc1 offset] { w' with pc := top } := by
      push_cast at back
      simpa [Cond.eval, on, at_, back] using last
    simpa using walked.append (again.append walked')

/-- Straight-line code as one turn. -/
theorem Run.turn {program : Program} (target : Target) {code : List Instr} {r r' : Regs} (run : Run code r r')
    {pc stop : Nat} (placed : PlacedAt program pc (idle maxStates ++ padded target code ++ idle maxStates) stop)
    (w : Wave) (running : w.status = .running) (here : w.pc = pc) (same : w.regs = r) :
    Walk program w (idle maxStates ++ padded target code ++ idle maxStates) { w with regs := r', pc := stop } ∧
      wellSpaced target (idle maxStates ++ padded target code) = true :=
  ⟨(((run_idle maxStates r).append (padded_expected target code _ _ run).1).append (run_idle maxStates r')).walk
    placed w running here same, wellSpaced_idle _ _ _ (padded_spaced ..)⟩

theorem loop_expected : LoopExpected := by
  rintro program target top stop body ⟨branch, offset, size, placed, fetch, back, rfl⟩ state turn n w running here holds
  have result := walk_loop target fetch back
    (fun n v => state n v.regs ∧ v.vm = w.vm ∧ v.lgkm = w.lgkm ∧ v.flat = w.flat) (fun _ _ _ same => same)
    (fun n v holds running here => by
      obtain ⟨r', run, holds', scc⟩ := turn n v.regs holds.1
      obtain ⟨walked, spaced⟩ := run.turn target placed v running here rfl
      exact ⟨_, _, walked, running, rfl, ⟨holds', holds.2⟩, scc, spaced⟩)
    n w ⟨holds, rfl, rfl, rfl⟩ running here
  obtain ⟨list, w', walked, running', done, ⟨holds', vm, lgkm, flat⟩, spaced⟩ := result
  refine ⟨list, w'.regs, ?_, holds', spaced⟩
  have same : w' = { w with regs := w'.regs, pc := branch + size } := by
    cases w'
    simp_all
  rwa [← same]

end AMDGPU.Lowering.Rows
