import AMDGPU.Lowering.Instr.AnnouncedRunSpec
import AMDGPU.Lowering.Instr.ArriveRow

/-! Every run of the row of `cp.async.mbarrier.arrive` without `.noinc` is an execution of PTX. -/

namespace AMDGPU.Lowering.Rows

open Relation (ReflTransGen)

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}

theorem phase_may_end_expected : PhaseMayEndExpected := by
  intro expected copies some_
  have step := CopyBarrier.Step.other (s := ⟨Phase.init expected, copies, false, 0⟩) (.arrive expected some_ le_rfl)
  have ends : (Phase.init expected).arrive expected = ⟨1, expected, expected, 0⟩ := by simp [Phase.init, Phase.arrive, Phase.close]
  rw [ends] at step
  exact .single step

/-- A step of the machine while the wave waits: it passes, or some of its operations complete. -/
theorem waiting_step {m m' : Machine Group waves} {pc size : Nat} (fetch : program pc = some (waitAll, size)) (step : m.Step program m')
    (running : (m.wave g i).status = .running) (here : (m.wave g i).pc = pc) :
    (Machine.Issue program (m.wave g i) (m'.wave g i) ∧ (m.wave g i).outstanding = []) ∨
      (m'.wave g i).status = .running ∧ (m'.wave g i).pc = pc ∧ (m'.wave g i).outstanding.length ≤ (m.wave g i).outstanding.length := by
  by_cases mine : ∃ w, Machine.Issue program (m.wave g i) w ∧ m' = m.setWave g i w
  · obtain ⟨w, issue, rfl⟩ := mine
    rw [setWave_wave]
    exact .inl ⟨issue, (waitAll_issue (by rw [here]; exact fetch) issue).1⟩
  have zero : Among program g i (fun _ _ => False) m 0 m' := by
    have same : OwnSame (fun _ _ => False) g m m' := fun _ _ inside => inside.elim
    cases step with
    | @issue h j w issue =>
      by_cases equal : (g, i) = (h, j)
      · cases equal
        exact absurd ⟨w, issue, rfl⟩ mine
      · exact .other .start (.issue h j issue) (Machine.setWave_other m _ equal) same
    | completeVm h j head allowed =>
      by_cases equal : (h, j) = (g, i)
      · exact .complete .start (agent := .vm h j) ⟨_, _, _, head, allowed, rfl⟩ equal
      · exact .other .start (.completeVm h j head allowed) (Machine.complete_other m _ _ _ (Ne.symm equal)) same
    | completeLgkm h j member first allowed =>
      by_cases equal : (h, j) = (g, i)
      · exact .complete .start (agent := .lgkm h j _) ⟨_, _, _, _, rfl, member, first, allowed, rfl⟩ equal
      · exact .other .start (.completeLgkm h j member first allowed) (Machine.complete_other m _ _ _ (Ne.symm equal)) same
    | completeFlat h j member allowed =>
      by_cases equal : (h, j) = (g, i)
      · exact .complete .start (agent := .flat h j _) ⟨_, _, _, _, rfl, member, allowed, rfl⟩ equal
      · exact .other .start (.completeFlat h j member allowed) (Machine.complete_other m _ _ _ (Ne.symm equal)) same
    | release h waiting arrived =>
      have wave : (m.openBarrier h).wave g i = m.wave g i := by
        by_cases equal : g = h
        · subst equal
          rw [Machine.openBarrier_self, ite_eq_right (by rw [running]; decide)]
        · rw [Machine.openBarrier_other _ equal]
      exact .other .start (.release h waiting arrived) wave same
  obtain ⟨status, pc', -, fewer⟩ := zero.settling (keep := fun _ => True) rfl running trivial fun _ _ _ _ _ => trivial
  exact .inr ⟨status, pc'.trans here, fewer.length_le⟩

theorem waiting_trace {run : Nat → Machine Group waves} {pc size : Nat} (fetch : program pc = some (waitAll, size))
    (steps : Machine.Trace program run) (k : Nat) (running : ((run k).wave g i).status = .running) (here : ((run k).wave g i).pc = pc) :
    (Machine.Issue program ((run k).wave g i) ((run (k + 1)).wave g i) ∧ ((run k).wave g i).outstanding = []) ∨
      ((run (k + 1)).wave g i).status = .running ∧ ((run (k + 1)).wave g i).pc = pc ∧
        ((run (k + 1)).wave g i).outstanding.length ≤ ((run k).wave g i).outstanding.length :=
  (steps k).elim (fun same => .inr (by rw [same]; exact ⟨running, here, le_rfl⟩)) fun step => waiting_step fetch step running here

/-- Copies end one after the other. -/
theorem copies_end (phase : Phase) (issued : Bool) (arrivals : Nat) {few many : Nat} (less : few ≤ many) :
    ReflTransGen CopyBarrier.Step ⟨phase, many, issued, arrivals⟩ ⟨phase, few, issued, arrivals⟩ := by
  induction many, less using Nat.le_induction with
  | base => exact .refl
  | succ many _ rest => exact .head (.copy (s := ⟨phase, many + 1, issued, arrivals⟩) (Nat.succ_pos _)) rest

theorem planned_expected : PlannedExpected := by
  refine ⟨fun count some_ => ⟨fun both => some_.ne' both.1, some_, rfl, nofun⟩, ?_⟩
  have closes (p : Phase) (some_ : 0 < p.expected) : p.close.Open ∧ p.close.expected = p.expected ∧ (p.tx = 0 → p.close.tx = 0) ∧ p.close.tx = p.tx := by
    unfold Phase.close
    split_ifs with done
    · exact ⟨fun both => some_.ne' both.1, rfl, id, rfl⟩
    · exact ⟨done, rfl, id, rfl⟩
  rintro p p' asked asked' ⟨open_, some_, tx, sizes⟩ (⟨count, more, most⟩ | room | ⟨bytes, more, room⟩ | ⟨bytes, announced, room⟩)
  · obtain ⟨open', expected, -, same⟩ := closes { p with pending := p.pending - count } some_
    exact ⟨⟨open', expected.symm ▸ some_, same.trans tx, sizes⟩, .arrive count more most⟩
  · exact ⟨⟨fun both => Nat.succ_ne_zero _ both.1, some_, tx, sizes⟩, .raise room⟩
  · refine ⟨⟨fun both => ?_, some_, ?_, fun size member => ?_⟩, .expectTx bytes room⟩
    · have := both.2
      change p.tx + (bytes : Int) = 0 at this
      omega
    · change p.tx + (bytes : Int) = _
      rw [tx, List.sum_cons]
      push_cast
      ring
    · exact (List.mem_cons.mp member).elim (fun same => same ▸ more) (sizes size)
  · obtain ⟨open', expected, -, same⟩ := closes { p with tx := p.tx - bytes } some_
    refine ⟨⟨open', expected.symm ▸ some_, same.trans ?_, fun size member => sizes size (List.mem_of_mem_erase member)⟩, .completeTx bytes room⟩
    have total : bytes + (asked.erase bytes).sum = asked.sum := List.sum_erase announced
    change p.tx - (bytes : Int) = _
    rw [tx, ← total]
    push_cast
    ring

theorem announced_run_expected : AnnouncedRunExpected Group waves := by
  intro program run phases g i pc size from' steps fetch running here moves state k later
  have move := moves k later
  have place : ∀ k, from' ≤ k → Passed program run g i from' k ∨ ((run k).wave g i).status = .running ∧ ((run k).wave g i).pc = pc := by
    intro k later
    induction k, later using Nat.le_induction with
    | base => exact .inr ⟨running, here⟩
    | succ k later before =>
      rcases before with ⟨j, after, early, passes⟩ | ⟨running, here⟩
      · exact .inl ⟨j, after, by omega, passes⟩
      · rcases waiting_trace fetch steps k running here with passes | ⟨running, here, -⟩
        · exact .inl ⟨k, later, by omega, passes⟩
        · exact .inr ⟨running, here⟩
  refine ⟨?_, place k later⟩
  -- What the other threads do to the barrier in this step.
  have others : ∀ copies issued, ReflTransGen CopyBarrier.Step ⟨phases k, copies, issued, 0⟩ ⟨phases (k + 1), copies, issued, 0⟩ := by
    intro copies issued
    rcases move with same | moves
    · rw [same]
    · exact .single (.other (s := ⟨phases k, copies, issued, 0⟩) moves)
  by_cases before : Passed program run g i from' k
  · have after : Passed program run g i from' (k + 1) := by
      obtain ⟨j, late, early, passes⟩ := before
      exact ⟨j, late, by omega, passes⟩
    exact .inl (by simpa [state, ptxState, before, after] using others 0 true)
  by_cases after : Passed program run g i from' (k + 1)
  · -- The wave leaves the row: PTX issues the instruction and arrives.
    have idle : ((run k).wave g i).outstanding = [] := by
      obtain ⟨j, late, early, issue, idle⟩ := after
      by_cases last : j = k
      · exact last ▸ idle
      · exact absurd ⟨j, late, by omega, issue, idle⟩ before
    by_cases open_ : (phases k).Open
    swap
    · exact .inr (.inr ⟨before, after, open_⟩)
    have cancel : (phases k).announce.arrive 1 = phases k := by
      rw [Phase.announce, Phase.arrive, Phase.close]
      simp only [Nat.add_sub_cancel]
      rw [ite_eq_right open_]
    by_cases room : (phases k).pending + 1 ≤ Phase.countMax
    swap
    · exact .inr (.inl ⟨by simp [state, ptxState, before], Nat.lt_of_not_le room⟩)
    have first := CopyBarrier.Step.announce (s := ⟨phases k, 0, false, 0⟩) rfl room
    have second := CopyBarrier.Step.land (s := ⟨(phases k).announce, 0, true, 1⟩) rfl one_pos (Nat.succ_pos _)
    simp only [cancel] at second
    exact .inl (by simpa [state, ptxState, before, after, idle] using (ReflTransGen.head first (.head second (others 0 true))))
  · obtain ⟨running, here⟩ := (place k later).resolve_left before
    rcases waiting_trace fetch steps k running here with passes | ⟨-, -, fewer⟩
    · exact absurd ⟨k, later, by omega, passes⟩ after
    · exact .inl (by simpa [state, ptxState, before, after] using (copies_end (phases k) false 0 fewer).trans (others _ false))

theorem planned_run_expected : PlannedRunExpected Group waves := by
  intro program run phases asked g i pc size from' steps fetch running here first planned state
  have counts : ∀ k, from' ≤ k → (phases k).Counts (asked k) := fun k later => by
    induction k, later using Nat.le_induction with
    | base => exact first
    | succ k later before =>
      rcases planned k later with ⟨same, same'⟩ | moves
      · rw [same, same']; exact before
      · exact (planned_expected.2 _ _ _ _ before moves).1
  intro k later
  obtain ⟨move, place⟩ := announced_run_expected program run phases g i pc size from' steps fetch running here
    (fun k later => (planned k later).imp And.left fun moves => (planned_expected.2 _ _ _ _ (counts k later) moves).2) k later
  exact ⟨move.imp_right fun rest => rest.resolve_right fun full => full.2.2 (counts k later).open_, place⟩

theorem noinc_arrive_expected : NoincArriveExpected Group waves := by
  intro program g i own start dst limit addr place expected pc stop placed running here r safe operands
  refine (arrive_row_expected program g i own start dst limit addr place expected pc stop placed running here safe operands).weaken fun m _ _ there => ?_
  obtain ⟨before, after, takes, single, lands, rest⟩ := there
  refine ⟨before, after, takes, single, fun p q asked deferred same defined word => ?_, rest⟩
  have all : ∀ k ≤ activeCount r, Deferred (p.arrivals k) (q.arrivals k) asked := fun k => by
    induction k with
    | zero => exact fun _ => deferred
    | succ k step =>
      intro most
      have next := (deferred_arrival_expected _ _ _ (step (by omega))).2.2.1 (defined k (by omega))
      rw [Phase.arrivals, Phase.arrivals, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact next
  exact ⟨(lands q deferred.valid deferred.none (deferred.expected.trans same) word).1, all _ le_rfl,
    fun parity => (deferred_arrival_expected _ _ _ (all _ le_rfl)).2.2.2 parity⟩

/-! ### A run that ends -/

namespace AnnouncedEnd

def store : Pending := .store .global [(0, 1)]

def rowProgram : Program := fun pc => [waitAll, .endpgm][pc]?.map (·, 1)

def wave : Wave := { regs := { sgpr := fun _ => 0, vgpr := fun _ => Vector.replicate 64 0, scc := false }, pc := 0 }

def start : Machine Unit 1 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { wave with vm := [store] }

def stored : Machine Unit 1 := start.complete () 0 store wave (start.coherent () store)
def passed : Machine Unit 1 := stored.setWave () 0 { wave with pc := 1 }
def ended : Machine Unit 1 := passed.setWave () 0 { wave with pc := 1, status := .done }

/-- The store completes, the wave passes the row, and it ends. Meanwhile the other thread announces a copy, makes the last arrival, and the copy ends. -/
def steps : Nat → Machine Unit 1
  | 0 | 1 | 2 => start
  | 3 => stored
  | 4 => passed
  | _ + 5 => ended

def phases : Nat → Phase
  | 0 => ⟨0, 1, 1, 0⟩
  | 1 => ⟨0, 1, 1, 4⟩
  | 2 | 3 | 4 => ⟨0, 0, 1, 4⟩
  | _ + 5 => ⟨1, 1, 1, 0⟩

def asked : Nat → List Nat
  | 0 => []
  | 1 | 2 | 3 | 4 => [4]
  | _ + 5 => []

theorem stored_wave : stored.wave () 0 = wave := by rw [stored, complete_wave]; rfl

end AnnouncedEnd

open AnnouncedEnd in
theorem announced_run_ends_expected : AnnouncedRunEndsExpected := by
  have first : start.Step rowProgram stored := .completeVm () 0 rfl (start.allows_coherent () store)
  have idle : wave.waited (some 0) (some 0) := by simp [Wave.waited, wave]
  have issue : Machine.Issue rowProgram wave { wave with pc := 1 } := .wait (w := wave) (instr := waitAll) (size := 1) rfl rfl rfl idle
  have second : stored.Step rowProgram passed := .issue () 0 (by rw [stored_wave]; exact issue)
  have here : passed.wave () 0 = { wave with pc := 1 } := setWave_wave ..
  have third : passed.Step rowProgram ended := .issue () 0 (by rw [here]; exact .exit (instr := .endpgm) (size := 1) rfl rfl rfl rfl)
  have there : Passed rowProgram steps () 0 0 5 := ⟨3, by decide, by decide, by
    change Machine.Issue rowProgram (stored.wave () 0) (passed.wave () 0)
    rw [stored_wave, here]; exact issue, by change (stored.wave () 0).outstanding = []; rw [stored_wave]; rfl⟩
  refine ⟨rowProgram, steps, phases, asked, 1, fun k => ?_, rfl, rfl, rfl, List.cons_ne_nil _ _, (planned_expected.1 1 one_pos), fun k => ?_, ⟨2, by decide, rfl, ?_⟩,
    5, fun k late => ?_⟩
  · match k with
    | 0 | 1 => exact .inl rfl
    | 2 => exact .inr first
    | 3 => exact .inr second
    | 4 => exact .inr third
    | _ + 5 => exact .inl rfl
  · match k with
    | 0 => exact .inr (.expectTx 4 (by decide) (by decide))
    | 1 => exact .inr (.arrive 1 (by decide) (by decide))
    | 2 | 3 => exact .inl ⟨rfl, rfl⟩
    | 4 => exact .inr (.completeTx 4 (by decide) (by decide))
    | _ + 5 => exact .inl ⟨rfl, rfl⟩
  · rintro ⟨j, -, early, -, none⟩
    have : (start.wave () 0).outstanding = [] := by
      match j with
      | 0 | 1 => exact none
      | _ + 2 => omega
    cases this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' late
    obtain ⟨j, low, before, facts⟩ := there
    exact ⟨rfl, fun g i => by rw [Subsingleton.elim i 0]; exact congrArg Wave.status (setWave_wave ..), ⟨j, low, by omega, facts⟩, rfl⟩

end AMDGPU.Lowering.Rows
