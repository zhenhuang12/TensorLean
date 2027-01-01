import AMDGPU.Reconstruct.Outcome
import AMDGPU.Symbolic.MetaTheory.RunSound

/-!
Symbolic runs whose stores may write mixed LDS bytes or shared global cells. Such a run is a path of
`Plan.NextWith`, with at most as many steps as the run had fuel.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {C : Cells Group waves}
  {program : Program} {access : Access} {g : Group} {i : Fin waves}

/-- What an event requires if stores may also write the cells `C`. -/
def Event.HoldsWith (P : Plan Group waves) (C : Cells Group waves) (access : Access) (g : Group)
    (i : Fin waves) (env : Env) (G : Graph) : Event → Prop
  | .access interval op => P.OpValid access g i (env.start + interval) (op.denote env G) ∨
      P.ShareValid C access g i (env.start + interval) (op.denote env G)
  | .unwaited .. => False
  | event => event.Holds P access g i env G

/-- A step that no LDS operation crosses a barrier with. -/
def _root_.AMDGPU.Plan.NextSettled (P : Plan Group waves) (C : Cells Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves) (x y : Point) : Prop :=
  P.NextWith C program access g i x y ∧ (y.interval ≠ x.interval → x.carried = [])

theorem Event.holdsWith_congr {env : Env} {G G' : Graph} (le : G.Le G') {event : Event}
    (bound : ∀ id ∈ event.ids, id < G.size) :
    event.HoldsWith P C access g i env G' ↔ event.HoldsWith P C access g i env G := by
  cases event with
  | access interval op =>
    simp only [Event.HoldsWith]
    rw [SymOp.denote_congr fun id used => le.value env id (bound id used)]
  | unwaited => exact .rfl
  | _ => exact Event.holds_congr (P := P) (access := access) (g := g) (i := i) (env := env) le bound

theorem openChecks_check {G : Graph} {event : Event} : ∀ {checks : List Check},
    event ∈ openChecks G checks → ∃ check, event = .check check
  | [], member => by cases member
  | check :: rest, member => by
    unfold openChecks at member
    cases decided : check.decided G <;> rw [decided] at member
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨check, rfl⟩
      · exact openChecks_check member
    · exact openChecks_check member

/-- A step that emits a plain access issues that operation. Scratch loads, whose rule for outstanding operations
is weaker, are left out. -/
theorem step_access (access : Access) (i : Fin waves) {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {readbacks : List Nat} {p p' : SymPoint} {x : Point} {decisions rest : List Bool}
    {events : List Event} (h : p.Describes env x) (active : p.finished = false)
    (ok : step code readbacks decisions p = .ok (p', rest, events)) {interval : Nat} {op : SymOp}
    (member : .access interval op ∈ events)
    (checks : ∀ check, .check check ∈ events → check.Holds env p'.regs.graph)
    (used : ∀ dst mask values, op.denote env p'.regs.graph ≠ .deliver dst mask values) :
    ∃ instr size queue, program x.pc = some (instr, size) ∧
      (∀ old ∈ x.vm ++ x.lgkm, old.hazard instr = false) ∧
      instr.effect x.regs (x.pc + size) = .memory queue (op.denote env p'.regs.graph) ∧
      queue ≠ .flat ∧ env.start + interval = x.interval ∧
      operations env p'.regs.graph events = [(x.interval, op.denote env p'.regs.graph)] ∧
      p'.Describes env (P.issue g x queue (op.denote env p'.regs.graph) (x.pc + size)) := by
  have issues : operations env p'.regs.graph events ≠ [] := by
    intro none
    have : (env.start + interval, op.denote env p'.regs.graph) ∈ operations env p'.regs.graph events :=
      List.mem_filterMap.mpr ⟨_, member, rfl⟩
    rw [none] at this
    cases this
  unfold step at ok
  rw [force_eq] at ok
  split at ok
  · cases ok
  · cases ok
  rename_i instr size fetched
  have fetch : program x.pc = some (instr, size) := by rw [h.pc]; exact of _ _ fetched
  cases hazard : p.vm.any (·.blocks instr) || p.lgkm.any (·.hazard instr)
  case true => rw [hazard] at ok; cases ok
  rw [hazard, Bool.cond_false] at ok
  rw [Bool.or_eq_false_iff] at hazard
  have clear : (∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false) ∨
      ∃ count dst slot, instr = .scratchLoad count dst slot := by
    have other (none : p.vm.any (·.hazard instr) = false) : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false :=
      fun op member => (List.mem_append.mp member).elim (h.vm.clear none op) (h.lgkm.clear hazard.2 op)
    cases instr with
    | scratchLoad count dst slot => exact .inr ⟨count, dst, slot, rfl⟩
    | _ => exact .inl (other hazard.1)
  have outcome := effect_sound (env := env) (r := x.regs) (G := p.regs.graph) instr (p.pc + size)
    p.regs h.regs (.refl _)
  rw [← h.pc] at outcome ok
  generalize effect instr (x.pc + size) p.regs = result at outcome ok
  obtain ⟨S, symbolic⟩ := result
  obtain ⟨describes, le, is⟩ := outcome
  dsimp only at describes le is ok
  generalize concrete : instr.effect x.regs (x.pc + size) = effect at is
  cases is with
  | @regs writes list target pc checks effect writesAre jump inside eq =>
    dsimp only at ok
    split at ok
    · cases ok
    rename_i found
    cases ok
    refine absurd ?_ issues
    have applied := applyAll_sound describes writesAre
    have resolved := Jump.resolve_sound (P := P) (access := access) (g := g) (i := i)
      describes.wf jump found
    rw [operations_congr applied.2 ((openChecks_bounded inside).append resolved.1),
      operations_append, openChecks_operations, resolved.2.1]
    rfl
  | @memory queue op' pending checks' effect isOp inside eq =>
    dsimp only at ok
    split at ok
    · cases ok
    rename_i p'' event issue
    cases ok
    generalize readbacks.any (·.beq x.pc) = readback at issue
    have counted := issue_counted issue
    have done := issue_sound (P := P) (access := access) (g := g) (i := i) memory h describes le isOp
      issue
    have bound : Bounded S.graph (openChecks S.graph checks' ++ [event]) :=
      (openChecks_bounded inside).append done.2.1
    have eventIs : event = .access interval op := by
      rcases List.mem_append.mp member with listed | listed
      · have none : operations env S.graph (openChecks S.graph checks') = [] := openChecks_operations ..
        have : (env.start + interval, op.denote env S.graph) ∈
            operations env S.graph (openChecks S.graph checks') := List.mem_filterMap.mpr ⟨_, listed, rfl⟩
        rw [none] at this
        cases this
      · exact (List.mem_singleton.mp listed).symm
    subst eventIs
    have issued := done.2.2.1
    simp only [operations, List.filterMap_cons, List.filterMap_nil, List.cons.injEq, Prod.mk.injEq,
      and_true] at issued
    have same : op.denote env p'.regs.graph = pending := by
      rw [SymOp.denote_congr fun id used => done.1.value env id
        (done.2.1 (.access interval op) (List.mem_singleton.mpr rfl) id used)]
      exact issued.2
    have plain : readback = false := by
      cases readback
      · rfl
      · unfold SymPoint.issue at issue
        simp only [Bool.cond_eq_ite, ite_true] at issue
        repeat' split at issue
        all_goals first
          | (cases issue; done)
          | (injection issue with issue; injection issue with _ other; cases other)
    subst plain
    have effect_eq : instr.effect x.regs (x.pc + size) = .memory queue (op.denote env p'.regs.graph) := by
      rw [same]
      refine concrete.trans (eq (openChecks_sound (P := P) (access := access) (g := g) (i := i) describes.wf inside
        fun event listed => ?_))
      obtain ⟨check, rfl⟩ := openChecks_check listed
      have holds : (Event.check check).Holds P access g i env p'.regs.graph :=
        checks check (List.mem_append_left _ listed)
      exact (Event.holds_congr done.1 (bound _ (List.mem_append_left _ listed))).mp holds
    refine ⟨instr, size, queue, fetch, clear.resolve_right fun ⟨_, _, _, scratch⟩ => ?_, effect_eq, counted,
      issued.1, ?_, ?_⟩
    · subst scratch
      have found := (scratch_effect ..).symm.trans effect_eq
      injection found with _ found
      exact used _ _ _ found.symm
    · rw [operations_congr done.1 bound, operations_append, openChecks_operations, done.2.2.1, same]
      rfl
    · rw [same]
      have described := done.2.2.2.1
      cases queue <;> exact described
  | wait | barrier | exit =>
    cases ok
    refine absurd ?_ issues
    first | rfl | (cases (p.lgkm.filterMap (·.known)).isEmpty && !(p.olderLgkm || p.lgkm.any (·.isForgotten)) <;> rfl)
  | unsupported => cases ok

/-- A step at a barrier with nothing unwaited has no LDS operation outstanding. -/
theorem step_settled {env : Env} {code : Code} (of : code.Of program) {readbacks : List Nat}
    {p p' : SymPoint} {x : Point} {decisions rest : List Bool} {events : List Event}
    (h : p.Describes env x) (ok : step code readbacks decisions p = .ok (p', rest, events))
    (waited : ∀ pc interval older ops, Event.unwaited pc interval older ops ∉ events)
    (changed : p'.interval ≠ p.interval) {instr : Instr}
    {size : Nat} (here : program x.pc = some (instr, size))
    (barrier : instr.effect x.regs (x.pc + size) = .barrier) : x.carried = [] := by
  unfold step at ok
  rw [force_eq] at ok
  split at ok
  · cases ok
  · cases ok
  rename_i instr' size' fetched
  have fetch : program x.pc = some (instr', size') := by rw [h.pc]; exact of _ _ fetched
  cases Option.some.inj (here.symm.trans fetch)
  cases hazard : p.vm.any (·.blocks instr) || p.lgkm.any (·.hazard instr)
  case true => rw [hazard] at ok; cases ok
  rw [hazard, Bool.cond_false] at ok
  have outcome := effect_sound (env := env) (r := x.regs) (G := p.regs.graph) instr (p.pc + size)
    p.regs h.regs (.refl _)
  rw [← h.pc] at outcome ok
  generalize effect instr (x.pc + size) p.regs = result at outcome ok
  obtain ⟨S, symbolic⟩ := result
  obtain ⟨describes, le, is⟩ := outcome
  dsimp only at describes le is ok
  generalize concrete : instr.effect x.regs (x.pc + size) = effect at is
  rw [barrier] at concrete
  subst concrete
  cases is with
  | barrier =>
    cases ok
    have free : ((p.lgkm.filterMap (·.known)).isEmpty && !(p.olderLgkm || p.lgkm.any (·.isForgotten))) = true := by
      by_contra other
      rw [Bool.not_eq_true] at other
      exact waited _ _ _ _ (by rw [other]; exact List.mem_singleton_self _)
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', Bool.or_eq_false_iff] at free
    obtain ⟨none, early, addressed⟩ := free
    refine List.filter_eq_nil_iff.mpr fun op member lds => ?_
    rcases List.mem_append.mp member with member | member
    · rw [h.vm_global op member] at lds; cases lds
    · obtain ⟨known, listed, _⟩ := (early ▸ h.lgkm).lds_known addressed member lds
      rw [none] at listed; cases listed
  | regs =>
    dsimp only at ok
    split at ok
    · cases ok
    cases ok
    exact absurd rfl changed
  | memory =>
    dsimp only at ok
    split at ok
    · cases ok
    rename_i issue
    cases ok
    unfold SymPoint.issue at issue
    simp only [Bool.cond_eq_ite] at issue
    repeat' split at issue
    all_goals first
      | (cases issue; done)
      | (cases issue; exact absurd rfl changed)
  | unsupported => cases ok

theorem step_sound_with {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {readbacks : List Nat} {p p' : SymPoint} {x : Point} {decisions rest : List Bool}
    {events : List Event} (h : p.Describes env x) (active : p.finished = false)
    (ok : step code readbacks decisions p = .ok (p', rest, events))
    (holds : ∀ event ∈ events, event.HoldsWith P C access g i env p'.regs.graph) :
    ∃ y, P.NextSettled C program access g i x y ∧ Emits x y (operations env p'.regs.graph events) ∧
      p'.Describes env y := by
  by_cases strict : ∀ event ∈ events, event.Holds P access g i env p'.regs.graph
  · obtain ⟨y, next, rest⟩ := (step_sound of memory h active ok).next strict
    refine ⟨y, ⟨.plan next, fun changed => ?_⟩, rest⟩
    have settled := @step_settled _ _ _ of _ _ _ _ _ _ _ h ok
      (fun _ _ _ _ member => holds _ member) fun same => changed (by rw [rest.2.interval, h.interval, same])
    cases next with
    | barrier _ fetch effect => exact settled fetch effect
    | carry _ fetch effect => exact settled fetch effect
    | readback | update => exact absurd (by unfold Plan.push; split <;> rfl) changed
    | _ => exact absurd rfl changed
  simp only [not_forall] at strict
  obtain ⟨event, member, fails⟩ := strict
  have here := holds event member
  cases event with
  | access interval op =>
    obtain ⟨instr, size, queue, fetch, clear, effect, counted, same, issued, described⟩ :=
      step_access access i of memory h active ok member (fun check listed => holds _ listed)
        fun dst mask values same => fails (by
          change P.OpValid access g i _ (op.denote env p'.regs.graph)
          rw [same]
          exact ⟨⟨nofun, nofun, nofun⟩, nofun, fun _ => nofun, rfl⟩)
    refine ⟨_, ⟨Plan.issue_expected _ _ P C program access g i x instr size queue _
      (h.finished.trans active) fetch clear effect (same ▸ here) fun flat => absurd flat counted,
      fun changed => absurd (by cases queue <;> rfl) changed⟩, ?_, described⟩
    rw [issued]
    cases queue <;> exact .one rfl rfl rfl
  | unwaited => exact here.elim
  | _ => exact absurd here fails

/-- A successful run whose events hold, with stores to `C`, is a path of `NextSettled`. -/
theorem run_sound_with {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} (steps : Nat) : ∀ {decisions : List Bool} {p last : SymPoint} {x : Point}
      {events : List Event}, p.Describes env x → p.finished = false →
      run code stops steps decisions p readbacks = .ok (last, events) →
      (∀ event ∈ events, event.HoldsWith P C access g i env last.regs.graph) →
      ∃ count ≤ steps, ∃ y, StepsBy (P.NextSettled C program access g i) count x
        (operations env last.regs.graph events) y ∧ last.Describes env y := by
  induction steps with
  | zero => intro _ _ _ _ _ _ _ ok; cases ok
  | succ steps ih =>
    intro decisions p last x events h active ok holds
    rw [run_succ] at ok
    split at ok
    · cases ok
    rename_i p' decisions' first stepped
    have one := step_sound (access := access) (i := i) of memory h active stepped
    cases stop : p'.finished || stops.any (·.beq p'.pc)
    · rw [stop, Bool.cond_false] at ok
      split at ok
      · cases ok
      rename_i rest ran
      cases ok
      obtain ⟨_, any⟩ := one.point
      have active' := (Bool.or_eq_false_iff.mp stop).1
      have le := (run_le access i of memory steps any active' ran).1
      obtain ⟨y, next, emits, here⟩ := step_sound_with (C := C) of memory h active stepped
        fun event member => (Event.holdsWith_congr le (one.bounded event member)).mp
          (holds event (List.mem_append_left _ member))
      obtain ⟨count, few, z, others, final⟩ := ih here active' ran fun event member =>
        holds event (List.mem_append_right _ member)
      refine ⟨count + 1, by omega, z, ?_, final⟩
      rw [operations_append, operations_congr le one.bounded]
      exact .cons next emits others
    · rw [stop, Bool.cond_true] at ok
      cases ok
      obtain ⟨y, next, emits, here⟩ := step_sound_with (C := C) of memory h active stepped holds
      exact ⟨1, by omega, y, by simpa using StepsBy.cons next emits .nil, here⟩

/-- Runs whose stores may write `C` are paths of `NextSettled`. -/
theorem Code.Of.runsWith {code : Code} (of : code.Of program) (P : Plan Group waves) (C : Cells Group waves)
    (access : Access) (g : Group) (i : Fin waves) :
    RunsBy code (P.NextSettled C program access g i) (fun env G event => event.HoldsWith P C access g i env G)
      (fun env => env.Matches P g) where
  run memory h active ran holds := by
    obtain ⟨count, -, y, steps, final⟩ := run_sound_with of memory _ h active ran holds
    exact ⟨count, y, steps, final⟩
  after p memory := memory.after p
  decided test := test

end AMDGPU.Symbolic
