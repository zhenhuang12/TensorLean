import AMDGPU.Symbolic.MetaTheory.StepSoundVal

/-!
A symbolic run is a sequence of steps of `Plan.Next`. `Steps` counts them and lists the memory
operations they issue. `Reaches` relates symbolic points, so that runs, branches and loops compose
without mentioning the concrete points between them.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat}

variable {P : Plan Group waves} {program : Program} {access : Access} {g : Group} {i : Fin waves}

theorem StepsBy.append {next : Point → Point → Prop} {m n : Nat} {x y z : Point}
    {first rest : List (Nat × Pending)} (h : StepsBy next m x first y) (h' : StepsBy next n y rest z) :
    StepsBy next (m + n) x (first ++ rest) z := by
  induction h with
  | nil => rw [Nat.zero_add]; exact h'
  | cons one emits _ ih =>
    rw [Nat.succ_add, List.append_assoc]
    exact .cons one emits (ih h')

theorem run_succ (code : Code) (stops : List Nat) (steps : Nat) (decisions : List Bool)
    (p : SymPoint) (readbacks : List Nat) : run code stops (steps + 1) decisions p readbacks =
      match step code readbacks decisions p with
      | .error failure => .error failure
      | .ok (p, decisions, events) =>
        bif p.finished || stops.any (·.beq p.pc) then .ok (p, events)
        else match run code stops steps decisions p readbacks with
          | .error failure => .error failure
          | .ok (last, rest) => .ok (last, events ++ rest) := by
  rw [run]
  cases step code readbacks decisions p <;> rfl

/-- The graph only grows in a run, the events of the run are about its last graph, and the last point
describes registers. This does not depend on the events. -/
theorem run_le (access : Access) (i : Fin waves) {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} (steps : Nat) : ∀ {decisions : List Bool} {p last : SymPoint} {x : Point}
      {events : List Event}, p.Describes env x → p.finished = false →
      run code stops steps decisions p readbacks = .ok (last, events) →
      p.regs.graph.Le last.regs.graph ∧ Bounded last.regs.graph events ∧
        ∃ y, last.Describes env y := by
  induction steps with
  | zero => intro _ _ _ _ _ _ _ ok; cases ok
  | succ steps ih =>
    intro decisions p last x events h active ok
    rw [run_succ] at ok
    split at ok
    · cases ok
    · rename_i p' decisions' first stepped
      have one := step_sound (access := access) (i := i) of memory h active stepped
      cases stop : p'.finished || stops.any (·.beq p'.pc)
      · rw [stop, Bool.cond_false] at ok
        split at ok
        · cases ok
        · rename_i rest ran
          cases ok
          obtain ⟨_, next⟩ := one.point
          have all := ih next (Bool.or_eq_false_iff.mp stop).1 ran
          exact ⟨one.le.trans all.1, (one.bounded.mono all.1).append all.2.1, all.2.2⟩
      · rw [stop, Bool.cond_true] at ok
        cases ok
        exact ⟨one.le, one.bounded, one.point⟩

/-- A successful run whose events hold is a sequence of steps, and its last symbolic point describes
the point they end in. -/
theorem run_sound {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} (steps : Nat) : ∀ {decisions : List Bool} {p last : SymPoint} {x : Point}
      {events : List Event}, p.Describes env x → p.finished = false →
      run code stops steps decisions p readbacks = .ok (last, events) →
      (∀ event ∈ events, event.Holds P access g i env last.regs.graph) →
      ∃ count y, Steps P program access g i count x (operations env last.regs.graph events) y ∧
        last.Describes env y := by
  induction steps with
  | zero => intro _ _ _ _ _ _ _ ok; cases ok
  | succ steps ih =>
    intro decisions p last x events h active ok holds
    rw [run_succ] at ok
    split at ok
    · cases ok
    · rename_i p' decisions' first stepped
      have one := step_sound (access := access) (i := i) of memory h active stepped
      cases stop : p'.finished || stops.any (·.beq p'.pc)
      · rw [stop, Bool.cond_false] at ok
        split at ok
        · cases ok
        · rename_i rest ran
          cases ok
          obtain ⟨_, any⟩ := one.point
          have active := (Bool.or_eq_false_iff.mp stop).1
          have le := (run_le access i of memory steps any active ran).1
          obtain ⟨y, next, emits, here⟩ := one.next fun event member =>
            (Event.holds_congr le (one.bounded event member)).mp
              (holds event (List.mem_append_left _ member))
          obtain ⟨count, z, others, final⟩ := ih here active ran fun event member =>
            holds event (List.mem_append_right _ member)
          refine ⟨count + 1, z, ?_, final⟩
          rw [operations_append, operations_congr le one.bounded]
          exact .cons next emits others
      · rw [stop, Bool.cond_true] at ok
        cases ok
        obtain ⟨y, next, emits, here⟩ := one.next holds
        exact ⟨1, y, by simpa using StepsBy.cons next emits .nil, here⟩

theorem SymRegs.Describes.eq_values {S : SymRegs} {env : Env} {r : Regs} (h : S.Describes env r) :
    r = S.values env := by
  obtain ⟨sgpr, vgpr, scc⟩ := r
  unfold SymRegs.values
  congr 1
  · funext index
    have := h.sgpr index
    split at this
    · rw [this.eq]
    · exact this
  · funext index
    have := h.vgpr index
    split at this
    · rw [this.eq]; exact Vector.ext fun n lt => by simp
    · exact this
  · have := h.scc
    split at this
    · rw [this.eq, Simplify.flag_ne_zero]
    · exact this

theorem DestIs.forget {env : Env} {G : Graph} {dest : Dest} {op : Pending} (h : DestIs env G dest op)
    (env' : Env) (G' : Graph) : DestIs env' G' dest.forget op := by
  have lds := h.lds
  unfold Dest.forget
  split at lds <;> rename_i eq
  · rw [eq]
    exact ⟨h.vregs, h.sregs, h.scalar, by rw [eq]; exact lds, h.scratch⟩
  all_goals
    rw [eq]
    exact ⟨h.vregs, h.sregs, h.scalar, trivial, h.scratch⟩

theorem Outstanding.continues {env env' : Env} {G G' : Graph} {older older' : Bool} {dests dests' : List Dest}
    {ops : List Pending} (h : Outstanding env G older dests ops)
    (ok : continues older older' dests dests' = true) : Outstanding env' G' older' dests' ops := by
  obtain ⟨before, after, rfl, all, old, free⟩ := h
  simp only [Symbolic.continues, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_iff, List.all_eq_true] at ok
  rcases ok with ⟨rfl, weaker⟩ | ⟨⟨rfl, rfl⟩, stores⟩
  · have moved : List.Forall₂ (DestIs env' G') (dests.map (·.forget)) after := by
      clear old free
      induction all with
      | nil => exact .nil
      | @cons dest op dests after is _ ih => exact .cons (is.forget env' G') ih
    refine ⟨before, after, rfl, moved, fun none => old ?_, free⟩
    rcases weaker with weaker | weaker
    · exact weaker
    · rw [weaker] at none; cases none
  · refine ⟨before ++ after, [], by simp, .nil, (fun none => by cases none), ?_⟩
    intro op member
    rcases List.mem_append.mp member with member | member
    · exact free op member
    · clear old free
      induction all with
      | nil => cases member
      | @cons dest op' dests after is _ ih =>
        rcases List.mem_cons.mp member with rfl | member
        · have none : dest.registers = [] := by simp [Dest.registers, stores dest (by simp)]
          simp [is.vregs, is.sregs, none]
        · exact ih (fun dest member => stores dest (List.mem_cons_of_mem _ member)) (by simp [member])
            member

namespace ReachesBy

variable {next : Point → Point → Prop} {holds : Env → Graph → Event → Prop} {fits : Env → Prop}

theorem refl (p : SymPoint) (env : Env) : ReachesBy next p env [] p env :=
  fun x h => ⟨0, x, .nil, h⟩

theorem trans {p p' p'' : SymPoint} {env env' env'' : Env} {first rest : List (Nat × Pending)}
    (h : ReachesBy next p env first p' env') (h' : ReachesBy next p' env' rest p'' env'') :
    ReachesBy next p env (first ++ rest) p'' env'' := by
  intro x start
  obtain ⟨_, y, steps, middle⟩ := h x start
  obtain ⟨_, z, steps', final⟩ := h' y middle
  exact ⟨_, z, steps.append steps', final⟩

theorem of_run {env : Env} {code : Code} (sound : RunsBy code next holds fits) (memory : fits env)
    {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {p last : SymPoint}
    {events : List Event} (ran : run code stops steps decisions p readbacks = .ok (last, events))
    (active : p.finished = false) (valid : ∀ event ∈ events, holds env last.regs.graph event) :
    ReachesBy next p env (operations env last.regs.graph events) last env :=
  fun _ h => sound.run memory h active ran valid

/-- Forget how the registers were computed and continue from `head`, whose known registers have to
hold. -/
theorem restart {p head : SymPoint} {env : Env} (ok : p.continuesAt head = true)
    (known : head.regs.Describes (p.after env) (p.regs.values env)) :
    ReachesBy next p env [] head (p.after env) := by
  intro x h
  simp only [SymPoint.continuesAt, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨pc, interval⟩, finished⟩, stores⟩, vm⟩, lgkm⟩ := ok
  refine ⟨0, x, .nil, ?_, h.pc.trans pc, ?_, h.vm.continues vm, h.lgkm.continues lgkm, h.vm_global,
    h.finished.trans finished, by simp [stores]⟩
  · rw [h.regs.eq_values]; exact known
  · rw [h.interval, interval]; rfl

/-- A run that ends where another one can start. -/
theorem segment {env : Env} {code : Code} (sound : RunsBy code next holds fits) (memory : fits env)
    {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {p last head : SymPoint}
    {events : List Event} (ran : run code stops steps decisions p readbacks = .ok (last, events))
    (active : p.finished = false) (valid : ∀ event ∈ events, holds env last.regs.graph event)
    (ok : last.continuesAt head = true)
    (known : head.regs.Describes (last.after env) (last.regs.values env)) :
    ReachesBy next p env (operations env last.regs.graph events) head (last.after env) := by
  simpa using (of_run sound memory ran active valid).trans (restart ok known)

end ReachesBy

theorem Env.Matches.after {env : Env} {P : Plan Group waves} {g : Group} (h : env.Matches P g)
    (p : SymPoint) : (p.after env).Matches P g := ⟨h.global, h.final, h.lds⟩

/-- Runs are paths of the plan's steps. -/
theorem Code.Of.runs {code : Code} (of : code.Of program) (P : Plan Group waves) (access : Access) (g : Group)
    (i : Fin waves) : RunsBy code (P.Next program access g i) (fun env G event => event.Holds P access g i env G)
      (fun env => env.Matches P g) where
  run memory h active ran holds := run_sound of memory _ h active ran holds
  after p memory := memory.after p
  decided test := test

namespace Reaches

theorem refl (p : SymPoint) (env : Env) : Reaches P program access g i p env [] p env := ReachesBy.refl p env

theorem trans {p p' p'' : SymPoint} {env env' env'' : Env} {first rest : List (Nat × Pending)}
    (h : Reaches P program access g i p env first p' env')
    (h' : Reaches P program access g i p' env' rest p'' env'') :
    Reaches P program access g i p env (first ++ rest) p'' env'' := ReachesBy.trans h h'

theorem of_run {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {p last : SymPoint}
    {events : List Event} (ran : run code stops steps decisions p readbacks = .ok (last, events))
    (active : p.finished = false)
    (holds : ∀ event ∈ events, event.Holds P access g i env last.regs.graph) :
    Reaches P program access g i p env (operations env last.regs.graph events) last env :=
  ReachesBy.of_run (of.runs P access g i) memory ran active holds

theorem restart {p head : SymPoint} {env : Env} (ok : p.continuesAt head = true)
    (known : head.regs.Describes (p.after env) (p.regs.values env)) :
    Reaches P program access g i p env [] head (p.after env) := ReachesBy.restart ok known

/-- A run that ends where another one can start. -/
theorem segment {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {p last head : SymPoint}
    {events : List Event} (ran : run code stops steps decisions p readbacks = .ok (last, events))
    (active : p.finished = false)
    (holds : ∀ event ∈ events, event.Holds P access g i env last.regs.graph)
    (ok : last.continuesAt head = true)
    (known : head.regs.Describes (last.after env) (last.regs.values env)) :
    Reaches P program access g i p env (operations env last.regs.graph events) head
      (last.after env) :=
  ReachesBy.segment (of.runs P access g i) memory ran active holds ok known

end Reaches

/-- Registers that hold the known words are described by the launch registers. -/
theorem launch_describes {env : Env} (known : List (SReg × Word))
    (holds : ∀ entry ∈ known, env.regs.sgpr entry.1 = entry.2) :
    (SymRegs.launch known).Describes env env.regs := by
  have all : ∀ (list : List (SReg × Word)) (S : SymRegs), S.Describes env env.regs →
      (∀ entry ∈ list, env.regs.sgpr entry.1 = entry.2) →
      (list.foldl (fun S entry => match lit entry.2 S with
        | (S, id) => { S with sgpr := S.sgpr.insert entry.1 id }) S).Describes env env.regs := by
    intro list
    induction list with
    | nil => intro S h _; exact h
    | cons entry rest ih =>
      intro S h holds
      refine ih _ ?_ fun other member => holds other (List.mem_cons_of_mem _ member)
      have added := lit_runs (env := env) (r := env.regs) (G := S.graph) entry.2 S h (.refl _)
      have written := writeS_describes added.describes (dst := entry.1) added.post
      have same : env.regs.set (.s entry.1 entry.2) = env.regs := by
        simp only [Regs.set, ← holds entry (by simp), Function.update_eq_self]
      rw [same] at written
      exact written
  exact all known _
    { wf := Graph.wf_empty
      sgpr := fun index => by simp [Table.get_empty]
      vgpr := fun index => by simp [Table.get_empty]
      scc := rfl } holds

/-- A table made from a list of entries holds instructions of a program that has them. -/
theorem Code.get_entries (entries : List (Option (Instr × Nat))) (pc : Nat) :
    (Code.ofEntries entries).get pc = entries[pc]? := by
  have get : ∀ (list : List (Option (Instr × Nat))) (code : Code) (pc : Nat),
      (list.foldl Code.push code).get pc =
        if pc < code.size then code.get pc else list[pc - code.size]? := by
    intro list
    induction list with
    | nil =>
      intro code pc
      by_cases lt : pc < code.size
      · simp [lt]
      · simp [lt, Code.get, blt_eq_false.mpr (not_lt.mp lt)]
    | cons entry rest ih =>
      intro code pc
      have size : (code.push entry).size = code.size + 1 := by simp [Code.push]
      rw [List.foldl_cons, ih, size]
      have entries : (code.push entry).get pc = if pc = code.size then some entry
          else if pc < code.size then code.get pc else none := by
        by_cases le : pc ≤ code.size
        · have below : pc.blt (code.size + 1) = true := blt_iff.mpr (by omega)
          simp only [Code.push, force_eq, Code.get, below, Bool.cond_true, Log.get_push _ _ _ _ le]
          by_cases last : pc = code.size
          · simp [last]
          · have lt : pc < code.size := by omega
            simp [last, lt, blt_iff.mpr lt]
        · have above : pc.blt (code.size + 1) = false := blt_eq_false.mpr (by omega)
          simp [Code.push, Code.get, above, show pc ≠ code.size by omega,
            show ¬pc < code.size by omega]
      rw [entries]
      by_cases lt : pc < code.size
      · simp [lt, show pc < code.size + 1 by omega, show pc ≠ code.size by omega]
      · by_cases last : pc = code.size
        · subst last; simp
        · have : pc - code.size = (pc - (code.size + 1)) + 1 := by omega
          simp [lt, show ¬pc < code.size + 1 by omega, this]
  rw [Code.ofEntries, get]
  simp

theorem Code.of_entries (entries : List (Option (Instr × Nat))) :
    (Code.ofEntries entries).Of fun pc => (entries[pc]?).join := by
  intro pc entry found
  rw [Code.get_entries] at found
  simp [found]

end AMDGPU.Symbolic
