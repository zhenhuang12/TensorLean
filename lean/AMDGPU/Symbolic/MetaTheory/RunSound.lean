import AMDGPU.Symbolic.MetaTheory.StepSoundVal

/-!
A symbolic run is a sequence of steps of `Plan.Next`. `Steps` counts them and lists the memory
operations they issue. `Reaches` relates symbolic points, so that runs, branches and loops compose
without mentioning the concrete points between them.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat}

/-- `count` steps in program order, and the operations they issue with their barrier intervals. -/
inductive Steps (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) : Nat → Point → List (Nat × Pending) → Point → Prop where
  | nil {x} : Steps P program access g i 0 x [] x
  | cons {count x y z first rest} (next : P.Next program access g i x y) (emits : Emits x y first)
      (steps : Steps P program access g i count y rest z) :
      Steps P program access g i (count + 1) x (first ++ rest) z

variable {P : Plan Group waves} {program : Program} {access : Access} {g : Group} {i : Fin waves}

theorem Steps.append {m n : Nat} {x y z : Point} {first rest : List (Nat × Pending)}
    (h : Steps P program access g i m x first y) (h' : Steps P program access g i n y rest z) :
    ∃ count, Steps P program access g i count x (first ++ rest) z := by
  induction h with
  | nil => exact ⟨n, h'⟩
  | cons next emits _ ih =>
    obtain ⟨count, steps⟩ := ih h'
    exact ⟨count + 1, by rw [List.append_assoc]; exact .cons next emits steps⟩

/-- An operation with the destination registers of the entry. -/
theorem Dest.exists_pending (dest : Dest) : ∃ op, DestIs dest op := by
  obtain ⟨vector, first, count⟩ := dest
  cases vector
  · exact ⟨.sload first (List.replicate count 0), by
      constructor <;> simp [Pending.vregs, Pending.sregs, Dest.registers]⟩
  · exact ⟨.vload .global first (Vector.replicate 64 false)
      (List.replicate count (Vector.replicate 64 none)), by
      constructor <;> simp [Pending.vregs, Pending.sregs, Dest.registers]⟩

theorem Outstanding.exists_ops (older : Bool) (dests : List Dest) :
    ∃ ops, Outstanding older dests ops := by
  induction dests using List.reverseRecOn with
  | nil => exact ⟨[], [], [], rfl, .nil, fun _ => rfl, by simp⟩
  | append_singleton dests dest ih =>
    obtain ⟨ops, h⟩ := ih
    obtain ⟨op, is⟩ := dest.exists_pending
    exact ⟨_, h.push is⟩

theorem SymPoint.exists_point {p : SymPoint} {env : Env} {r : Regs} (h : p.regs.Describes env r) :
    ∃ x, p.Describes env x := by
  obtain ⟨vm, hvm⟩ := Outstanding.exists_ops p.olderVm p.vm
  obtain ⟨lgkm, hlgkm⟩ := Outstanding.exists_ops p.olderLgkm p.lgkm
  exact ⟨{ regs := r, pc := p.pc, interval := env.start + p.interval, vm, lgkm
           finished := p.finished }, h, rfl, rfl, hvm, hlgkm, rfl⟩

theorem Bounded.append {G : Graph} {first rest : List Event} (h : Bounded G first)
    (h' : Bounded G rest) : Bounded G (first ++ rest) :=
  fun event member => (List.mem_append.mp member).elim (h event) (h' event)

/-- The graph only grows in a run, and the events of the run are about its last graph. -/
theorem run_le (access : Access) (i : Fin waves) {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops : List Nat} (steps : Nat) : ∀ {decisions : List Bool} {p last : SymPoint} {x : Point}
      {events : List Event}, p.Describes env x → p.finished = false →
      run code stops steps decisions p = .ok (last, events) →
      p.regs.graph.Le last.regs.graph ∧ Bounded last.regs.graph events := by
  induction steps with
  | zero => intro _ _ _ _ _ _ _ ok; cases ok
  | succ steps ih =>
    intro decisions p last x events h active ok
    unfold run at ok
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
          obtain ⟨_, described⟩ := one.regs
          obtain ⟨_, next⟩ := SymPoint.exists_point described
          have all := ih next (Bool.or_eq_false_iff.mp stop).1 ran
          exact ⟨one.le.trans all.1, (one.bounded.mono all.1).append all.2⟩
      · rw [stop, Bool.cond_true] at ok
        cases ok
        exact ⟨one.le, one.bounded⟩

/-- A successful run whose events hold is a sequence of steps, and its last symbolic point describes
the point they end in. -/
theorem run_sound {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops : List Nat} (steps : Nat) : ∀ {decisions : List Bool} {p last : SymPoint} {x : Point}
      {events : List Event}, p.Describes env x → p.finished = false →
      run code stops steps decisions p = .ok (last, events) →
      (∀ event ∈ events, event.Holds P access g i env last.regs.graph) →
      ∃ count y, Steps P program access g i count x (operations env last.regs.graph events) y ∧
        last.Describes env y := by
  induction steps with
  | zero => intro _ _ _ _ _ _ _ ok; cases ok
  | succ steps ih =>
    intro decisions p last x events h active ok holds
    unfold run at ok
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
          obtain ⟨_, described⟩ := one.regs
          obtain ⟨_, any⟩ := SymPoint.exists_point described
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
        exact ⟨1, y, by simpa using Steps.cons next emits .nil, here⟩

/-- The registers that the symbolic registers stand for. -/
def SymRegs.values (S : SymRegs) (env : Env) : Regs where
  sgpr index := match S.sgpr.get index with
    | some id => S.graph.value env id 0
    | none => env.regs.sgpr index
  vgpr index := match S.vgpr.get index with
    | some id => Vector.ofFn (S.graph.value env id)
    | none => env.regs.vgpr index
  scc := match S.scc with
    | some id => S.graph.value env id 0 != 0
    | none => env.regs.scc

theorem SymRegs.Describes.eq_values {S : SymRegs} {env : Env} {r : Regs} (h : S.Describes env r) :
    r = S.values env := by
  obtain ⟨sgpr, vgpr, scc⟩ := r
  unfold SymRegs.values
  congr 1
  · funext index
    have := h.sgpr index
    split at this <;> rename_i found <;> simp only [found]
    · rw [this.eq]
    · exact this
  · funext index
    have := h.vgpr index
    split at this <;> rename_i found <;> simp only [found]
    · rw [this.eq]; exact Vector.ext fun n lt => by simp
    · exact this
  · have := h.scc
    split at this <;> rename_i found <;> simp only [found]
    · rw [this.eq, Simplify.flag_ne_zero]
    · exact this

/-- The environment at the end of a run, for a new run that starts there. Every register is a symbol
again, and keeps its value. -/
def SymPoint.after (p : SymPoint) (env : Env) : Env :=
  { env with regs := p.regs.values env, start := env.start + p.interval }

/-- Whether outstanding operations described by one list are also described by another. -/
def continues (older older' : Bool) (dests dests' : List Dest) : Bool :=
  (dests == dests' && (!older || older')) ||
    (dests'.isEmpty && older' && dests.all (·.count == 0))

theorem Outstanding.continues {older older' : Bool} {dests dests' : List Dest} {ops : List Pending}
    (h : Outstanding older dests ops) (ok : continues older older' dests dests' = true) :
    Outstanding older' dests' ops := by
  obtain ⟨before, after, rfl, all, old, free⟩ := h
  simp only [Symbolic.continues, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_iff, List.all_eq_true] at ok
  rcases ok with ⟨rfl, weaker⟩ | ⟨⟨rfl, rfl⟩, stores⟩
  · refine ⟨before, after, rfl, all, fun none => old ?_, free⟩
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

/-- Whether a run may continue from `head` at the point `p`. This leaves the known registers of
`head` to be proved. -/
def SymPoint.continuesAt (p head : SymPoint) : Bool :=
  p.pc == head.pc && head.interval == 0 && p.finished == head.finished &&
    continues p.olderVm head.olderVm p.vm head.vm &&
    continues p.olderLgkm head.olderLgkm p.lgkm head.lgkm

/-- From every point that `p` describes, steps lead to a point that `p'` describes. -/
def Reaches (P : Plan Group waves) (program : Program) (access : Access) (g : Group) (i : Fin waves)
    (p : SymPoint) (env : Env) (ops : List (Nat × Pending)) (p' : SymPoint) (env' : Env) : Prop :=
  ∀ x, p.Describes env x →
    ∃ count y, Steps P program access g i count x ops y ∧ p'.Describes env' y

namespace Reaches

theorem refl (p : SymPoint) (env : Env) : Reaches P program access g i p env [] p env :=
  fun x h => ⟨0, x, .nil, h⟩

theorem trans {p p' p'' : SymPoint} {env env' env'' : Env} {first rest : List (Nat × Pending)}
    (h : Reaches P program access g i p env first p' env')
    (h' : Reaches P program access g i p' env' rest p'' env'') :
    Reaches P program access g i p env (first ++ rest) p'' env'' := by
  intro x start
  obtain ⟨_, y, steps, middle⟩ := h x start
  obtain ⟨_, z, steps', final⟩ := h' y middle
  obtain ⟨count, all⟩ := steps.append steps'
  exact ⟨count, z, all, final⟩

theorem of_run {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops : List Nat} {steps : Nat} {decisions : List Bool} {p last : SymPoint}
    {events : List Event} (ran : run code stops steps decisions p = .ok (last, events))
    (active : p.finished = false)
    (holds : ∀ event ∈ events, event.Holds P access g i env last.regs.graph) :
    Reaches P program access g i p env (operations env last.regs.graph events) last env :=
  fun _ h => run_sound of memory steps h active ran holds

/-- Forget how the registers were computed and continue from `head`, whose known registers have to
hold. -/
theorem restart {p head : SymPoint} {env : Env} (ok : p.continuesAt head = true)
    (known : head.regs.Describes (p.after env) (p.regs.values env)) :
    Reaches P program access g i p env [] head (p.after env) := by
  intro x h
  simp only [SymPoint.continuesAt, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨pc, interval⟩, finished⟩, vm⟩, lgkm⟩ := ok
  refine ⟨0, x, .nil, ?_, h.pc.trans pc, ?_, h.vm.continues vm, h.lgkm.continues lgkm,
    h.finished.trans finished⟩
  · rw [h.regs.eq_values]; exact known
  · rw [h.interval, interval]; rfl

/-- A run that ends where another one can start. -/
theorem segment {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops : List Nat} {steps : Nat} {decisions : List Bool} {p last head : SymPoint}
    {events : List Event} (ran : run code stops steps decisions p = .ok (last, events))
    (active : p.finished = false)
    (holds : ∀ event ∈ events, event.Holds P access g i env last.regs.graph)
    (ok : last.continuesAt head = true)
    (known : head.regs.Describes (last.after env) (last.regs.values env)) :
    Reaches P program access g i p env (operations env last.regs.graph events) head
      (last.after env) := by
  simpa using (of_run of memory ran active holds).trans (restart ok known)

end Reaches

theorem Env.Matches.after {env : Env} {P : Plan Group waves} {g : Group} (h : env.Matches P g)
    (p : SymPoint) : (p.after env).Matches P g := ⟨h.global, h.lds⟩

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
theorem Code.of_entries (entries : List (Option (Instr × Nat))) :
    (Code.ofEntries entries).Of fun pc => (entries[pc]?).join := by
  have get : ∀ (list : List (Option (Instr × Nat))) (pc : Nat),
      (Code.ofEntries list).get pc = list[pc]? := by
    intro list
    induction list with
    | nil => intro pc; rfl
    | cons entry rest ih =>
      intro pc
      cases pc with
      | zero => exact Stack.get_push_zero _ _
      | succ pc => exact (Stack.get_push_succ _ _ _).trans (ih pc)
  intro pc entry found
  rw [get] at found
  simp [found]

end AMDGPU.Symbolic
