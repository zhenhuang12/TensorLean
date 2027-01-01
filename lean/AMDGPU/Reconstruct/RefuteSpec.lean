import AMDGPU.Reconstruct.CertifiedSpec

/-!
Expected statements for disproofs. A counterexample is a schedule of agents that `Machine.run?`
computes from the launch on coherent memory, so it is an execution the hardware may take, and a
violation in the state it ends in. They cover the machine-level obligations of
`Reconstruct/Disproof.lean` (`runGroupTrace_sound`, `rd_writeRange_hit`, `rd_writeCells_lookup`).
There is no counterpart of
`not_deadlockFree_and_not_terminates_of_stuck`, because `NoStuckExpected` in
`AMDGPU.Semantics.MachineSpec` excludes stuck states for every program.
-/

namespace AMDGPU.Machine

/-- What a reachable state shows to be wrong with a launch that should satisfy `post`. A finished state is wrong if some order
of the last write-backs leaves a memory without `post`. -/
inductive Violation {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program)
    (access : Access) (post : Memory → Prop) (m : Machine Group waves) : Prop where
  | faulty (wrong : m.GoesWrong program access)
  | race (race : m.Race)
  | wrong (finished : m.Finished) {memory : Memory} (left : m.Leaves memory) (value : ¬post memory)

/-- A computed schedule is an execution of the machine. -/
def ScheduleExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves) (schedule : List (Agent Group waves)),
    start.run? program schedule = some m → Steps program start schedule.length m

/-- A schedule that ends in a violation refutes correctness for every final memory that satisfies
the specification and every bound. -/
def RefutationExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (post : Memory → Prop) (start m : Machine Group waves) (schedule : List (Agent Group waves)),
    start.run? program schedule = some m → Violation program access post m →
    ¬∃ final bound, start.Correct program access final bound ∧ post final

/-- A schedule that returns to its first state refutes the bound on every execution. It does not
refute fair termination unless the repeated schedule is fair. -/
def CycleExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start m : Machine Group waves) (prefix' cycle : List (Agent Group waves)),
    start.run? program prefix' = some m → m.run? program cycle = some m → cycle ≠ [] →
    ¬∃ final bound, start.Correct program access final bound

/-- What a wave issues along a schedule. -/
def issuedBy {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program) (g : Group)
    (i : Fin waves) : Machine Group waves → List (Agent Group waves) → List Instr
  | _, [] => []
  | m, agent :: rest =>
    let later := ((m.act? program agent).map (issuedBy program g i · rest)).getD []
    if agent = .issue g i then
      ((program (m.wave g i).pc).map Prod.fst).toList ++ later
    else later

def IssuedByExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves) (schedule : List (Agent Group waves)) (g : Group)
    (i : Fin waves), start.run? program schedule = some m →
    start.Issued program g i (start.issuedBy program g i schedule) m

/-- A violation, or a wave that breaks a wait state, refutes every certificate of the launch. -/
def CertificateRefutationExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (post : Memory → Prop) (start m : Machine Group waves)
    (schedule : List (Agent Group waves)), start.run? program schedule = some m →
    (Violation program access post m ∨
      ∃ g i, Instr.wellSpaced target (start.issuedBy program g i schedule) = false) →
    ¬∃ final bound, start.Certified target program access final bound ∧ post final

/-! ### Concrete memories -/

/-- Consecutive words from `base` on. -/
def _root_.AMDGPU.Memory.array (memory : Memory) (base : Nat) (values : List Word) : Memory :=
  memory.writes (values.zipIdx.map fun entry => (base + 4 * entry.2, entry.1))

/-- Words written at separate addresses read back, and all other bytes are kept. -/
def WordsExpected : Prop :=
  ∀ (memory : Memory) (list : List (Nat × Word)),
    list.Pairwise (fun a b => a.1 + 4 ≤ b.1 ∨ b.1 + 4 ≤ a.1) →
    (∀ entry ∈ list, (memory.writes list).read entry.1 = entry.2) ∧
    ∀ byte, (∀ entry ∈ list, byte < entry.1 ∨ entry.1 + 4 ≤ byte) →
      memory.writes list byte = memory byte

def ArrayExpected : Prop :=
  ∀ (memory : Memory) (base : Nat) (values : List Word),
    (∀ k (small : k < values.length), (memory.array base values).read (base + 4 * k) = values[k]) ∧
    ∀ byte, byte < base ∨ base + 4 * values.length ≤ byte →
      memory.array base values byte = memory byte

end AMDGPU.Machine
