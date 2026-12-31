import AMDGPU.Semantics.MachineRun

/-!
Expected statements for disproofs. A counterexample is a schedule of agents that `Machine.run?`
computes from the launch on coherent memory, so it is an execution the hardware may take, and a
violation in the state it ends in. They cover the machine-level obligations of
`Reconstruct/Disproof.lean` (`runGroupTrace_sound`). There is no counterpart of
`not_deadlockFree_and_not_terminates_of_stuck`, because `NoStuckExpected` in
`AMDGPU.Semantics.MachineSpec` excludes stuck states for every program.
-/

namespace AMDGPU.Machine

/-- What a reachable state shows to be wrong with a launch that should satisfy `post`. -/
inductive Violation {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program)
    (access : Access) (post : Memory → Prop) (m : Machine Group waves) : Prop where
  | faulty (wrong : m.GoesWrong program access)
  | race (race : m.Race)
  | wrong (finished : m.Finished) (value : ¬post m.global)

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

end AMDGPU.Machine
