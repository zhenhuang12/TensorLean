import Mathlib.Logic.Relation

/-!
How the AMD statements for data races, termination and memory protection speak about executions
(`docs/amdgpu/differences/execution-form.md`): about every state that a step relation reaches from one start. For a
certificate `Step` is a step of the machine and `start` its state at launch, with the whole grid.
-/

namespace AMDGPU.Shared.ExecutionForm

variable {State : Type*} (Step : State → State → Prop) (start : State)

/-- All executions, fair or not, end within one bound, and every state reached can go on to a finished one. -/
def Ends (Finished : State → Prop) : Prop :=
  (∃ bound, ∀ (run : Nat → State) (steps : Nat), run 0 = start → (∀ k < steps, Step (run k) (run (k + 1))) →
    steps ≤ bound) ∧
  ∀ state, Relation.ReflTransGen Step start state → ∃ last, Relation.ReflTransGen Step state last ∧ Finished last

/-- No state reached has a conflict, and an unfinished one has a next step. -/
def NoConflict (Conflict Finished : State → Prop) : Prop :=
  ∀ state, Relation.ReflTransGen Step start state → ¬Conflict state ∧ (¬Finished state → ∃ next, Step state next)

/-- Whatever memory a state reached may leave, the bytes outside `Written` have their value from `before`. -/
def Keeps {Byte : Type*} (Leaves : State → (Nat → Byte) → Prop) (Written : Nat → Prop) (before : Nat → Byte) : Prop :=
  ∀ state, Relation.ReflTransGen Step start state → ∀ memory, Leaves state memory →
    ∀ byte, ¬Written byte → memory byte = before byte

end AMDGPU.Shared.ExecutionForm
