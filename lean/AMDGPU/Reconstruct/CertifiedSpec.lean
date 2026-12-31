import AMDGPU.Reconstruct.SpacingSpec

/-!
The conclusion a certificate states about a launch. The machine model describes the hardware only
while a wave respects the software-inserted wait states, so `Certified` requires them together with
`Machine.Correct`, for everything a wave can issue in any execution.
-/

namespace AMDGPU.Machine

/-- No wave breaks a required wait state in any execution. -/
def Spaced {Group : Type} [DecidableEq Group] {waves : Nat} (target : Target) (program : Program)
    (start : Machine Group waves) : Prop :=
  ∀ g i list m, start.Issued program g i list m → Instr.wellSpaced target list = true

/-- What a certificate proves: `Correct`, in the range where the model describes `target`. -/
structure Certified {Group : Type} [DecidableEq Group] {waves : Nat} (target : Target)
    (program : Program) (access : Access) (start : Machine Group waves) (final : Memory)
    (bound : Nat) : Prop where
  spaced : start.Spaced target program
  correct : start.Correct program access final bound

/-- What a wave issues follows the control flow graph from its first instruction. -/
def IssuedPathExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves) (g : Group) (i : Fin waves) (list : List Instr),
    start.Issued program g i list m → Instr.Path program (start.wave g i).pc list

/-- One check of the program covers the wait states of every launch and every execution. `length`
bounds the program counters that hold instructions. -/
def SpacedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (length : Nat) (start : Machine Group waves), (∀ pc, length ≤ pc → program pc = none) →
    Instr.unspaced target program length = [] → start.Spaced target program

/-- A valid plan for a program that passes the check gives the whole conclusion. -/
def CertifiedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (target : Target) (program : Program) (length : Nat) (access : Access)
    (start : Machine Group waves) (path : Plan.Path Group waves),
    (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
    P.Valid program access start path →
    ∃ bound, start.Certified target program access P.globalEnd bound

end AMDGPU.Machine
