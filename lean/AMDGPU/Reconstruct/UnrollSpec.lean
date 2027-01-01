import AMDGPU.Reconstruct.PipelineRunSpec

/-! Expected statements for programs with loops, and the straight code that one launch of them runs.

A loop of a kernel may run as often as an argument says. Its waves then come to the same instruction again and again. In the straight
code every turn has instructions of its own, and a branch goes to the next of them. Both machines take the same steps if each branch of
the program goes where the straight code goes on, which depends on the registers of the wave alone. So all that is shown of the straight code
holds of the program: what it leaves in memory, the absence of races and faults, and its end. -/

namespace AMDGPU.Unroll

open Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- Each wave at the instruction of the program that stands for the place where it is. -/
def aim (place : Group → Fin waves → Nat → Nat) (m : Machine Group waves) : Machine Group waves :=
  { m with wave := fun g i => { m.wave g i with pc := place g i (m.wave g i).pc } }

def _root_.AMDGPU.Effect.aim (place : Nat → Nat) : Effect → Effect
  | .regs writes pc => .regs writes (place pc)
  | effect => effect

/-- A wave of the straight code is at an instruction that does the same as the one of the program, and both go on at places that belong
together. -/
def Matches (flat program : Program) (place : Nat → Nat) (w : Wave) : Prop :=
  match flat w.pc, program (place w.pc) with
  | none, none => True
  | some (instr, size), some (instr', size') =>
    instr'.effect w.regs (place w.pc + size') = (instr.effect w.regs (w.pc + size)).aim place ∧
      ((∀ writes pc, instr.effect w.regs (w.pc + size) ≠ .regs writes pc) → instr.effect w.regs (w.pc + size) ≠ .exit →
        place (w.pc + size) = place w.pc + size') ∧
      (w.Blocked instr' ↔ w.Blocked instr)
  | _, _ => False

def Unrolls (program flat : Program) (place : Group → Fin waves → Nat → Nat) (start : Machine Group waves) : Prop :=
  ∀ m, start.Reachable flat m → ∀ g i, (m.wave g i).status = .running → Matches flat program (place g i) (m.wave g i)

/-- Both machines reach the same states, except for the places. In these they can take the same steps, race alike and go wrong
alike. -/
def StatesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program flat : Program) (place : Group → Fin waves → Nat → Nat)
    (start : Machine Group waves), Unrolls program flat place start →
    (∀ m', (aim place start).Reachable program m' ↔ ∃ m, start.Reachable flat m ∧ m' = aim place m) ∧
    ∀ m, start.Reachable flat m →
      (∀ m', (aim place m).Step program m' ↔ ∃ next, m.Step flat next ∧ m' = aim place next) ∧
      ((aim place m).Race ↔ m.Race) ∧ ((aim place m).Finished ↔ m.Finished) ∧
      ∀ access, (aim place m).GoesWrong program access ↔ m.GoesWrong flat access

/-- No instruction leaves its wave as it was. A branch to itself would. -/
def Moves (flat : Program) (place : Group → Fin waves → Nat → Nat) (start : Machine Group waves) : Prop :=
  ∀ m, start.Reachable flat m → ∀ g i w, Issue flat (m.wave g i) w →
    { w with pc := place g i w.pc } ≠ { m.wave g i with pc := place g i (m.wave g i).pc }

/-- Every execution of the program is one of the straight code, and fair if it is. -/
def ExecutionsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program flat : Program) (place : Group → Fin waves → Nat → Nat)
    (start : Machine Group waves), Unrolls program flat place start →
    ∀ run, Pipeline.Execution program (aim place start) run →
      ∃ straight, Pipeline.Execution flat start straight ∧ (∀ k, run k = aim place (straight k)) ∧
        (Moves flat place start → Machine.Fair program run → Machine.Fair flat straight)

/-- To show that a program unrolls it is enough to look at the steps of each wave, with any contents of memory. `inv` is what is known of
the wave, such as how many turns are left. -/
def LocalExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program flat : Program) (place : Group → Fin waves → Nat → Nat)
    (start : Machine Group waves) (inv : Group → Fin waves → Wave → Prop),
    (∀ g i, inv g i (start.wave g i)) →
    (∀ g i w w', inv g i w → Issue flat w w' → inv g i w') →
    (∀ g i w op (rest : Wave) writes, inv g i w → op ∈ w.outstanding → (∃ views, writes = op.loaded views) →
      rest.regs = w.regs → rest.pc = w.pc → rest.status = w.status → (∀ other ∈ rest.outstanding, other ∈ w.outstanding) →
      inv g i { rest with regs := rest.regs.setAll writes }) →
    (∀ g i w, inv g i w → w.status = .barrier → inv g i { w with status := .running }) →
    (∀ m, start.Reachable flat m → ∀ g i, inv g i (m.wave g i)) ∧
      ((∀ g i w, inv g i w → w.status = .running → Matches flat program (place g i) w) → Unrolls program flat place start)

end AMDGPU.Unroll
