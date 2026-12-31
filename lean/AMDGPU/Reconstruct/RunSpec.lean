import AMDGPU.Reconstruct.Plan
import AMDGPU.Semantics.MachineRun
import Mathlib.Logic.Relation

/-!
Expected statements for control flow: a plan is checked by following each wave through its
branches, loops and barrier intervals. The number of steps, loop trips and intervals may depend on
the launch and its inputs.

They cover the obligations of `PtxSem/Semantics/Structured/{Syntax,ThreadStep}.lean` (`Stmt.seq`,
`Stmt.ite`, `Stmt.doWhile`, `sexec`), stated on the program counter. No translation to structured
code is trusted, because each rule concerns the decoded instructions themselves.
-/

namespace AMDGPU.Plan

variable {Group : Type} {waves : Nat}

/-- A wave goes from one point to another in program order. -/
def Reaches (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) : Point → Point → Prop :=
  Relation.ReflTransGen (P.Next program access g i)

/-- A wave as launched. -/
def _root_.AMDGPU.Point.initial (regs : Regs) (pc : Nat) : Point := { regs, pc }

/-- A point has one successor, so following a wave visits every instruction it executes. -/
def NextUniqueExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program) (access : Access)
    (g : Group) (i : Fin waves) (x y z : Point),
    P.Next program access g i x y → P.Next program access g i x z → y = z

/-- A conditional: a branch goes to its target or falls through, and both arms reach `y`. Only the
arm that is taken has to be followed. Lanes that disagree run both arms under `EXEC`, which needs no
rule here. -/
def ConditionalExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program) (access : Access)
    (g : Group) (i : Fin waves) (x y : Point) (cond : Cond) (offset : Int) (size : Nat),
    x.finished = false → program x.pc = some (.cbranch cond offset, size) →
    (∀ op ∈ x.vm ++ x.lgkm, op.hazard (.cbranch cond offset) = false) →
    (cond.eval x.regs = true →
      P.Reaches program access g i { x with pc := ((x.pc + size : Nat) + offset).toNat } y) →
    (cond.eval x.regs = false → P.Reaches program access g i { x with pc := x.pc + size } y) →
    P.Reaches program access g i x y

/-- A loop whose body, run from any point satisfying the invariant, either reaches the exit or
satisfies the invariant again with a smaller measure. Neither the trip count nor the body's length
is fixed. -/
def LoopExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program) (access : Access)
    (g : Group) (i : Fin waves) (invariant exit : Point → Prop) (measure : Point → Nat),
    (∀ x, invariant x → ∃ y, P.Reaches program access g i x y ∧
      (exit y ∨ invariant y ∧ measure y < measure x)) →
    ∀ x, invariant x → ∃ y, P.Reaches program access g i x y ∧ exit y

/-- A counted loop with one point for every iteration. -/
def CountedLoopExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program) (access : Access)
    (g : Group) (i : Fin waves) (trips : Nat) (head : Nat → Point),
    (∀ k < trips, P.Reaches program access g i (head k) (head (k + 1))) →
    P.Reaches program access g i (head 0) (head trips)

/-- One run for each wave, given by the points before and after each barrier. Wave `i` of workgroup
`g` passes `barriers g i` barriers, which may depend on the inputs and differ between waves. It
starts interval `k` at `enter g i k` and leaves it at `leave g i k`. A wave that a partial workgroup
lacks starts finished. -/
structure Phases (P : Plan Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (barriers : Group → Fin waves → Nat)
    (enter leave : Group → Fin waves → Nat → Point) : Prop where
  first : ∀ g i, enter g i 0 = { regs := (start.wave g i).regs, pc := (start.wave g i).pc
                                 finished := (enter g i 0).finished }
  launched : ∀ g i, start.wave g i = (enter g i 0).launch
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value
  within : ∀ g i k, k ≤ barriers g i → P.Reaches program access g i (enter g i k) (leave g i k)
  /-- Each step from `leave` to `enter` is the barrier. -/
  barrier : ∀ g i k, k < barriers g i →
    P.Next program access g i (leave g i k) (enter g i (k + 1)) ∧
    (leave g i k).interval = k ∧ (enter g i (k + 1)).interval = k + 1
  finished : ∀ g i, (leave g i (barriers g i)).finished = true ∧
    (leave g i (barriers g i)).interval = barriers g i
  sums_apart : ∀ g i, ∀ op ∈ (leave g i (barriers g i)).issued, ∀ byte,
    op.ReadsAt .global byte ∨ op.StoresAt .global byte → P.Plain .global byte := by
      exact fun _ _ _ _ _ _ => rfl
  sums : ∀ [Fintype Group] word kind, word % 4 = 0 → P.globalSum word = some kind →
    P.globalEnd.read word = (∑ g, ∑ i, contributions word
      (leave g i (barriers g i)).issued).foldl kind.eval (P.globalStart.read word) := by
        intro _ _ _ _ sum; cases sum
  global_covered : ∀ byte, P.Plain .global byte → P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, ∃ k ≤ barriers g i, Covers (leave g i k).issued .global byte
  lds_covered : ∀ g i k, k < barriers g i → ∀ byte, P.ldsAt g (k + 1) byte = P.ldsAt g k byte ∨
    ∃ j, k ≤ barriers g j ∧ Covers (leave g j k).recent .lds byte

/-- Checking the phases of every wave determines all interleaved executions. -/
def PhasesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (start : Machine Group waves)
    (barriers : Group → Fin waves → Nat) (enter leave : Group → Fin waves → Nat → Point),
    P.Phases program access start barriers enter leave →
    ∃ bound, start.Correct program access P.globalEnd bound

end AMDGPU.Plan
