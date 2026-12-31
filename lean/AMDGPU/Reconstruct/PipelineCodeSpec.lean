import AMDGPU.Lowering.Instr.PhaseSpec
import AMDGPU.Reconstruct.PipelineRunSpec
import AMDGPU.Reconstruct.StreamsSpec

/-! Expected statements for the code of arrivals and waits.

`PipelineRunSpec` asks for code that follows a list of arrivals and waits. Here is such code for every list: an atomic
increment for an arrival, and for a wait a loop around an atomic read, as in the rows for `mbarrier`. So the
statements on pipelines hold of programs for the machine, with any order of memory operations and in every fair execution.

One lane is active. It stands for its wave, which is one arrival. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} {waves : Nat}

/-- The instructions follow each other in the program from `pc` on, each with its size. -/
def Lays (program : Program) : Nat → List (Instr × Nat) → Prop
  | _, [] => True
  | pc, (instr, size) :: code => program pc = some (instr, size) ∧ Lays program (pc + size) code

/-- An atomic operation on counter `o`. `SCC` tells whether the word from before is at least the size of a phase. -/
def touch (C : Counters) (o : Nat) (op : AtomicOp) (data : Word) : List (Instr × Nat) :=
  [(.vop1 .mov 1 (.scalar (.lit (BitVec.ofNat 32 (C.place o)))), 2), (.vop1 .mov 2 (.scalar (.lit data)), 2),
    (.atomic op (some 4) (.lds 1 0) 2 0, 2), (waitAll, 1), (.readfirstlane 2 4, 1),
    (.scmp .geU32 (.reg 2) (.lit (BitVec.ofNat 32 (C.expected o))), 2)]

/-- Look at the counter again and again, while its parity is that of `against`. -/
def poll (C : Counters) (o : Nat) (against : SSrc) : List (Instr × Nat) :=
  touch C o .add 0 ++ [(.scselect32 1 (.lit 1) (.lit 0), 1), (.scmp .lgU32 (.reg 1) against, 1), (.cbranch .scc0 (-9), 1)]

/-- An arrival leaves the parity of its phase in `s0`. -/
def Act.code (C : Counters) : Act → List (Instr × Nat)
  | .arrive o _ => touch C o .inc (phaseLimit (C.expected o)) ++ [(.scselect32 0 (.lit 1) (.lit 0), 1)]
  | .parity o p => poll C o (.lit (BitVec.ofNat 32 (p % 2)))
  | .round o => poll C o (.reg 0)

def codeOf (C : Counters) (acts : List Act) : List (Instr × Nat) := acts.flatMap (·.code C) ++ [(.endpgm, 1)]

def Act.counter : Act → Nat
  | .arrive o _ | .parity o _ | .round o => o

/-- The counters are words of LDS apart from each other, of a size that the instructions can count. -/
structure Counters.Fits (C : Counters) : Prop where
  small : ∀ o < C.number, 0 < C.expected o ∧ C.expected o < 2 ^ 31 ∧ C.place o < 2 ^ 32
  apart : ∀ o < C.number, ∀ o' < C.number, o ≠ o' → C.place o + 4 ≤ C.place o' ∨ C.place o' + 4 ≤ C.place o

/-- Every arrival is one, at a counter of the list. -/
def Act.Single (C : Counters) (a : Act) : Prop := a.counter < C.number ∧ ∀ o amount, a = .arrive o amount → amount = 1

/-- Wave `i` stands before its code, with one lane active. -/
structure Ready (program : Program) (C : Counters) (prog : Fin waves → List Act) (g : Group) (start : Machine Group waves) :
    Prop where
  laid : ∀ i, Lays program (start.wave g i).pc (codeOf C (prog i))
  running : ∀ i, (start.wave g i).status = .running
  idle : ∀ i, (start.wave g i).outstanding = []
  one : ∀ i, ∃ lane : Fin 64, ∀ other : Fin 64, (start.wave g i).regs.exec[other] = decide (other = lane)
  ticket : ∀ i, (start.wave g i).regs.sgpr 0 = 0
  zero : ∀ o < C.number, C.word start g o = 0

/-- The code does what the list says. -/
def CodeExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (start : Machine Group waves)
    (C : Counters) (prog : Fin waves → List Act), C.Fits → (∀ i, ∀ a ∈ prog i, a.Single C) → Ready program C prog g start →
    ∃ S : Stages waves, S.counters = C ∧ S.prog = prog ∧ Obeys program g start S

/-- Such programs and states exist for all lists. -/
def ReadyExpected : Prop :=
  ∀ (waves : Nat) (C : Counters) (prog : Fin waves → List Act),
    ∃ (program : Program) (start : Machine Unit waves), Ready program C prog () start

/-- The waves of a loop over ring buffers, with these counters, end in every fair execution, and in no reachable state is
the workgroup stuck before. This holds for all numbers of rings, slots, stages and turns, so for the pipelines of
`KernelsExpected`. `wave` numbers the waves. -/
def StreamsEndExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Streams ι) (waves : Nat) (wave : Fin waves ≃ ι) (C : Counters),
    S.Valid → C.Fits → (∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number) →
    (∀ o phase, C.expected o = S.program.model.need o phase) →
    ∀ (Group : Type) [DecidableEq Group] (program : Program) (g : Group) (start : Machine Group waves),
      Ready program C (fun i => S.program.model.prog (wave i)) g start →
      (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → ∀ i, (m.wave g i).status = .done) ∧
      ∀ run, Execution program start run → Machine.Fair program run →
        ∃ n, ∀ k, n ≤ k → ∀ i, ((run k).wave g i).status = .done ∧ ((run k).wave g i).outstanding = []

/-- Such counters exist for every loop with fewer than `2 ^ 31` waves. They fit if addresses reach them all. -/
def CountersExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] (S : Streams ι), Fintype.card ι < 2 ^ 31 →
    ∃ C : Counters, (∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number) ∧
      (∀ o phase, C.expected o = S.program.model.need o phase) ∧ (∀ o, C.place o = 4 * o) ∧
      (4 * C.number ≤ 2 ^ 32 → C.Fits)

end AMDGPU.Pipeline
