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

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- The instructions follow each other in the program from `pc` on, each with its size. -/
def Lays (program : Program) : Nat → List (Instr × Nat) → Prop
  | _, [] => True
  | pc, (instr, size) :: code => program pc = some (instr, size) ∧ Lays program (pc + size) code

/-- The address form of a counter. `v6` and `v7` hold its address. -/
def Counters.address (C : Counters Group) (o : Nat) : Address :=
  match C.home o with
  | none => .global 6 0
  | some _ => .lds 6 0

/-- An atomic operation on counter `o`. `SCC` tells whether the word from before is at least the size of a phase. -/
def touch (C : Counters Group) (o : Nat) (op : AtomicOp) (data : Word) : List (Instr × Nat) :=
  [(.vop1 .mov 6 (.scalar (.lit (BitVec.ofNat 32 (C.place o)))), 2), (.vop1 .mov 7 (.scalar (.lit (BitVec.ofNat 32 (C.place o / 2 ^ 32)))), 2),
    (.vop1 .mov 2 (.scalar (.lit data)), 2), (.atomic op (some 4) (C.address o) 2 0, 2), (waitAll, 1), (.readfirstlane 2 4, 1),
    (.scmp .geU32 (.reg 2) (.lit (BitVec.ofNat 32 (C.expected o))), 2)]

/-- Look at the counter again and again, while its parity is that of `against`. -/
def poll (C : Counters Group) (o : Nat) (against : SSrc) : List (Instr × Nat) :=
  touch C o .add 0 ++ [(.scselect32 1 (.lit 1) (.lit 0), 1), (.scmp .lgU32 (.reg 1) against, 1), (.cbranch .scc0 (-9), 1)]

/-- An arrival leaves the parity of its phase in `s0`. -/
def Act.code (C : Counters Group) : Act → List (Instr × Nat)
  | .arrive o _ => touch C o .inc (phaseLimit (C.expected o)) ++ [(.scselect32 0 (.lit 1) (.lit 0), 1)]
  | .parity o p => poll C o (.lit (BitVec.ofNat 32 (p % 2)))
  | .round o => poll C o (.reg 0)

def codeOf (C : Counters Group) (acts : List Act) : List (Instr × Nat) := acts.flatMap (·.code C) ++ [(.endpgm, 1)]

/-- The counters are words apart from each other, of a size that the instructions can count. -/
structure Counters.Fits (C : Counters Group) : Prop where
  small : ∀ o < C.number, 0 < C.expected o ∧ C.expected o < 2 ^ 31 ∧ C.place o < if (C.home o).isSome then 2 ^ 32 else 2 ^ 64
  apart : ∀ o < C.number, ∀ o' < C.number, o ≠ o' → C.home o = C.home o' → C.place o + 4 ≤ C.place o' ∨ C.place o' + 4 ≤ C.place o

/-- Every arrival is one, at a counter of the list that a wave of workgroup `g` can reach. -/
def Act.Single (C : Counters Group) (g : Group) (a : Act) : Prop :=
  a.counter < C.number ∧ (∀ h, C.home a.counter = some h → h = g) ∧ ∀ o amount, a = .arrive o amount → amount = 1

/-- Wave `i` stands before its code, with one lane active. -/
structure Ready (program : Program) (C : Counters Group) (site : ι → Group × Fin waves) (prog : ι → List Act)
    (start : Machine Group waves) : Prop where
  laid : ∀ i, Lays program (start.wave (site i).1 (site i).2).pc (codeOf C (prog i))
  running : ∀ i, (start.wave (site i).1 (site i).2).status = .running
  idle : ∀ i, (start.wave (site i).1 (site i).2).outstanding = []
  one : ∀ i, ∃ lane : Fin 64, ∀ other : Fin 64, (start.wave (site i).1 (site i).2).regs.exec[other] = decide (other = lane)
  ticket : ∀ i, (start.wave (site i).1 (site i).2).regs.sgpr 0 = 0
  zero : ∀ o < C.number, C.word start o = 0
  clean : C.Clean start

/-- Waves that take no part leave the counters alone. For LDS this holds if all waves of the workgroup take part
(`AloneExpected`), and for all counters if there are no other waves. -/
def Quiet (program : Program) (C : Counters Group) (site : ι → Group × Fin waves) (start : Machine Group waves) : Prop :=
  ∀ m m' agent, start.Reachable program m → Machine.Agent.Acts program m m' agent →
    (∀ i, ¬agent.Serves (site i).1 (site i).2) → 
      (∀ o < C.number, C.word m' o = C.word m o) ∧ (C.Clean m → C.Clean m')

/-- The code does what the list says. -/
def CodeExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) (program : Program) (start : Machine Group waves)
    (C : Counters Group) (site : ι → Group × Fin waves) (prog : ι → List Act), C.Fits → Function.Injective site →
    (∀ i, ∀ a ∈ prog i, a.Single C (site i).1) → Ready program C site prog start → Quiet program C site start →
    ∃ S : Stages Group waves ι, S.counters = C ∧ S.site = site ∧ S.prog = prog ∧ Obeys program start S

/-- Such programs and states exist for all lists. -/
def ReadyExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (C : Counters Group) (prog : Group × Fin waves → List Act),
    ∃ (program : Program) (start : Machine Group waves), Ready program C id prog start ∧ Quiet program C id start

/-- The waves of a loop over ring buffers, with these counters, end in every fair execution, and in no reachable state is
the machine stuck before. The waves may be spread over workgroups, if the counters that they share are in global memory. This holds for all numbers of rings, slots, stages and turns, so for the pipelines of
`KernelsExpected`. -/
def StreamsEndExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Streams ι) (Group : Type) [DecidableEq Group] (waves : Nat)
    (site : ι → Group × Fin waves) (C : Counters Group), S.Valid → C.Fits → Function.Injective site →
    (∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number ∧ ∀ h, C.home a.counter = some h → h = (site i).1) →
    (∀ o phase, C.expected o = S.program.model.need o phase) →
    ∀ (program : Program) (start : Machine Group waves), Ready program C site S.program.model.prog start → Quiet program C site start →
      let wave (m : Machine Group waves) (i : ι) := m.wave (site i).1 (site i).2
      (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → ∀ i, (wave m i).status = .done) ∧
      ∀ run, Execution program start run → Machine.Fair program run →
        ∃ n, ∀ k, n ≤ k → ∀ i, (wave (run k) i).status = .done ∧ (wave (run k) i).outstanding = []

/-- A bound for the numbers of the counters, if no ring has more than `K` slots. -/
def Streams.counters (S : Streams ι) (K : Nat) : Nat := 3 * max S.rings K ^ 2 + 3 * S.barriers + 1

/-- Such counters exist for every loop with fewer than `2 ^ 31` waves, in LDS or global memory. They fit if addresses reach them. -/
def CountersExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] (S : Streams ι) (Group : Type) (home : Option Group), Fintype.card ι < 2 ^ 31 →
    ∃ C : Counters Group, (∀ o, C.home o = home) ∧ (∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number) ∧
      (∀ o phase, C.expected o = S.program.model.need o phase) ∧ (∀ o, C.place o = 4 * o) ∧
      ((4 * C.number ≤ if home.isSome then 2 ^ 32 else 2 ^ 64) → C.Fits) ∧
      ∀ K, S.Valid → (∀ r < S.rings, S.slots r ≤ K) → C.number ≤ S.counters K

end AMDGPU.Pipeline
