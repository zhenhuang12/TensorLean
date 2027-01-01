import AMDGPU.Reconstruct.PipelineCodeSpec
import AMDGPU.Reconstruct.UnrollSpec

/-! Expected statements for programs with counted loops.

The text of the program is fixed. How often a loop runs is in a scalar register, so an argument of the kernel may say it. Loops may
follow each other and contain each other, and a loop may run no time at all. The straight code has the instructions of each turn
one after the other. The program takes the same steps, as `UnrollSpec` says, for all numbers of turns. -/

namespace AMDGPU.Unroll

open Machine Pipeline

def words (code : List (Instr × Nat)) : Nat := (code.map (·.2)).sum

/-- Code of one wave. A loop counts down in `s[counter]` from the value of `s[source]`, which is `turns`. -/
inductive Nest where
  | block (code : List (Instr × Nat))
  | seq (first second : Nest)
  | loop (counter source turns : Nat) (body : Nest)

/-- Before the loop. Without turns the branch leaves it out. -/
def enter (counter source skip : Nat) : List (Instr × Nat) :=
  [(.smov counter (.reg source), 1), (.scmp .lgU32 (.reg counter) (.lit 0), 1), (.cbranch .scc0 skip, 1)]

/-- At the end of a turn. -/
def again (counter back : Nat) : List (Instr × Nat) :=
  [(.sop2 .subU32 counter (.reg counter) (.lit 1), 1), (.scmp .lgU32 (.reg counter) (.lit 0), 1), (.cbranch .scc1 (-(back : Int)), 1)]

namespace Nest

/-- The program. -/
def code : Nest → List (Instr × Nat)
  | block code => code
  | seq first second => first.code ++ second.code
  | loop counter source _ body => enter counter source (words body.code + 3) ++ body.code ++ again counter (words body.code + 3)

/-- The straight code. The branches of the loops go to the next instruction there. -/
def straight : Nest → List (Instr × Nat)
  | block code => code
  | seq first second => first.straight ++ second.straight
  | loop counter source turns body => enter counter source 0 ++ (List.replicate turns (body.straight ++ again counter 0)).flatten

end Nest

/-- What an instruction of a block does: it goes on in the block or right behind it, and leaves the registers of `kept`. So do
the operations that it starts. -/
structure Steady (kept : List Nat) (code : List (Instr × Nat)) : Prop where
  positive : ∀ entry ∈ code, 0 < entry.2
  step : ∀ n entry, code[n]? = some entry → ∀ r : Regs,
    (∃ writes stop, stop ≤ code.length ∧ stop ≠ n ∧ (∀ start, entry.1.effect r (start + words (code.take (n + 1))) =
      .regs writes (start + words (code.take stop))) ∧ ∀ s ∈ kept, (r.setAll writes).sgpr s = r.sgpr s) ∨
    ∃ effect, (∀ next, entry.1.effect r next = effect) ∧ (∀ writes pc, effect ≠ .regs writes pc) ∧ effect ≠ .exit ∧
      ∀ queue op, effect = .memory queue op → ∀ views (r : Regs), ∀ s ∈ kept, (r.setAll (op.loaded views)).sgpr s = r.sgpr s

/-- The registers have these values. -/
def Holds (facts : List (Nat × Word)) (r : Regs) : Prop := ∀ fact ∈ facts, r.sgpr fact.1 = fact.2

/-- The blocks leave the registers of `kept` alone, which are those of the loops. A loop has a counter of its own, and the number of
its turns is known from `facts`. -/
def Nest.Proper (kept : List Nat) : List (Nat × Word) → Nest → Prop
  | _, block code => Steady kept code
  | facts, seq first second => first.Proper kept facts ∧ second.Proper kept facts
  | facts, loop counter source turns body => counter ∈ kept ∧ counter ∉ facts.map Prod.fst ∧ (source, BitVec.ofNat 32 turns) ∈ facts ∧
      turns < 2 ^ 32 ∧ ∀ left : Word, body.Proper kept ((counter, left) :: facts)

/-- The waves run such code, each its own, and stand before it. The facts hold at launch. -/
structure Starts {Group : Type} {waves : Nat} (program : Program) (nest : Group → Fin waves → Nest) (kept : List Nat)
    (facts : Group → Fin waves → List (Nat × Word)) (start : Machine Group waves) : Prop where
  proper : ∀ g i, (nest g i).Proper kept (facts g i)
  inside : ∀ g i, ∀ fact ∈ facts g i, fact.1 ∈ kept
  laid : ∀ g i, Lays program (start.wave g i).pc ((nest g i).code ++ [(.endpgm, 1)])
  idle : ∀ g i, (start.wave g i).outstanding = []
  holds : ∀ g i, Holds (facts g i) (start.wave g i).regs

/-- There is straight code for it, from the same state except for the places. With `StatesExpected` and `ExecutionsExpected` the
program has the executions of that code, for every number of turns. -/
def NestExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (program : Program) (nest : Group → Fin waves → Nest) (kept : List Nat)
    (facts : Group → Fin waves → List (Nat × Word)) (start : Machine Group waves), Starts program nest kept facts start →
    ∃ (flat : Program) (place : Group → Fin waves → Nat → Nat) (begin : Machine Group waves), start = aim place begin ∧
      (∀ g i, Lays flat (begin.wave g i).pc ((nest g i).straight ++ [(.endpgm, 1)])) ∧
      Unrolls program flat place begin ∧ Moves flat place begin

/-- A body that writes the counter is refused, and one that writes another register is not. -/
def WrittenExpected : Prop :=
  let twice (dst : Nat) : Nest := .loop 3 4 2 (.block [(.smov dst (.lit 1), 1)])
  ¬(twice 3).Proper [3, 4] [(4, 2)] ∧ (twice 5).Proper [3, 4] [(4, 2)]

end AMDGPU.Unroll
