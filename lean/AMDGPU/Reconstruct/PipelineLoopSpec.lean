import AMDGPU.Reconstruct.HandOffSpec
import AMDGPU.Reconstruct.LoopNestSpec
import AMDGPU.Reconstruct.PipelineCopySpec
import AMDGPU.Reconstruct.StreamsSpec

/-! Expected statements for pipelines whose waves run loops.

`PipelineWorkSpec` has the code of every turn one after the other. Here the program has loops, and a scalar register that is set at launch
says how often each runs. So one program serves for all numbers of turns, as the PTX kernels with `Var.ctaTrips` do. The lists of
arrivals and waits come from the program and these numbers. -/

namespace AMDGPU.Pipeline

open Unroll

abbrev Code := List (Instr × Nat)

abbrev Uses := Space → Nat → Use → Prop

/-- The program of a wave. `uses` are the bytes that the operations of a piece of work touch. -/
inductive Routine where
  | work (code : Code) (uses : Uses)
  | act (a : Act)
  | seq (first second : Routine)
  /-- `turns` times, which is the value of `s[source]` at launch. -/
  | loop (counter source turns : Nat) (body : Routine)

variable {Group : Type}

/-- Work with the bytes that it uses. -/
abbrev Piece := Code × Uses

/-- The actions in order, each with the work before it, and the work after the last. -/
abbrev Parts := List (Piece × Act) × Piece

def Piece.join (a b : Piece) : Piece := (a.1 ++ b.1, fun space byte use => a.2 space byte use ∨ b.2 space byte use)

def Parts.join (a b : Parts) : Parts :=
  match b.1 with
  | [] => (a.1, a.2.join b.2)
  | (work, act) :: rest => (a.1 ++ (a.2.join work, act) :: rest, b.2)

def noUse : Uses := fun _ _ _ => False

namespace Routine

/-- The code with its loops. -/
def nest (C : Counters Group) : Routine → Nest
  | work code _ => .block code
  | act a => .block (a.code C)
  | seq first second => .seq (first.nest C) (second.nest C)
  | loop counter source turns body => .loop counter source turns (body.nest C)

/-- What the wave does, turn after turn. The instructions of the loops count as work. -/
def parts : Routine → Parts
  | work code uses => ([], (code, uses))
  | act a => ([(([], noUse), a)], ([], noUse))
  | seq first second => first.parts.join second.parts
  | loop counter source turns body => Parts.join ([], (enter counter source 0, noUse))
      ((List.replicate turns (body.parts.join ([], (again counter 0, noUse)))).foldr Parts.join ([], ([], noUse)))

def acts (r : Routine) : List Act := r.parts.1.map Prod.snd

/-- The work before action `k`, or after the last. -/
def piece (r : Routine) (k : Nat) : Piece := (r.parts.1[k]?.map Prod.fst).getD r.parts.2

/-- The conditions on the work, the actions and the counters of the loops. `s0` to `s2` belong to the synchronization. -/
def Fit [DecidableEq Group] (waves : Nat) (C : Counters Group) (g : Group) : Routine → Prop
  | work code uses => ∃ inside, Serial waves C g code uses inside
  | act a => a.Single C g
  | seq first second => first.Fit waves C g ∧ second.Fit waves C g
  | loop counter _ _ body => 2 < counter ∧ counter < execReg ∧ body.Fit waves C g

end Routine

/-- All waves stand before their programs, and the counters are zero. -/
structure Launches [DecidableEq Group] {waves : Nat} (program : Program) (C : Counters Group) (routine : Group × Fin waves → Routine)
    (kept : List Nat) (facts : Group × Fin waves → List (Nat × Word)) (start : Machine Group waves) : Prop where
  fits : C.Fits
  fit : ∀ i : Group × Fin waves, (routine i).Fit waves C i.1
  proper : ∀ i, ((routine i).nest C).Proper kept (facts i)
  inside : ∀ i : Group × Fin waves, ∀ fact ∈ facts i, fact.1 ∈ kept
  laid : ∀ i : Group × Fin waves, Lays program (start.wave i.1 i.2).pc (((routine i).nest C).code ++ [(.endpgm, 1)])
  between : ∀ i : Group × Fin waves, Between 0 (start.wave i.1 i.2)
  holds : ∀ i : Group × Fin waves, Holds (facts i) (start.wave i.1 i.2).regs
  zero : ∀ o < C.number, C.word start o = 0
  clean : C.Clean start

/-- Such a program takes the steps of straight code with the same work and actions. -/
def RoutineExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (program : Program) (C : Counters Group)
    (routine : Group × Fin waves → Routine) (kept : List Nat) (facts : Group × Fin waves → List (Nat × Word)) (start : Machine Group waves),
    Launches program C routine kept facts start →
    ∃ (flat : Program) (place : Group → Fin waves → Nat → Nat) (begin : Machine Group waves), start = aim place begin ∧
      Unrolls program flat place begin ∧ Moves flat place begin ∧
      WorkReady flat C id (fun i k => ((routine i).piece k).1) (fun i => (routine i).acts) begin ∧ Quiet flat C id begin ∧
      ∀ i k, ∃ inside, Serial waves C i.1 ((routine i).piece k).1 ((routine i).piece k).2 inside

/-- The lists of the waves, which may be numbered in another way. -/
def routineModel {waves : Nat} (C : Counters Group) (routine : Group × Fin waves → Routine) {ι : Type} (site : ι ≃ Group × Fin waves) : Model ι :=
  ⟨fun i => (routine (site i)).acts, fun o _ => C.expected o⟩

/-- The bytes that wave `i` uses after `k` actions. -/
def routineUses {waves : Nat} (C : Counters Group) (routine : Group × Fin waves → Routine) :
    Group × Fin waves → Nat → Space → Nat → Use → Prop :=
  workUses C (fun i k => ((routine i).piece k).2) fun i => (routine i).acts

/-- So if the lists have a plan, the program with its loops cannot get stuck and ends in every fair execution. If the plan also keeps
apart what two waves use, no two operations race. This holds for every number of turns that has a plan. What a wave of another workgroup
reads then is another question (`RoutineCrossGroupExpected`). -/
def RoutineEndsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (program : Program) (C : Counters Group)
    (routine : Group × Fin waves → Routine) (kept : List Nat) (facts : Group × Fin waves → List (Nat × Word)) (start : Machine Group waves)
    (ι : Type) [Fintype ι] [DecidableEq ι] (site : ι ≃ Group × Fin waves) (P : Model.Plan ι), Launches program C routine kept facts start →
    let M := routineModel C routine site
    M.Scheduled P →
    (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → m.Finished) ∧
    (∀ run, Execution program start run → Machine.Fair program run → ∃ n, ∀ k, n ≤ k → (run k).Finished) ∧
    ((∀ i j k l space byte a b, i ≠ j → k ≤ (M.prog i).length → l ≤ (M.prog j).length → (space = .lds → (site i).1 = (site j).1) → routineUses C routine (site i) k space byte a →
      routineUses C routine (site j) l space byte b → a.Clashes b → Apart M P (i, k) (j, l) ∨ Apart M P (j, l) (i, k)) →
      ∀ m, start.Reachable program m → ¬m.Race)

/-- What one wave hands to another through global memory, when they may be in two workgroups. The plan alone does not give the reader the
new value. The writer needs a write-back before its arrival, and a reader that uses loads an invalidation after its wait, as `Handing`
says. `follow` are the actions that the waves have done: the counters hold their arrivals, and each wave has operations of its current
piece of work only. -/
def RoutineCrossGroupExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (program : Program) (C : Counters Group)
    (routine : Group × Fin waves → Routine) (kept : List Nat) (facts : Group × Fin waves → List (Nat × Word)) (start : Machine Group waves)
    (ι : Type) [Fintype ι] [DecidableEq ι] (site : ι ≃ Group × Fin waves) (P : Model.Plan ι), Launches program C routine kept facts start →
    start.Launched →
    let M := routineModel C routine site
    M.Scheduled P → ∀ run, Execution program start run → ∃ follow : Nat → State ι, M.Run follow ∧
      (∀ n, (∀ o < C.number, C.word (run n) o = M.count (follow n) o % (2 * C.expected o)) ∧
        ∀ i, ∀ op ∈ ((run n).wave (site i).1 (site i).2).outstanding, ∀ space byte,
          (op.WritesAt space byte → routineUses C routine (site i) ((follow n).pos i) space byte (.of op .write)) ∧
          (op.ReadsAt space byte → routineUses C routine (site i) ((follow n).pos i) space byte (.of op .read))) ∧
      ∀ i k j l byte, routineUses C routine (site j) l .global byte .read → Apart M P (i, k) (j, l) →
        (∀ h q use, routineUses C routine (site h) q .global byte use → use ≠ .read →
          h = i ∧ q ≤ k ∨ Apart M P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart M P (j, l) (h, q)) →
        Handing run (site i) (site j) (fun n => (follow n).pos i) (fun n => (follow n).pos j) k l byte

/-- A byte only changes in a step of a wave whose work, or whose counter, writes it. So if one wave alone writes it in global memory, no
other wave changes it at any time, and a byte that none writes keeps its value. If the waves that write it are in one workgroup, the
dispatch can only leave its last value, in whatever order the caches are written back. -/
def OneWriterExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (program : Program) (C : Counters Group)
    (routine : Group × Fin waves → Routine) (kept : List Nat) (facts : Group × Fin waves → List (Nat × Word)) (start : Machine Group waves)
    (ι : Type) [Fintype ι] [DecidableEq ι] (site : ι ≃ Group × Fin waves) (P : Model.Plan ι), Launches program C routine kept facts start →
    (routineModel C routine site).Scheduled P →
    ∀ m, start.Reachable program m →
      (∀ m' g space byte, m.Step program m' → m'.memory g space byte ≠ m.memory g space byte →
        ∃ i, (space = .lds → i.1 = g) ∧ m'.wave i.1 i.2 ≠ m.wave i.1 i.2 ∧ ∃ k use, use ≠ .read ∧ routineUses C routine i k space byte use) ∧
      (∀ g space byte, (∀ i k use, (space = .lds → i.1 = g) → routineUses C routine i k space byte use → use = .read) →
        m.memory g space byte = start.memory g space byte) ∧
      ∀ g byte, start.Private g byte → (∀ i k use, i.1 ≠ g → routineUses C routine i k .global byte use → use = .read) →
        ∀ memory, m.Leaves memory → memory byte = m.global byte

/-- The blocks of such programs leave the counters of the loops alone: the code of an action writes `s0` to `s2`, and a copy writes
`EXEC`. -/
def SteadyExpected : Prop :=
  ∀ (Group : Type) (C : Counters Group) (kept : List Nat), (∀ s ∈ kept, 2 < s ∧ s < execReg) →
    (∀ a : Act, Steady kept (a.code C)) ∧ ∀ c : Copy, Steady kept c.code

/-! ### A ring with a number of items that is known at launch -/

/-- One ring with `K` slots and `n` items. -/
def ring (ι : Type) (K n : Nat) (producer : ι → Bool) : Streams ι where
  steps := n
  rings := 1
  slots _ := K
  on _ _ := true
  hold _ := false
  ahead _ := false
  producer i _ := producer i
  consumer i _ := !producer i
  barriers := 0
  meets _ _ := false
  member _ _ := false

/-- The actions for an item. They are the same after `2 * K` items, when slots and parities are back. -/
def ringTurn (K : Nat) (producer : Bool) (n : Nat) : List Act :=
  if producer then (if K ≤ n then [.parity (Rings.empty 0 (n % K)) ((n / K - 1) % 2)] else []) ++ [.arrive (Rings.full 0 (n % K)) 1]
  else [.parity (Rings.full 0 (n % K)) (n / K % 2), .arrive (Rings.empty 0 (n % K)) 1]

def inOrder : List Act → Routine
  | [] => .work [] noUse
  | a :: rest => .seq (.act a) (inOrder rest)

/-- The first `2 * K` items, and a loop that passes `2 * K` in each turn. `s4` has the number of turns, and `s3` counts them. -/
def ringRoutine (K turns : Nat) (producer : Bool) : Routine :=
  .seq (inOrder ((List.range (2 * K)).flatMap (ringTurn K producer)))
    (.loop 3 4 turns (inOrder ((List.range' (2 * K) (2 * K)).flatMap (ringTurn K producer))))

/-- The code does not depend on the number of turns, and its list is that of the ring with `2 * K * (turns + 1)` items. So one
program ends for every number of turns below `2 ^ 32`, without a race. -/
def RingLoopExpected : Prop :=
  ∀ (K : Nat), 0 < K →
    (∀ (Group : Type) (C : Counters Group) producer turns turns', ((ringRoutine K turns producer).nest C).code = ((ringRoutine K turns' producer).nest C).code) ∧
    (∀ (ι : Type) [Fintype ι] (producer : ι → Bool) turns i,
      (ringRoutine K turns (producer i)).acts = (ring ι K (2 * K * (turns + 1)) producer).program.model.prog i) ∧
    ∀ (waves : Nat) (producer : Fin waves → Bool), waves < 2 ^ 31 → (∃ i, producer i = true) → (∃ i, producer i = false) →
      12 * Nat.pair 0 K ≤ 2 ^ 32 →
      ∃ (C : Counters Unit) (program : Program) (start : Word → Machine Unit waves),
        (∀ turns, start turns = { start 0 with wave := fun g i =>
          { (start 0).wave g i with regs := ((start 0).wave g i).regs.set (.s 4 turns) } }) ∧
        ∀ turns < 2 ^ 32, let begin := start (BitVec.ofNat 32 turns)
          Launches program C (fun i => ringRoutine K turns (producer i.2)) [3, 4] (fun _ => [(4, BitVec.ofNat 32 turns)]) begin ∧
          (∀ m, begin.Reachable program m → (∀ m', ¬m.Step program m') → m.Finished) ∧
          (∀ run, Execution program begin run → Machine.Fair program run → ∃ n, ∀ k, n ≤ k → (run k).Finished) ∧
          ∀ m, begin.Reachable program m → ¬m.Race

end AMDGPU.Pipeline
