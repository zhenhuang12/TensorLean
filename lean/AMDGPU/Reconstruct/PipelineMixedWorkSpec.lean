import AMDGPU.Reconstruct.PipelineMixedSpec
import AMDGPU.Reconstruct.PipelineWorkSpec

/-! Expected statements for the code of waves that use `s_barrier` and polled counters.

The program of a wave is made of sections with `s_barrier` between them. In a section the wave works, arrives at counters and polls them, as in
`PipelineWorkSpec`. So such a program meets the conditions of `PipelineMixedSpec`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- The actions of a section, the work before each of them and after the last, with the bytes that it uses, and the conditions inside it. -/
structure Section where
  acts : List Act
  work : Nat → List (Instr × Nat)
  uses : Nat → Space → Nat → Use → Prop
  inside : Nat → Nat → Nat → Wave → Prop

/-- What is asked of a section of a wave of workgroup `g`. Its work does not end the wave, and a wait for the phase of the last arrival comes after
an arrival in the section. -/
structure Section.Good (waves : Nat) (C : Counters Group) (g : Group) (s : Section) : Prop where
  single : ∀ a ∈ s.acts, a.Single C g
  serial : ∀ k ≤ s.acts.length, Serial waves C g (s.work k) (s.uses k) (s.inside k)
  stays : ∀ k, ∀ entry ∈ s.work k, entry.1 ≠ .endpgm
  arrived : ∀ (k o : Nat), s.acts[k]? = some (Act.round o) → ∃ j < k, ∃ o' amount, s.acts[j]? = some (Act.arrive o' amount)

/-- `workCode` without the end. -/
def openCode (C : Counters Group) (work : Nat → List (Instr × Nat)) : Nat → List Act → List (Instr × Nat)
  | k, [] => work k
  | k, a :: acts => work k ++ (a.code C ++ openCode C work (k + 1) acts)

def mixedCode (C : Counters Group) : Section → List Section → List (Instr × Nat)
  | s, [] => openCode C s.work 0 s.acts ++ [(.endpgm, 1)]
  | s, next :: rest => openCode C s.work 0 s.acts ++ (.barrier, 1) :: mixedCode C next rest

/-- The list of the wave. At the barrier it arrives at the counter `gate` and waits. -/
def mixedActs (gate : Nat) : Section → List Section → List Act
  | s, [] => s.acts
  | s, next :: rest => s.acts ++ .arrive gate 1 :: .round gate :: mixedActs gate next rest

/-- What the wave uses after `k` actions of this list. At the barrier it uses nothing. -/
def mixedUses (C : Counters Group) : Section → List Section → Nat → Space → Nat → Use → Prop
  | s, rest, k, space, byte, use =>
    if k ≤ s.acts.length then
      s.uses k space byte use ∨ use = .atomic ∧ ∃ a, s.acts[k]? = some a ∧
        space = (if (C.home a.counter).isSome then .lds else .global) ∧ C.place a.counter ≤ byte ∧ byte < C.place a.counter + 4
    else match rest with
      | [] => False
      | next :: rest => s.acts.length + 2 ≤ k ∧ mixedUses C next rest (k - (s.acts.length + 2)) space byte use

/-- All waves stand before their programs, and the counters are zero. Waves of one workgroup have the same number of sections. -/
structure Sectioned (program : Program) (C : Counters Group) (gate : Group → Nat) (site : ι → Group × Fin waves) (first : ι → Section)
    (rest : ι → List Section) (start : Machine Group waves) : Prop where
  fits : C.Fits
  apart : Function.Injective site
  whole : ∀ i j, ∃ i', site i' = ((site i).1, j)
  beyond : ∀ g, C.number ≤ gate g
  distinct : Function.Injective gate
  size : ∀ g, C.expected (gate g) = waves
  good : ∀ i, ∀ s ∈ first i :: rest i, s.Good waves C (site i).1
  level : ∀ i j, (site i).1 = (site j).1 → (rest i).length = (rest j).length
  laid : ∀ i, Lays program (start.wave (site i).1 (site i).2).pc (mixedCode C (first i) (rest i))
  between : ∀ i, Between 0 (start.wave (site i).1 (site i).2)
  zero : ∀ o < C.number, C.word start o = 0
  clean : C.Clean start
  quiet : Quiet program C site start

/-- Such a program follows its list, and uses no more than the work and the counters. -/
def SectionsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) (program : Program) (start : Machine Group waves) (C : Counters Group) (gate : Group → Nat)
    (site : ι → Group × Fin waves) (first : ι → Section) (rest : ι → List Section), Sectioned program C gate site first rest start →
    ∃ S : Stages Group waves ι, S.counters = C ∧ S.site = site ∧ S.prog = (fun i => mixedActs (gate (site i).1) (first i) (rest i)) ∧ Mixes program start S gate ∧
      ∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
        (op.WritesAt space byte → mixedUses C (first i) (rest i) k space byte (.of op .write)) ∧
          (op.ReadsAt space byte → mixedUses C (first i) (rest i) k space byte (.of op .read))

/-- So if the lists have a plan, the program is never stuck before its end and ends in every fair execution, and if the plan keeps apart
what two waves use, no two operations race. -/
def SectionsEndExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program) (start : Machine Group waves) (C : Counters Group)
    (gate : Group → Nat) (site : ι ≃ Group × Fin waves) (first : ι → Section) (rest : ι → List Section) (P : Model.Plan ι),
    Sectioned program C gate site first rest start →
    let M : Model ι := ⟨fun i => mixedActs (gate (site i).1) (first i) (rest i), fun o _ => C.expected o⟩
    M.Scheduled P →
    (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → m.Finished) ∧
    (∀ run, Execution program start run → Machine.Fair program run → ∃ n, ∀ k, n ≤ k → (run k).Finished) ∧
    ((∀ i j k l space byte a b, i ≠ j → (space = .lds → (site i).1 = (site j).1) → mixedUses C (first i) (rest i) k space byte a →
      mixedUses C (first j) (rest j) l space byte b → a.Clashes b → Apart M P (i, k) (j, l) ∨ Apart M P (j, l) (i, k)) →
      ∀ m, start.Reachable program m → ¬m.Race)

/-- Two waves of one workgroup. Wave 0 arrives at a counter in LDS and wave 1 polls it, and then both meet at `s_barrier` two times. Their
program has both kinds of synchronization, a state to start from exists, and it ends in every fair execution. -/
def SectionsSampleExpected : Prop :=
  let C : Counters Unit := ⟨1, fun _ => some (), fun _ => 1024, fun o => if o = 1 then 2 else 1⟩
  let free (acts : List Act) : Section := ⟨acts, fun _ => [], fun _ _ _ _ => False, fun _ t _ w => Between t w⟩
  let first (i : Fin 2) : Section := free (if i = 0 then [.arrive 0 1] else [.parity 0 0])
  let rest (_ : Fin 2) : List Section := [free [], free []]
  ∃ (program : Program) (start : Machine Unit 2), Sectioned program C (fun _ => 1) (fun i => ((), i)) first rest start ∧
    (mixedCode C (first 0) (rest 0)).count (.barrier, 1) = 2 ∧
    (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → m.Finished) ∧
    (∀ run, Execution program start run → Machine.Fair program run → ∃ n, ∀ k, n ≤ k → (run k).Finished) ∧
    ∀ m, start.Reachable program m → ¬m.Race

/-- Programs and states exist for all sections whose instructions have a size. -/
def SectionsReadyExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (C : Counters Group) (first : Group × Fin waves → Section)
    (rest : Group × Fin waves → List Section), (∀ i, ∀ entry ∈ mixedCode C (first i) (rest i), 0 < entry.2) →
    ∃ (program : Program) (start : Machine Group waves), (∀ i, Lays program (start.wave i.1 i.2).pc (mixedCode C (first i) (rest i))) ∧
      (∀ i : Group × Fin waves, Between 0 (start.wave i.1 i.2)) ∧ (∀ o < C.number, C.word start o = 0) ∧ C.Clean start ∧ Quiet program C id start

end AMDGPU.Pipeline
