import AMDGPU.Reconstruct.PipelineCheckSpec
import AMDGPU.Reconstruct.PipelineLoopSpec
import Mathlib.Logic.Equiv.Fin.Basic

/-! Expected statements for the decision whether a program is a pipeline that ends without races.

The input is the program, as the decoder gives it, and for each wave what it is meant to do: copies, arrivals and waits, and loops whose
numbers of turns are those of this launch. `check` compares the program with that, takes the lists of arrivals and waits from it, and decides the
conditions of the plan and of the separation of all bytes. Nothing is taken from the description without a check. -/

namespace AMDGPU.Pipeline

open Unroll

/-- The program of a wave that copies tiles. -/
inductive Plain where
  | act (a : Act)
  | copies (list : List Copy)
  | seq (first second : Plain)
  | loop (counter source turns : Nat) (body : Plain)

/-- The copies before each action and after the last. -/
abbrev Copied := List (List Copy × Act) × List Copy

def Copied.join (a b : Copied) : Copied :=
  match b.1 with
  | [] => (a.1, a.2 ++ b.2)
  | (copies, act) :: rest => (a.1 ++ (a.2 ++ copies, act) :: rest, b.2)

namespace Plain

def routine : Plain → Routine
  | act a => .act a
  | copies list => .work (Pipeline.copies list) (copiesUse list)
  | seq first second => .seq first.routine second.routine
  | loop counter source turns body => .loop counter source turns body.routine

def parts : Plain → Copied
  | act a => ([([], a)], [])
  | copies list => ([], list)
  | seq first second => first.parts.join second.parts
  | loop _ _ turns body => (List.replicate turns body.parts).foldr Copied.join ([], [])

def acts (p : Plain) : List Act := p.parts.1.map Prod.snd

/-- The copies before action `k`. -/
def copiesAt (p : Plain) (k : Nat) : List Copy := (p.parts.1[k]?.map Prod.fst).getD p.parts.2

variable {Group : Type}

/-- The actions are single arrivals at counters that the workgroup reaches, the copies fit and spare the counters, and each loop has a
counter of its own and the number of turns that its source register has at launch. `taken` are the counters of the loops around. -/
def Good (C : Counters Group) (g : Group) (facts : List (Nat × Word)) : List Nat → Plain → Prop
  | _, act a => a.Single C g
  | _, copies list => ∀ c ∈ list, c.Fits ∧ c.Clear C g
  | taken, seq first second => first.Good C g facts taken ∧ second.Good C g facts taken
  | taken, loop counter source turns body => 2 < counter ∧ counter < execReg ∧ counter ∉ taken ∧ counter ∉ facts.map Prod.fst ∧
      (source, BitVec.ofNat 32 turns) ∈ facts ∧ turns < 2 ^ 32 ∧ body.Good C g facts (counter :: taken)

end Plain

/-- No register has two values. Else no launch meets the facts. -/
def Agree (facts : List (Nat × Word)) : Prop := ∀ a ∈ facts, ∀ b ∈ facts, a.1 = b.1 → a = b

/-- A launch of `groups` workgroups with `waves` waves each. Wave `i` of workgroup `g` has the number `g * waves + i`. -/
structure Setup (groups waves : Nat) where
  program : Program
  /-- For each counter the workgroup whose LDS has it, or `none` for global memory, its address, and the arrivals that a phase takes. -/
  counter : List (Option (Fin groups) × Nat × Nat)
  wave : Fin groups × Fin waves → Plain
  pc : Fin groups × Fin waves → Nat
  /-- The registers that hold the numbers of turns. -/
  facts : Fin groups × Fin waves → List (Nat × Word)
  /-- The phase that each action belongs to. -/
  num : Fin groups × Fin waves → List Nat
  phases : List Nat

namespace Setup

variable {groups waves : Nat} (S : Setup groups waves)

def counters : Counters (Fin groups) where
  number := S.counter.length
  home o := S.counter[o]?.bind (·.1)
  place o := (S.counter[o]?.map (·.2.1)).getD 0
  expected o := (S.counter[o]?.map (·.2.2)).getD 1

/-- The lists of the program with the numbers of the plan. -/
def listing : Listing where
  waves := (List.finRange (groups * waves)).map fun i => (S.wave (finProdFinEquiv.symm i)).acts.zipIdx.map fun entry =>
    (entry.1, (S.num (finProdFinEquiv.symm i)).getD entry.2 0)
  need := S.counter.map (·.2.2)
  phases := S.phases

abbrev Index := Fin S.listing.waves.length

/-- The wave with this number. -/
def site : S.Index ≃ Fin groups × Fin waves :=
  (finCongr (by simp [listing])).trans finProdFinEquiv.symm

/-- The bytes that a wave uses after `k` actions. -/
def uses (i : S.Index) (k : Nat) (space : Space) (byte : Nat) (use : Use) : Prop :=
  (∃ c ∈ (S.wave (S.site i)).copiesAt k, c.uses space byte use) ∨ use = .atomic ∧ ∃ a, (S.wave (S.site i)).acts[k]? = some a ∧
    space = (if (S.counters.home a.counter).isSome then .lds else .global) ∧
      S.counters.place a.counter ≤ byte ∧ byte < S.counters.place a.counter + 4

/-- The conditions on the program and the plan. -/
structure Right : Prop where
  fits : S.counters.Fits
  /-- `s0` to `s2` belong to the synchronization. -/
  sources : ∀ i, ∀ fact ∈ S.facts i, 2 < fact.1 ∧ fact.1 < execReg
  alike : ∀ i, Agree (S.facts i)
  good : ∀ i, (S.wave i).Good S.counters i.1 (S.facts i) []
  /-- The program has the code of each wave at its place. -/
  laid : ∀ i, Lays S.program (S.pc i) (((S.wave i).routine.nest S.counters).code ++ [(.endpgm, 1)])
  scheduled : S.listing.model.Scheduled S.listing.plan
  apart : ∀ i j k l space byte a b, i ≠ j → k ≤ (S.wave (S.site i)).acts.length → l ≤ (S.wave (S.site j)).acts.length →
    (space = .lds → (S.site i).1 = (S.site j).1) → S.uses i k space byte a → S.uses j l space byte b → a.Clashes b → Apart S.listing.model S.listing.plan (i, k) (j, l) ∨ Apart S.listing.model S.listing.plan (j, l) (i, k)

/-! ### The decision -/

/-- Bytes from `first` on, and how they are used. -/
structure Range where
  space : Space
  first : Nat
  size : Nat
  use : Use

/-- The byte ranges of `uses`. -/
def ranges (i : Fin groups × Fin waves) (k : Nat) : List Range :=
  ((S.wave i).copiesAt k).flatMap (fun c => [⟨c.source, c.first, 256, .read⟩, ⟨c.target, c.last, 256, .write⟩]) ++
    (((S.wave i).acts[k]?).map fun a =>
      (⟨if (S.counters.home a.counter).isSome then .lds else .global, S.counters.place a.counter, 4, .atomic⟩ : Range)).toList

/-- The two ranges have a byte in common, and one of the uses changes it. -/
def Range.meets (sameGroup : Bool) (a b : Range) : Bool :=
  a.space == b.space && (a.space != .lds || sameGroup) && a.first < b.first + b.size && b.first < a.first + a.size &&
    (a.use != .read || b.use != .read) && !(a.use == .atomic && b.use == .atomic)

/-- One of the actions comes before the other wave gets to its place. -/
def apartCheck (sets : List Nat) : Bool :=
  let all := (List.finRange S.listing.waves.length).flatMap fun i =>
    (List.range ((S.wave (S.site i)).acts.length + 1)).map fun k => (i, k, S.ranges (S.site i) k)
  let before (a b : S.Index × Nat × List Range) : Bool := b.2.1 != 0 && S.listing.before sets (a.1, a.2.1) (b.1, b.2.1 - 1)
  all.all fun a => all.all fun b => a.1 == b.1 || before a b || before b a ||
    a.2.2.all fun x => b.2.2.all fun y => !x.meets ((S.site a.1).1 == (S.site b.1).1) y

end Setup

def agreeCheck (facts : List (Nat × Word)) : Bool := facts.all fun a => facts.all fun b => a.1 != b.1 || a == b

def laysCheck (program : Program) : Nat → Code → Bool
  | _, [] => true
  | pc, entry :: code => program pc == some entry && laysCheck program (pc + entry.2) code

namespace Setup

variable {groups waves : Nat} (S : Setup groups waves)

def countersCheck : Bool :=
  let C := S.counters
  (List.range C.number).all fun o => 0 < C.expected o && C.expected o < 2 ^ 31 && C.place o < (if (C.home o).isSome then 2 ^ 32 else 2 ^ 64) &&
    (List.range C.number).all fun o' => o == o' || C.home o != C.home o' || C.place o + 4 ≤ C.place o' || C.place o' + 4 ≤ C.place o

def reaches (g : Fin groups) (o : Nat) : Bool := S.counters.home o == none || S.counters.home o == some g

def copyCheck (g : Fin groups) (c : Copy) : Bool :=
  let fits (space : Space) (place : Nat) : Bool := place % 2 ^ 32 + 256 ≤ 2 ^ 32 && place < if space = .lds then 2 ^ 32 else 2 ^ 64
  fits c.source c.first && fits c.target c.last && (List.range S.counters.number).all fun o => !S.reaches g o ||
    c.target != (if (S.counters.home o).isSome then .lds else .global) || S.counters.place o + 4 ≤ c.last || c.last + 256 ≤ S.counters.place o

def goodCheck (g : Fin groups) (facts : List (Nat × Word)) : List Nat → Plain → Bool
  | _, .act a => a.counter < S.counters.number && S.reaches g a.counter && match a with
    | .arrive _ amount => amount == 1
    | _ => true
  | _, .copies list => list.all (S.copyCheck g)
  | taken, .seq first second => goodCheck g facts taken first && goodCheck g facts taken second
  | taken, .loop counter source turns body => 2 < counter && counter < execReg && !taken.contains counter && !(facts.map Prod.fst).contains counter &&
      facts.contains (source, BitVec.ofNat 32 turns) && turns < 2 ^ 32 && goodCheck g facts (counter :: taken) body

def check : Bool :=
  let all := (List.finRange groups).flatMap fun g => (List.finRange waves).map fun i => (g, i)
  S.countersCheck && all.all (fun i => ((S.facts i).all (fun fact => 2 < fact.1 && fact.1 < execReg) && agreeCheck (S.facts i)) &&
    S.goodCheck i.1 (S.facts i) [] (S.wave i) &&
    laysCheck S.program (S.pc i) (((S.wave i).routine.nest S.counters).code ++ [(.endpgm, 1)])) && S.listing.check && S.apartCheck S.listing.sets

/-- The state at launch: the waves stand at their places with one active lane, the registers have the numbers of turns, and the
counters are zero. Other registers and the rest of memory are free. -/
structure Begins (start : Machine (Fin groups) waves) : Prop where
  pc : ∀ i : Fin groups × Fin waves, (start.wave i.1 i.2).pc = S.pc i
  between : ∀ i : Fin groups × Fin waves, Between 0 (start.wave i.1 i.2)
  facts : ∀ i : Fin groups × Fin waves, Holds (S.facts i) (start.wave i.1 i.2).regs
  zero : ∀ o < S.counters.number, S.counters.word start o = 0
  clean : S.counters.Clean start

end Setup

/-- `check` accepts exactly the setups that meet all conditions. -/
def SetupExpected : Prop := ∀ (groups waves : Nat) (S : Setup groups waves), S.check = true ↔ S.Right

/-- From `start` the program is never stuck before its end, ends in every fair execution, and has no race. Only the waves that the setup
names change a byte. Where these are in one workgroup, the dispatch leaves the last value of a byte of global memory, in whatever order the
caches are written back. The copies have no cache instructions, so nothing is said of what a wave of another workgroup reads of it
(`CrossGroupExpected`). -/
def Setup.Ends {groups waves : Nat} (S : Setup groups waves) (start : Machine (Fin groups) waves) : Prop :=
  (∀ m, start.Reachable S.program m → (∀ m', ¬m.Step S.program m') → m.Finished) ∧
  (∀ run, Execution S.program start run → Machine.Fair S.program run → ∃ n, ∀ k, n ≤ k → (run k).Finished) ∧
  (∀ m, start.Reachable S.program m → ¬m.Race) ∧
  (∀ m, start.Reachable S.program m → ∀ g space byte,
    (∀ i k use, (space = .lds → (S.site i).1 = g) → S.uses i k space byte use → use = .read) → m.memory g space byte = start.memory g space byte) ∧
  ∀ m, start.Reachable S.program m → ∀ g byte, start.Private g byte →
    (∀ i k use, (S.site i).1 ≠ g → S.uses i k .global byte use → use = .read) → ∀ memory, m.Leaves memory → memory byte = m.global byte

/-- There is a launch that `Begins` allows, and a fair execution from it. -/
def Setup.Starts {groups waves : Nat} (S : Setup groups waves) : Prop :=
  ∃ start, S.Begins start ∧ start.Launched ∧ ∃ run, Execution S.program start run ∧ Machine.Fair S.program run

/-- This holds for every accepted setup. -/
def SetupEndsExpected : Prop := ∀ (groups waves : Nat) (S : Setup groups waves), S.check = true → ∀ start, S.Begins start → S.Ends start

/-- Each accepted setup has such a start, and it has a fair execution. So `Ends` is about something. -/
def SetupBeginsExpected : Prop :=
  ∀ (groups waves : Nat) (S : Setup groups waves), S.check = true → S.Starts

/-! ### Examples -/

/-- Places a list of code from `pc` on. -/
def placed (pc : Nat) : Code → Program
  | [], _ => none
  | entry :: code, at_ => if at_ = pc then some entry else placed (pc + entry.2) code at_

/-- A ring with one slot, the 256 bytes of LDS from 0 on. Wave 0 fills it from global memory and wave 1 empties it, twice and then twice
more in each turn of a loop. `s4` has the number of turns. Counter 0 says that the slot is full, and counter 1 that it is empty. -/
def sampleWave (turns : Nat) (i : Fin 1 × Fin 2) : Plain :=
  let fill : Plain := .copies [⟨.global, 4096, .lds, 0⟩]
  let drain : Plain := .copies [⟨.lds, 0, .global, 8192⟩]
  let give (p : Nat) : Plain := .seq (.act (.parity 1 p)) (.seq fill (.act (.arrive 0 1)))
  let take (p : Nat) : Plain := .seq (.act (.parity 0 p)) (.seq drain (.act (.arrive 1 1)))
  if i.2 = 0 then .seq (.seq fill (.act (.arrive 0 1))) (.seq (give 0) (.loop 3 4 turns (.seq (give 1) (give 0))))
  else .seq (take 0) (.seq (take 1) (.loop 3 4 turns (.seq (take 0) (take 1))))

def sample (turns : Nat) : Setup 1 2 where
  counter := [(some 0, 1024, 1), (some 0, 1028, 1)]
  wave := sampleWave turns
  facts _ := [(4, BitVec.ofNat 32 turns)]
  num i := if i.2 = 0 then 0 :: (List.range (2 * turns + 1)).flatMap fun n => [n, n + 1]
    else (List.range (2 * turns + 2)).flatMap fun n => [n, n]
  phases := [2 * turns + 2, 2 * turns + 2]
  pc i := 4096 * i.2
  program := fun pc => placed (if pc < 4096 then 0 else 4096)
    (((sampleWave 0 (0, if pc < 4096 then 0 else 1)).routine.nest
      (⟨2, fun _ => some 0, fun o => 1024 + 4 * o, fun _ => 1⟩ : Counters (Fin 1))).code ++ [(.endpgm, 1)]) pc

/-- The example with another program at one place. -/
def sampleAt (pc : Nat) (entry : Option (Instr × Nat)) : Setup 1 2 :=
  { sample 1 with program := fun at_ => if at_ = pc then entry else (sample 1).program at_ }

/-- The setup with the program that its waves and counters have. -/
def Setup.coded (S : Setup 1 2) : Setup 1 2 :=
  { S with
    program := fun pc => placed (if pc < 4096 then 0 else 4096)
      (((S.wave (0, if pc < 4096 then 0 else 1)).routine.nest S.counters).code ++ [(.endpgm, 1)]) pc }

/-- The example with other waves and their program. -/
def sampleOf (wave : Fin 1 × Fin 2 → Plain) : Setup 1 2 := Setup.coded { sample 1 with wave }

/-- Every copy of the wave changed. -/
def Plain.mapCopies (f : Copy → Copy) : Plain → Plain
  | .act a => .act a
  | .copies list => .copies (list.map f)
  | .seq first second => .seq (first.mapCopies f) (second.mapCopies f)
  | .loop counter source turns body => .loop counter source turns (body.mapCopies f)

/-- The registers of every loop changed. -/
def Plain.mapLoops (counter source : Nat) : Plain → Plain
  | .seq first second => .seq (first.mapLoops counter source) (second.mapLoops counter source)
  | .loop _ _ turns body => .loop counter source turns body
  | p => p

/-- The check accepts the example for several numbers of turns with one program, and refuses each change that breaks one condition. -/
def SetupCasesExpected : Prop :=
  (sample 0).check = true ∧ (sample 1).check = true ∧ (sample 2).check = true ∧ (sample 0).program = (sample 2).program ∧
  -- An instruction of the program is missing, or is another one.
  (sampleAt 0 none).check = false ∧ (sampleAt 0 (some (.endpgm, 1))).check = false ∧ (sampleAt 4096 none).check = false ∧
  -- The register has another number of turns than the list, or its value is not known.
  { sample 1 with facts := fun _ => [(4, 2)] }.check = false ∧ { sample 1 with facts := fun _ => [] }.check = false ∧
  -- A register has two values, or the same value twice.
  { sample 1 with facts := fun _ => [(4, 1), (4, 2)] }.check = false ∧ { sample 1 with facts := fun _ => [(4, 1), (7, 0), (7, 1)] }.check = false ∧
  { sample 1 with facts := fun _ => [(4, 1), (4, 1)] }.check = true ∧
  -- The loop counts in a register of the synchronization, in `EXEC`, or in the register with the number of turns.
  (sampleOf fun i => (sampleWave 1 i).mapLoops 2 4).check = false ∧ (sampleOf fun i => (sampleWave 1 i).mapLoops execReg 4).check = false ∧
  (sampleOf fun i => (sampleWave 1 i).mapLoops 4 4).check = false ∧
  -- A second loop inside counts in the same register.
  (sampleOf fun i => .seq (sampleWave 1 i) (.loop 3 4 1 (.loop 3 4 1 (.copies [])))).check = false ∧
  (sampleOf fun i => .seq (sampleWave 1 i) (.loop 3 4 1 (.loop 5 4 1 (.copies [])))).check = true ∧
  -- The copies write a counter, or leave the memory.
  (sampleOf fun i => (sampleWave 1 i).mapCopies fun c => if c.target = .lds then { c with last := 1020 } else c).check = false ∧
  (sampleOf fun i => (sampleWave 1 i).mapCopies fun c => if c.source = .global then { c with first := 2 ^ 32 - 128 } else c).check = false ∧
  -- Both waves write the same bytes of global memory with nothing in between.
  (sampleOf fun i => .seq (sampleWave 1 i) (.copies [⟨.global, 0, .global, 16384⟩])).check = false ∧
  (sampleOf fun i => .seq (sampleWave 1 i) (.copies [⟨.global, 0, .global, 16384 + 256 * i.2⟩])).check = true ∧
  -- Wave 1 reads the slot before it waits.
  (sampleOf fun i => if i.2 = 0 then sampleWave 1 i else .seq (.copies [⟨.lds, 0, .global, 8192⟩]) (sampleWave 1 i)).check = false ∧
  -- The counters overlap, or one needs two arrivals.
  (Setup.coded { sample 1 with counter := [(some 0, 1024, 1), (some 0, 1026, 1)] }).check = false ∧
  (Setup.coded { sample 1 with counter := [(some 0, 1024, 2), (some 0, 1028, 1)] }).check = false ∧
  (Setup.coded { sample 1 with counter := [(some 0, 1024, 1), (some 0, 1032, 1)] }).check = true ∧
  -- The plan numbers a phase wrongly.
  { sample 1 with phases := [3, 4] }.check = false

end AMDGPU.Pipeline
