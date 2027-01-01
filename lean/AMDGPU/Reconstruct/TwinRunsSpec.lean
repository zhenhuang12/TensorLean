import AMDGPU.Reconstruct.LoopedLdsSpec
import AMDGPU.Reconstruct.OutcomeSpec
import AMDGPU.Symbolic.Meaning.StoredRuns
import AMDGPU.Symbolic.MetaTheory.MixedSteps

/-! Expected statement for a grid in which waves hold the same data and store it to the same LDS addresses.

A flow lists what a wave issues when LDS of its workgroup has a given contents in every interval. The flows of a
workgroup determine that contents interval by interval, so programs with loops need no other description. A cell that
two waves store to is joint in the sense of `Cells`. Every wave stores the same bytes there, so one plan is enough. -/

namespace AMDGPU.Timeline

open Symbolic

variable {Group : Type} {waves : Nat}

/-- What a wave issues, given LDS of its workgroup at the start of every interval. -/
abbrev Flow := (Nat → Memory) → List (Nat × Pending)

/-- What a wave stores to LDS in an interval only depends on LDS up to the start of the interval. -/
def Flow.Causal (flow : Flow) : Prop := ∀ (lds lds' : Nat → Memory) (interval : Nat),
  (∀ k ≤ interval, lds k = lds' k) → ldsStoresIn (flow lds) interval = ldsStoresIn (flow lds') interval

/-- LDS up to the start of an interval, each from the stores of the interval before. -/
noncomputable def ldsUpTo (flows : Fin waves → Flow) (first : Memory) : Nat → Nat → Memory
  | 0 => fun _ => first
  | interval + 1 =>
    let before := ldsUpTo flows first interval
    fun k => if k ≤ interval then before k else
      landed (fun i => ldsStoresIn (flows i before) interval) (before interval)

noncomputable def flowLds (flows : Fin waves → Flow) (first : Memory) (interval : Nat) : Memory :=
  ldsUpTo flows first interval interval

/-- What the waves of a workgroup store in an interval. -/
noncomputable def flowStores (flows : Fin waves → Flow) (first : Memory) (interval : Nat) (i : Fin waves) :
    List Stored :=
  ldsStoresIn (flows i (flowLds flows first)) interval

/-- Two waves store to the byte. -/
def Shared (stores : Fin waves → List Stored) (byte : Nat) : Prop :=
  ∃ i j, i ≠ j ∧ (∃ entry ∈ stores i, At entry byte) ∧ ∃ entry ∈ stores j, At entry byte

section

variable (flows : Group → Fin waves → Flow) (global : Memory) (first : Group → Memory)

noncomputable def flowGlobal (w : Group × Fin waves) : List Stored :=
  globalStoresIn (flows w.1 w.2 (flowLds (flows w.1) (first w.1)))

open Classical in
/-- Memory changes by the stores of the flows. Nobody owns a byte that two waves store to. -/
noncomputable def flowPlan : Plan Group waves where
  globalStart := global
  globalEnd := landed (flowGlobal flows first) global
  ldsAt g := flowLds (flows g) (first g)
  globalOwner := Symbolic.writer (flowGlobal flows first)
  ldsOwner g interval byte := if Shared (flowStores (flows g) (first g) interval) byte then none else
    Symbolic.writer (flowStores (flows g) (first g) interval) byte

/-- An entry of the operation covers the byte of LDS. -/
def StoresTo (op : Pending) (byte : Nat) : Prop := ∃ entry ∈ entriesOf op .lds, At entry byte

/-- The cell that an aligned access of the operation at the byte covers. Waves store equal bytes there. -/
def cellAt (op : Pending) (byte : Nat) : Joint where
  address := byte / op.width * op.width
  width := op.width
  number := .bits

open Classical in
/-- The cells that two waves store to. -/
noncomputable def flowCells : Cells Group waves where
  joint g interval byte :=
    if h : ∃ op, Shared (flowStores (flows g) (first g) interval) byte ∧
      (∃ i, (interval, op) ∈ flows g i (flowLds (flows g) (first g))) ∧ StoresTo op byte then
        some (cellAt h.choose byte) else none
  joined g interval address value := Shared (flowStores (flows g) (first g) interval) address ∧
    ∃ i, ∃ entry ∈ flowStores (flows g) (first g) interval i, entry.address = address ∧ entry.value = value

end

/-- Every access of the store has a width that PTX has, and an address that is a multiple of it. For an access of one
word or less the second part follows from `Tidy`. -/
def AlignedStores (op : Pending) : Prop := ∀ (index : Nat) (entry : Nat × Word), (op.stores .lds)[index]? = some entry →
  ∃ address value, op.access? index = some (address, value) ∧ address % op.width = 0

/-- Two waves of a workgroup only meet in LDS with the same store, whose accesses are aligned, and one wave does not
meet itself. An operation that stores to LDS reads nothing. -/
structure Twinned (limit : Nat) (ops : Fin waves → List (Nat × Pending)) : Prop where
  cross : ∀ i j, i ≠ j → ∀ a ∈ ops i, ∀ b ∈ ops j, a.1 = b.1 → Meet a.2 b.2 → a.2 = b.2 ∧ a.2.reads = [] ∧ AlignedStores a.2
  alone : ∀ i, (ops i).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2
  tidy : ∀ i, ∀ entry ∈ ops i, Tidy limit entry.2
  stores : ∀ i, ∀ entry ∈ ops i, entry.2.stores .lds ≠ [] → entry.2.reads = []

/-- An operation of a flow is valid in the plan if it is allowed and nobody stores to the global bytes it reads. -/
def FlowValidExpected : Prop := ∀ (Group : Type) (waves : Nat) (flows : Group → Fin waves → Flow) (global : Memory)
    (first : Group → Memory) (access : Access) (g : Group) (i : Fin waves) (interval limit : Nat) (op : Pending),
  (∀ i, (flows g i).Causal) → Twinned limit (fun i => flows g i (flowLds (flows g) (first g))) → OneWriter (flowGlobal flows first) →
  (interval, op) ∈ flows g i (flowLds (flows g) (first g)) → op.Allowed access → op.isLate = false →
  (∀ read ∈ op.reads, read.1 = .global → ∀ w, ∀ entry ∈ flowGlobal flows first w, ∀ k < op.size,
    ¬At entry (read.2 + k)) →
    (flowPlan flows global first).OpValid access g i interval op ∨
      (flowPlan flows global first).ShareValid (flowCells flows first) access g i interval op

/-- A grid whose waves follow such flows meets a specification that holds for global memory with their stores. Waves
only conflict where they store equal bytes with accesses of one address and width. -/
def TwinsExpected : Prop := ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (target : Target)
    (program : Program) (length : Nat) (access : Access) (start : Machine Group waves)
    (flows : Group → Fin waves → Flow) (barriers : Group → Nat) (limit : Nat) (post : Memory → Prop),
  let P := flowPlan flows start.global start.lds
  let C := flowCells flows start.lds
  (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
  (∀ cache g byte value, ¬start.stale cache g byte value) →
  (∀ g i, (flows g i).Causal) →
  (∀ g, Twinned limit fun i => flows g i (P.ldsAt g)) → OneWriter (flowGlobal flows start.lds) →
  (∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
    ∃ (p last : SymPoint) (env env' : Env),
      p.Describes env { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
      ReachesBy (P.NextSettled C program access g i) p env (flows g i (P.ldsAt g)) last env' ∧
      last.finished = true ∧ env'.start + last.interval ≤ barriers g) →
  post P.globalEnd → start.Meets target program access (fun _ => False) post fun _ _ number => number = .bits

end AMDGPU.Timeline
