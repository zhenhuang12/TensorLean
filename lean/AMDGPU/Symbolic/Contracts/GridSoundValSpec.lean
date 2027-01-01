import AMDGPU.Semantics.MachineRun
import AMDGPU.Symbolic.Meaning.Grids

/-!
Expected conclusion for a grid from symbolic runs of its waves, over every interleaving of the machine.
-/

namespace AMDGPU.Symbolic.Contracts

/-- One symbolic run to the program end, whose events hold for every wave that is present, makes the grid
correct: no fault, no race, progress, bounded termination, and the planned global memory. -/
def GridExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves : Nat)
    (P : Plan Group waves) (program : Program) (access : Access) (start : Machine Group waves) (code : Code) (known : List (SReg × Word)) (pc steps : Nat) (decisions : List Bool)
    (readbacks : List Nat) (last : SymPoint) (events : List Event),
  code.Of program →
  run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events) →
  last.finished = true → Launched P start pc known →
  (∀ g i, Machine.Runs start g i → ∀ event ∈ events,
    event.Holds P access g i (launchEnv P start g i) last.regs.graph) →
  Covered P (issuedBy P start last.regs.graph events) (fun _ => last.interval) →
    ∃ bound, start.Correct program access P.globalEnd bound

/-- Whenever such a grid has finished and the caches have been written back in some order, every byte that a wave stores holds the byte of the value its term
has, every word it stores is that value, and every byte that no wave stores is unchanged. -/
def FinalMemoryExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves : Nat)
    (P : Plan Group waves) (program : Program) (access : Access) (start : Machine Group waves) (code : Code) (known : List (SReg × Word)) (pc steps : Nat) (decisions : List Bool)
    (readbacks : List Nat) (last : SymPoint) (events : List Event),
  code.Of program →
  run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events) →
  last.finished = true → Launched P start pc known →
  (∀ g i, Machine.Runs start g i → ∀ event ∈ events,
    event.Holds P access g i (launchEnv P start g i) last.regs.graph) →
  Covered P (issuedBy P start last.regs.graph events) (fun _ => last.interval) →
    ∀ m, Machine.Reachable program start m → m.Finished → ∀ memory, m.Leaves memory →
      (∀ g i, Machine.Runs start g i → ∀ interval op, Event.access interval op ∈ events →
        let pending := op.denote (launchEnv P start g i) last.regs.graph
        ∀ entry ∈ pending.stores .global,
          (∀ k < pending.size, memory (entry.1 + k) = wordByte entry.2 k) ∧
          (pending.size = 4 → memory.read entry.1 = entry.2)) ∧
      ∀ byte, P.Plain .global byte →
        (∀ g i, ∀ entry ∈ issuedBy P start last.regs.graph events g i, ¬entry.2.StoresAt .global byte) →
          memory byte = start.global byte

/-- Waves whose execution is composed from several runs, for example through loops with a number of passes
that depends on the wave. -/
def ComposedGridExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves : Nat)
    (P : Plan Group waves) (program : Program) (access : Access) (start : Machine Group waves) (pc : Nat) (last : SymPoint)
    (issued : Env → List (Nat × Pending)) (final : Env → Env) (barriers : Group → Nat),
  Launched P start pc [] → last.finished = true →
  (∀ g i, Machine.Runs start g i → Reaches P program access g i { regs := .launch [], pc }
    (launchEnv P start g i) (issued (launchEnv P start g i)) last (final (launchEnv P start g i))) →
  (∀ g i, Machine.Runs start g i →
    (final (launchEnv P start g i)).start + last.interval ≤ barriers g) →
  Covered P (issuedByWave P start issued) barriers →
    ∃ bound, start.Correct program access P.globalEnd bound

/-- The plan whose only changes of memory are the listed stores. A load of bytes that no wave stores and a
store of a listed word are valid in it, if no two waves store one byte and no byte gets two values. -/
def StoredPlanExpected : Prop := ∀ (Group : Type) (waves : Nat) (stores : Stores Group waves)
    (global : Memory) (lds : Group → Memory) (access : Access),
  OneWriter stores.global → (∀ g interval, OneWriter (stores.lds g interval)) →
  (∀ g i interval (op : Pending), op.Allowed access → op.isLate = false →
    (∀ entry ∈ op.reads, stores.Unwritten g interval entry.2 op.size entry.1) →
    (∀ entry ∈ entriesOf op .global, entry ∈ stores.global (g, i)) →
    (∀ entry ∈ entriesOf op .lds, entry ∈ stores.lds g interval i) →
      (stores.plan global lds).OpValid access g i interval op) ∧
  ∀ (ops : Group → Fin waves → List (Nat × Pending)) (barriers : Group → Nat),
    (∀ g i, ∀ store ∈ stores.global (g, i), ∃ entry ∈ ops g i, store ∈ entriesOf entry.2 .global) →
    (∀ g interval i, interval < barriers g → ∀ store ∈ stores.lds g interval i,
      ∃ entry ∈ ops g i, entry.1 = interval ∧ store ∈ entriesOf entry.2 .lds) →
        Covered (stores.plan global lds) ops barriers

end AMDGPU.Symbolic.Contracts
