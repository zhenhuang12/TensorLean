import AMDGPU.Semantics.Wave

/-!
Interleaved execution of a grid of workgroups. Every wave issues in program order.

* Outstanding vector memory, loads and stores alike, leaves `VM_CNT` in issue order (CDNA4 ISA,
  section 4.4). LDS operations of a wave complete in issue order, scalar loads in any order, and
  the two kinds in any order relative to each other (same section).
* `LGKM_CNT` counts 1 for an LDS operation and a load of one dword, and 2 for a longer scalar load.
  Section 4.4 decrements it for each returned dword, section 8.3 when the instruction completes and
  says that partial results return at different times. A longer load may therefore still be
  outstanding with a count of 1, so a wait for `n` may pass when at most `n` operations are left.
* Completion order is not visibility order. L2 channels have separate request queues and L1 caches
  are not coherent between compute units (LLVM AMDGPU usage, memory model GFX942). A loaded byte is
  therefore any value of `Machine.Visible`: the current one, a store that has not completed, or, in
  global memory, a value the byte held earlier that a cache may still have. Each lane and word is
  loaded independently.
* A vector load does not return a value that was replaced before its own workgroup last completed a
  store to the byte. The workgroup's waves share one vector L1, and "no special action is required
  for coherence between the lanes of a single wavefront" or "between wavefronts in the same
  work-group" (same section). The CDNA4 ISA, section 9.1.10, has stores write through that cache.
  A load that overlaps such a store may see the older value, which `Machine.Race` reports.
* "The scalar and vector L1 caches are not coherent" (same section), so a scalar load may return any
  value the byte held since launch, even one its own wave replaced.
* The words of one store land in any order, so lanes that store to one address leave any of their
  values.
* An atomic operation reads and writes each of its words in one step. Atomics run in LDS and in the
  L2 cache (CDNA4 ISA, section 9.2) and bypass the L1 cache (LLVM, same section), so completing one
  does not refresh what vector loads of its workgroup may return.
* `s_barrier` waits for no counter. It opens when every wave that has not ended is waiting (CDNA3
  and CDNA4 ISA, section 4.3 and `S_BARRIER`).
* `s_endpgm` waits for all counters (CDNA4 ISA, `S_ENDPGM`).

Outside the model: programs that break the wait states of `AMDGPU.Semantics.WaitStates`, which
`AMDGPU.Reconstruct.SpacingSpec` reduces to a check of each path, trap handlers, context switches,
tgsplit mode, and writes to the same memory by the host or another dispatch.
-/

namespace AMDGPU

/-- Decoded instructions with their size, by program counter in 32-bit words. -/
abbrev Program := Nat → Option (Instr × Nat)

inductive Status | running | barrier | done
  deriving DecidableEq, Repr

structure Wave where
  regs : Regs
  pc : Nat
  status : Status := .running
  vm : List Pending := []
  lgkm : List Pending := []

def Wave.outstanding (w : Wave) : List Pending := w.vm ++ w.lgkm

def Wave.enqueue (w : Wave) (queue : Queue) (op : Pending) : Wave :=
  match queue with
  | .vm => { w with vm := w.vm ++ [op] }
  | .lgkm => { w with lgkm := w.lgkm ++ [op] }

/-- Whether the outstanding operations may satisfy a wait. -/
def Wave.waited (w : Wave) (vm lgkm : Option Nat) : Prop :=
  (∀ count, vm = some count → w.vm.length ≤ count) ∧
    ∀ count, lgkm = some count → w.lgkm.length ≤ count

/-- The L1 cache a load goes through. -/
inductive Cache | scalar | vector
  deriving DecidableEq, Repr

structure Machine (Group : Type) (waves : Nat) where
  global : Memory
  lds : Group → Memory
  wave : Group → Fin waves → Wave
  /-- Earlier values of a global byte that a cache serving a workgroup may still return. -/
  stale : Cache → Group → Nat → BitVec 8 → Prop := fun _ _ _ _ => False

/-- The memory an operation accesses. `deliver` accesses none. -/
def Pending.space : Pending → Space
  | .sload .. | .deliver .. => .global
  | .vload space .. | .store space _ | .rmw space .. => space
  | .tload .. => .lds

def Pending.cache : Pending → Cache
  | .sload .. => .scalar
  | _ => .vector

/-- The kind of an atomic operation. -/
def Pending.atomic : Pending → Option Rmw
  | .rmw _ kind _ => some kind
  | _ => none

/-- Words an operation changes, with the stored value or the operand. -/
def Pending.written (space : Space) : Pending → List (Nat × Word)
  | .rmw target _ writes => if target = space then writes else []
  | op => op.stores space

/-- Apply the written words in the given order. -/
def Pending.land (op : Pending) (memory : Memory) (order : List (Nat × Word)) : Memory :=
  match op with
  | .rmw _ kind _ => memory.updates kind order
  | _ => memory.writes order

def Pending.StoresAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.stores space, entry.1 ≤ byte ∧ byte < entry.1 + 4

def Pending.WritesAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.written space, entry.1 ≤ byte ∧ byte < entry.1 + 4

/-- A value that an outstanding operation may already show. For an atomic it can be anything. -/
def Pending.Early (op : Pending) (space : Space) (byte : Nat) (value : BitVec 8) : Prop :=
  (∃ entry ∈ op.stores space, ∃ k < 4, byte = entry.1 + k ∧ value = wordByte entry.2 k) ∨
    op.atomic ≠ none ∧ op.WritesAt space byte

def Pending.ReadsAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.reads, entry.1 = space ∧ entry.2 ≤ byte ∧ byte < entry.2 + 4

/-- A register of a transposed load when word `k` of a lane is read from `views k lane`. -/
def Pending.transposedFrom (views : Nat → Fin 64 → Memory) (addresses : Lanes Nat)
    (source : Fin 64 → Fin 4 → Fin 64 × Fin 4) (upperWord : Bool) : Lanes Word :=
  Vector.ofFn fun lane =>
    let half (index : Fin 4) : Half :=
      item (views ((source lane index).2.val / 2) (source lane index).1)
        addresses[(source lane index).1] (source lane index).2
    if upperWord then half 3 ++ half 2 else half 1 ++ half 0

/-- Register writes of a completed load when word `k` of a lane is read from `views k lane`. -/
def Pending.loaded (views : Nat → Fin 64 → Memory) : Pending → List RegWrite
  | .sload dst addresses =>
    addresses.zipIdx.map fun entry => .s (dst + entry.2) ((views entry.2 0).read entry.1)
  | .vload _ dst mask addresses =>
    addresses.zipIdx.map fun entry => .v (dst + entry.2) mask
      (Vector.ofFn fun lane => (entry.1[lane].map (views entry.2 lane).read).getD 0)
  | .store .. | .rmw .. => []
  | .tload dst addresses source =>
    [.v dst allLanes (transposedFrom views addresses source false),
      .v (dst + 1) allLanes (transposedFrom views addresses source true)]
  | .deliver dst mask values => values.zipIdx.map fun entry => .v (dst + entry.2) mask entry.1

/-- What the memory system chooses when an operation completes. -/
structure Completion where
  views : Nat → Fin 64 → Memory
  /-- The order in which the written words land. -/
  order : Space → List (Nat × Word)

variable {Group : Type} {waves : Nat}

namespace Machine

def memory (m : Machine Group waves) (g : Group) : Space → Memory
  | .global => m.global
  | .lds => m.lds g

/-- Values a load of workgroup `g` through `cache` may return for a byte. LDS has no cache. -/
def Visible (m : Machine Group waves) (g : Group) (cache : Cache) (space : Space) (byte : Nat)
    (value : BitVec 8) : Prop :=
  value = m.memory g space byte ∨ (space = .global ∧ m.stale cache g byte value) ∨
  ∃ h j, (space = .lds → h = g) ∧ ∃ op ∈ (m.wave h j).outstanding, op.Early space byte value

/-- The completions of `op` that the memory system may choose. -/
structure Allows (m : Machine Group waves) (g : Group) (op : Pending) (result : Completion) :
    Prop where
  views : ∀ k lane byte, m.Visible g op.cache op.space byte (result.views k lane byte)
  order : ∀ space, (result.order space).Perm (op.written space)

/-- The completion that reads the current memory and stores in lane order. -/
def coherent (m : Machine Group waves) (g : Group) (op : Pending) : Completion where
  views _ _ := m.memory g op.space
  order := op.written

theorem allows_coherent (m : Machine Group waves) (g : Group) (op : Pending) :
    m.Allows g op (m.coherent g op) :=
  ⟨fun _ _ _ => .inl rfl, fun _ => .refl _⟩

variable [DecidableEq Group]

def setWave (m : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) :
    Machine Group waves :=
  { m with wave := Function.update m.wave g (Function.update (m.wave g) i w) }

/-- Complete `op` of wave `i`, whose remaining state is `rest`. -/
def complete (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave)
    (result : Completion) : Machine Group waves :=
  let landed := { m with
    global := op.land m.global (result.order .global)
    lds := Function.update m.lds g (op.land (m.lds g) (result.order .lds))
    stale := fun cache h byte value =>
      (m.stale cache h byte value ∨ value = m.global byte) ∧
        ¬(cache = Cache.vector ∧ h = g ∧ op.StoresAt .global byte) }
  landed.setWave g i { rest with regs := rest.regs.setAll (op.loaded result.views) }

/-- Let the waiting waves of a workgroup continue. -/
def openBarrier (m : Machine Group waves) (g : Group) : Machine Group waves :=
  { m with
    wave := Function.update m.wave g fun i =>
      if (m.wave g i).status = .barrier then { m.wave g i with status := .running }
      else m.wave g i }

/-- Issue the current instruction of a wave. -/
inductive Issue (program : Program) (w : Wave) : Wave → Prop where
  | regs {instr size writes pc} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .regs writes pc) :
      Issue program w { w with regs := w.regs.setAll writes, pc := pc }
  | memory {instr size queue op} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .memory queue op) :
      Issue program w { w.enqueue queue op with pc := w.pc + size }
  | wait {instr size vm lgkm} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .wait vm lgkm) (waited : w.waited vm lgkm) :
      Issue program w { w with pc := w.pc + size }
  | barrier {instr size} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .barrier) :
      Issue program w { w with pc := w.pc + size, status := .barrier }
  /-- A wave is counted as finished once its outstanding operations are complete. -/
  | exit {instr size} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .exit) (idle : w.outstanding = []) :
      Issue program w { w with status := .done }

inductive Step (program : Program) (m : Machine Group waves) : Machine Group waves → Prop where
  | issue (g : Group) (i : Fin waves) {w : Wave} (issue : Issue program (m.wave g i) w) :
      Step program m (m.setWave g i w)
  | completeVm (g : Group) (i : Fin waves) {op rest result} (head : (m.wave g i).vm = op :: rest)
      (allowed : m.Allows g op result) :
      Step program m (m.complete g i op { m.wave g i with vm := rest } result)
  | completeLgkm (g : Group) (i : Fin waves) {before op after result}
      (member : (m.wave g i).lgkm = before ++ op :: after)
      (first : op.cache = .scalar ∨ ∀ old ∈ before, old.cache = .scalar)
      (allowed : m.Allows g op result) :
      Step program m (m.complete g i op { m.wave g i with lgkm := before ++ after } result)
  /-- A barrier opens when every wave of the workgroup that has not ended has reached it. -/
  | release (g : Group) (waiting : ∃ i, (m.wave g i).status = .barrier)
      (arrived : ∀ i, (m.wave g i).status ≠ .running) :
      Step program m (m.openBarrier g)

inductive Reachable (program : Program) (start : Machine Group waves) :
    Machine Group waves → Prop where
  | start : Reachable program start start
  | step {m m'} (reachable : Reachable program start m) (step : Step program m m') :
      Reachable program start m'

def Finished (m : Machine Group waves) : Prop := ∀ g i, (m.wave g i).status = .done

end Machine

/-- Two operations conflict on a byte when the first writes it, unless both are atomics of one kind.
Those commute, so their order does not matter. -/
def Pending.Conflicts (a b : Pending) (space : Space) (byte : Nat) : Prop :=
  a.WritesAt space byte ∧
    (b.ReadsAt space byte ∨ b.WritesAt space byte ∧ ¬(a.atomic ≠ none ∧ a.atomic = b.atomic))

/-- Two waves have conflicting operations outstanding. LDS bytes are only shared within a
workgroup. -/
def Machine.Race {Group : Type} {waves : Nat} (m : Machine Group waves) : Prop :=
  ∃ g i h j, (g, i) ≠ (h, j) ∧
    ∃ a ∈ (m.wave g i).outstanding, ∃ b ∈ (m.wave h j).outstanding, ∃ space byte,
      (space = .lds → g = h) ∧ a.Conflicts b space byte

/-- What the launch allows a wave to touch. -/
structure Access where
  readable : Nat → Prop
  writable : Nat → Prop
  ldsBytes : Nat

/-- Every accessed word is aligned and allowed. -/
def Pending.Allowed (access : Access) (op : Pending) : Prop :=
  (∀ entry ∈ op.reads, entry.2 % 4 = 0 ∧ match entry.1 with
    | .global => ∀ k < 4, access.readable (entry.2 + k)
    | .lds => entry.2 + 4 ≤ access.ldsBytes) ∧
  (∀ entry ∈ op.written .global, entry.1 % 4 = 0 ∧ ∀ k < 4, access.writable (entry.1 + k)) ∧
  (∀ entry ∈ op.written .lds, entry.1 % 4 = 0 ∧ entry.1 + 4 ≤ access.ldsBytes)

/-- The next instruction is undefined, uses a register before its load completes, faults, or
accesses memory the launch does not allow. -/
def Wave.Faulty (program : Program) (access : Access) (w : Wave) : Prop :=
  w.status = .running ∧ match program w.pc with
  | none => True
  | some (instr, size) =>
    (∃ op ∈ w.outstanding, op.hazard instr) ∨
    match instr.effect w.regs (w.pc + size) with
    | .fault => True
    | .memory _ op => ¬op.Allowed access
    | _ => False

end AMDGPU
