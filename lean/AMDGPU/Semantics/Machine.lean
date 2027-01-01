import AMDGPU.Semantics.Wave

/-! Interleaved execution of a grid of workgroups. Every wave issues in program order. The rules are
the same for gfx942 and gfx950. `docs/amdgpu/evidence/memory-model.md` gives the source of each rule
for each target and the assumptions that have no source.

* Outstanding vector memory, loads and stores alike, leaves `VM_CNT` in issue order (CDNA4 ISA,
section 4.4). LDS operations of a wave complete in issue order, scalar loads in any order, and the
two kinds in any order relative to each other (same section). * `LGKM_CNT` counts 1 for an LDS
operation and a load of one dword, and 2 for a longer scalar load. Section 4.4 decrements it for
each returned dword, section 8.3 when the instruction completes and says that partial results return
at different times. A longer load may therefore still be outstanding with a count of 1, so a wait
for `n` may pass when at most `n` operations are left. * Completion order is not visibility order.
L2 channels have separate request queues and L1 caches are not coherent between compute units (LLVM
AMDGPU usage, memory model GFX942, which LLVM also applies to gfx950). A loaded byte is therefore
any value of `Machine.Visible`: that of the operation that completed last, a store that has not completed, or, in global
memory, a value the byte held earlier that a cache may still have. Each lane and word is loaded
independently. * A vector load does not return a value that was replaced before its own workgroup
last completed a store to the byte. The workgroup's waves share one vector L1, and "no special
action is required for coherence between the lanes of a single wavefront" or "between wavefronts in
the same work-group" (same section). A store leaves `VM_CNT` once its data is in the L2 cache (CDNA3
and CDNA4 ISA, section 4.4). A load that overlaps such a store may see the older value, which
`Machine.Race` reports. * "The scalar and vector L1 caches are not coherent" (same section), so a
scalar load may return any value the byte held since launch, even one its own wave replaced. * The
words of one store land in any order, so lanes that store to one address leave any of their values.
* An atomic operation reads and writes each of its words in one step. Atomics run in LDS and in the
L2 cache (CDNA4 ISA, section 9.2) and bypass the L1 cache (LLVM, same section), so completing one
does not refresh what vector loads of its workgroup may return. In global
memory an atomic operation works on a value of `Machine.Held`, because a store of another workgroup may still be in the L2
cache of that workgroup. `buffer_wbl2` and `buffer_inv` rule old values out, as `MachineCoherenceSpec` states. An operation that returns nothing
and does not depend on the order of its lanes is `Pending.rmw`. The others are `Pending.lanewise`,
whose lanes take turns in any order. * A buffer load into LDS
counts in `VM_CNT`. Its words, read from global memory, land in LDS when it completes, in any order.
Until then the LDS bytes it writes have any value. * An 8- or 16-bit access reads or writes only its own bytes. *
A flat operation counts in both counters, which drop separately, and is done when both have. It
completes in any order relative to every other operation, so "the only sensible S_WAITCNT value to
use after FLAT instructions is zero" (CDNA3 and CDNA4 ISA, section 10.2). A single wait for zero on
both counters covers it. The model does not count a wait for one of them, or one after the other, as
covering it. A flat operation whose lanes address both LDS and global memory faults. * A scratch operation counts in `VM_CNT` alone (CDNA3
and CDNA4 ISA, section 10.5). The private words are registers of the wave from `scratchReg` on. A store
writes them when it is issued, so a later load of the lane gets the value whether the store has completed
or not. `MachineScratchSpec` states the rule and its source. * `s_barrier`
waits for no counter. It opens when every wave that has not ended is waiting (CDNA3 and CDNA4 ISA,
section 4.3 and `S_BARRIER`). * `s_endpgm` waits for all counters (CDNA4 ISA, `S_ENDPGM`).

Outside the model: programs that break the wait states of `AMDGPU.Semantics.WaitStates`, which
`AMDGPU.Reconstruct.SpacingSpec` reduces to a check of each path, trap handlers, context switches,
`TG_SPLIT` mode, in which the waves of a workgroup may run on different compute units, and writes to
the same memory by the host or another dispatch. The launch check has to reject a descriptor that
sets `TG_SPLIT`. -/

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
  flat : List Pending := []

def Wave.outstanding (w : Wave) : List Pending := w.vm ++ w.lgkm ++ w.flat

def Wave.enqueue (w : Wave) (queue : Queue) (op : Pending) : Wave :=
  match queue with
  | .vm => { w with regs := w.regs.setAll op.spills, vm := w.vm ++ [op] }
  | .lgkm => { w with regs := w.regs.setAll op.spills, lgkm := w.lgkm ++ [op] }
  | .flat => { w with regs := w.regs.setAll op.spills, flat := w.flat ++ [op] }

/-- Only a scratch store changes registers when it is issued. -/
theorem Wave.enqueue_regs {w : Wave} {queue : Queue} {op : Pending} (calm : op.spills = []) :
    (w.enqueue queue op).regs = w.regs := by
  cases queue <;> rw [Wave.enqueue, calm] <;> rfl

/-- Whether the outstanding operations may satisfy a wait. -/
def Wave.waited (w : Wave) (vm lgkm : Option Nat) : Prop :=
  (∀ count, vm = some count → w.vm.length ≤ count) ∧
    (∀ count, lgkm = some count → w.lgkm.length ≤ count) ∧
      (vm = some 0 → lgkm = some 0 → w.flat = [])

/-- What `Machine.stale` lists. A load goes through `.scalar` or `.vector`. -/
inductive Cache
  | scalar | vector | l2 | memory | span
  | late (wave : Nat)
  | kept (wave : Nat)
  deriving DecidableEq, Repr

/-- Global memory has one value per byte only where no L2 cache holds a store that is not written back. `global`
is what the operation that completed last has left, and `stale` lists what else the memory system may still bring up. -/
structure Machine (Group : Type) (waves : Nat) where
  global : Memory
  lds : Group → Memory
  wave : Group → Fin waves → Wave
  /-- Values of a global byte by the place that has them. `.scalar` and `.vector` are earlier values that a cache
  serving the workgroup may still return. `.l2` is what the workgroup has stored and its L2 cache may not have written
  back (`Machine.dirty`). `.memory` are values that the workgroup may find in the memory behind the L2 caches instead of
  `global` (`Machine.behind`). Its own store hides the ones from before it. `.span` is the size of the last store of the
  workgroup to the byte (`Machine.Tied`). The last two are about the cache instructions that are outstanding in a wave
  of the workgroup. `.late` marks bytes that a write-back may have missed, because the workgroup stored to them after
  it was issued. `.kept` are values that an L1 cache may have loaded again after an invalidation has run. -/
  stale : Cache → Group → Nat → BitVec 8 → Prop := fun _ _ _ _ => False

/-- The memory an operation accesses, or reads if it moves words. `deliver` accesses none. -/
def Pending.space : Pending → Space
  | .sload .. | .deliver .. | .fill _ | .cacheControl _ => .global
  | .vload space .. | .nload space .. | .store space .. | .nstore space .. | .rmw space .. => space
  | .tload .. | .bload _ => .lds
  | .lanewise op => op.space

def Pending.cache : Pending → Cache
  | .sload .. => .scalar
  | _ => .vector

/-- The kind of an atomic operation whose order does not matter. -/
def Pending.atomic : Pending → Option Rmw
  | .rmw _ kind _ => some kind
  | _ => none

def Pending.isAtomic : Pending → Bool
  | .rmw .. | .lanewise _ => true
  | _ => false

/-- What the operation does depends on memory when it completes. -/
def Pending.isLate : Pending → Bool
  | .rmw .. | .lanewise _ | .fill _ | .cacheControl _ => true
  | _ => false

/-- Values an operation writes, by address: the stored value, the operand, the lane whose turn it
is when an atomic runs lane by lane, or zero in place of a word that is not loaded yet. -/
def Pending.written (space : Space) : Pending → List (Nat × Word)
  | .rmw target _ writes => if target = space then writes else []
  | .lanewise op => if op.space = space then (List.finRange 64).filterMap fun lane =>
      (op.address? lane).map (·, BitVec.ofNat 32 lane) else []
  | .fill transfer => if space = .lds then transfer.words.flatMap fun word =>
      (List.finRange 64).filterMap fun lane =>
        if transfer.mask[lane] then some (word.2[lane], 0) else none
    else []
  | op => op.stores space

/-- `written` once word `k` of a lane has been read from `views k lane`. -/
def Pending.arrived (views : Nat → Fin 64 → Memory) (space : Space) :
    Pending → List (Nat × Word)
  | .fill transfer => if space = .lds then transfer.words.zipIdx.flatMap fun word =>
      (List.finRange 64).filterMap fun lane => if transfer.mask[lane] then
        some (word.1.2[lane], (word.1.1[lane].map (views word.2 lane).read).getD 0) else none
    else []
  | op => op.written space

/-- The lanes that `written` lists. -/
def lanesOf (order : List (Nat × Word)) : List (Fin 64) :=
  order.map fun entry => Fin.ofNat 64 entry.2.toNat

/-- Apply the written words in the given order. -/
def Pending.land (op : Pending) (memory : Memory) (order : List (Nat × Word)) : Memory :=
  match op with
  | .rmw _ kind _ => memory.updates kind order
  | .lanewise op => op.run memory (lanesOf order)
  | .store .. => memory.writes order
  | _ => memory.put op.size order

/-- `written` without atomic operations. -/
@[simp] def Pending.placed (space : Space) : Pending → List (Nat × Word)
  | .fill transfer => (Pending.fill transfer).written space
  | op => op.stores space

def Pending.StoresAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.placed space, entry.1 ≤ byte ∧ byte < entry.1 + op.size

def Pending.WritesAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.written space, entry.1 ≤ byte ∧ byte < entry.1 + op.size

/-- A value that an outstanding operation may already show. If it depends on memory it can be
anything. -/
def Pending.Early (op : Pending) (space : Space) (byte : Nat) (value : BitVec 8) : Prop :=
  (∃ entry ∈ op.stores space, ∃ k < op.size, byte = entry.1 + k ∧ value = wordByte entry.2 k) ∨
    op.isLate ∧ op.WritesAt space byte

def Pending.ReadsAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.reads, entry.1 = space ∧ entry.2 ≤ byte ∧ byte < entry.2 + op.size

/-- A register of a transposed load when word `k` of a lane is read from `views k lane`. -/
def Pending.transposedFrom (views : Nat → Fin 64 → Memory) (addresses : Lanes Nat)
    (source : Fin 64 → Fin 4 → Fin 64 × Fin 4) (upperWord : Bool) : Lanes Word :=
  Vector.ofFn fun lane =>
    let half (index : Fin 4) : Half :=
      item (views ((source lane index).2.val / 2) (source lane index).1)
        addresses[(source lane index).1] (source lane index).2
    if upperWord then half 3 ++ half 2 else half 1 ++ half 0

/-- A register of a transposed byte load when word `k` of a lane is read from `views k lane`. -/
def _root_.AMDGPU.ByteLoad.registerFrom (load : ByteLoad) (views : Nat → Fin 64 → Memory)
    (upper : Bool) : Lanes Word :=
  Vector.ofFn fun lane =>
    let byte (index : Nat) : BitVec 8 :=
      let source := load.source lane (Fin.ofNat 8 (4 * upper.toNat + index))
      views (source.2.val / 4) source.1 (load.addresses[source.1] + source.2.val)
    byte 3 ++ byte 2 ++ byte 1 ++ byte 0

/-- Register writes of a completed load when word `k` of a lane is read from `views k lane`. A lane
of an atomic takes its turn on `views 0 lane`. -/
def Pending.loaded (views : Nat → Fin 64 → Memory) : Pending → List RegWrite
  | .sload dst addresses =>
    addresses.zipIdx.map fun entry => .s (dst + entry.2) ((views entry.2 0).read entry.1)
  | .vload _ dst mask addresses =>
    addresses.zipIdx.map fun entry => .v (dst + entry.2) mask
      (Vector.ofFn fun lane => (entry.1[lane].map (views entry.2 lane).read).getD 0)
  | .nload _ load dst mask addresses old =>
    [.v dst mask (Vector.ofFn fun lane =>
      load.value ((addresses[lane].map (views 0 lane).read).getD 0) old[lane])]
  | .store .. | .nstore .. | .rmw .. | .fill _ | .cacheControl _ => []
  | .lanewise op => op.results (views 0)
  | .tload dst addresses source =>
    [.v dst allLanes (transposedFrom views addresses source false),
      .v (dst + 1) allLanes (transposedFrom views addresses source true)]
  | .bload load => [.v load.dst allLanes (load.registerFrom views false),
      .v (load.dst + 1) allLanes (load.registerFrom views true)]
  | .deliver dst mask values =>
    if scratchReg ≤ dst then [] else values.zipIdx.map fun entry => .v (dst + entry.2) mask entry.1

/-- What the memory system chooses when an operation completes. -/
structure Completion where
  views : Nat → Fin 64 → Memory
  /-- The order in which the written words land. -/
  order : Space → List (Nat × Word)
  /-- Global memory as an atomic operation finds it. -/
  base : Memory

variable {Group : Type} {waves : Nat}

namespace Machine

def memory (m : Machine Group waves) (g : Group) : Space → Memory
  | .global => m.global
  | .lds => m.lds g

/-- The value of a global byte that a workgroup has stored and that its L2 cache may not have written back. -/
def dirty (m : Machine Group waves) (g : Group) : Nat → BitVec 8 → Prop := m.stale .l2 g

/-- Values other than `global` that some workgroup may find in the memory behind the L2 caches. -/
def behind (m : Machine Group waves) (byte : Nat) (value : BitVec 8) : Prop := ∃ g, m.stale .memory g byte value

/-- Values of a global byte that an access of workgroup `g` may find in its L2 cache or behind it. Every workgroup
may have an L2 cache of its own, and every cache may be written back at any time. So the workgroup finds its last store,
or what the memory has held since then. -/
def Held (m : Machine Group waves) (g : Group) (byte : Nat) (value : BitVec 8) : Prop :=
  value = m.global byte ∨ m.stale .memory g byte value ∨ ∃ h, m.dirty h byte value

/-- Every workgroup finds the value of `global` for the byte. -/
def Settled (m : Machine Group waves) (byte : Nat) : Prop :=
  (∀ h value, ¬m.dirty h byte value) ∧ ∀ value, m.behind byte value → value = m.global byte

/-- Values a load of workgroup `g` through `cache` may return for a byte. LDS has no cache. -/
def Visible (m : Machine Group waves) (g : Group) (cache : Cache) (space : Space) (byte : Nat)
    (value : BitVec 8) : Prop :=
  value = m.memory g space byte ∨ (space = .global ∧ (m.Held g byte value ∨ m.stale cache g byte value)) ∨
  ∃ h j, (space = .lds → h = g) ∧ ∃ op ∈ (m.wave h j).outstanding, op.Early space byte value

/-- The memory that an operation changes. An atomic operation runs behind the L2 caches of other workgroups, so it
may miss what they have not written back. -/
def found (m : Machine Group waves) (g : Group) (op : Pending) (result : Completion) : Space → Memory
  | .global => bif op.isAtomic then result.base else m.global
  | .lds => m.lds g

/-- The completions of `op` that the memory system may choose. -/
structure Allows (m : Machine Group waves) (g : Group) (op : Pending) (result : Completion) :
    Prop where
  views : (∀ atomic, op ≠ .lanewise atomic) → ∀ k lane byte,
    m.Visible g op.cache op.space byte (result.views k lane byte)
  /-- The lanes of an atomic take turns on the memory it finds, in the order in which they write. -/
  turns : ∀ atomic, op = .lanewise atomic → ∀ k lane, result.views k lane =
    atomic.run (m.found g op result op.space) ((lanesOf (result.order op.space)).takeWhile (· ≠ lane))
  base : ∀ byte, result.base byte = m.global byte ∨
    op.WritesAt .global byte ∧ m.Held g byte (result.base byte)
  order : ∀ space, (result.order space).Perm (op.arrived result.views space)

/-- The completion that reads the current memory and stores in lane order. -/
def coherent (m : Machine Group waves) (g : Group) (op : Pending) : Completion where
  views _ lane := match op with
    | .lanewise atomic => atomic.run (m.memory g op.space)
      ((lanesOf (op.written op.space)).takeWhile (· ≠ lane))
    | _ => m.memory g op.space
  order space := op.arrived (fun _ _ => m.global) space
  base := m.global

theorem found_coherent (m : Machine Group waves) (g : Group) (op : Pending) (space : Space) :
    m.found g op (m.coherent g op) space = m.memory g space := by
  cases space with
  | lds => rfl
  | global => cases h : op.isAtomic <;> simp [found, h, coherent, memory]

theorem allows_coherent (m : Machine Group waves) (g : Group) (op : Pending) :
    m.Allows g op (m.coherent g op) :=
  { views := fun plain _ _ _ => by
      cases op with
      | lanewise atomic => exact absurd rfl (plain atomic)
      | _ => exact .inl rfl
    turns := by rintro atomic rfl _ _; rw [found_coherent]; rfl
    base := fun _ => .inl rfl
    order := fun _ => by cases op <;> exact .refl _ }

variable [DecidableEq Group]

def setWave (m : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) :
    Machine Group waves :=
  { m with wave := Function.update m.wave g (Function.update (m.wave g) i w) }

/-- `op` of wave `i` writes a byte of the L2 cache of `g` back for good. Where another workgroup has a store that may
not be written back either, the order of the two write-backs is open, and nothing is known about the byte. The same holds
of a store of the workgroup that has completed after the write-back was issued. -/
def Cleans (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (byte : Nat) : Prop :=
  op = .cacheControl .writeBack ∧ (∃ value, m.dirty g byte value) ∧ (∀ h value, m.dirty h byte value → h = g) ∧
    ∀ value, ¬m.stale (.late i) g byte value

/-- Wave `wave` of `h` has an outstanding cache instruction once wave `i` of `g` is in the state `rest`. -/
def Awaits (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (kind : CacheOp) (h : Group) (wave : Nat) : Prop :=
  ∃ j : Fin waves, j.val = wave ∧
    Pending.cacheControl kind ∈ ((Function.update m.wave g (Function.update (m.wave g) i rest)) h j).outstanding

/-- Complete `op` of wave `i`, whose remaining state is `rest`. A store stays in the L2 cache of its workgroup. An
atomic operation writes that cache back at its words and runs behind it. A write-back covers the earlier operations of
its own wave, which leave `VM_CNT` before it, and of other waves what has completed when it is issued. -/
def complete (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave)
    (result : Completion) : Machine Group waves :=
  let now := op.land (m.found g op result .global) (result.order .global)
  let landed := { m with
    global := now
    lds := Function.update m.lds g (op.land (m.lds g) (result.order .lds))
    stale := fun cache h byte value =>
      match cache with
      | .l2 => (h = g ∧ op.StoresAt .global byte ∧ value = now byte) ∨
          m.dirty h byte value ∧ ¬(h = g ∧ (op.WritesAt .global byte ∨ m.Cleans g i op byte))
      | .memory => (op.StoresAt .global byte ∧ h ≠ g ∧ (m.stale .memory h byte value ∨ value = m.global byte ∨ m.dirty g byte value)) ∨
          (m.Cleans g i op byte ∧ m.dirty g byte value) ∨
          ¬op.WritesAt .global byte ∧ ¬m.Cleans g i op byte ∧ m.stale .memory h byte value
      | .span => (h = g ∧ op.StoresAt .global byte ∧ value = BitVec.ofNat 8 op.size) ∨
          m.stale .span h byte value ∧ ¬(h = g ∧ op.StoresAt .global byte)
      | .late wave => (m.stale (.late wave) h byte value ∨ h = g ∧ op.StoresAt .global byte) ∧
          (h = g → op.StoresAt .global byte → wave ≠ i ∨ op ∈ (m.wave g i).flat) ∧ m.Awaits g i rest .writeBack h wave
      | .kept wave => (m.stale (.kept wave) h byte value ∨ m.Held h byte value) ∧
          ¬(h = g ∧ op.StoresAt .global byte) ∧ m.Awaits g i rest .invalidate h wave
      | .scalar => m.stale .scalar h byte value ∨ m.Held h byte value
      | .vector => (m.stale .vector h byte value ∨ m.Held h byte value) ∧ ¬(h = g ∧ op.StoresAt .global byte) ∧
          (h = g → op = Pending.cacheControl .invalidate → m.stale (.kept i) g byte value) }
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
  | completeFlat (g : Group) (i : Fin waves) {before op after result}
      (member : (m.wave g i).flat = before ++ op :: after) (allowed : m.Allows g op result) :
      Step program m (m.complete g i op { m.wave g i with flat := before ++ after } result)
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

/-- The last store of `h` to the two bytes is the same one, so they are written back together. All stores are aligned to
their size, and a later store to one of the bytes alone would have another size. -/
def Tied (m : Machine Group waves) (h : Group) (a b : Nat) : Prop :=
  ∃ size, m.stale .span h a size ∧ m.stale .span h b size ∧ a / size.toNat = b / size.toNat

/-- Global memory once the caches have been written back after the dispatch. For each word, `order` lists the last
write-backs, each by the workgroup and the bytes that it writes. A workgroup may have written some bytes of a word back
before it stored to others, so its last write-back need not have all of them. What one store has written stays together. -/
def Leaves (m : Machine Group waves) (memory : Memory) : Prop :=
  ∀ word, ∃ order : List (Group × (Nat → Prop)),
    (∀ entry ∈ order, ∀ j < 4, ∀ k < 4, m.Tied entry.1 (4 * word + j) (4 * word + k) → entry.2 j → entry.2 k) ∧
    ∀ k < 4, let byte := 4 * word + k
      (∃ before last after, order = before ++ last :: after ∧ last.2 k ∧ m.dirty last.1 byte (memory byte) ∧
        ∀ later ∈ after, later.2 k → ∀ value, ¬m.dirty later.1 byte value) ∨
      (∀ entry ∈ order, entry.2 k → ∀ value, ¬m.dirty entry.1 byte value) ∧
        (memory byte = m.global byte ∨ (∀ h value, ¬m.dirty h byte value) ∧ m.behind byte (memory byte))

omit [DecidableEq Group] in
/-- The values of `global` are always a possible outcome. -/
theorem leaves_global (m : Machine Group waves) : m.Leaves m.global :=
  fun _ => ⟨[], nofun, fun _ _ => .inr ⟨nofun, .inl rfl⟩⟩

end Machine

/-- Two operations conflict on a byte when the first writes it and not both are atomic. Atomics take
effect one after the other. If their order shows in the final memory, `Machine.Correct` fails. -/
def Pending.Conflicts (a b : Pending) (space : Space) (byte : Nat) : Prop :=
  a.WritesAt space byte ∧ (b.ReadsAt space byte ∨ b.WritesAt space byte) ∧
    ¬(a.isAtomic ∧ b.isAtomic)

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

/-- Every access is aligned and allowed. -/
def Pending.Allowed (access : Access) (op : Pending) : Prop :=
  (∀ entry ∈ op.reads, entry.2 % op.size = 0 ∧ match entry.1 with
    | .global => ∀ k < op.size, access.readable (entry.2 + k)
    | .lds => entry.2 + op.size ≤ access.ldsBytes) ∧
  (∀ entry ∈ op.written .global, entry.1 % op.size = 0 ∧
    ∀ k < op.size, access.writable (entry.1 + k)) ∧
  (∀ entry ∈ op.written .lds, entry.1 % op.size = 0 ∧ entry.1 + op.size ≤ access.ldsBytes)

/-- Memory that a load of whole words from vector memory reads. -/
inductive LoadKind | scratch | global
  deriving DecidableEq, Repr

def Instr.loadKind? : Instr → Option LoadKind
  | .scratchLoad count dst _ => if dst + count ≤ scratchReg then some .scratch else none
  | .bufferLoad .. | .load _ _ (.buffer ..) | .load _ _ (.bufferBase ..) | .load _ _ (.global ..)
  | .load _ _ (.globalBase ..) => some .global
  | _ => none

/-- In `VM_CNT` a `deliver` that writes registers is a scratch load. -/
def Pending.loadKind? : Pending → Option LoadKind
  | .deliver .. => some .scratch
  | .vload .global .. => some .global
  | _ => none

/-- Whether an instruction may not be issued while this vector memory operation is outstanding. Memory
operations of one type return in the order they were issued (CDNA3 and CDNA4 ISA, section 4.4), scratch and
global loads count in `VM_CNT` alone (sections 10.3 to 10.5), and LLVM leaves out the wait between two writes of
a register by them (`FeatureVmemWriteVgprInOrder`). So a load may write registers that an outstanding load of
the same kind will write, and its values remain. It may not read them. -/
def Pending.blocks (old : Pending) (instr : Instr) : Bool :=
  if old.loadKind?.isSome ∧ old.loadKind? = instr.loadKind? then old.vregs.any (instr.vreads.contains ·)
  else old.hazard instr

/-- An outstanding operation will write a register that the instruction uses. The operations of the other queues
complete in no fixed order with vector memory operations. -/
def Wave.Blocked (w : Wave) (instr : Instr) : Prop :=
  (∃ op ∈ w.vm, op.blocks instr) ∨ ∃ op ∈ w.lgkm ++ w.flat, op.hazard instr

/-- The next instruction is undefined, uses a register before its load completes, faults, or
accesses memory the launch does not allow. -/
def Wave.Faulty (program : Program) (access : Access) (w : Wave) : Prop :=
  w.status = .running ∧ match program w.pc with
  | none => True
  | some (instr, size) =>
    w.Blocked instr ∨
    match instr.effect w.regs (w.pc + size) with
    | .fault => True
    | .memory _ op => ¬op.Allowed access
    | _ => False

end AMDGPU
