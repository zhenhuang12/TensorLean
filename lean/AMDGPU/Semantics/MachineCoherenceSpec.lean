import AMDGPU.Semantics.MachineRun

/-!
What the workgroups of a dispatch see of each other's stores to global memory, for gfx942 and gfx950.

An agent may have several L2 caches. A plain store completes when its data is in the L2 cache of its compute unit
(CDNA3 and CDNA4 ISA, section 4.4, and table 49 or 50: wave and group scope "Hit LRU" in the L2 cache). "To ensure
coherence of local memory writes of CUs with different L1 caches in the same agent a `buffer_wbl2` is required. It does
nothing if the agent is configured to have a single L2, or will writeback dirty L2 cache lines if configured to have
multiple L2 caches", and "a `buffer_inv sc1` is required" for the reads (LLVM AMDGPU usage, memory model GFX942).
A release is `buffer_wbl2 sc1` and `s_waitcnt vmcnt(0)` before the operation that the other workgroup waits for. An acquire
is `s_waitcnt vmcnt(0)` after that operation, and then `buffer_inv sc1`. An atomic operation bypasses the L1 cache, so a
workgroup that reads the data with atomic operations needs the release only.

`docs/amdgpu/evidence/memory-model.md` has the sources for each target. `tests/amdgpu/isa_memory.py` runs the programs, and
`handoff`, `overwrite` and `overwrite_late` show the old values on a device.
-/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- An execution in which no operation that writes the byte completes. -/
inductive Undisturbed (program : Program) (byte : Nat) (start : Machine Group waves) : Machine Group waves → Prop where
  | start : Undisturbed program byte start start
  | step {m m'} (agent : Agent Group waves) (before : Undisturbed program byte start m) (acts : agent.Acts program m m')
      (quiet : ∀ g i, ¬agent.Completes m g i fun op => op.WritesAt .global byte) : Undisturbed program byte start m'

/-- Wave `i` of `g` completes `op`. -/
def Finishes (m m' : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) : Prop :=
  ∃ rest result, m.Allows g op result ∧ m' = m.complete g i op rest result

/-- Without a write-back a completed store may stay unseen. After `g` has stored to bytes that were settled, an operation
of another workgroup that runs in the L2 cache or behind it may still find the old bytes, at any later time at which `g`
has not written them back. An atomic operation that changes them then works on the old value. -/
def OldValueExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ m₂ : Machine Group waves) (g h : Group)
    (i : Fin waves) (store op : Pending), h ≠ g →
    m.Finishes m₁ g i store → (∀ byte, op.WritesAt .global byte → store.StoresAt .global byte ∧ m.Settled byte) →
    (∀ byte, op.WritesAt .global byte → Undisturbed program byte m₁ m₂) →
    (∀ byte, op.WritesAt .global byte → ∃ value, m₂.dirty g byte value) → op.isAtomic = true →
    ∃ result, m₂.Allows h op result ∧
      ∀ byte, op.WritesAt .global byte → m₂.found h op result .global byte = m.global byte

/-- With a write-back of the storing workgroup, whichever of its waves issues it, every workgroup finds the stored byte
from then on until the next operation that writes it. Nobody else may have a store to the byte that is not written back.
The write-back is issued after the store has completed, or it follows the store in the same wave. A flat store does not
complete in order, so it has to be waited for in both cases. -/
def WriteBackExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ m₂ m₃ m₄ : Machine Group waves) (g : Group)
    (i j : Fin waves) (store : Pending) (byte : Nat), store.StoresAt .global byte →
    (∀ h value, m.dirty h byte value → h = g) → m.Finishes m₁ g i store →
    (i = j ∧ store ∉ (m.wave g i).flat ∧ Undisturbed program byte m₁ m₂ ∨
      ∃ start issued, start.Launched ∧ Reachable program start m₁ ∧ Undisturbed program byte m₁ issued ∧ .cacheControl .writeBack ∉ (issued.wave g j).outstanding ∧
        Undisturbed program byte issued m₂) →
    m₂.Finishes m₃ g j (.cacheControl .writeBack) → Undisturbed program byte m₃ m₄ →
    m₄.Settled byte ∧ m₄.global byte = m₁.global byte ∧
    ∀ h op result, m₄.Allows h op result → m₄.found h op result .global byte = m₁.global byte

/-- A store of another wave that completes while the write-back is outstanding may be missed. Its value is then still
not written back after the write-back has completed. -/
def LateStoreExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m m₁ m₂ : Machine Group waves) (g : Group) (i j : Fin waves) (store : Pending)
    (byte : Nat), i ≠ j → store.StoresAt .global byte → .cacheControl .writeBack ∈ (m.wave g j).outstanding →
    m.Finishes m₁ g i store → m₁.Finishes m₂ g j (.cacheControl .writeBack) → m₂.dirty g byte (m₂.global byte)

/-- A plain load of another workgroup needs its own invalidation too, issued after the write-back. From its completion on,
a load finds the stored byte or that of a store which is still outstanding. -/
def InvalidateExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (start issued m m₁ m₂ : Machine Group waves) (h : Group)
    (j : Fin waves) (byte : Nat), start.Launched → Reachable program start issued → issued.Settled byte →
    .cacheControl .invalidate ∉ (issued.wave h j).outstanding → Undisturbed program byte issued m →
    m.Finishes m₁ h j (.cacheControl .invalidate) → Undisturbed program byte m₁ m₂ →
    ∀ value, m₂.Visible h .vector .global byte value →
      value = issued.global byte ∨ ∃ g i, ∃ op ∈ (m₂.wave g i).outstanding, op.Early .global byte value

/-- Without the invalidation the load may return any byte that was there before, whatever the writer did. -/
def OldLoadExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ : Machine Group waves) (g h : Group)
    (i : Fin waves) (op : Pending) (byte : Nat), h ≠ g → op ≠ .cacheControl .invalidate →
    m.Finishes m₁ g i op → m₁.Visible h .vector .global byte (m.global byte)

/-- Two workgroups store to one byte, one after the other. Without a write-back between the stores either value may be left
after the dispatch. With one, only the second is. -/
def OverwriteExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ m₂ m₃ m₄ : Machine Group waves) (g h : Group)
    (i j : Fin waves) (first second : Pending) (byte : Nat), h ≠ g → first.StoresAt .global byte →
    second.StoresAt .global byte → (∀ h value, ¬m.dirty h byte value) → m.Finishes m₁ g i first →
    Undisturbed program byte m₁ m₂ → m₂.Finishes m₃ h j second → Undisturbed program byte m₃ m₄ →
    ((∃ value, m₂.dirty g byte value) → (∃ value, m₄.dirty g byte value) →
      ∃ memory, m₄.Leaves memory ∧ memory byte = m₁.global byte) ∧
    (∃ memory, m₄.Leaves memory ∧ memory byte = m₃.global byte) ∧
    (m₂.Settled byte → (∃ value, m₄.dirty h byte value) → ∀ memory, m₄.Leaves memory → memory byte = m₃.global byte)

/-- A store of the workgroup itself is never missed by its own later operations. -/
def OwnAtomicExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ m₂ : Machine Group waves) (g : Group)
    (i : Fin waves) (store : Pending) (byte : Nat), store.StoresAt .global byte →
    (∀ h value, m.dirty h byte value → h = g) → m.Finishes m₁ g i store → Undisturbed program byte m₁ m₂ →
    ∀ op result, m₂.Allows g op result → m₂.found g op result .global byte = m₁.global byte

/-! ### One word between two workgroups, as `handoff` of `tests/amdgpu/isa_memory.py` runs it -/

def sampleStore : Pending := .store .global [(0, 1)]

def sampleRead : Pending := .rmw .global .add [(0, 0)]

/-- Memory holds 0, and nothing has been stored. -/
def sampleStart : Machine (Fin 2) 1 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs := ⟨fun _ => 0, fun _ => Vector.replicate 64 0, false⟩, pc := 0 }

/-- Workgroup 0 has stored 1 to the word. -/
def sampleStored : Machine (Fin 2) 1 :=
  sampleStart.complete 0 0 sampleStore (sampleStart.wave 0 0) (sampleStart.coherent 0 sampleStore)

/-- Then workgroup `g` completes a cache instruction. -/
def sampleControl (g : Fin 2) (kind : CacheOp) : Machine (Fin 2) 1 :=
  sampleStored.complete g 0 (.cacheControl kind) (sampleStored.wave g 0) (sampleStored.coherent g (.cacheControl kind))

/-- Byte 0 as an atomic operation of workgroup 1 may find it. -/
def Found (m : Machine (Fin 2) 1) (value : BitVec 8) : Prop :=
  ∃ result, m.Allows 1 sampleRead result ∧ m.found 1 sampleRead result .global 0 = value

/-- Only the write-back of the storing workgroup hides the old value. An invalidation, or a write-back of the reading workgroup, does not.
The stored value may be found in all cases. -/
def SampleExpected : Prop :=
  (∀ value, Found sampleStored value ↔ value = 0 ∨ value = 1) ∧
  (∀ value, Found (sampleControl 0 .writeBack) value ↔ value = 1) ∧
  (∀ g value, Found (sampleControl g .invalidate) value ↔ value = 0 ∨ value = 1) ∧
  ∀ value, Found (sampleControl 1 .writeBack) value ↔ value = 0 ∨ value = 1

/-! ### Two write-backs of two workgroups, as `hidden_atomic` and `mixed_older` run them -/

/-- Wave 0 of `g` completes `op` in the order of its lanes. -/
def after (m : Machine (Fin 2) 1) (g : Fin 2) (op : Pending) : Machine (Fin 2) 1 :=
  m.complete g 0 op (m.wave g 0) (m.coherent g op)

/-- Workgroup 1 stores 1 and workgroup 0 stores 2. Workgroup 1 writes back, then workgroup 0. Workgroup 0 stores 3. -/
def sampleHidden : Machine (Fin 2) 1 :=
  after (after (after (after (after sampleStart 1 (.store .global [(0, 1)])) 0 (.store .global [(0, 2)])) 1 (.cacheControl .writeBack)) 0
    (.cacheControl .writeBack)) 0 (.store .global [(0, 3)])

/-- Workgroup 1 may find its own value, the one that the other workgroup has written back over it, or the last one. The value from
before its own store is gone. -/
def HiddenExpected : Prop := ∀ value, Found sampleHidden value ↔ value = 1 ∨ value = 2 ∨ value = 3

/-- Workgroup 1 stores `0x010101` and workgroup 0 stores `0x020202`. Workgroup 0 writes back, then workgroup 1. Workgroup 0 stores 3
to byte 1. -/
def sampleMixed : Machine (Fin 2) 1 :=
  after (after (after (after (after sampleStart 1 (.store .global [(0, 0x010101)])) 0 (.store .global [(0, 0x020202)])) 0
    (.cacheControl .writeBack)) 1 (.cacheControl .writeBack)) 0 (.nstore .global false [(1, 3)])

/-- The dispatch may leave `0x010101`, `0x010301` and `0x020302`. The model allows `0x020102` as well. Bytes 0 and 2 were last stored
together by each workgroup, so they always come from the same one. -/
def MixedExpected : Prop :=
  ∀ a b c, (∃ memory, sampleMixed.Leaves memory ∧ memory 0 = a ∧ memory 1 = b ∧ memory 2 = c) ↔
    (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 3) ∧ c = a

end AMDGPU.Machine
