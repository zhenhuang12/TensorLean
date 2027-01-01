import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Semantics.SharingSpec

/-!
Loads and stores of global memory as other workgroups and the host see them, for `ld`, `ldv`, `st`, `stv` and `cpAsync`.

`StoreWordsExpected` and `StoreNarrowExpected` say what a store leaves in the last value of each byte. A PTX thread of another CTA reads
it once it is synchronized with the writer. Here the writer needs a release before the two synchronize, which is `buffer_wbl2 sc1` and
`s_waitcnt vmcnt(0)`, and the reader needs an acquire after it, `buffer_inv sc1` and `s_waitcnt vmcnt(0)`. What the dispatch leaves needs
neither if one workgroup alone writes the byte.
-/

namespace AMDGPU.Lowering.Rows

/-- `op` stores `value` to the byte for everybody. Before it no other workgroup has a store of the byte that is not written back. Until
the next write to the byte the workgroup itself finds the value, and the dispatch can leave no other. After a release all workgroups
find it with atomic operations, and after their acquire with loads too. -/
def StoresForAll (op : Pending) (byte : Nat) (value : BitVec 8) : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ : Machine Group waves) (g : Group) (i : Fin waves),
    (∀ h old, m.dirty h byte old → h = g) → m.Finishes m₁ g i op →
    (∀ m₂, m₁.Undisturbed program byte m₂ → (∀ memory, m₂.Leaves memory → memory byte = value) ∧
      ∀ later result, m₂.Allows g later result → m₂.found g later result .global byte = value) ∧
    ∀ m₂, m₁.Released program m₂ g byte → (∀ memory, m₂.Leaves memory → memory byte = value) ∧
      (∀ h later result, m₂.Allows h later result → m₂.found h later result .global byte = value) ∧
      ∀ m₃ h, m₂.Acquired program m₃ h byte → ∀ seen, m₃.Visible h .vector .global byte seen →
        seen = value ∨ ∃ g' j, ∃ op ∈ (m₃.wave g' j).outstanding, op.Early .global byte seen

/-- `st` of 32, 64 and 128 bits and `st.v2`, `st.v4` of words to global memory. Bytes outside the stored words are not written at all, so
what is known of them stays. -/
def StoreWordsForAllExpected : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (count src next : Nat),
    r.locate address = some location → location.queue = some queue → location.space = .global →
    let stores (index : Fin 64 × Fin count) := r.exec[index.1] = true ∧ ((location.address (4 * index.2.val))[index.1]).isSome
    let target (index : Fin 64 × Fin count) := ((location.address (4 * index.2.val))[index.1]).getD 0
    BytesApart 4 stores target →
    ∃ op, (Instr.store count src address).effect r next = .memory queue op ∧
      (∀ index, stores index → ∀ k < 4, StoresForAll op (target index + k) (wordByte (r.vgpr (src + index.2.val))[index.1] k)) ∧
      ∀ byte, (∀ index, stores index → byte < target index ∨ target index + 4 ≤ byte) → ¬op.WritesAt .global byte

/-- `st` of 8 and 16 bits to global memory. -/
def StoreNarrowForAllExpected : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (short : Bool) (src next : Nat),
    r.locate address = some location → location.queue = some queue → location.space = .global →
    let size := if short then 2 else 1
    let stores (lane : Fin 64) := r.exec[lane] = true ∧ (location.address 0)[lane].isSome
    let target (lane : Fin 64) := (location.address 0)[lane].getD 0
    BytesApart size stores target →
    ∃ op, (Instr.narrowStore short false src address).effect r next = .memory queue op ∧
      (∀ lane, stores lane → ∀ k < size, StoresForAll op (target lane + k) (wordByte (r.vgpr src)[lane] k)) ∧
      ∀ byte, (∀ lane, stores lane → byte < target lane ∨ target lane + size ≤ byte) → ¬op.WritesAt .global byte

/-- Every workgroup found the `size` bytes at `place` behind the L1 caches in `m`. Workgroup `h` has made an acquire since then, and no
write to them is outstanding. -/
def Handed {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program) (m m₁ : Machine Group waves) (h : Group)
    (place size : Nat) : Prop :=
  ∀ k < size, m.Settled (place + k) ∧ m.Acquired program m₁ h (place + k) ∧
    ∀ g j, ∀ op ∈ (m₁.wave g j).outstanding, ¬op.WritesAt .global (place + k)

/-- `ld` of whole words that another workgroup has stored and released. A lane gets the word of `m`. -/
def LoadWordsHandedExpected : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (count dst next : Nat),
    r.locate address = some location → location.queue = some queue → location.space = .global →
    ∃ op, (Instr.load count dst address).effect r next = .memory queue op ∧
      ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ : Machine Group waves) (h : Group) (i : Fin waves)
        (rest : Wave) (result : Completion), m₁.Allows h op result →
        ∀ word < count, ∀ (lane : Fin 64) (place : Nat), r.exec[lane] = true → (location.address (4 * word))[lane] = some place →
          Handed program m m₁ h place 4 →
          (((m₁.complete h i op rest result).wave h i).regs.vgpr (dst + word))[lane] = m.global.read place

/-- `ld` of 8 and 16 bits. -/
def LoadNarrowHandedExpected : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (short signed : Bool) (dst next : Nat),
    r.locate address = some location → location.queue = some queue → location.space = .global →
    let size := if short then 2 else 1
    ∃ op, (Instr.narrowLoad ⟨short, signed, .word⟩ dst address).effect r next = .memory queue op ∧
      ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ : Machine Group waves) (h : Group) (i : Fin waves)
        (rest : Wave) (result : Completion), m₁.Allows h op result →
        ∀ (lane : Fin 64) (place : Nat), r.exec[lane] = true → (location.address 0)[lane] = some place → Handed program m m₁ h place size →
          let value := (((m₁.complete h i op rest result).wave h i).regs.vgpr dst)[lane]
          ∃ bits : Word, (if signed then value.toInt else value.toNat) = lowInteger signed size bits ∧
            ∀ k < size, wordByte bits k = m.global (place + k)

/-! ### The code -/

/-- The writer's side, in a program that was launched. No write to the byte is outstanding on the way, so the stores before the code have
been waited for. -/
def ReleaseCodeExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves), (∃ first : Machine Group waves, first.Launched ∧ first.Reachable program start) →
    Performs program g i own [.cacheControl .writeBack, waitAll] start fun m =>
      (∀ byte, own .global byte → (∀ seen, start.Reachable program seen → seen.Reachable program m → ∀ h j,
        ∀ op ∈ (seen.wave h j).outstanding, ¬op.WritesAt .global byte) → start.Released program m g byte) ∧
      OwnSame own g start m ∧ (m.wave g i).regs = (start.wave g i).regs

/-- The reader's side. -/
def AcquireCodeExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves), (∃ first : Machine Group waves, first.Launched ∧ first.Reachable program start) →
    Performs program g i own [.cacheControl .invalidate, waitAll] start fun m =>
      (∀ byte, (∀ seen, start.Reachable program seen → seen.Reachable program m → ∀ h j,
        ∀ op ∈ (seen.wave h j).outstanding, ¬op.WritesAt .global byte) → start.Acquired program m g byte) ∧
      OwnSame own g start m ∧ (m.wave g i).regs = (start.wave g i).regs

/-- For rows that are stated with `Performs`, such as `AsyncCopyExpected`. What they say about a global byte of `own` also holds of every
memory that the dispatch may leave, if it ended there. -/
def PerformsLeavesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start m : Machine Group waves) (count : Nat), Fresh own g start → Among program g i own start count m →
    ∀ byte, own .global byte → ∀ memory, m.Leaves memory → memory byte = m.global byte

end AMDGPU.Lowering.Rows
