import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Lowering.Instr.SyncSpec

/-!
Copies between and within memory spaces, for `cp.async`, `cp.async.bulk` and pairs of `ld` and `st`. AMDGPU has
no copy instruction. A lane loads to registers, waits until the load is complete, and stores.

Other waves may run between the two completions. So the statements say what the store writes to any later
state of memory, in terms of the values that the load may return (`Machine.Visible`). When no store to the
source is outstanding or cached, that is the byte in memory. `s_waitcnt` after the store gives what
`cp.async.wait_all` gives (`WarpSyncExpected`).
-/

namespace AMDGPU.Lowering.Rows

/-- Copy `count` words for each active lane. PTX copies of 4, 8 and 16 bytes are 1, 2 and 4 words. A bulk copy
is several of them. The load completes in `m`, the store in any `m₂`. -/
def CopyWordsExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (src dst : Address) (from' to' : Location) (loadQueue storeQueue : Queue)
    (count temp next next' : Nat),
    r.locate src = some from' → from'.queue = some loadQueue → r.locate dst = some to' → to'.queue = some storeQueue →
    (∀ index : Nat, index ∈ Instr.addressRegs dst → index < temp ∨ temp + count ≤ index) →
    let source (lane : Fin 64) (word : Nat) := ((from'.address (4 * word))[lane]).getD 0
    let target (index : Fin 64 × Fin count) := ((to'.address (4 * index.2.val))[index.1]).getD 0
    let copies (index : Fin 64 × Fin count) := r.exec[index.1] = true
    (∀ lane : Fin 64, r.exec[lane] = true → ∀ word < count,
      ((from'.address (4 * word))[lane]).isSome ∧ ((to'.address (4 * word))[lane]).isSome) →
    BytesApart 4 copies target →
    ∃ loads, (Instr.load count temp src).effect r next = .memory loadQueue loads ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g loads result → rest.regs = r →
        let r₁ := ((m.complete g i loads rest result).wave g i).regs
        Keeps r r₁ ((List.range count).map (temp + ·)) [] ∧
        ∃ stores, (Instr.store count temp dst).effect r₁ next' = .memory storeQueue stores ∧
          ∀ (m₂ : Machine Group waves) (rest₂ : Wave) (result₂ : Completion), m₂.Allows g stores result₂ →
            let m₃ := m₂.complete g i stores rest₂ result₂
            (∀ index, copies index → ∀ k < 4,
              m.Visible g .vector from'.space (source index.1 index.2.val + k) (m₃.memory g to'.space (target index + k))) ∧
            (∀ byte, (∀ index, copies index → byte < target index ∨ target index + 4 ≤ byte) →
              m₃.memory g to'.space byte = m₂.memory g to'.space byte) ∧
            OnlyMemory m₂ m₃ g i rest₂ to'.space

/-- The code before and after the load of byte `byte`: only lanes with `byte < size` load, the others keep 0. -/
def fillBefore (temp saved below byte : Nat) (size : VSrc) : List Instr :=
  [.vop1 .mov temp (.scalar (.lit 0)), .smov64 saved (.reg execReg),
    .vcmp (.u32 .lt) below (.scalar (.lit (BitVec.ofNat 32 byte))) size, .sand64 execReg (.reg execReg) (.reg below)]

def fillAfter (saved : Nat) : List Instr := [.smov64 execReg (.reg saved)]

/-- One byte of `cp.async` with a source size below the size of the copy. Each lane has its own size. The bytes
from there on are 0, and their source is not read.  The load
runs under a smaller `EXEC`, which may change the window of a flat address, so its address is not flat. -/
def FillByteExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (src dst : Address) (from' to' : Location) (loadQueue storeQueue : Queue) (size : VSrc)
    (byte temp saved below next next' : Nat),
    r.locate src = some from' → from'.queue = some loadQueue → r.locate dst = some to' → to'.queue = some storeQueue →
    loadQueue ≠ .flat →
    byte < 2 ^ 32 → temp ∉ Instr.addressRegs src ++ Instr.addressRegs dst → size ≠ .vgpr temp →
    saved + 1 < below → below + 1 < execReg →
    (∀ index : Nat, index ∈ Instr.addressScalars src ++ Instr.addressScalars dst → index < saved) →
    (∀ index : Nat, size = .scalar (.reg index) → index < saved) →
    let loads' (lane : Fin 64) := r.exec[lane] = true ∧ byte < (r.vsrc lane size).toNat
    let stores' (lane : Fin 64) := r.exec[lane] = true
    let target (lane : Fin 64) := ((to'.address 0)[lane]).getD 0
    (∀ lane, loads' lane → ((from'.address 0)[lane]).isSome) →
    (∀ lane, stores' lane → ((to'.address 0)[lane]).isSome) → BytesApart 1 stores' target →
    ∃ (r₁ r₂ : Regs) (loads : Pending), Run (fillBefore temp saved below byte size) r r₁ ∧
      (Instr.narrowLoad ⟨false, false, .word⟩ temp src).effect r₁ next = .memory loadQueue loads ∧
      Run (fillAfter saved) r₁ r₂ ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g loads result → rest.regs = r₂ →
        let r₃ := ((m.complete g i loads rest result).wave g i).regs
        r₃.exec = r.exec ∧
        Keeps r r₃ [temp] ([saved, saved + 1] ++ [below, below + 1] ++ [execReg, execReg + 1]) ∧
        ∃ stores, (Instr.narrowStore false false temp dst).effect r₃ next' = .memory storeQueue stores ∧
          ∀ (m₂ : Machine Group waves) (rest₂ : Wave) (result₂ : Completion), m₂.Allows g stores result₂ →
            let m₃ := m₂.complete g i stores rest₂ result₂
            (∀ lane, stores' lane →
              if byte < (r.vsrc lane size).toNat then
                m.Visible g .vector from'.space (((from'.address 0)[lane]).getD 0) (m₃.memory g to'.space (target lane))
              else m₃.memory g to'.space (target lane) = 0) ∧
            (∀ place, (∀ lane, stores' lane → place ≠ target lane) →
              m₃.memory g to'.space place = m₂.memory g to'.space place) ∧
            OnlyMemory m₂ m₃ g i rest₂ to'.space

end AMDGPU.Lowering.Rows
