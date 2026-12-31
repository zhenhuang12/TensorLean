import AMDGPU.Semantics.MachineRun

/-!
Expected behaviour of a buffer load into LDS (CDNA3 and CDNA4 ISA, sections 9.1.9, 10.3 and 4.4) and
of the transposed 8-bit load `DS_READ_B64_TR_B8` (CDNA4 ISA, section 11.4).
-/

namespace AMDGPU.Machine

/-- A buffer whose lanes all add `base` to their offset. The formula of the range check in section
9.1.5.1 leaves the scalar offset out, and `Device.scalarOffsetChecked` says whether the device adds it. -/
def shifted (target : Target) (buffer : Buffer) (base : Nat) : Buffer where
  base := buffer.base + base
  records := if (device target).scalarOffsetChecked then buffer.records - base else buffer.records

/-- The LDS address of dword `k` of a lane. `M0` gives the start in 16 bits on gfx942 and 18 on
gfx950, without its two low bits. A lane has room for its dwords whether it is active or not. -/
def ldsPlace (target : Target) (r : Regs) (count : Nat) (lane k : Nat) : Nat :=
  (r.sgpr m0Reg).toNat % 2 ^ (match target with | .gfx942 => 16 | .gfx950 => 18) / 4 * 4 +
    4 * count * lane + 4 * k

/-- The value of the global word that dword `k` of a lane reads, and zero outside the buffer. -/
def bufferWord (memory : Memory) (r : Regs) (buffer : Buffer) (addr : VReg) (lane : Fin 64)
    (k : Nat) : Word :=
  ((buffer.address? ((r.vgpr addr)[lane].toNat + 4 * k)).map memory.read).getD 0

/-- The load faults without a valid buffer. With one it is outstanding in `VM_CNT` order, reads
global memory for the active lanes and writes LDS. -/
def LdsLoadEffectExpected : Prop :=
  ∀ (r : Regs) (target : Target) (count : Nat) (addr : VReg) (resource : SReg) (base : SSrc)
    (next : Nat),
    let instr := Instr.ldsLoad target count addr resource base
    (r.buffer? resource = none → instr.effect r next = .fault) ∧
    ∀ buffer, r.buffer? resource = some buffer → ∃ op, instr.effect r next = .memory .vm op ∧
      op.vregs = [] ∧ op.sregs = [] ∧ op.size = 4 ∧
      (∀ entry, entry ∈ op.reads ↔ ∃ (lane : Fin 64) (k : Nat), r.exec[lane] = true ∧ k < count ∧
        entry.1 = .global ∧
        (shifted target buffer (r.ssrc base).toNat).address? ((r.vgpr addr)[lane].toNat + 4 * k) =
          some entry.2) ∧
      op.written .global = [] ∧
      ∀ byte, op.WritesAt .lds byte ↔ ∃ (lane : Fin 64) (k : Nat), r.exec[lane] = true ∧
        k < count ∧ ldsPlace target r count lane k ≤ byte ∧
        byte < ldsPlace target r count lane k + 4

/-- When the load completes and every byte it reads has one visible value, the words of the active
lanes are in LDS. The rest of LDS, global memory, the LDS of other workgroups and the registers keep
their values. -/
def LdsLoadLandsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m : Machine Group waves) (g : Group)
    (i : Fin waves) (rest : Wave) (r : Regs) (target : Target) (count : Nat) (addr : VReg)
    (resource : SReg) (base : SSrc) (next : Nat) (buffer : Buffer) (op : Pending)
    (result : Completion),
    r.buffer? resource = some buffer →
    (Instr.ldsLoad target count addr resource base).effect r next = .memory .vm op →
    m.Allows g op result →
    (∀ entry ∈ op.reads, ∀ k < 4, ∀ value,
      m.Visible g .vector .global (entry.2 + k) value → value = m.global (entry.2 + k)) →
    let after := m.complete g i op rest result
    (∀ lane : Fin 64, r.exec[lane] = true → ∀ k < count,
      (after.lds g).read (ldsPlace target r count lane k) =
        bufferWord m.global r (shifted target buffer (r.ssrc base).toNat) addr lane k) ∧
    (∀ byte, ¬op.WritesAt .lds byte → after.lds g byte = m.lds g byte) ∧
    after.global = m.global ∧ (∀ h, h ≠ g → after.lds h = m.lds h) ∧
    (after.wave g i).regs = rest.regs

/-- Until the load completes, an LDS load of the workgroup may find anything in the bytes it
writes, and a store to them by another wave is a race. -/
def LdsLoadEarlyExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m : Machine Group waves) (g : Group)
    (i : Fin waves) (transfer : Transfer) (byte : Nat),
    Pending.fill transfer ∈ (m.wave g i).outstanding →
    (Pending.fill transfer).WritesAt .lds byte →
    (∀ value, m.Visible g .vector .lds byte value) ∧
    ∀ j, i ≠ j → ∀ op ∈ (m.wave g j).outstanding, op.StoresAt .lds byte → m.Race

/-- The transposed load needs a full wave and addresses aligned to 8 bytes. If its bytes have one
visible value, byte `n` of the register pair of a lane is the byte that the permutation names. -/
def ByteLoadExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m : Machine Group waves) (g : Group)
    (r later : Regs) (target : Target) (dst addr : VReg) (offset next : Nat),
    let instr := Instr.dsReadTr8 target dst addr offset
    let address (lane : Fin 64) := (r.vgpr addr)[lane].toNat + offset
    ((r.full = true ∧ ∀ lane : Fin 64, address lane % 8 = 0) ∨ instr.effect r next = .fault) ∧
    ∀ op, instr.effect r next = .memory .lgkm op → ∀ result, m.Allows g op result →
      (∀ (lane : Fin 64), ∀ k < 8, ∀ value,
        m.Visible g .vector .lds (address lane + k) value →
          value = m.lds g (address lane + k)) →
      ∀ (lane : Fin 64) (n : Fin 8),
        let source := (device target).transpose8 lane n
        wordByte (((later.setAll (op.loaded result.views)).vgpr (dst + n.val / 4))[lane])
          (n.val % 4) = m.lds g (address source.1 + source.2.val)

end AMDGPU.Machine
