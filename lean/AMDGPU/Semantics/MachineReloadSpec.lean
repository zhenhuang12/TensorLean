import AMDGPU.Semantics.MachineRun

/-!
Expected behaviour of a load that is issued while an earlier load of the same registers is outstanding.

CDNA3 and CDNA4 ISA, section 4.4: "Instructions of a given type return in order, but instructions of different
types can complete out-of-order", and for `VM_CNT` "Memory reads and writes return in the order they were issued,
including mixing reads and writes". The sources and the kernels that depend on this are in
`docs/amdgpu/evidence/memory-model.md`.
-/

namespace AMDGPU.Machine

/-- An address of global memory that only `VM_CNT` tracks. -/
inductive GlobalAddress : Address → Prop
  | buffer (addr : VReg) (resource : SReg) (offset : Nat) : GlobalAddress (.buffer addr resource offset)
  | bufferBase (target : Target) (addr : VReg) (resource : SReg) (base : SSrc) (offset : Nat) :
      GlobalAddress (.bufferBase target addr resource base offset)
  | global (addr : VReg) (offset : Int) : GlobalAddress (.global addr offset)
  | globalBase (base : SReg) (addr : VReg) (offset : Int) : GlobalAddress (.globalBase base addr offset)

/-- An outstanding load of whole words, and an instruction that loads words from the same kind of memory: scratch
memory, or global memory through a buffer or not. -/
inductive SameLoad : Pending → Instr → Prop
  | scratch {first mask values count dst slot} (registers : dst + count ≤ scratchReg) :
      SameLoad (.deliver first mask values) (.scratchLoad count dst slot)
  | buffer {first mask addresses count dst addr resource offset} :
      SameLoad (.vload .global first mask addresses) (.bufferLoad count dst addr resource offset)
  | global {first mask addresses count dst address} (counted : GlobalAddress address) :
      SameLoad (.vload .global first mask addresses) (.load count dst address)

/-- Exactly when the next instruction of a running wave is a fault. It may use no register that an outstanding
operation will write, with one exception: a load may write the registers of outstanding loads of its kind,
if these are vector memory operations. It may not read them. -/
def RegisterUseExpected : Prop :=
  ∀ (program : Program) (access : Access) (w : Wave) (instr : Instr) (size : Nat),
    w.status = .running → program w.pc = some (instr, size) →
    (w.Faulty program access ↔
      (∃ op ∈ w.vm ++ w.lgkm ++ w.flat, ∃ reg ∈ op.sregs, reg ∈ instr.sregs) ∨
      (∃ op ∈ w.vm ++ w.lgkm ++ w.flat, ∃ reg ∈ op.vregs, reg ∈ instr.vreads) ∨
      (∃ op ∈ w.vm, ∃ reg ∈ op.vregs, reg ∈ instr.vwrites ∧ ¬SameLoad op instr) ∨
      (∃ op ∈ w.lgkm ++ w.flat, ∃ reg ∈ op.vregs, reg ∈ instr.vwrites) ∨
      instr.effect w.regs (w.pc + size) = .fault ∨
      ∃ queue op, instr.effect w.regs (w.pc + size) = .memory queue op ∧ ¬op.Allowed access)

/-- Two global loads are the outstanding vector memory operations of a wave. Any two steps of the machine that
empty the queue leave the words of the second load in the lanes and registers that it covers. The words of the
first one remain elsewhere. `views` is the memory that each word is read from, which is visible to the load. -/
def GlobalOverwriteExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) [DecidableEq Group] (program : Program) (m m₁ m₂ : Machine Group waves) (g : Group)
    (i : Fin waves) (dst dst' : VReg) (mask mask' : Lanes Bool) (addresses addresses' : List (Lanes (Option Nat))),
    (m.wave g i).vm = [.vload .global dst mask addresses, .vload .global dst' mask' addresses'] →
    Step program m m₁ → Step program m₁ m₂ → (m₂.wave g i).vm = [] →
    ∃ views views' : Nat → Fin 64 → Memory,
      (∀ k lane byte, m.Visible g .vector .global byte (views k lane byte)) ∧
      (∀ k lane byte, m₁.Visible g .vector .global byte (views' k lane byte)) ∧ ∀ (reg : Nat) (lane : Fin 64),
      ((m₂.wave g i).regs.vgpr reg)[lane] =
        if mask'[lane] = true ∧ dst' ≤ reg ∧ reg < dst' + addresses'.length
        then (((addresses'.getD (reg - dst') (Vector.replicate 64 none))[lane]).map (views' (reg - dst') lane).read).getD 0
        else if mask[lane] = true ∧ dst ≤ reg ∧ reg < dst + addresses.length
        then (((addresses.getD (reg - dst) (Vector.replicate 64 none))[lane]).map (views (reg - dst) lane).read).getD 0
        else ((m.wave g i).regs.vgpr reg)[lane]

end AMDGPU.Machine
