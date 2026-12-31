import AMDGPU.Semantics.MachineRun

/-!
Expected behaviour of the private segment. A wave's private words are the vector registers from
`scratchReg` on, one for each dword offset, with a value for each lane.

CDNA3 and CDNA4 ISA, section 4.4, on `VM_CNT`: "Memory reads and writes return in the order they were
issued, including mixing reads and writes". Section 10.5 counts scratch operations in `VM_CNT` alone, and
section 10.7 calls the memory thread-private. The manuals do not say in so many words that a load gets the
value of an earlier store that has not returned. That is a trusted assumption, listed with its evidence in
`docs/amdgpu/evidence/memory-model.md`.
-/

namespace AMDGPU.Machine

/-- A store changes its words for the enabled lanes when it is issued, whatever is outstanding, and nothing
else. It stays in `VM_CNT`, and completing it changes nothing any more. -/
def ScratchStoreExpected : Prop :=
  ∀ (program : Program) (w w' : Wave) (count src slot size : Nat),
    program w.pc = some (.scratchStore count src slot, size) → Issue program w w' →
    w'.regs.sgpr = w.regs.sgpr ∧ w'.regs.scc = w.regs.scc ∧
    (∀ reg < scratchReg, w'.regs.vgpr reg = w.regs.vgpr reg) ∧
    (∀ (word : Nat) (lane : Fin 64), (w'.regs.vgpr (scratchReg + word))[lane] =
      if w.regs.exec[lane] ∧ slot ≤ word ∧ word < slot + count
      then (w.regs.vgpr (src + (word - slot)))[lane] else (w.regs.vgpr (scratchReg + word))[lane]) ∧
    ∃ op, w'.vm = w.vm ++ [op] ∧ w'.lgkm = w.lgkm ∧ w'.flat = w.flat ∧ op.vregs = [] ∧ op.sregs = [] ∧
      ∀ views, op.loaded views = []

/-- A load takes the words as the instructions before it left them, stores that have not completed
included. Its registers change only when it completes. Until then they are the destinations of an outstanding
operation, so `Plan` admits no instruction that uses them. -/
def ScratchLoadExpected : Prop :=
  ∀ (program : Program) (w w' : Wave) (count dst slot size : Nat), dst + count ≤ scratchReg →
    program w.pc = some (.scratchLoad count dst slot, size) → Issue program w w' →
    w'.regs = w.regs ∧
    ∃ op, w'.vm = w.vm ++ [op] ∧ w'.lgkm = w.lgkm ∧ w'.flat = w.flat ∧
      (∀ reg, reg ∈ op.vregs ↔ dst ≤ reg ∧ reg < dst + count) ∧
      ∀ (r : Regs) (views) (reg : Nat) (lane : Fin 64), ((r.setAll (op.loaded views)).vgpr reg)[lane] =
        if w.regs.exec[lane] ∧ dst ≤ reg ∧ reg < dst + count
        then (w.regs.vgpr (scratchReg + (slot + (reg - dst))))[lane] else (r.vgpr reg)[lane]

/-- A store and a load of the same words, one after the other without a wait: the load delivers what was
stored, and both are outstanding. -/
def ScratchForwardExpected : Prop :=
  ∀ (program : Program) (w w₁ w₂ : Wave) (count src dst slot size size' : Nat), dst + count ≤ scratchReg →
    program w.pc = some (.scratchStore count src slot, size) → Issue program w w₁ →
    program w₁.pc = some (.scratchLoad count dst slot, size') → Issue program w₁ w₂ →
    ∃ store load, w₂.vm = w.vm ++ [store, load] ∧
      ∀ (r : Regs) (views) (word : Nat) (lane : Fin 64), word < count → w.regs.exec[lane] = true →
        ((r.setAll (load.loaded views)).vgpr (dst + word))[lane] = (w.regs.vgpr (src + word))[lane]

/-- A second scratch load may write registers that an outstanding scratch load will write. No operation that is
outstanding makes it faulty if all of them are scratch loads and stores. -/
def ScratchReloadExpected : Prop :=
  ∀ (program : Program) (access : Access) (w : Wave) (count dst slot size : Nat), dst + count ≤ scratchReg →
    program w.pc = some (.scratchLoad count dst slot, size) →
    (∀ op ∈ w.vm, ∃ first mask values, op = .deliver first mask values ∧
      (first + values.length ≤ scratchReg ∨ scratchReg ≤ first)) →
    w.lgkm = [] → w.flat = [] → ¬w.Faulty program access

/-- Two scratch loads without a wait between them, with common destinations. Whatever memory returns, the first
loaded words arrive first. After both every register holds what the second load read, in the lanes that were
enabled when it was issued. Elsewhere it holds what the first one read, or its old value. -/
def ScratchOverwriteExpected : Prop :=
  ∀ (program : Program) (w w₁ w₂ : Wave) (count dst slot size count' dst' slot' size' : Nat),
    dst + count ≤ scratchReg → dst' + count' ≤ scratchReg → w.vm = [] →
    program w.pc = some (.scratchLoad count dst slot, size) → Issue program w w₁ →
    program w₁.pc = some (.scratchLoad count' dst' slot', size') → Issue program w₁ w₂ →
    ∃ first second, w₂.vm = [first, second] ∧
      ∀ (r : Regs) (views views') (reg : Nat) (lane : Fin 64),
        (((r.setAll (first.loaded views)).setAll (second.loaded views')).vgpr reg)[lane] =
          if w₁.regs.exec[lane] ∧ dst' ≤ reg ∧ reg < dst' + count'
          then (w.regs.vgpr (scratchReg + (slot' + (reg - dst'))))[lane]
          else if w.regs.exec[lane] ∧ dst ≤ reg ∧ reg < dst + count
          then (w.regs.vgpr (scratchReg + (slot + (reg - dst))))[lane] else (r.vgpr reg)[lane]

/-- Every other use of a register that an outstanding operation will write is a fault: by an instruction that
is no scratch load, by a scratch load of a register that a load of another kind writes, and by one that is
issued behind an operation of `LGKM_CNT` or a flat operation. -/
def ScratchReloadLimitsExpected : Prop :=
  ∀ (program : Program) (access : Access) (w : Wave) (instr : Instr) (size : Nat) (op : Pending),
    w.status = .running → program w.pc = some (instr, size) → op.hazard instr = true →
    (op ∈ w.vm ∧ ((∀ count dst slot, instr ≠ .scratchLoad count dst slot) ∨
        ∀ first mask values, op ≠ .deliver first mask values) ∨ op ∈ w.lgkm ∨ op ∈ w.flat) →
    w.Faulty program access

end AMDGPU.Machine
