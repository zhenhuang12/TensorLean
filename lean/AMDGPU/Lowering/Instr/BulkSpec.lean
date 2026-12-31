import AMDGPU.Lowering.Instr.StraightSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-!
`st.bulk`: a loop that stores 8 zero bytes per lane and turn in LDS. Lanes may have different addresses
and sizes. A lane leaves the loop when its bytes are written, by its bit of `EXEC`.
-/

namespace AMDGPU.Lowering.Rows

/-- Four VGPRs from `v`: the address, the bytes left, and two zeros. Four SGPRs from `s`: the lanes that
entered and a comparison. A size of 8 or 16 bits is the low part of `size`, whose other bits can be anything. -/
def bulkStart (v s bits : Nat) (addr size : VSrc) : List Instr :=
  [.vop1 .mov v addr, .vop2 .and (v + 1) (.scalar (.lit (BitVec.ofNat 32 (2 ^ min bits 32 - 1)))) size, .vop1 .mov (v + 2) (.scalar (.lit 0)),
    .vop1 .mov (v + 3) (.scalar (.lit 0)), .smov64 s (.reg execReg),
    .vcmp (.u32 .ne) (s + 2) (.vgpr (v + 1)) (.scalar (.lit 0)), .sand64 execReg (.reg execReg) (.reg (s + 2))]

def bulkTurn (v s : Nat) : List Instr :=
  [.dsWrite64 v (v + 2) 0, .vop2 .addU32 v (.scalar (.lit 8)) (.vgpr v),
    .vop2 .addU32 (v + 1) (.scalar (.lit (-8))) (.vgpr (v + 1)),
    .vcmp (.u32 .ne) (s + 2) (.vgpr (v + 1)) (.scalar (.lit 0)), .sand64 execReg (.reg execReg) (.reg (s + 2))]

def bulkEnd (s : Nat) : List Instr := [.smov64 execReg (.reg s)]

/-- Memory after the operations, which complete in the order of issue. The words of each may land in any
order. -/
def landAll (memory : Memory) (orders : List (List (Nat × Word))) : Memory := orders.foldl Memory.writes memory

/-- The loop ends and issues stores to LDS only. When they are complete, in every order that the machine
allows, the bytes of each active lane are 0 and all others are unchanged. PTX leaves a size that is not a
multiple of 8 undefined, and shared addresses do not wrap. `given` is the operand of the size, of which `size`
is the low word. A size of 64 or 128 bits fits in that word, because PTX allows at most 16777216. -/
def StoreBulkExpected : Prop :=
  ∀ (program : Program) (target : Target) (v s bits start top bottom stop : Nat) (addr size : VSrc)
    (given : Fin 64 → Nat), s + 4 ≤ execReg → bits ∈ [8, 16, 32, 64, 128] →
    (∀ index : Nat, VSrc.vgpr index ∈ [addr, size] → index < v ∨ v + 4 ≤ index) →
    PlacedAt program start (padded target (bulkStart v s bits addr size) ++ idle Instr.maxStates) top →
    LoopAt program top (idle Instr.maxStates ++ padded target (bulkTurn v s) ++ idle Instr.maxStates) bottom →
    PlacedAt program bottom (idle Instr.maxStates ++ bulkEnd s) stop →
    ∀ w : Wave, w.status = .running → w.pc = start →
      let from' (lane : Fin 64) := (w.regs.vsrc lane addr).toNat
      let count (lane : Fin 64) := given lane % 2 ^ bits
      (∀ lane : Fin 64, (w.regs.vsrc lane size).toNat = given lane % 2 ^ 32) →
      (∀ lane : Fin 64, w.regs.exec[lane] = true → count lane % 8 = 0 ∧ from' lane + count lane < 2 ^ 32) →
      ∃ (list : List Instr) (w' : Wave) (ops : List Pending), Walk program w list w' ∧
        Instr.wellSpaced target list = true ∧ w'.status = .running ∧ w'.pc = stop ∧ w'.vm = w.vm ∧
        w'.lgkm = w.lgkm ++ ops ∧ (∀ op ∈ ops, ∃ words, op = .store .lds words 2) ∧
        (∀ (memory : Memory) (orders : List (List (Nat × Word))),
          List.Forall₂ (fun order op => order.Perm (Pending.written .lds op)) orders ops →
          ∀ byte, ((∃ lane : Fin 64, w.regs.exec[lane] = true ∧ from' lane ≤ byte ∧ byte < from' lane + count lane) →
              landAll memory orders byte = 0) ∧
            ((∀ lane : Fin 64, w.regs.exec[lane] = true → byte < from' lane ∨ from' lane + count lane ≤ byte) →
              landAll memory orders byte = memory byte)) ∧
        w'.regs.exec = w.regs.exec ∧
        Keeps w.regs w'.regs ((List.range 4).map (v + ·)) ((List.range 4).map (s + ·))

end AMDGPU.Lowering.Rows
