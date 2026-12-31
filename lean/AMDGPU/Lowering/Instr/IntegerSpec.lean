import AMDGPU.Lowering.Instr.MoveSpec

/-!
Expected behaviour of the 32-bit PTX integer instructions that the modeled AMDGPU opcodes implement.
Results are stated on integers modulo `2 ^ 32`, so overflow wraps for signed and unsigned types
alike.
-/

namespace AMDGPU.Lowering.Rows

/-- `code` puts `value` in the active lanes of `dst` and may use the VGPRs `temps`. -/
def ComputesInto (code : List Instr) (r : Regs) (dst : Nat) (temps : List Nat)
    (value : Fin 64 → Word) : Prop :=
  ∃ r', Run code r r' ∧ Writes r r' dst value ∧ Keeps r r' (dst :: temps) [] ∧ r'.scc = r.scc

/-- `add.u32` and `add.s32`: the sum modulo `2 ^ 32`. -/
def AddExpected : Prop :=
  ∀ (dst : Nat) (a b : VSrc) (r : Regs), ∃ value,
    ComputesInto [.vop2 .addU32 dst a b] r dst [] value ∧
      ∀ lane, (value lane).toNat = ((r.vsrc lane a).toNat + (r.vsrc lane b).toNat) % 2 ^ 32 ∧
        (value lane).toInt = ((r.vsrc lane a).toInt + (r.vsrc lane b).toInt).bmod (2 ^ 32)

/-- `mul.lo.u32` and `mul.lo.s32`: the low word of the product. -/
def MulLoExpected : Prop :=
  ∀ (dst : Nat) (a b : VSrc) (r : Regs), ∃ value,
    ComputesInto [.vop2 .mulLoU32 dst a b] r dst [] value ∧
      ∀ lane, (value lane).toNat = ((r.vsrc lane a).toNat * (r.vsrc lane b).toNat) % 2 ^ 32 ∧
        (value lane).toInt = ((r.vsrc lane a).toInt * (r.vsrc lane b).toInt).bmod (2 ^ 32)

/-- `mad.lo.u32` and `mad.lo.s32`. -/
def MadLoExpected : Prop :=
  ∀ (dst : Nat) (a b c : VSrc) (r : Regs), c ≠ .vgpr dst → ∃ value,
    ComputesInto [.vop2 .mulLoU32 dst a b, .vop2 .addU32 dst (.vgpr dst) c] r dst [] value ∧
      ∀ lane,
        (value lane).toNat =
          ((r.vsrc lane a).toNat * (r.vsrc lane b).toNat + (r.vsrc lane c).toNat) % 2 ^ 32 ∧
        (value lane).toInt =
          ((r.vsrc lane a).toInt * (r.vsrc lane b).toInt + (r.vsrc lane c).toInt).bmod (2 ^ 32)

/-- `and.b32` and `or.b32`, bit by bit. -/
def LogicExpected : Prop :=
  ∀ (dst : Nat) (a b : VSrc) (r : Regs),
    (∃ value, ComputesInto [.vop2 .and dst a b] r dst [] value ∧ ∀ lane i,
      (value lane).getLsbD i = ((r.vsrc lane a).getLsbD i && (r.vsrc lane b).getLsbD i)) ∧
    (∃ value, ComputesInto [.vop2 .or dst a b] r dst [] value ∧ ∀ lane i,
      (value lane).getLsbD i = ((r.vsrc lane a).getLsbD i || (r.vsrc lane b).getLsbD i))

/-- The shift opcodes use the amount modulo 32, while PTX gives 0 from 32 on. `v_lshrrev_b32` by 5
leaves the part of the amount that the opcode ignores. It is below `2 ^ 27`, so the signed
comparison is exact. The comparison writes `mask`. -/
def shiftCode (op : VOp2) (dst temp : Nat) (mask : Nat) (a amount : VSrc) : List Instr :=
  [.vop2 .lshrrev temp (.scalar (.lit 5)) amount,
   .vop2 op dst amount a,
   .vcmpGtI32 mask (.vgpr temp) (.scalar (.lit 0)),
   .vcndmask dst (.vgpr dst) (.scalar (.lit 0)) mask]

/-- What a shift may change: the result, a temporary VGPR and the mask. -/
def ComputesShift (code : List Instr) (r : Regs) (dst temp mask : Nat) (value : Fin 64 → Word) :
    Prop :=
  ∃ r', Run code r r' ∧ Writes r r' dst value ∧ Keeps r r' [dst, temp] [mask, mask + 1] ∧
    r'.scc = r.scc

/-- `shl.b32`: for every amount, `a * 2 ^ amount` modulo `2 ^ 32`, which is 0 from 32 on. -/
def ShlExpected : Prop :=
  ∀ (dst temp mask : Nat) (a amount : VSrc) (r : Regs), temp ≠ dst → amount ≠ .vgpr temp →
    a ≠ .vgpr temp → mask + 1 < execReg → ∃ value,
      ComputesShift (shiftCode .lshlrev dst temp mask a amount) r dst temp mask value ∧
        ∀ lane, (value lane).toNat =
          (r.vsrc lane a).toNat * 2 ^ (r.vsrc lane amount).toNat % 2 ^ 32

/-- `shr.u32` and `shr.b32`: for every amount, the quotient by `2 ^ amount`, 0 from 32 on. -/
def ShrExpected : Prop :=
  ∀ (dst temp mask : Nat) (a amount : VSrc) (r : Regs), temp ≠ dst → amount ≠ .vgpr temp →
    a ≠ .vgpr temp → mask + 1 < execReg → ∃ value,
      ComputesShift (shiftCode .lshrrev dst temp mask a amount) r dst temp mask value ∧
        ∀ lane, (value lane).toNat =
          (r.vsrc lane a).toNat / 2 ^ (r.vsrc lane amount).toNat

/-- `add`, `mul.lo`, `and`, `or` and `shl` of 16-bit types use the same opcodes: the low half of the
result is the 16-bit result of the low halves. -/
def HalfwordExpected : Prop :=
  ∀ a b : Word,
    (VOp2.addU32.eval a b).setWidth 16 = a.setWidth 16 + b.setWidth 16 ∧
    (VOp2.mulLoU32.eval a b).setWidth 16 = a.setWidth 16 * b.setWidth 16 ∧
    (VOp2.and.eval a b).setWidth 16 = a.setWidth 16 &&& b.setWidth 16 ∧
    (VOp2.or.eval a b).setWidth 16 = a.setWidth 16 ||| b.setWidth 16 ∧
    (b.toNat < 32 → ((VOp2.lshlrev.eval b a).setWidth 16).toNat =
      (a.setWidth 16).toNat * 2 ^ b.toNat % 2 ^ 16)

/-- The bare opcode is not `shl.b32`: an amount of 32 leaves the operand unshifted. -/
def ShiftMasksAmount : Prop := VOp2.lshlrev.eval 32 1 = 1 ∧ VOp2.lshrrev.eval 32 1 = 1

/-- `setp.gt.s32`, and `setp.lt.s32` with the operands exchanged. An inactive lane's bit is cleared,
so its predicate does not survive in the same SGPR pair. -/
def SetpGtExpected : Prop :=
  ∀ (dst : Nat) (a b : VSrc) (r : Regs), ∃ r', Run [.vcmpGtI32 dst a b] r r' ∧
    (∀ lane : Fin 64, (r'.pair dst).getLsbD lane =
      (r.exec[lane] && decide ((r.vsrc lane b).toInt < (r.vsrc lane a).toInt))) ∧
    Keeps r r' [] [dst, dst + 1] ∧ r'.scc = r.scc

end AMDGPU.Lowering.Rows
