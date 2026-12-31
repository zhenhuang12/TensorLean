import AMDGPU.Lowering.Instr.FloatRowsSpec
import AMDGPU.Semantics.FloatConvert

/-!
PTX float instructions on `.f16` and `.f16x2` codes. The machine decodes no arithmetic on binary16, so a
sequence widens the operands exactly, computes in binary32 and rounds the result to binary16.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

/-- A number rounded to nearest even in binary16, or infinity when the result is above the largest number. -/
def F16.rounded (negative : Bool) (magnitude : ℚ) : Value :=
  if FloatFormat.fp16.maxFinite < FloatFormat.fp16.round magnitude then .inf negative
  else .finite negative (FloatFormat.fp16.round magnitude)

/-- `value` rounded to binary16. -/
def F16.roundValue : Value → Value
  | .nan => .nan
  | .inf negative => .inf negative
  | .finite negative magnitude => F16.rounded negative magnitude

namespace Lowering.Rows

open F32 (decode order fmaExpected)

/-- The low and the high code of a register. -/
def half (word : Word) (high : Bool) : Half := word.extractLsb' (if high then 16 else 0) 16

/-- `cvt.f32.f16`, exact. -/
def WidenHalfExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.fop1 target .cvtF32F16 dst ⟨a, false⟩] r dst [] fun lane value =>
      decode value = F16.decode (half (r.vsrc lane a) false)

/-- `cvt.rn.f16.f32`: rounded once. The upper half of the register is 0. -/
def NarrowHalfExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.fop1 target .cvtF16F32 dst ⟨a, false⟩] r dst [] fun lane value =>
      F16.decode (half value false) = F16.roundValue (decode (r.vsrc lane a)) ∧ half value true = 0

/-- `cvt.rn.f16x2.f32 dst, a, b`: `a` goes to the upper half. -/
def packHalf (target : Target) (dst temp : Nat) (a b : VSrc) : List Instr :=
  [.fop1 target .cvtF16F32 temp ⟨a, false⟩, .fop1 target .cvtF16F32 (temp + 1) ⟨b, false⟩,
    .vop2 .lshlrev temp (.scalar (.lit 16)) (.vgpr temp), .vop2 .or dst (.vgpr temp) (.vgpr (temp + 1))]

def PackHalfExpected : Prop :=
  ∀ (target : Target) (dst temp : Nat) (a b : VSrc) (r : Regs), b ≠ .vgpr temp →
    FloatResult (packHalf target dst temp a b) r dst [temp, temp + 1] fun lane value =>
      F16.decode (half value true) = F16.roundValue (decode (r.vsrc lane a)) ∧
        F16.decode (half value false) = F16.roundValue (decode (r.vsrc lane b))

/-- `fma.f32.f16`: both factors are widened exactly and the sum is rounded once to binary32. -/
def fmaHalf (target : Target) (dst temp : Nat) (a b c : VSrc) : List Instr :=
  [.fop1 target .cvtF32F16 temp ⟨a, false⟩, .fop1 target .cvtF32F16 (temp + 1) ⟨b, false⟩,
    .fop3 target .fma dst ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 1), false⟩ ⟨c, false⟩]

def FmaHalfExpected : Prop :=
  ∀ (target : Target) (dst temp : Nat) (a b c : VSrc) (r : Regs), b ≠ .vgpr temp → c ≠ .vgpr temp →
    c ≠ .vgpr (temp + 1) →
    FloatResult (fmaHalf target dst temp a b c) r dst [temp, temp + 1] fun lane value =>
      decode value = fmaExpected (F16.decode (half (r.vsrc lane a) false)) (F16.decode (half (r.vsrc lane b) false))
        (decode (r.vsrc lane c))

/-- `setp.cmp.f16` after both operands are widened: a comparison of the widened codes is the comparison of the
binary16 values, with a NaN operand too. -/
def CompareHalfExpected : Prop :=
  ∀ (target : Target) (compare : FloatCompare) (unordered : Bool) (a b : Word),
    compare.result unordered (F16.toF32 target a) (F16.toF32 target b) =
      match order (F16.decode (half a false)), order (F16.decode (half b false)) with
      | some p, some q => compare.holds p q
      | _, _ => unordered

end Lowering.Rows

end AMDGPU
