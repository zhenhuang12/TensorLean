import AMDGPU.Lowering.Instr.DivideDoubleSpec
import AMDGPU.Lowering.Instr.UnaryRowsSpec

/-!
`cvt` between `.f64` and integers, and to integral values of `.f64`. For 64-bit integers there is no instruction. The
high word of a number is the floor of its quotient by `2 ^ 32`, which is exact, and the low word is what remains.
-/

namespace AMDGPU.Lowering.Rows

def IntegerRound.opcode64 : IntegerRound → F64Op
  | .nearest => .rndne
  | .zero => .trunc
  | .down => .floor
  | .up => .ceil

def doubleRegister (register : Nat) : FSrc64 := ⟨.vgpr register, false⟩
def doubleLiteral (code : Double) : FSrc64 := ⟨.scalar (.lit code), false⟩

/-- `cvt{.rni|.rzi|.rmi|.rpi}.f64.f64`: an integral value, exact. -/
def DoubleIntegralExpected : Prop :=
  ∀ (target : Target) (mode : IntegerRound) (dst : Nat) (a : VSrc64) (r : Regs),
    DoubleResult [.f64 target mode.opcode64 dst ⟨a, false⟩ (doubleLiteral 0) (doubleLiteral 0)] r dst [] fun lane value =>
      let operand := r.fsrc64 lane ⟨a, false⟩
      (∀ x, F64.number? operand = some x → ∃ z : ℤ, mode.Takes x z ∧ F64.number? value = some (z : ℚ)) ∧
      (∀ negative, F64.decode operand = .inf negative → F64.decode value = .inf negative) ∧
      (F64.decode operand = .nan → F64.decode value = .nan)

/-- The integer of the mode, clamped to the range from `low` to `high`. A NaN gives 0, where `PtxSem` is undefined. -/
def ClampedInteger (mode : IntegerRound) (low high : ℤ) (operand : Double) {width : Nat} (value : BitVec width) : Prop :=
  (∀ x, F64.number? operand = some x →
    ∃ z : ℤ, mode.Takes x z ∧ value = BitVec.ofInt width (max low (min high z))) ∧
  (∀ negative, F64.decode operand = .inf negative → value = BitVec.ofInt width (if negative then low else high)) ∧
  (F64.decode operand = .nan → value = 0)

def integerLow (signed : Bool) (width : Nat) : ℤ := if signed then -2 ^ (width - 1) else 0
def integerHigh (signed : Bool) (width : Nat) : ℤ := if signed then 2 ^ (width - 1) - 1 else 2 ^ width - 1

/-- `cvt{.rni|.rzi|.rmi|.rpi}.{s32|u32}.f64`. -/
def DoubleToWordExpected : Prop :=
  ∀ (target : Target) (mode : IntegerRound) (signed : Bool) (dst a temp : Nat) (r : Regs),
    TypedResult [.f64 target mode.opcode64 temp (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0),
        .cvtIntF64 signed dst (doubleRegister temp)] r dst [temp, temp + 1] [] fun lane value =>
      ClampedInteger mode (integerLow signed 32) (integerHigh signed 32) (r.vsrc64 lane (.vgpr a)) value

/-- `-2 ^ 31` and `2 ^ 31 - 1`, or 0 and `2 ^ 32 - 1`, as codes. -/
def highLowest (signed : Bool) : Double := if signed then 0xc1e0000000000000 else 0
def highLargest (signed : Bool) : Double := if signed then 0x41dfffffffc00000 else 0x41efffffffe00000

/-- A constant in a register pair. `VOP3` has no literals on these targets. -/
def loadDouble (dst : Nat) (code : Double) : List Instr :=
  [.vop1 .mov dst (.scalar (.lit (code.extractLsb' 0 32))), .vop1 .mov (dst + 1) (.scalar (.lit (code.extractLsb' 32 32)))]

/-- Six temporaries from `temp`. The high word is clamped before it is multiplied, so that the remainder of a number out of
range is below 0 or above `2 ^ 32 - 1` and saturates in the same direction. -/
def doubleToPair (target : Target) (mode : IntegerRound) (signed : Bool) (dst a temp : Nat) : List Instr :=
  let whole := doubleRegister temp
  let high := doubleRegister (temp + 2)
  let constant := doubleRegister (temp + 4)
  let zero := doubleLiteral 0
  [.f64 target mode.opcode64 temp (doubleRegister a) zero zero,
    .vop1 .mov (temp + 4) (.scalar (.lit (-32))),
    .f64Ldexp target (temp + 2) whole (.vgpr (temp + 4)),
    .f64 target .floor (temp + 2) high zero zero,
    .cvtIntF64 signed (dst + 1) high] ++
  loadDouble (temp + 4) (highLowest signed) ++
  .f64 target .max (temp + 2) high constant zero :: loadDouble (temp + 4) (highLargest signed) ++
  .f64 target .min (temp + 2) high constant zero ::
  -- `-2 ^ 32`
  loadDouble (temp + 4) 0xc1f0000000000000 ++
  [.f64 target .fma (temp + 2) high constant whole,
    .cvtIntF64 false dst high]

/-- `cvt{.rni|.rzi|.rmi|.rpi}.{s64|u64}.f64`. -/
def DoubleToPairExpected : Prop :=
  ∀ (target : Target) (mode : IntegerRound) (signed : Bool) (dst a temp : Nat) (r : Regs),
    (dst + 2 ≤ temp ∨ temp + 6 ≤ dst) →
    DoubleResult (doubleToPair target mode signed dst a temp) r dst ((List.range 6).map (temp + ·)) fun lane value =>
      ClampedInteger mode (integerLow signed 64) (integerHigh signed 64) (r.vsrc64 lane (.vgpr a)) value

/-- `cvt.f64.{s32|u32}`, exact. -/
def WordToDoubleExpected : Prop :=
  ∀ (signed : Bool) (dst : Nat) (a : VSrc) (r : Regs),
    DoubleResult [.cvtF64Int signed dst a] r dst [] fun lane value =>
      F64.number? value = some ((if signed then (r.vsrc lane a).toInt else (r.vsrc lane a).toNat : ℤ) : ℚ)

/-- Four temporaries from `temp`. Only the sum rounds. -/
def pairToDouble (target : Target) (signed : Bool) (dst a temp : Nat) : List Instr :=
  [.cvtF64Int signed (temp + 2) (.vgpr (a + 1)),
    .cvtF64Int false temp (.vgpr a),
    .f64Ldexp target (temp + 2) (doubleRegister (temp + 2)) (.scalar (.lit 32)),
    .f64 target .add dst (doubleRegister (temp + 2)) (doubleRegister temp) (doubleLiteral 0)]

/-- `cvt.rn.f64.{s64|u64}`: the integer rounded once to nearest even. -/
def PairToDoubleExpected : Prop :=
  ∀ (target : Target) (signed : Bool) (dst a temp : Nat) (r : Regs), a + 2 ≤ temp →
    DoubleResult (pairToDouble target signed dst a temp) r dst ((List.range 4).map (temp + ·)) fun lane value =>
      let source := r.vsrc64 lane (.vgpr a)
      F64.number? value = some (F64.format.round ((if signed then source.toInt else source.toNat : ℤ) : ℚ))

end AMDGPU.Lowering.Rows
