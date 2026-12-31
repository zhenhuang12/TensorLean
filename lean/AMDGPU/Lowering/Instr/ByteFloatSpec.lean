import AMDGPU.Lowering.Instr.UnaryRowsSpec
import AMDGPU.Semantics.Float8

/-!
`cvt.rn.satfinite` from `.f32` to two FP8 codes, and `cvt.rn.f16x2` from two FP8 or E5M2 codes.

The FP8 conversions of a target use `Target.fp8`: the OCP format E4M3 on gfx950, which is the one of PTX, and E4M3FNUZ on
gfx942. The statements name the format, so on gfx942 they are about its own codes. The machine decodes no conversion for
BF8. An E5M2 code is the upper byte of a binary16 code, which needs no conversion.
-/

namespace AMDGPU.Lowering.Rows

open F32 (decode order)
open Spec.Numerics (FloatFormat)

/-- The largest finite FP8 value of the target as a binary32 code: 448 and 240. -/
def largestByte : Target → Word
  | .gfx950 => 0x43e00000
  | .gfx942 => 0x43700000

def clampByte (target : Target) (dst : Nat) (a : VSrc) : List Instr :=
  [.fop2 target .min dst ⟨a, false⟩ ⟨.scalar (.lit (largestByte target)), false⟩,
    .fop2 target .max dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit (largestByte target ^^^ 0x80000000)), false⟩]

/-- `cvt.rn.satfinite.e4m3x2.f32 dst, a, b`: `a` goes to the upper byte. The operands are clamped first, so the result does
not depend on what a device does with infinities. -/
def packBytes (target : Target) (dst temp : Nat) (a b : VSrc) : List Instr :=
  clampByte target temp b ++ (clampByte target (temp + 1) a ++ [.packFp8 target false false dst temp (temp + 1) none])

/-- A number on the extended line. -/
abbrev onLine (x : ℚ) : WithBot (WithTop ℚ) := ((x : WithTop ℚ) : WithBot (WithTop ℚ))

/-- `code` is `operand` clamped to the finite values of the format, as `.satfinite` says, and rounded once. PTX leaves a NaN
undefined. -/
def SaturatesTo (target : Target) (operand : Value) (code : BitVec 8) : Prop :=
  ∀ p, order operand = some p → ∃ exact : ℚ,
    onLine exact = onLine (-target.fp8.maxFinite) ⊔ (onLine target.fp8.maxFinite ⊓ p) ∧
    order (FloatCode.decode target.fp8 (code.setWidth _)) = some (onLine (target.fp8.round exact))

/-- The upper half of the register does not change. A 16-bit PTX register is the lower half. -/
def PackBytesExpected : Prop :=
  ∀ (target : Target) (dst temp : Nat) (a b : VSrc) (r : Regs), a ≠ .vgpr temp → (dst < temp ∨ temp + 2 ≤ dst) →
    TypedResult (packBytes target dst temp a b) r dst [temp, temp + 1] [] fun lane value =>
      SaturatesTo target (decode (r.vsrc lane a)) (value.extractLsb' 8 8) ∧
        SaturatesTo target (decode (r.vsrc lane b)) (value.extractLsb' 0 8)

/-- `cvt.rn.f16x2.e4m3x2 dst, a`, exact. -/
def unpackBytes (target : Target) (dst temp a : Nat) : List Instr :=
  .unpackFp8 target false temp a none :: packHalf target dst (temp + 2) (.vgpr (temp + 1)) (.vgpr temp)

def UnpackBytesExpected : Prop :=
  ∀ (target : Target) (dst temp a : Nat) (r : Regs), (dst < temp ∨ temp + 4 ≤ dst) →
    TypedResult (unpackBytes target dst temp a) r dst ((List.range 4).map (temp + ·)) [] fun lane value => ∀ high,
      F16.decode (half value high) =
        FloatCode.decode target.fp8 (((r.vgpr a)[lane].extractLsb' (if high then 8 else 0) 8).setWidth _)

/-- `cvt.rn.f16x2.e5m2x2 dst, a`: each byte moves to the upper byte of a half. -/
def unpackShortFloats : Code :=
  { steps := [.op2 .and (.lit 0xff00) (.src 0), .op2 .lshlrev (.lit 16) (.tmp 0), .op2 .and (.lit 0xff) (.src 0),
      .op3 .lshlOr (.tmp 2) (.lit 8) (.tmp 1)]
    words := [.tmp 3] }

/-- Each byte above a zero byte. -/
def spreadBytes (bytes : Half) : Word :=
  (bytes.extractLsb' 8 8 ++ (0 : BitVec 8) : Half) ++ (bytes.extractLsb' 0 8 ++ (0 : BitVec 8) : Half)

def UnpackShortFloatsExpected : Prop :=
  Implements unpackShortFloats [.w16] 0 [.w32] (fun operands _ =>
    some ([(spreadBytes (BitVec.ofNat 16 (operands.getD 0 0))).toNat], [])) ∧
  ∀ byte : BitVec 8, F16.decode (byte ++ (0 : BitVec 8)) = FloatCode.decode .e5m2 byte

end AMDGPU.Lowering.Rows
