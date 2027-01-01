import AMDGPU.Lowering.Instr.ByteFloatSpec
import AMDGPU.Semantics.FloatFormat

/-!
`cvt.rn.satfinite` to `.e4m3x2` and `.e5m2x2`, and `cvt.rn.f16x2.e4m3x2`, for the OCP formats of PTX on both targets.

gfx950 converts to these formats. gfx942 converts to E4M3FNUZ and E5M2FNUZ, whose exponent bias is larger by one. A finite
code of an OCP format is therefore the FNUZ code of half its number, except that an FNUZ zero has no sign. The sequence for
gfx942 halves the operand and uses the instruction for FNUZ. The other direction moves the fields of a code into those of a
binary16 code, whose number is smaller by the factor 256, and multiplies.
-/

namespace AMDGPU.Lowering.Rows

open F32 (decode order)
open Spec.Numerics (FloatFormat)

/-- The formats of `.e4m3x2` and `.e5m2x2`. -/
inductive OcpFormat | e4m3 | e5m2
  deriving DecidableEq, Repr

def OcpFormat.format : OcpFormat → FloatFormat
  | .e4m3 => .e4m3fn
  | .e5m2 => .e5m2

/-- The largest finite value as a binary32 code: 448 and 57344. -/
def OcpFormat.largest : OcpFormat → Word
  | .e4m3 => 0x43e00000
  | .e5m2 => 0x47600000

def clampOcp (target : Target) (kind : OcpFormat) (dst : Nat) (a : VSrc) : List Instr :=
  [.fop2 target .min dst ⟨a, false⟩ ⟨.scalar (.lit kind.largest), false⟩,
    .fop2 target .max dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit (kind.largest ^^^ 0x80000000)), false⟩]

/-- The operand of the conversion: half the number on gfx942. -/
def halveOcp (target : Target) (dst : Nat) : List Instr :=
  match target with
  | .gfx950 => []
  | .gfx942 => [.fop2 .gfx942 .mul dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit 0x3f000000), false⟩]

/-- The instruction that converts `temp` and `temp + 1` to the lower and the upper byte. -/
def packOcpBytes (target : Target) (kind : OcpFormat) (dst temp : Nat) : Instr :=
  match kind with
  | .e4m3 => .packFp8 target false false dst temp (temp + 1) none
  | .e5m2 => .packBf8 target false false dst temp (temp + 1)

def packOcp (target : Target) (kind : OcpFormat) (dst temp : Nat) (a b : VSrc) : List Instr :=
  clampOcp target kind temp b ++ (halveOcp target temp ++ (clampOcp target kind (temp + 1) a ++ (halveOcp target (temp + 1) ++
    [packOcpBytes target kind dst temp])))

/-- `code` is `operand` clamped to the finite values of the format and rounded once. PTX leaves a NaN undefined. -/
def SaturatesIn (F : FloatFormat) (operand : Value) (code : BitVec 8) : Prop :=
  ∀ p, order operand = some p → ∃ exact : ℚ,
    onLine exact = onLine (-F.maxFinite) ⊔ (onLine F.maxFinite ⊓ p) ∧
    order (FloatCode.decode F (code.setWidth _)) = some (onLine (F.round exact))

/-- `cvt.rn.satfinite.{e4m3x2|e5m2x2}.f32 dst, a, b`: `a` goes to the upper byte. The upper half of the register does not
change. A 16-bit PTX register is the lower half. -/
def PackOcpExpected : Prop :=
  ∀ (target : Target) (kind : OcpFormat) (dst temp : Nat) (a b : VSrc) (r : Regs), a ≠ .vgpr temp →
    (dst < temp ∨ temp + 2 ≤ dst) →
    TypedResult (packOcp target kind dst temp a b) r dst [temp, temp + 1] [] fun lane value =>
      SaturatesIn kind.format (decode (r.vsrc lane a)) (value.extractLsb' 8 8) ∧
        SaturatesIn kind.format (decode (r.vsrc lane b)) (value.extractLsb' 0 8) ∧
        value.extractLsb' 16 16 = (r.vgpr dst)[lane].extractLsb' 16 16

/-- `cvt.rn.f16x2.e4m3x2 dst, a`. -/
def unpackOcp (target : Target) (dst temp : Nat) (a : VSrc) : List Instr :=
  let lit (word : Word) : VSrc := .scalar (.lit word)
  let both (register : Nat) : HalfSrc × HalfSrc := (⟨.vgpr register, false, false⟩, ⟨.vgpr register, true, false⟩)
  let zero : HalfSrc := ⟨lit 0, false, false⟩
  [-- Each byte above a zero byte.
    .vop2 .and temp (lit 0xff00) a,
    .vop2 .lshlrev temp (lit 16) (.vgpr temp),
    .vop2 .and (temp + 1) (lit 0xff) a,
    .vop3 .lshlOr temp (.vgpr (temp + 1)) (lit 8) (.vgpr temp),
    -- The exponent and the fraction move down by one place, the sign stays.
    .vop2 .lshrrev (temp + 1) (lit 1) (.vgpr temp),
    .vop2 .and (temp + 1) (lit 0x3f803f80) (.vgpr (temp + 1)),
    .vop2 .and temp (lit 0x80008000) (.vgpr temp),
    .vop2 .or temp (.vgpr (temp + 1)) (.vgpr temp),
    -- Two times 256 in binary16.
    .vop1 .mov (temp + 1) (lit 0x5c005c00),
    .pkF16 target .mul dst (both temp) (both (temp + 1)) (zero, zero)]

/-- Every code but the two NaNs, which PTX leaves undefined. The conversion is exact. -/
def UnpackOcpExpected : Prop :=
  ∀ (target : Target) (dst temp : Nat) (a : VSrc) (r : Regs), a ≠ .vgpr temp →
    TypedResult (unpackOcp target dst temp a) r dst [temp, temp + 1] [] fun lane value => ∀ high,
      let code := (r.vsrc lane a).extractLsb' (if high then 8 else 0) 8
      FloatCode.decode .e4m3fn code ≠ .nan → F16.decode (half value high) = FloatCode.decode .e4m3fn code

end AMDGPU.Lowering.Rows
