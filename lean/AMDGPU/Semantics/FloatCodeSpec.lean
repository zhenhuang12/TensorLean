import AMDGPU.Lowering.FloatFormat
import AMDGPU.Semantics.FloatArithSpec

/-!
Codes of any binary format: sign, exponent field, fraction field. Unlike a number alone, the value
of a code keeps the sign of zero and tells infinity from NaN. The FNUZ formats of gfx942 have one
non-finite code, the one that would be negative zero.
-/

namespace AMDGPU.FloatCode

open Spec.Numerics

variable (F : FloatFormat)

/-- Bits of a code. -/
def width : ℕ := 1 + F.ebits + F.mbits

/-- The magnitude of a finite code by its fields. -/
def magnitudeOf (exponent fraction : ℕ) : ℚ :=
  if exponent = 0 then fraction * 2 ^ (F.emin - F.mbits)
  else (fraction + 2 ^ F.mbits) * 2 ^ ((exponent : ℤ) - F.bias - F.mbits)

/-- The value of a code given by its fields. -/
def valueOf (negative : Bool) (exponent fraction : ℕ) : Value :=
  let magnitude := magnitudeOf F exponent fraction
  match F.nonFinite with
  | .ieee =>
    if exponent = 2 ^ F.ebits - 1 then if fraction = 0 then .inf negative else .nan
    else .finite negative magnitude
  | .fn =>
    if exponent = 2 ^ F.ebits - 1 ∧ fraction = 2 ^ F.mbits - 1 then .nan
    else .finite negative magnitude
  | .fnuz =>
    if negative ∧ exponent = 0 ∧ fraction = 0 then .nan else .finite negative magnitude
  | .none => .finite negative magnitude

def decode (code : BitVec (width F)) : Value :=
  valueOf F (decide (code.toNat / 2 ^ (F.mbits + F.ebits) = 1))
    (code.toNat / 2 ^ F.mbits % 2 ^ F.ebits) (code.toNat % 2 ^ F.mbits)

def ofFields (negative : Bool) (exponent fraction : ℕ) : BitVec (width F) :=
  BitVec.ofNat _ ((if negative then 1 else 0) * 2 ^ (F.mbits + F.ebits) + exponent * 2 ^ F.mbits +
    fraction)

/-- The code of a finite value of the format. An FNUZ zero has no sign. -/
def encode (negative : Bool) (magnitude : ℚ) : BitVec (width F) :=
  if magnitude = 0 then ofFields F (negative && decide (F.nonFinite ≠ .fnuz)) 0 0
  else if magnitude < 2 ^ F.emin then
    ofFields F negative 0 ⌊magnitude / 2 ^ (F.emin - F.mbits)⌋.toNat
  else
    let exponent := Int.log 2 magnitude
    ofFields F negative (exponent + F.bias).toNat
      (⌊magnitude / 2 ^ (exponent - F.mbits)⌋.toNat - 2 ^ F.mbits)

/-- The generic decoder agrees with the register semantics and with the bf16 layout. -/
def RegisterFormatsExpected : Prop :=
  (∀ code : BitVec 32, decode .fp32 code = F32.decode code) ∧
  (∀ code : BitVec 16, decode .bf16 code = F32.decodeBf16 code)

/-- Encoding the value of a finite code gives the code back, in every format. So codes and finite
values correspond one to one. -/
def RoundTripExpected : Prop :=
  ∀ (F : FloatFormat) (code : BitVec (width F)) (negative : Bool) (magnitude : ℚ),
    decode F code = .finite negative magnitude → encode F negative magnitude = code

/-- Every rounded number within the format's range has a code, with the rounded value and sign. -/
def RoundedHasCodeExpected : Prop :=
  ∀ (F : FloatFormat), F.emin ≤ F.emax → (F.nonFinite = .fn → 1 ≤ F.mbits) →
    ∀ (negative : Bool) (x : ℚ), |F.round x| ≤ F.maxFinite →
      decode F (encode F negative |F.round x|) =
        .finite (negative && decide (F.round x ≠ 0 ∨ F.nonFinite ≠ .fnuz)) |F.round x|

/-- The codes without a number, by format. -/
def NonFiniteCodesExpected : Prop :=
  (∀ code : BitVec 16, (∀ s m, decode .fp16 code ≠ .finite s m) ↔ code &&& 0x7c00 = 0x7c00) ∧
  (∀ code : BitVec 16, (∀ s m, decode .bf16 code ≠ .finite s m) ↔ code &&& 0x7f80 = 0x7f80) ∧
  (∀ code : BitVec 8, (∀ s m, decode .e5m2 code ≠ .finite s m) ↔ code &&& 0x7c = 0x7c) ∧
  (∀ code : BitVec 8, (∀ s m, decode .e4m3fn code ≠ .finite s m) ↔ code &&& 0x7f = 0x7f) ∧
  (∀ code : BitVec 8, (∀ s m, decode .e4m3fnuz code ≠ .finite s m) ↔ code = 0x80) ∧
  (∀ code : BitVec 8, (∀ s m, decode e5m2fnuz code ≠ .finite s m) ↔ code = 0x80)

/-- The same byte differs between gfx950's and gfx942's FP8 and BF8. -/
def TargetsDifferExpected : Prop :=
  decode (Target.fp8 .gfx950) (0x80 : BitVec 8) = .finite true 0 ∧
  decode (Target.fp8 .gfx942) (0x80 : BitVec 8) = .nan ∧
  decode (Target.bf8 .gfx950) (0x7c : BitVec 8) = .inf false ∧
  decode (Target.bf8 .gfx942) (0x7c : BitVec 8) = .finite false 32768 ∧
  decode (Target.fp8 .gfx950) (0x38 : BitVec 8) = .finite false 1 ∧
  decode (Target.fp8 .gfx942) (0x38 : BitVec 8) = .finite false (1 / 2)

end AMDGPU.FloatCode
