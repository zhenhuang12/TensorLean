import AMDGPU.Semantics.Device
import Spec.Numerics.FloatFormat

/-!
The FP8 and BF8 formats of each target. gfx942 converts and multiplies the FNUZ formats
(CDNA 3 ISA, "Numeric formats"), gfx950 the OCP formats (CDNA 4 ISA, same table).

`Spec.Numerics.FloatFormat.name` writes a format it does not list as `e<ebits>m<mbits>`, which
makes gfx942's BF8 and OCP's E5M2 both `"e5m2"`. A binding names a pointer's element type by
this string, so AMD bindings use `formatName`.
-/

namespace AMDGPU

open Spec.Numerics

/-- E5M2 with bias 16, whose only non-finite code is negative zero. -/
def e5m2fnuz : FloatFormat := ⟨5, 2, 16, .fnuz⟩

/-- The format of `FP8` operands. -/
def Target.fp8 : Target → FloatFormat
  | .gfx950 => .e4m3fn
  | .gfx942 => .e4m3fnuz

/-- The format of `BF8` operands. -/
def Target.bf8 : Target → FloatFormat
  | .gfx950 => .e5m2
  | .gfx942 => e5m2fnuz

/-- The 8-bit formats that a matrix instruction names. -/
def Target.small (target : Target) : Fp8Kind → FloatFormat
  | .fp8 => target.fp8
  | .bf8 => target.bf8

/-- A format's name in an AMD binding. -/
def formatName (F : FloatFormat) : String :=
  if F = e5m2fnuz then "e5m2fnuz" else F.name

end AMDGPU
