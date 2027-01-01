import AMDGPU.Semantics.Line

/-!
The scope of the difference `docs/amdgpu/differences/exact-values.md`. A PTX register keeps the exact result of a float instruction
with the name of its format. An AMDGPU register keeps the code of that result rounded once. `HasCode` says for which results both
are the same number.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

namespace Lowering.Rows

/-- The scope is exact. The rounded result is the exact one just where the format has a code for it, so each result without a code
is one where the registers of PTX and AMDGPU hold different numbers. -/
def ExactValueExpected : Prop :=
  ∀ (format : FloatFormat) (exact : Line) (value : Value), exact.RoundedTo format value →
    (F32.order value = some exact ↔ exact.HasCode format)

/-- Both kinds of numbers occur. `1 + 2⁻²⁴` has no code in `f32` and rounds to 1, while 1 has one. A comparison with 1 then differs:
the exact number is greater, the rounded one is not. Both codes of zero are the rounded result of 0, and PTX reads the bits of 0 as
those of +0 only. -/
def ExactValueExample : Prop :=
  let sum := Line.number (1 + 1 / 2 ^ 24)
  (Line.number 1).HasCode .fp32 ∧ ¬sum.HasCode .fp32 ∧ sum.RoundedTo .fp32 (F32.decode 0x3f800000) ∧
    Line.number 1 < sum ∧ F32.order (F32.decode 0x3f800000) = some (Line.number 1) ∧
    (Line.number 0).RoundedTo .fp32 (F32.decode 0) ∧ (Line.number 0).RoundedTo .fp32 (F32.decode 0x80000000)

end Lowering.Rows

end AMDGPU
