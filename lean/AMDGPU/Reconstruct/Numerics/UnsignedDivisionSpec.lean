import AMDGPU.Semantics.Accuracy

/-!
Unsigned division as LLVM compiles it: an estimate of `2 ^ 32 / divisor` from `V_RCP_IFLAG_F32`, one Newton step
on integers and two corrections of the quotient. The estimate rests on `DivisionEstimate`, the rest is exact.
-/

namespace AMDGPU.UnsignedDivision

open Lowering

/-- The estimate after the Newton step. -/
def refined (target : Target) (divisor : Word) : Word :=
  let estimate := divisionEstimate target divisor
  estimate + Ops.mulHiU32 estimate ((0 - divisor) * estimate)

/-- One correction of a quotient and its remainder. -/
def correct (divisor : Word) (state : Word × Word) : Word × Word :=
  if divisor ≤ state.2 then (state.1 + 1, state.2 - divisor) else state

/-- The quotient and remainder that the compiled code computes. -/
def divide (target : Target) (dividend divisor : Word) : Word × Word :=
  let quotient := Ops.mulHiU32 dividend (refined target divisor)
  correct divisor (correct divisor (quotient, dividend - quotient * divisor))

/-- The compiled code divides exactly, for every dividend and every divisor but zero. -/
def UnsignedDivisionExpected : Prop :=
  ∀ target, DivisionEstimate target → ∀ dividend divisor : Word, divisor ≠ 0 →
    divide target dividend divisor = (dividend / divisor, dividend % divisor)

end AMDGPU.UnsignedDivision
