import AMDGPU.Semantics.DevicePremises
import AMDGPU.Semantics.Wave

/-!
Hypotheses about `device`. Those that the attention certificates use are in `DevicePremises`, the others are here.
The manual documents the approximate operations as accurate to 1 ULP with denormals flushed, and gives examples. A theorem that needs more than "some value" from such an
instruction must assume `Approximate` for its target, and one about a matrix product `AlignedDot` or
`AlignedMatrix`.
Nothing here is proved or an axiom: each is a proposition that a statement takes as a premise.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

/-- What the manual says about `V_SQRT_F32` and `V_RSQ_F32`. -/
structure ApproximateRoot (device : Device) : Prop where
  sqrt_normal : ∀ bits value, NormalValue bits value → 0 < value →
    WithinUlp (Real.sqrt ((value : ℚ) : ℝ)) (device.squareRoot bits)
  rsq_normal : ∀ bits value, NormalValue bits value → 0 < value →
    WithinUlp (1 / Real.sqrt ((value : ℚ) : ℝ)) (device.reciprocalSquareRoot bits)
  sqrt_denormal : ∀ bits, F32.isDenormal bits →
    device.squareRoot bits = device.squareRoot (flushed bits)
  rsq_denormal : ∀ bits, F32.isDenormal bits →
    device.reciprocalSquareRoot bits = device.reciprocalSquareRoot (flushed bits)
  negative : ∀ bits value, NormalValue bits value → value < 0 →
    F32.isNaN (device.squareRoot bits) ∧ F32.isNaN (device.reciprocalSquareRoot bits)
  nan : ∀ bits, F32.isNaN bits →
    F32.isNaN (device.squareRoot bits) ∧ F32.isNaN (device.reciprocalSquareRoot bits)
  /-- The examples listed with the instructions. -/
  sqrt_examples : F32.isNaN (device.squareRoot 0xff800000) ∧
    device.squareRoot 0x80000000 = 0x80000000 ∧ device.squareRoot 0 = 0 ∧
    device.squareRoot 0x40800000 = 0x40000000 ∧ device.squareRoot 0x7f800000 = 0x7f800000
  rsq_examples : F32.isNaN (device.reciprocalSquareRoot 0xff800000) ∧
    device.reciprocalSquareRoot 0x80000000 = 0xff800000 ∧
    device.reciprocalSquareRoot 0 = 0x7f800000 ∧
    device.reciprocalSquareRoot 0x40800000 = 0x3f000000 ∧ device.reciprocalSquareRoot 0x7f800000 = 0

/-- What the manual says about `V_RCP_F64`, `V_SQRT_F64` and `V_RSQ_F64`: an error below `2 ^ 29` units in the last
place, here for operands and results in the normal range. -/
structure ApproximateDouble (device : Device) : Prop where
  rcp : ∀ bits negative magnitude, F64.decode bits = .finite negative magnitude →
    (2 : ℚ) ^ (-1022 : ℤ) ≤ magnitude → magnitude ≤ (2 : ℚ) ^ (1022 : ℤ) →
    ∃ s m, F64.decode (device.recip64 bits) = .finite s m ∧
      |F32.signed s m - 1 / F32.signed negative magnitude| ≤
        2 ^ 29 * (2 : ℚ) ^ (Int.log 2 |1 / F32.signed negative magnitude| - 52)
  sqrt : ∀ bits magnitude, F64.decode bits = .finite false magnitude → (2 : ℚ) ^ (-1022 : ℤ) ≤ magnitude →
    ∃ s m, F64.decode (device.squareRoot64 bits) = .finite s m ∧
      |((F32.signed s m : ℚ) : ℝ) - Real.sqrt (magnitude : ℝ)| ≤
        2 ^ 29 * (2 : ℝ) ^ (Int.log 2 (Real.sqrt (magnitude : ℝ)) - 52)
  rsq : ∀ bits magnitude, F64.decode bits = .finite false magnitude → (2 : ℚ) ^ (-1022 : ℤ) ≤ magnitude →
    ∃ s m, F64.decode (device.reciprocalSquareRoot64 bits) = .finite s m ∧
      |((F32.signed s m : ℚ) : ℝ) - 1 / Real.sqrt (magnitude : ℝ)| ≤
        2 ^ 29 * (2 : ℝ) ^ (Int.log 2 (1 / Real.sqrt (magnitude : ℝ)) - 52)

/-- The accuracy of `V_RCP_IFLAG_F32` that compiled integer division relies on. The manual only calls the
instruction suitable for integer division, so this rests on measurement. -/
structure ApproximateInteger (device : Device) : Prop where
  normal : ∀ bits value, NormalValue bits value →
    WithinUlp (1 / ((value : ℚ) : ℝ)) (device.recipInteger bits)

/-- The estimate of `2 ^ 32 / divisor` with which LLVM starts an unsigned division: `V_CVT_F32_U32`,
`V_RCP_IFLAG_F32`, a multiplication by `2 ^ 32 - 512` and `V_CVT_U32_F32`. -/
def divisionEstimate (target : Target) (divisor : Word) : Word :=
  FOp1.eval target .cvtU32F32 (F32.mul target 0x4f7ffffe
    (ApproxOp.eval target .rcpIflag (FOp1.eval target .cvtF32U32 divisor)))

/-- The estimate is never too large, and too small by at most one unit and a relative error of 2^-21. An error of 1
ULP in `V_RCP_IFLAG_F32` would not exclude an estimate that is too large. Both devices satisfy this for every
divisor: the product stays 59 or more below `2 ^ 32`, and 775 replaces `2 ^ 11`. -/
def DivisionEstimate (target : Target) : Prop :=
  ∀ divisor : Word, divisor ≠ 0 →
    divisor.toNat * (divisionEstimate target divisor).toNat < 2 ^ 32 ∧
    2 ^ 32 ≤ divisor.toNat * (divisionEstimate target divisor).toNat + divisor.toNat + 2 ^ 11

/-- The partial sums of the 8-bit formats differ between the targets. -/
def smallGrouping : Target → Grouping
  | .gfx942 => .parity
  | .gfx950 => .halves

/-- The other formats. FP16 takes groups of 8 as well, the 8-bit formats take groups of 16. Binary32
products are fused into the sum one after the other. `small` gives the encodings of the 8-bit formats, which
`Target.fp8` and `Target.bf8` name for each target. -/
def matrixDot (target : Target) (small : Fp8Kind → FloatFormat) (format : MatrixFormat) (pairs : List (Word × Word))
    (addend : Word) : Word :=
  let products (F G : FloatFormat) := pairs.map fun pair => codeProduct F G pair.1.toNat pair.2.toNat
  match format with
  | .f32 => pairs.foldl (fun sum pair => F32.addValue
      (F32.exactMul (F32.decode pair.1) (F32.decode pair.2)) (F32.decode sum)) addend
  -- CDNA3 section 7.3 and CDNA4 section 7.4: only the factors are flushed.
  | .f32Flush => pairs.foldl (fun sum pair => F32.addValue
      (F32.exactMul (F32.decode (F32.flush pair.1)) (F32.decode (F32.flush pair.2))) (F32.decode sum)) addend
  | .f16 => alignedGroups .whole (products .fp16 .fp16) addend
  | .bf16 => alignedGroups .whole (products .bf16 .bf16) addend
  | .fp8 a b => alignedGroups (smallGrouping target) (products (small a) (small b)) addend
  | .i8 => byteDot pairs addend

/-- Matrix products of `target` follow `matrixDot`, up to the bits of a NaN. Nothing is said of binary32 factors
in a mode that flushes them, because no denormal factor was measured there. -/
def AlignedMatrix (target : Target) (small : Fp8Kind → FloatFormat) : Prop :=
  ∀ (form : MatrixForm) (pairs : List (Word × Word)) (addend : Word), pairs.length = form.depth →
    form.format ≠ .f32Flush →
    F32.decode ((device target).matrix form.format pairs addend) =
      F32.decode (matrixDot target small form.format pairs addend)

/-- With `FP16_OVFL` set, products of `target` that stay finite are the same. One that overflows after some group
of products does not become finite again. -/
def ClampedMatrix (target : Target) (small : Fp8Kind → FloatFormat) : Prop :=
  ∀ (form : MatrixForm) (pairs : List (Word × Word)) (addend : Word), pairs.length = form.depth →
    form.format ≠ .f32Flush →
    (F32.decode (matrixDot target small form.format pairs addend)).number?.isSome →
    F32.decode ((device target).clampedMatrix form.format pairs addend) =
      F32.decode (matrixDot target small form.format pairs addend)

/-- A product under the two scales of its block, which are biased exponents. 255 is a NaN. -/
def scaledProduct (product : Value × ℤ) (scale : Word × Word) : Value × ℤ :=
  if scale.1 = 255 ∨ scale.2 = 255 then (.nan, 0)
  else
    let exponent : ℤ := scale.1.toNat + scale.2.toNat - 254
    match product.1 with
    | .finite negative magnitude => (.finite negative (magnitude * (2 : ℚ) ^ exponent), product.2 + exponent)
    | value => (value, product.2)

/-- `V_MFMA_SCALE_F32_*`: the groups of the 8-bit formats, with scaled products. -/
def scaledDot (target : Target) (small : Fp8Kind → FloatFormat) (format : MatrixFormat)
    (pairs scales : List (Word × Word)) (addend : Word) : Word :=
  match format with
  | .fp8 a b =>
    alignedGroups (smallGrouping target) (pairs.zipIdx.map fun (pair, k) =>
      scaledProduct (codeProduct (small a) (small b) pair.1.toNat pair.2.toNat) (scales.getD (k / 32) (127, 127))) addend
  | _ => addend

/-- Products with block scales follow `scaledDot`, up to the bits of a NaN and, with `FP16_OVFL` set, as long as
they stay finite. -/
def AlignedScaledMatrix (target : Target) (small : Fp8Kind → FloatFormat) : Prop :=
  ∀ (form : MatrixForm) (pairs scales : List (Word × Word)) (addend : Word), pairs.length = form.depth →
    (F32.decode ((device target).scaledMatrix false form.format pairs scales addend) =
      F32.decode (scaledDot target small form.format pairs scales addend)) ∧
    ((F32.decode (scaledDot target small form.format pairs scales addend)).number?.isSome →
      F32.decode ((device target).scaledMatrix true form.format pairs scales addend) =
        F32.decode (scaledDot target small form.format pairs scales addend))

/-- The lane and byte from which `DS_READ_B64_TR_B8` fills a byte of a lane, measured on gfx950. Each half of a
block of 16 lanes receives the even or the odd lanes of the block. -/
def transposedByte (lane : Fin 64) (item : Fin 8) : Fin 64 × Fin 8 :=
  (Fin.ofNat 64 (lane.val / 16 * 16 + lane.val % 16 / 8 + 2 * item.val), Fin.ofNat 8 lane.val)

def ByteTranspose (device : Device) : Prop :=
  ∀ (lane : Fin 64) (item : Fin 8), device.transpose8 lane item = transposedByte lane item

/-- How `Approximate` enters a statement: what `V_RCP_F32` leaves in an active lane. Every use of
`Instr.approx` has the same form. -/
theorem rcp_accurate {target : Target} (accurate : Approximate (device target)) {r : Regs}
    {lane : Fin 64} {source : VSrc} {value : ℚ} (normal : NormalValue (r.vsrc lane source) value) :
    WithinUlp (1 / (value : ℝ)) (ApproxOp.rcp.eval target (r.vsrc lane source)) :=
  accurate.rcp _ _ normal

end AMDGPU
