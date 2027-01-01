import AMDGPU.Semantics.Wave
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Hypotheses about `device`. The manual documents the approximate operations as accurate to 1 ULP
with denormals flushed, and gives examples. A theorem that needs more than "some value" from such an
instruction must assume `Approximate` for its target, and one about a matrix product `AlignedDot` or
`AlignedMatrix`.
Nothing here is proved or an axiom: each is a proposition that a statement takes as a premise.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

/-- The spacing of binary32 values around `x`, for normal magnitudes. -/
noncomputable def ulp (x : ℝ) : ℝ := (2 : ℝ) ^ (Int.log 2 |x| - 23)

/-- `bits` is within 1 ULP of `exact`. A result below the normal range may be flushed to zero. One
that rounds beyond the largest finite value may be infinite. -/
def WithinUlp (exact : ℝ) (bits : Word) : Prop :=
  match F32.decode bits with
  | .nan => False
  | .inf negative => (2 : ℝ) ^ (128 : ℤ) - (2 : ℝ) ^ (104 : ℤ) ≤ (if negative then -exact else exact)
  | .finite negative magnitude =>
    let value : ℝ := ((F32.signed negative magnitude : ℚ) : ℝ)
    |value - exact| ≤ max (ulp exact) ((2 : ℝ) ^ (-149 : ℤ)) ∨
      (|exact| < (2 : ℝ) ^ (-126 : ℤ) ∧ magnitude = 0)

/-- A finite operand that is not denormal. -/
def NormalValue (bits : Word) (value : ℚ) : Prop :=
  ∃ negative magnitude, F32.decode bits = .finite negative magnitude ∧
    (2 : ℚ) ^ (-126 : ℤ) ≤ magnitude ∧ value = F32.signed negative magnitude

/-- Zero with the sign of `bits`. -/
def flushed (bits : Word) : Word := bits &&& 0x80000000

/-- `V_EXP_F32`, `V_LOG_F32` and `V_RCP_F32` as documented (CDNA3 and CDNA4, section 12.8). That
denormal operands act like zeros is a reading of "denormals are flushed". -/
structure Approximate (device : Device) : Prop where
  exp : ∀ bits value, NormalValue bits value →
    WithinUlp ((2 : ℝ) ^ ((value : ℚ) : ℝ)) (device.exp2 bits)
  log : ∀ bits value, NormalValue bits value → 0 < value → value ≠ 1 →
    WithinUlp (Real.logb 2 ((value : ℚ) : ℝ)) (device.log2 bits)
  rcp : ∀ bits value, NormalValue bits value →
    WithinUlp (1 / ((value : ℚ) : ℝ)) (device.recip bits)
  exp_denormal : ∀ bits, F32.isDenormal bits → device.exp2 bits = device.exp2 (flushed bits)
  log_denormal : ∀ bits, F32.isDenormal bits → device.log2 bits = device.log2 (flushed bits)
  rcp_denormal : ∀ bits, F32.isDenormal bits → device.recip bits = device.recip (flushed bits)
  exp_nan : ∀ bits, F32.isNaN bits → F32.isNaN (device.exp2 bits)
  log_nan : ∀ bits, F32.isNaN bits → F32.isNaN (device.log2 bits)
  rcp_nan : ∀ bits, F32.isNaN bits → F32.isNaN (device.recip bits)
  /-- The results the manual lists. -/
  exp_examples : device.exp2 0xff800000 = 0 ∧ device.exp2 0x80000000 = 0x3f800000 ∧
    device.exp2 0 = 0x3f800000 ∧ device.exp2 0x7f800000 = 0x7f800000
  log_examples : F32.isNaN (device.log2 0xff800000) ∧ device.log2 0x80000000 = 0xff800000 ∧
    device.log2 0 = 0xff800000 ∧ device.log2 0x3f800000 = 0 ∧ device.log2 0x7f800000 = 0x7f800000
  log_negative : ∀ bits value, NormalValue bits value → value < 0 → F32.isNaN (device.log2 bits)
  rcp_examples : device.recip 0xff800000 = 0x80000000 ∧ device.recip 0x80000000 = 0xff800000 ∧
    device.recip 0 = 0x7f800000 ∧ device.recip 0x7f800000 = 0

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

/-! ### Accumulation in aligned groups

What gfx942 and gfx950 do, found by measurement. The manual does not describe it. No order of fused
multiply-adds gives these results: with 1 and 3 * 2 ^ -25 as the only products that are not zero, every
order gives 1 + 2 ^ -23 and both devices give 1. -/

/-- How the products of a group are split into partial sums. Each has its own last place. -/
inductive Grouping
  /-- One sum of 8 products, for the 16-bit formats. -/
  | whole
  /-- Even and odd `k` of 16 products, for the 8-bit formats of gfx942. -/
  | parity
  /-- The first and the last 8 of 16 products, for the 8-bit formats of gfx950. -/
  | halves
  deriving DecidableEq, Repr

namespace Grouping

def size : Grouping → Nat
  | .whole => 8
  | .parity | .halves => 16

/-- How many places below its largest exponent a partial sum keeps. -/
def places : Grouping → ℤ
  | .whole | .parity => 24
  | .halves => 13

def split {α : Type} (grouping : Grouping) (products : List α) : List (List α) :=
  match grouping with
  | .whole => [products]
  | .parity =>
    let half (parity : Nat) := (products.zipIdx.filter (·.2 % 2 = parity)).map Prod.fst
    [half 0, half 1]
  | .halves => [products.take 8, products.drop 8]

end Grouping

/-- What a code of a small format stands for. -/
def codeValue (F : FloatFormat) (code : Nat) : Value :=
  let negative := code / 2 ^ (F.ebits + F.mbits) % 2 = 1
  let exponent := code / 2 ^ F.mbits % 2 ^ F.ebits
  let mantissa := code % 2 ^ F.mbits
  let special := exponent = 2 ^ F.ebits - 1
  let nan : Bool := match F.nonFinite with
    | .ieee => special ∧ mantissa ≠ 0
    | .fn => special ∧ mantissa = 2 ^ F.mbits - 1
    | .fnuz => negative ∧ exponent = 0 ∧ mantissa = 0
    | .none => false
  if nan then .nan
  else if F.nonFinite = .ieee ∧ special then .inf negative
  else
    let significand := if exponent = 0 then mantissa else mantissa + 2 ^ F.mbits
    .finite negative (significand * (2 : ℚ) ^ ((max exponent 1 : ℕ) - F.bias - F.mbits : ℤ))

/-- The product of two codes, and the sum of their exponents, where a denormal has the smallest normal
one. A product of 2 ^ 128 or more counts as an infinity. -/
def codeProduct (F G : FloatFormat) (a b : Nat) : Value × ℤ :=
  let exponent (F : FloatFormat) (code : Nat) : ℤ :=
    (max (code / 2 ^ F.mbits % 2 ^ F.ebits) 1 : ℕ) - F.bias
  let value := match F32.exactMul (codeValue F a) (codeValue G b) with
    | .finite negative magnitude =>
      if 2 ^ 128 ≤ magnitude then .inf negative else .finite negative magnitude
    | value => value
  (value, exponent F a + exponent G b)

/-- The next multiple of `2 ^ grid` towards zero. -/
def truncateTo (grid : ℤ) (value : ℚ) : ℚ :=
  let magnitude := (⌊|value| / (2 : ℚ) ^ grid⌋ : ℚ) * (2 : ℚ) ^ grid
  if value < 0 then -magnitude else magnitude

/-- The next multiple of `2 ^ grid` below. -/
def floorTo (grid : ℤ) (value : ℚ) : ℚ := (⌊value / (2 : ℚ) ^ grid⌋ : ℚ) * (2 : ℚ) ^ grid

/-- The sum of finite products without the bits more than `places` below the largest exponent, and that
exponent. Nothing if every product is zero. -/
def partialSum (places : ℤ) (products : List (ℚ × ℤ)) : Option (ℚ × ℤ) :=
  ((products.filter (·.1 ≠ 0)).map Prod.snd).max?.map fun largest =>
    ((products.map fun product => truncateTo (largest - places) product.1).sum, largest)

/-- The sum before rounding of some partial sums and an addend. A large addend drops low bits of the
products. For the 8-bit formats an addend two or more places below the last one is dropped itself. -/
def alignedSum (grouping : Grouping) (products : List (ℚ × ℤ)) (addend : ℚ) : ℚ :=
  let sums := (grouping.split products).filterMap (partialSum grouping.places)
  match (sums.map Prod.snd).max? with
  | none => addend
  | some largest =>
    let grid := largest - 24
    let sum := (sums.map fun part => floorTo grid part.1).sum
    if addend = 0 then sum
    else
      let leading := Int.log 2 |addend|
      let coarse := max grid (leading - 31)
      floorTo coarse sum + if grouping ≠ .whole ∧ leading + 2 ≤ coarse then 0 else floorTo coarse addend

/-- The number of a finite value. -/
def Value.number? : Value → Option ℚ
  | .finite negative magnitude => some (F32.signed negative magnitude)
  | _ => none

/-- One group of products added to `addend` with one rounding. An exact zero is positive. -/
def alignedGroup (grouping : Grouping) (addend : Word) (products : List (Value × ℤ)) : Word :=
  match products.mapM fun product => product.1.number?.map (·, product.2),
    (F32.decode addend).number? with
  | some terms, some start => F32.ofExact (alignedSum grouping terms start) false
  | _, _ =>
    ((products.map Prod.fst).filter fun value => value.number?.isNone).foldl
      (fun sum value => F32.addValue value (F32.decode sum)) addend

/-- One group after the other in ascending order. -/
def alignedGroups (grouping : Grouping) (products : List (Value × ℤ)) (addend : Word) : Word :=
  let size := grouping.size
  ((List.range ((products.length + size - 1) / size)).map fun group =>
    (products.drop (size * group)).take size).foldl (alignedGroup grouping) addend

/-- BF16 products take groups of 8. -/
def alignedDot (pairs : List (Half × Half)) (addend : Word) : Word :=
  alignedGroups .whole (pairs.map fun pair => codeProduct .bf16 .bf16 pair.1.toNat pair.2.toNat) addend

/-- BF16 products of `device` follow `alignedDot`, up to the bits of a NaN. -/
def AlignedDot (device : Device) : Prop :=
  ∀ (pairs : List (Half × Half)) (addend : Word), pairs.length ∈ [8, 16] →
    F32.decode (device.dot pairs addend) = F32.decode (alignedDot pairs addend)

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

/-- The lane and item from which `DS_READ_B64_TR_B16` fills an item of a lane, measured on gfx950. In
each block of 16 lanes the four items of lanes 0 to 15 are the columns of a 16x4 matrix that is written
back in the other order. -/
def transposedItem (lane : Fin 64) (item : Fin 4) : Fin 64 × Fin 4 :=
  (Fin.ofNat 64 (lane.val / 16 * 16 + lane.val % 16 / 4 + 4 * item.val), Fin.ofNat 4 lane.val)

/-- The manual only says that the data is transposed. -/
def BlockTranspose (device : Device) : Prop :=
  ∀ (lane : Fin 64) (item : Fin 4), device.transpose16 lane item = transposedItem lane item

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
