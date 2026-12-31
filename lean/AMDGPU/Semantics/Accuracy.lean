import AMDGPU.Lowering.FloatFormat
import AMDGPU.Semantics.Wave
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Hypotheses about `device`. The manual documents the approximate operations as accurate to 1 ULP
with denormals flushed, and gives examples. A theorem that needs more than "some value" from such an
instruction must assume `Approximate` for its target, and one about a matrix product `FusedDot` or `AlignedDot`.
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

/-- The accumulated value of a matrix product when the products are fused into the sum one after the
other. The manual does not give the order, so `order` is a parameter of the hypothesis. -/
def fusedDot (order : List (Half × Half) → List (Half × Half)) (pairs : List (Half × Half))
    (addend : Word) : Word :=
  (order pairs).foldl (fun sum pair =>
    F32.addValue (F32.exactMul (F32.decode (F32.ofBf16 pair.1)) (F32.decode (F32.ofBf16 pair.2)))
      (F32.decode sum)) addend

/-- Matrix products of `device` are sequential fused multiply-adds in some order that depends on the
number of products only. This does not specify the bits of a NaN. gfx942 does not satisfy it: see
`AlignedDot`. -/
def FusedDot (device : Device) : Prop :=
  ∃ order : (count : Nat) → List (Fin count), (∀ count, (order count).Perm (List.finRange count)) ∧
    ∀ (pairs : List (Half × Half)) (addend : Word),
      F32.decode (device.dot pairs addend) =
        F32.decode (fusedDot (fun pairs => (order pairs.length).map pairs.get) pairs addend)

/-! ### Accumulation in aligned groups

What gfx942 does, found by measurement. The manual does not describe it. -/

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

/-- The sum of finite products without the bits more than 24 places below the largest exponent, and the
exponent of its last place. Nothing if every product is zero. -/
def partialSum (products : List (ℚ × ℤ)) : Option (ℚ × ℤ) :=
  ((products.filter (·.1 ≠ 0)).map Prod.snd).max?.map fun largest =>
    ((products.map fun product => truncateTo (largest - 24) product.1).sum, largest - 24)

/-- The sum before rounding of some partial sums and an addend. A large addend drops low bits of the
products. With `drops`, an addend two or more places below the last one is dropped itself. -/
def alignedSum (drops : Bool) (parts : List (List (ℚ × ℤ))) (addend : ℚ) : ℚ :=
  let sums := parts.filterMap partialSum
  match (sums.map Prod.snd).max? with
  | none => addend
  | some grid =>
    let sum := (sums.map fun part => floorTo grid part.1).sum
    if addend = 0 then sum
    else
      let leading := Int.log 2 |addend|
      let coarse := max grid (leading - 31)
      floorTo coarse sum + if drops ∧ leading + 2 ≤ coarse then 0 else floorTo coarse addend

/-- One group of products added to `addend` with one rounding. An exact zero is positive. With `split`,
the products of even and odd `k` form two partial sums. -/
def alignedGroup (split : Bool) (addend : Word) (products : List (Value × ℤ)) : Word :=
  let finite? : Value → Option ℚ
    | .finite negative magnitude => some (F32.signed negative magnitude)
    | _ => none
  match products.mapM fun product => (finite? product.1).map (·, product.2),
    finite? (F32.decode addend) with
  | some terms, some start =>
    let half (parity : Nat) := (terms.zipIdx.filter (·.2 % 2 = parity)).map Prod.fst
    F32.ofExact (alignedSum split (if split then [half 0, half 1] else [terms]) start) false
  | _, _ =>
    ((products.map Prod.fst).filter fun value => (finite? value).isNone).foldl
      (fun sum value => F32.addValue value (F32.decode sum)) addend

/-- Groups of `size` products in ascending order. -/
def alignedGroups (size : Nat) (split : Bool) (products : List (Value × ℤ)) (addend : Word) : Word :=
  ((List.range ((products.length + size - 1) / size)).map fun group =>
    (products.drop (size * group)).take size).foldl (alignedGroup split) addend

/-- BF16 products take groups of 8. -/
def alignedDot (pairs : List (Half × Half)) (addend : Word) : Word :=
  alignedGroups 8 false (pairs.map fun pair => codeProduct .bf16 .bf16 pair.1.toNat pair.2.toNat) addend

/-- BF16 products of `device` follow `alignedDot`, up to the bits of a NaN. -/
def AlignedDot (device : Device) : Prop :=
  ∀ (pairs : List (Half × Half)) (addend : Word), pairs.length ∈ [8, 16] →
    F32.decode (device.dot pairs addend) = F32.decode (alignedDot pairs addend)

/-- The other formats. 16-bit formats take groups of 8 as well, 8-bit formats groups of 16 with two partial
sums. Binary32 products are fused into the sum one after the other. -/
def matrixDot (target : Target) (format : MatrixFormat) (pairs : List (Word × Word)) (addend : Word) :
    Word :=
  let small (kind : Fp8Kind) : FloatFormat := match kind with
    | .fp8 => target.fp8
    | .bf8 => target.bf8
  let products (F G : FloatFormat) := pairs.map fun pair => codeProduct F G pair.1.toNat pair.2.toNat
  match format with
  | .f32 => pairs.foldl (fun sum pair => F32.addValue
      (F32.exactMul (F32.decode pair.1) (F32.decode pair.2)) (F32.decode sum)) addend
  | .f16 => alignedGroups 8 false (products .fp16 .fp16) addend
  | .bf16 => alignedGroups 8 false (products .bf16 .bf16) addend
  | .fp8 a b => alignedGroups 16 true (products (small a) (small b)) addend

/-- Matrix products of a target follow `matrixDot`, up to the bits of a NaN. -/
def AlignedMatrix (target : Target) : Prop :=
  ∀ (form : MatrixForm) (pairs : List (Word × Word)) (addend : Word), pairs.length = form.depth →
    F32.decode ((device target).matrix form.format pairs addend) =
      F32.decode (matrixDot target form.format pairs addend)

/-- `DS_READ_B64_TR_B16` transposes the 4x4 blocks formed by the four items of lanes that are `stride`
apart. The manual names no stride. -/
def BlockTranspose (device : Device) (stride : Nat) : Prop :=
  ∀ (lane : Fin 64) (item : Fin 4),
    let row := lane.val / stride % 4
    device.transpose16 lane item =
      (Fin.ofNat 64 (lane.val - row * stride + item.val * stride), Fin.ofNat 4 row)

/-- How `Approximate` enters a statement: what `V_RCP_F32` leaves in an active lane. Every use of
`Instr.approx` has the same form. -/
theorem rcp_accurate {target : Target} (accurate : Approximate (device target)) {r : Regs}
    {lane : Fin 64} {source : VSrc} {value : ℚ} (normal : NormalValue (r.vsrc lane source) value) :
    WithinUlp (1 / (value : ℝ)) (ApproxOp.rcp.eval target (r.vsrc lane source)) :=
  accurate.rcp _ _ normal

end AMDGPU
