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

What gfx942 does for BF16, found by measurement. The manual does not describe it. -/

/-- The product of two BF16 codes. One of 2 ^ 128 or more counts as an infinity. -/
def bf16Product (pair : Half × Half) : Value :=
  match F32.exactMul (F32.decode (F32.ofBf16 pair.1)) (F32.decode (F32.ofBf16 pair.2)) with
  | .finite negative magnitude =>
    if 2 ^ 128 ≤ magnitude then .inf negative else .finite negative magnitude
  | value => value

/-- The sum of the exponents of two factors, where a denormal has the smallest normal exponent. -/
def productExponent (pair : Half × Half) : ℤ :=
  let exponent (code : Half) : ℤ := (max (F32.exponent (F32.ofBf16 code)) 1 : ℕ) - 127
  exponent pair.1 + exponent pair.2

/-- The next multiple of `2 ^ grid` towards zero. -/
def truncateTo (grid : ℤ) (value : ℚ) : ℚ :=
  let magnitude := (⌊|value| / (2 : ℚ) ^ grid⌋ : ℚ) * (2 : ℚ) ^ grid
  if value < 0 then -magnitude else magnitude

/-- The next multiple of `2 ^ grid` below. -/
def floorTo (grid : ℤ) (value : ℚ) : ℚ := (⌊value / (2 : ℚ) ^ grid⌋ : ℚ) * (2 : ℚ) ^ grid

/-- The sum before rounding of finite products, each with its exponent, and an addend. Products lose the
bits more than 24 places below the largest exponent, and a larger addend drops further bits. -/
def alignedSum (products : List (ℚ × ℤ)) (addend : ℚ) : ℚ :=
  match ((products.filter (·.1 ≠ 0)).map Prod.snd).max? with
  | none => addend
  | some largest =>
    let grid := largest - 24
    let sum := (products.map fun product => truncateTo grid product.1).sum
    if addend = 0 then sum
    else
      let coarse := max grid (Int.log 2 |addend| - 31)
      floorTo coarse sum + floorTo coarse addend

/-- One group of products added to `addend` with one rounding. An exact zero is positive. -/
def alignedGroup (addend : Word) (pairs : List (Half × Half)) : Word :=
  let finite? : Value → Option ℚ
    | .finite negative magnitude => some (F32.signed negative magnitude)
    | _ => none
  let values := pairs.map bf16Product
  match values.mapM finite?, finite? (F32.decode addend) with
  | some products, some start =>
    F32.ofExact (alignedSum (products.zip (pairs.map productExponent)) start) false
  | _, _ =>
    (values.filter fun value => (finite? value).isNone).foldl
      (fun sum value => F32.addValue value (F32.decode sum)) addend

/-- Groups of 8 products in ascending order. -/
def alignedDot (pairs : List (Half × Half)) (addend : Word) : Word :=
  ((List.range ((pairs.length + 7) / 8)).map fun group => (pairs.drop (8 * group)).take 8).foldl
    alignedGroup addend

/-- BF16 products of `device` follow `alignedDot`, up to the bits of a NaN. -/
def AlignedDot (device : Device) : Prop :=
  ∀ (pairs : List (Half × Half)) (addend : Word), pairs.length ∈ [8, 16] →
    F32.decode (device.dot pairs addend) = F32.decode (alignedDot pairs addend)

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
