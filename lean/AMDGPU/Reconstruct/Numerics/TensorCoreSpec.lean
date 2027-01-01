import AMDGPU.Semantics.FloatFormat
import AMDGPU.Semantics.Accuracy
import AMDGPU.Semantics.Arith
import AMDGPU.Reconstruct.Numerics.DotProductSpec

/-!
Error of the matrix instructions (`V_MFMA_F32_*`). The manual promises fused multiply-add but does not
describe how the products of an element are added. Both devices add 16-bit and 8-bit products in aligned
groups that lose low bits, so the bounds rest on the measured rules `AlignedDot` and `AlignedMatrix`.

The lost bits are relative to the largest exponent of a product, and the exponent of a denormal factor
counts as the smallest normal one. The bounds therefore use `productSize`, which is the magnitude of the
product when both factors are normal.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-! ### Products of codes -/

/-- The number of a finite code. -/
def codeNumber? (F : FloatFormat) (code : ℕ) : Option ℚ := (codeValue F code).number?

/-- The same, used only for finite codes. -/
def codeNumber (F : FloatFormat) (code : ℕ) : ℚ := (codeNumber? F code).getD 0

/-- The exponent of a code, where a denormal has the smallest normal one. -/
def codeExponent (F : FloatFormat) (code : ℕ) : ℤ :=
  (max (code / 2 ^ F.mbits % 2 ^ F.ebits) 1 : ℕ) - F.bias

/-- What a product counts in the bounds of the aligned formats. -/
def productSize (F G : FloatFormat) (a b : ℕ) : ℚ :=
  let product := codeNumber F a * codeNumber G b
  if product = 0 then 0 else max |product| (2 ^ (codeExponent F a + codeExponent G b))

/-- `productSize` is the magnitude for normal and zero factors. A denormal factor adds at most the
smallest normal number of its format times the other factor. -/
def ProductSizeExpected : Prop :=
  ∀ (F G : FloatFormat) (a b : ℕ), (codeNumber? F a).isSome → (codeNumber? G b).isSome →
    |codeNumber F a * codeNumber G b| ≤ productSize F G a b ∧
    ((codeNumber F a = 0 ∨ 2 ^ F.emin ≤ |codeNumber F a|) →
      (codeNumber G b = 0 ∨ 2 ^ G.emin ≤ |codeNumber G b|) →
      productSize F G a b = |codeNumber F a * codeNumber G b|) ∧
    productSize F G a b ≤ (|codeNumber F a| + 2 ^ F.emin) * (|codeNumber G b| + 2 ^ G.emin)

/-! ### Errors -/

/-- Growth through `count` roundings. -/
def roundings (count : ℕ) : ℚ := (1 + unit32) ^ count

/-- What `count` fused steps on values of total magnitude `size` can add. -/
def accumulationError (count : ℕ) (size : ℚ) : ℚ :=
  (roundings count - 1) * size + count * roundings count * eta32

/-- What aligning one group loses of its addend, relative. -/
def addendLoss : ℚ := 2 ^ (-30 : ℤ)

/-- What aligning one group loses of its products, relative to their sizes. A partial sum has at most 8
products, each truncated to its last place. -/
def productLoss (grouping : Grouping) : ℚ := 8 * 2 ^ (-grouping.places) + 4 * 2 ^ (-24 : ℤ)

/-- Growth of the addend, and of the products added to it, through one group and its rounding. -/
def addendGrowth : ℚ := (1 + unit32) * (1 + addendLoss)
def productGrowth (grouping : Grouping) : ℚ := (1 + unit32) * (1 + productLoss grouping)

/-- What `groups` aligned groups add to a start of magnitude `start` and products of total size
`products`. A product is truncated once, so only the part that grows with the sum compounds. -/
def alignedError (grouping : Grouping) (groups : ℕ) (start products : ℚ) : ℚ :=
  (addendGrowth ^ groups - 1) * (start + products) +
    (productGrowth grouping - 1) * addendGrowth ^ groups * products +
    groups * addendGrowth ^ groups * eta32

/-! ### BF16 products of `Instr.mfma` -/

/-- The product of two bf16 codes, as a number. Used only for finite codes. -/
def halfProduct (pair : Half × Half) : ℚ :=
  numberOf (F32.ofBf16 pair.1) * numberOf (F32.ofBf16 pair.2)

def FiniteHalves (pairs : List (Half × Half)) : Prop :=
  ∀ pair ∈ pairs, (F32.number? (F32.ofBf16 pair.1)).isSome ∧ (F32.number? (F32.ofBf16 pair.2)).isSome

def exactSum (pairs : List (Half × Half)) : ℚ := (pairs.map halfProduct).sum

def sizeSum (pairs : List (Half × Half)) : ℚ :=
  (pairs.map fun pair => productSize .bf16 .bf16 pair.1.toNat pair.2.toNat).sum

/-- The error of `count` products, in groups of 8. -/
def halvesError (count : ℕ) (start products : ℚ) : ℚ :=
  alignedError .whole (count / Grouping.whole.size) start products

/-- One output element of a matrix instruction. -/
def MatrixElementExpected : Prop :=
  ∀ device, AlignedDot device → ∀ (pairs : List (Half × Half)) (addend : Word) (start : ℚ),
    pairs.length ∈ [8, 16] → F32.number? addend = some start → FiniteHalves pairs →
    F32.NoOverflow (|start| + sizeSum pairs + halvesError pairs.length |start| (sizeSum pairs)) →
    ∃ r, F32.number? (device.dot pairs addend) = some r ∧
      |r - (start + exactSum pairs)| ≤ halvesError pairs.length |start| (sizeSum pairs)

/-- The factors of element `(i, j)`: row `i` of `A` and column `j` of `B`. -/
def factors (shape : MfmaShape) (a b : Nat → Lanes Word) (i j : Nat) : List (Half × Half) :=
  (List.range shape.depth).map fun k => (shape.factor a i k, shape.factor b j k)

/-- Every element of `D = A * B + C`, at the register and lane where the instruction puts it. -/
def MatrixProductExpected : Prop :=
  ∀ target, AlignedDot (device target) →
    ∀ (shape : MfmaShape) (a b c : Nat → Lanes Word) (reg : Nat) (lane : Fin 64) (start : ℚ),
    let pairs := factors shape a b (shape.row reg lane) (lane.val % shape.side)
    F32.number? (c reg)[lane] = some start → FiniteHalves pairs →
    F32.NoOverflow (|start| + sizeSum pairs + halvesError shape.depth |start| (sizeSum pairs)) →
    ∃ r, F32.number? (shape.result (device target).dot a b c reg)[lane] = some r ∧
      |r - (start + exactSum pairs)| ≤ halvesError shape.depth |start| (sizeSum pairs)

/-- A chain of matrix instructions, each adding to the result of the one before. -/
def chain (step : ℕ → Word → Word) (start : Word) : ℕ → Word
  | 0 => start
  | k + 1 => step k (chain step start k)

/-- All products of the first `count` steps. -/
def chainPairs {α : Type} (steps : ℕ → List α) (count : ℕ) : List α := (List.range count).flatMap steps

/-- After any number of steps the error is that of one accumulation of all the products. -/
def ChainExpected : Prop :=
  ∀ device, AlignedDot device → ∀ (steps : ℕ → List (Half × Half)) (init : Word) (start : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    (∀ k < count, (steps k).length ∈ [8, 16]) → F32.number? init = some start → FiniteHalves pairs →
    F32.NoOverflow (|start| + sizeSum pairs + halvesError pairs.length |start| (sizeSum pairs)) →
    ∃ r, F32.number? (chain (fun k => device.dot (steps k)) init count) = some r ∧
      |r - (start + exactSum pairs)| ≤ halvesError pairs.length |start| (sizeSum pairs)

/-! ### Every format of `Instr.matrix`

The bounds leave out binary32 factors in a mode that flushes them (`AlignedMatrix`), and integers, whose products
are exact (`Device.matrixBytes`). -/

namespace Factors

variable (target : Target) (format : MatrixFormat)

/-- The formats of the two factors. -/
def left : FloatFormat :=
  match format with
  | .f32 | .f32Flush | .i8 => .fp32
  | .f16 => .fp16
  | .bf16 => .bf16
  | .fp8 kind _ => target.small kind

def right : FloatFormat :=
  match format with
  | .fp8 _ kind => target.small kind
  | other => left target other

/-- How the products of an element are grouped. Binary32 products are fused one after the other. -/
def grouping : Option Grouping :=
  match format with
  | .f32 | .f32Flush | .i8 => none
  | .f16 | .bf16 => some .whole
  | .fp8 .. => some (smallGrouping target)

def product (pair : Word × Word) : ℚ :=
  codeNumber (left target format) pair.1.toNat * codeNumber (right target format) pair.2.toNat

def size (pair : Word × Word) : ℚ :=
  match grouping target format with
  | none => |product target format pair|
  | some _ => productSize (left target format) (right target format) pair.1.toNat pair.2.toNat

def Finite (pairs : List (Word × Word)) : Prop :=
  ∀ pair ∈ pairs, (codeNumber? (left target format) pair.1.toNat).isSome ∧
    (codeNumber? (right target format) pair.2.toNat).isSome

def exactSum (pairs : List (Word × Word)) : ℚ := (pairs.map (product target format)).sum
def sizeSum (pairs : List (Word × Word)) : ℚ := (pairs.map (size target format)).sum

/-- The error of `count` products added to a start of magnitude `start`. -/
def error (count : ℕ) (start products : ℚ) : ℚ :=
  match grouping target format with
  | none => accumulationError count (start + products)
  | some grouping => alignedError grouping (count / grouping.size) start products

end Factors

/-- One output element, in binary32, fp16, bf16 and the 8-bit formats of each target. -/
def FormatElementExpected : Prop :=
  ∀ target, AlignedMatrix target target.small →
    ∀ form : MatrixForm, form.format ≠ .f32Flush → form.format ≠ .i8 → ∀ (pairs : List (Word × Word)) (addend : Word) (start : ℚ),
    let size := Factors.sizeSum target form.format pairs
    let error := Factors.error target form.format form.depth |start| size
    pairs.length = form.depth → F32.number? addend = some start → Factors.Finite target form.format pairs →
    F32.NoOverflow (|start| + size + error) →
    ∃ r, F32.number? ((device target).matrix form.format pairs addend) = some r ∧
      |r - (start + Factors.exactSum target form.format pairs)| ≤ error

/-- The factors of an element, as in `factors`. -/
def formFactors (form : MatrixForm) (a b : Nat → Lanes Word) (i j : Nat) : List (Word × Word) :=
  (List.range form.depth).map fun k => (form.factor a i k, form.factor b j k)

/-- Every element of `D = A * B + C`. -/
def FormatProductExpected : Prop :=
  ∀ target, AlignedMatrix target target.small →
    ∀ form : MatrixForm, form.format ≠ .f32Flush → form.format ≠ .i8 → ∀ (a b c : Nat → Lanes Word) (reg : Nat) (lane : Fin 64) (start : ℚ),
    let pairs := formFactors form a b (form.row reg lane) (lane.val % form.side)
    let size := Factors.sizeSum target form.format pairs
    let error := Factors.error target form.format form.depth |start| size
    F32.number? (c reg)[lane] = some start → Factors.Finite target form.format pairs →
    F32.NoOverflow (|start| + size + error) →
    ∃ r, F32.number? (form.result ((device target).matrix form.format) a b c reg)[lane] = some r ∧
      |r - (start + Factors.exactSum target form.format pairs)| ≤ error

/-- A chain of instructions of one form. -/
def FormatChainExpected : Prop :=
  ∀ target, AlignedMatrix target target.small →
    ∀ form : MatrixForm, form.format ≠ .f32Flush → form.format ≠ .i8 →
      ∀ (steps : ℕ → List (Word × Word)) (init : Word) (start : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    let size := Factors.sizeSum target form.format pairs
    let error := Factors.error target form.format pairs.length |start| size
    (∀ k < count, (steps k).length = form.depth) → F32.number? init = some start →
    Factors.Finite target form.format pairs → F32.NoOverflow (|start| + size + error) →
    ∃ r, F32.number? (chain (fun k => (device target).matrix form.format (steps k)) init count) = some r ∧
      |r - (start + Factors.exactSum target form.format pairs)| ≤ error

end AMDGPU.Reconstruct.Numerics
