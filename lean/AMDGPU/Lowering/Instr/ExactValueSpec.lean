import AMDGPU.Semantics.Line

/-!
The scope of the difference `docs/amdgpu/differences/exact-values.md`, for the instruction rows whose result is one exact number rounded
once. A PTX register can keep that number without a code of its format. An AMDGPU register has a code.

`ExactStep` is one element of such an instruction, with the formats of its operands and its result. `Included` says for which operands
both registers hold the same number. The operands are the same numbers on both sides, so a difference that an earlier instruction has
made is outside. An operation without an exact result, a NaN operand included, is an error in PTX and outside too.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

namespace Line

/-- A quotient by zero has no value. -/
def div (a b : Line) : Option Line :=
  match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
  | some (some x), some (some y) => if y = 0 then none else some (number (x / y))
  | i, some (some c) => if c = 0 then none else some (infinity ((i matches some none) == decide (0 < c)))
  | some (some _), _ => some (number 0)
  | _, _ => none

/-- `min.xorsign.abs`: the smaller magnitude with the product of both signs. -/
def smallerMagnitude (a b : Line) : Line :=
  let sign (x : ℚ) : ℚ := if x < 0 then -1 else 1
  match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
  | some (some x), some (some y) => number (sign x * sign y * min |x| |y|)
  | i, some (some y) | some (some y), i => number ((if i matches some none then 1 else -1) * y)
  | i, j => infinity (i == j)

/-- The nearest finite number of a format, before rounding. -/
def clampTo (format : FloatFormat) (a : Line) : Line := number (-format.maxFinite) ⊔ (number format.maxFinite ⊓ a)

end Line

namespace Lowering.Rows

inductive ExactOp
  | add | sub | mul | div | min | max | smallerMagnitude | fma | max3
  /-- The operand itself, in another format. With `.rni` and the like the operand of the step is the integer that the
  register was rounded to. -/
  | convert
  /-- An integer operand as a number. -/
  | fromInteger
  /-- The operand clamped to the finite numbers of the result format. -/
  | saturate
  deriving DecidableEq

/-- One element of an instruction. `addend` is the format of the third operand. -/
structure ExactStep where
  op : ExactOp
  source : FloatFormat
  addend : FloatFormat
  result : FloatFormat
  sat : Bool := false

/-- The exact result, before rounding. `.sat` clamps it to [0, 1]. -/
def ExactStep.exact (step : ExactStep) (a b c : Line) : Option Line :=
  (match step.op with
    | .add => Line.add a b
    | .sub => Line.sub a b
    | .mul => Line.mul a b
    | .div => Line.div a b
    | .min => some (a ⊓ b)
    | .max => some (a ⊔ b)
    | .smallerMagnitude => some (Line.smallerMagnitude a b)
    | .fma => Line.fma a b c
    | .max3 => some (a ⊔ b ⊔ c)
    | .convert | .fromInteger => some a
    | .saturate => some (Line.clampTo step.result a)).map fun (exact : Line) => if step.sat then exact.sat else exact

/-- The rows of `coverage.tsv`. `cvt` is here with its conversions to float formats. -/
inductive ExactRow | ffma | ffmaMix | fbin | fmax3 | cvt | cvtPack | cvtFromF8x2 | cvtToF8x2
  deriving DecidableEq

/-- The formats of a register of `.f16`, `.bf16`, `.f32` and `.f64`. A packed type has two elements. -/
def registerFormats : List FloatFormat := [.fp16, .bf16, .fp32, ⟨11, 52, 1023, .ieee⟩]

/-- The steps of a row, with every form that PTX parses and its formats. Of `fbin`, PTX parses `.sat` with `add`, `sub` and `mul` only. -/
def ExactRow.Has (row : ExactRow) (step : ExactStep) : Prop :=
  match row with
  | .ffma => step.op = .fma ∧ step.result ∈ registerFormats ∧ step.source = step.result ∧ step.addend = step.result
  | .ffmaMix => step.op = .fma ∧ step.source ∈ [.fp16, .bf16] ∧ step.addend = .fp32 ∧ step.result = .fp32
  | .fbin => step.op ∈ [.add, .sub, .mul, .div, .min, .max, .smallerMagnitude] ∧ step.result ∈ registerFormats ∧ step.source = step.result ∧
      (step.sat = true → step.op ∈ [.add, .sub, .mul])
  | .fmax3 => step.op = .max3 ∧ step.sat = false ∧ step.result ∈ registerFormats ∧ step.source = step.result ∧ step.addend = step.result
  | .cvt => (step.op = .convert ∧ step.source ∈ registerFormats ∨ step.op = .fromInteger) ∧ step.result ∈ registerFormats
  | .cvtPack => step.op = .convert ∧ step.sat = false ∧ step.source = .fp32 ∧ step.result ∈ [.fp16, .bf16]
  | .cvtFromF8x2 => step.op = .convert ∧ step.sat = false ∧ step.source ∈ [.e4m3fn, .e5m2] ∧ step.result = .fp16
  | .cvtToF8x2 => step.op = .saturate ∧ step.sat = false ∧ step.source = .fp32 ∧ step.result ∈ [.e4m3fn, .e5m2]

/-- The first operand is a number that both registers hold: one with a code, or an integer. -/
def ExactStep.Operand (step : ExactStep) (a : Line) : Prop :=
  if step.op = .fromInteger then ∃ z : ℤ, a = Line.number z else a.HasCode step.source

/-- The operands that the operation reads have codes, and so has the exact result. -/
def ExactStep.Included (step : ExactStep) (a b c : Line) : Prop :=
  step.Operand a ∧ (step.op ∉ [.convert, .fromInteger, .saturate] → b.HasCode step.source) ∧
    (step.op ∈ [.fma, .max3] → c.HasCode step.addend) ∧ ∃ exact, step.exact a b c = some exact ∧ exact.HasCode step.result

/-- The scope is exact for every step of these rows. The operands `x`, `y` and `z` of AMDGPU are the numbers `a`, `b` and `c` of PTX, and
`value` is the exact result rounded once. Both results are the same number just for the included operands. Both zeros are the number 0. -/
def ExactValueExpected : Prop :=
  ∀ (row : ExactRow) (step : ExactStep), row.Has step → ∀ (a b c exact : Line) (value : Value), step.Operand a →
    (step.op ∉ [.convert, .fromInteger, .saturate] → b.HasCode step.source) → (step.op ∈ [.fma, .max3] → c.HasCode step.addend) →
    step.exact a b c = some exact → exact.RoundedTo step.result value → (F32.order value = some exact ↔ step.Included a b c)

/-- A finite number whose rounded value is not above the largest finite number has a finite result, and the others give the infinity of
their sign. So a number a little above the largest one can still be rounded to it. The examples are for `f32`, and a byte format has no
code of an infinity. `1 + 2⁻²⁴` rounds to 1, and a comparison with 1 then differs. The last step subtracts 1 from it. The exact difference
has a code, and the register has 0, because its operand is another number. Both codes of zero are the rounded result of 0, and PTX reads
the bits of 0 as those of +0 only. -/
def ExactValueExample : Prop :=
  let sum := Line.number (1 + 1 / 2 ^ 24)
  (Line.number 1).HasCode .fp32 ∧ ¬sum.HasCode .fp32 ∧ sum.RoundedTo .fp32 (F32.decode 0x3f800000) ∧
    Line.number 1 < sum ∧ F32.order (F32.decode 0x3f800000) = some (Line.number 1) ∧
    Line.sub sum (Line.number 1) = some (Line.number (1 / 2 ^ 24)) ∧ (Line.number (1 / 2 ^ 24)).HasCode .fp32 ∧
    (Line.number 0).RoundedTo .fp32 (F32.decode 0) ∧ (Line.number 0).RoundedTo .fp32 (F32.decode 0x80000000) ∧
    FloatFormat.fp32.round ((FloatFormat.fp32.maxFinite : ℚ) + 1) = (FloatFormat.fp32.maxFinite : ℚ) ∧ ¬Line.HasCode .e4m3fn ⊤ ∧ Line.HasCode .e5m2 ⊤

end Lowering.Rows

end AMDGPU
