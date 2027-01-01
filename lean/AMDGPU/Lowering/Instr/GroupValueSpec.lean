import AMDGPU.Lowering.Instr.GroupProductSpec
import AMDGPU.Reconstruct.Numerics.TensorCoreSpec

/-! The distance of a floating-point result of `wgmma` from the exact sum, which is the result in the PTX semantics. -/

namespace AMDGPU.Lowering.Rows

open AMDGPU.Reconstruct.Numerics

/-- The number of a factor, after the negation that the instruction asks for. Used only for finite codes. -/
def FactorType.number (type : FactorType) (negate : Bool) (code : Word) : ℚ :=
  if negate then -codeNumber type.format code.toNat else codeNumber type.format code.toNat

namespace GroupProduct

variable (p : GroupProduct)

/-- The codes that the matrix instructions get, with zeros behind the last column. -/
def factorPairs (a b : Nat → Word) : List (Word × Word) :=
  (List.range (p.form.depth * p.steps)).map fun k =>
    (p.convert p.a p.negateA (if k < p.depth then a k else 0), p.convert p.b p.negateB (if k < p.depth then b k else 0))

/-- The exact sum. -/
def exact (start : ℚ) (a b : Nat → Word) : ℚ :=
  start + ((List.range p.depth).map fun k => p.a.number p.negateA (a k) * p.b.number p.negateB (b k)).sum

end GroupProduct

/-- For factors that are numbers, and without overflow, the result is a number whose distance from the exact sum is within the
bound of the matrix instructions. -/
def GroupValueExpected : Prop :=
  ∀ (p : GroupProduct) (a b : Nat → Word) (start : Word) (from' : ℚ), p.a.isInteger = false → p.b.isInteger = false →
    AlignedMatrix p.target p.target.small → F32.number? start = some from' →
    (∀ k < p.depth, (a k).toNat < 2 ^ (8 * p.a.bytes) ∧ (codeNumber? p.a.format (a k).toNat).isSome) →
    (∀ k < p.depth, (b k).toNat < 2 ^ (8 * p.b.bytes) ∧ (codeNumber? p.b.format (b k).toNat).isSome) →
    let size := Factors.sizeSum p.target p.form.format (p.factorPairs a b)
    let error := Factors.error p.target p.form.format (p.form.depth * p.steps) |from'| size
    F32.NoOverflow (|from'| + size + error) →
    ∃ result, F32.number? (p.sum start a b) = some result ∧ |result - p.exact from' a b| ≤ error

end AMDGPU.Lowering.Rows
