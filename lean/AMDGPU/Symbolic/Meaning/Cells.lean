import AMDGPU.Symbolic.ValueEval

/-!
Values of a memory cell or register as integers, floating-point numbers and pairs of halves. `Cell` and
`Cell.Agree` restate `Val` and `Val.Agree` of the PTX semantics, which AMDGPU modules may not import. There a
register holds such a value. Here it holds bits, and `Cell.Reads` says which values the bits can be
read as.
-/

namespace AMDGPU.Symbolic

open Spec.Numerics (FloatFormat)

inductive Cell where
  | int (value : ℤ)
  | num (format : FloatFormat) (value : Exact)
  | pair (low high : Cell)

namespace Cell

/-- The integers of a value fit its width, and those of a pair fit the halves. -/
def Fits : Nat → Cell → Prop
  | width, .int value => 0 ≤ value ∧ value < 2 ^ width
  | _, .num .. => True
  | width, .pair low high => ∃ h, width = 2 * h ∧ low.Fits h ∧ high.Fits h

/-- Two values are the same, or the first is the integer that packs the pair of the second. -/
inductive Agree : Nat → Cell → Cell → Prop where
  | refl (width : Nat) (cell : Cell) : Agree width cell cell
  | packed {width h : Nat} (halves : width = 2 * h) {low high : Cell} {a b : ℤ}
      (lower : Agree h (.int a) low) (upper : Agree h (.int b) high)
      (small : 0 ≤ a ∧ a < 2 ^ h) (small' : 0 ≤ b ∧ b < 2 ^ h) :
      Agree width (.int (a + b * 2 ^ h)) (.pair low high)

/-- No part is a floating-point number. -/
def Integral : Cell → Prop
  | .int _ => True
  | .num .. => False
  | .pair low high => low.Integral ∧ high.Integral

/-- The values that bits can be read as. A number is read in any format of its width. -/
def Reads : (width : Nat) → BitVec width → Cell → Prop
  | _, bits, .int value => value = bits.toNat
  | width, bits, .num format value =>
    format.ebits + format.mbits + 1 = width ∧ value = .ofCode format bits.toNat
  | width, bits, .pair low high => ∃ h, width = 2 * h ∧
      low.Reads h (bits.extractLsb' 0 h) ∧ high.Reads h (bits.extractLsb' h h)

end Cell

end AMDGPU.Symbolic
