import AMDGPU.Semantics.FloatOpsSpec

/-!
Exact arithmetic on the extended number line, and what rounding to a format keeps of it.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

/-- The number line with both infinities. Both zeros of a format are 0. -/
abbrev Line := WithBot (WithTop ℚ)

namespace Line

def number (x : ℚ) : Line := ((x : WithTop ℚ) : WithBot (WithTop ℚ))

/-- The infinity of a sign. -/
def infinity (positive : Bool) : Line := if positive then ⊤ else ⊥

def neg (a : Line) : Line :=
  match (a : Option (Option ℚ)) with
  | some (some x) => number (-x)
  | some none => ⊥
  | none => ⊤

/-- Two infinities of different signs have no sum. -/
def add (a b : Line) : Option Line :=
  match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
  | some (some x), some (some y) => some (number (x + y))
  | none, some none | some none, none => none
  | none, _ | _, none => some ⊥
  | some none, _ | _, some none => some ⊤

def sub (a b : Line) : Option Line := add a (neg b)

/-- Zero and an infinity have no product. -/
def mul (a b : Line) : Option Line :=
  match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
  | some (some x), some (some y) => some (number (x * y))
  | some (some c), i | i, some (some c) => if c = 0 then none else some (infinity ((i matches some none) == decide (0 < c)))
  | i, j => some (infinity (i == j))

/-- `a * b + c`, without rounding in between. -/
def fma (a b c : Line) : Option Line := (mul a b).bind (add · c)

/-- `.sat`. -/
def sat (a : Line) : Line :=
  match (a : Option (Option ℚ)) with
  | some (some x) => number (max 0 (min 1 x))
  | some none => number 1
  | none => number 0

/-- `value` is `ideal` rounded once in `format`, to nearest with ties to even. A number that rounds to more than the largest
one of the format gives the infinity of its sign, and an infinity stays. -/
def RoundedTo (format : FloatFormat) (ideal : Line) (value : Value) : Prop :=
  match (ideal : Option (Option ℚ)) with
  | some (some x) =>
    if |format.round x| ≤ format.maxFinite then F32.order value = some (number (format.round x)) else value = .inf (x < 0)
  | some none => value = .inf false
  | none => value = .inf true

/-- The format has a code for the number, so rounding keeps it. Both infinities have one. This is the scope of the difference
`docs/amdgpu/differences/exact-values.md`: a PTX register keeps the exact result of a float instruction, and an AMDGPU register
the code of that result rounded once. -/
def HasCode (format : FloatFormat) (exact : Line) : Prop :=
  match (exact : Option (Option ℚ)) with
  | some (some x) => format.round x = x ∧ |x| ≤ format.maxFinite
  | _ => True

end Line

end AMDGPU
