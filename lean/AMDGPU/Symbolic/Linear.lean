import AMDGPU.Symbolic.Affine

/-!
Products of linear forms, such as `stride * (64 * group + row)`, where the products of two atoms are atoms.
`Graph.wides` finds the forms of a program, and a specification uses these to write down the expected one.
-/

namespace AMDGPU.Symbolic

namespace Affine

/-- An atom times a form, if the product of the atom with each atom of the form is an atom. -/
def timesAtom (product : Nat → Nat → Option Nat) (atom : Nat) (x : Affine) : Option Affine :=
  x.terms.foldr
    (fun term rest => rest.bind fun rest => (product atom term.1).map fun both =>
      add ⟨0, [(both, term.2)]⟩ rest)
    (some ⟨0, [(atom, x.constant)]⟩)

/-- The product of two forms, multiplied out. -/
def expand (product : Nat → Nat → Option Nat) (x y : Affine) : Option Affine :=
  x.terms.foldr
    (fun term rest => rest.bind fun rest => (y.timesAtom product term.1).map fun part =>
      add (part.scale term.2) rest)
    (some (y.scale x.constant))

/-- The form without terms that are zero, which `timesAtom` may leave. -/
def tidy (x : Affine) : Affine where
  constant := x.constant % 2 ^ 32
  terms := x.terms.foldr (fun term rest => insert term.1 (term.2 % 2 ^ 32) rest) []

end Affine

end AMDGPU.Symbolic
