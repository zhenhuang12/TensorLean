import AMDGPU.Symbolic.Run

/-!
Addresses as linear forms. The strides, pointers and workgroup ids of a launch are unknown words, called
atoms here. For one lane of one wave an address is a constant plus multiples of atoms, modulo `2 ^ 32`.
`Graph.affine` computes this form by evaluation, and `MetaTheory.Affine` proves that the node has its value.
-/

namespace AMDGPU.Symbolic

/-- A constant plus coefficients times atoms, in ascending order of the atoms and without zeros. -/
structure Affine where
  constant : Nat
  terms : List (Nat × Nat) := []
  deriving DecidableEq, Repr

namespace Affine

def value (atoms : Nat → Word) (x : Affine) : Word :=
  x.terms.foldr (fun term sum => BitVec.ofNat 32 term.2 * atoms term.1 + sum) (BitVec.ofNat 32 x.constant)

/-- The same number without the modulus. -/
def total (atoms : Nat → Word) (x : Affine) : Nat :=
  x.terms.foldr (fun term sum => term.2 * (atoms term.1).toNat + sum) x.constant

def insert (atom coefficient : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if coefficient = 0 then [] else [(atom, coefficient)]
  | (atom', coefficient') :: rest =>
    if atom = atom' then
      if (coefficient + coefficient') % 2 ^ 32 = 0 then rest
      else (atom, (coefficient + coefficient') % 2 ^ 32) :: rest
    else if atom < atom' then
      if coefficient = 0 then (atom', coefficient') :: rest
      else (atom, coefficient) :: (atom', coefficient') :: rest
    else (atom', coefficient') :: insert atom coefficient rest

def add (x y : Affine) : Affine where
  constant := (x.constant + y.constant) % 2 ^ 32
  terms := x.terms.foldr (fun term rest => insert term.1 term.2 rest) y.terms

def scale (factor : Nat) (x : Affine) : Affine where
  constant := factor * x.constant % 2 ^ 32
  terms := x.terms.foldr (fun term rest => insert term.1 (factor * term.2 % 2 ^ 32) rest) []

/-- A product with a constant, or of two atoms whose product is an atom. -/
def mul (product : Nat → Nat → Option Nat) (x y : Affine) : Option Affine :=
  match x, y with
  | ⟨factor, []⟩, y => some (y.scale factor)
  | x, ⟨factor, []⟩ => some (x.scale factor)
  | ⟨0, [(a, 1)]⟩, ⟨0, [(b, 1)]⟩ => (product a b).map fun atom => ⟨0, [(atom, 1)]⟩
  | _, _ => none

/-- The constant of a form without atoms. -/
def constant? : Affine → Option Word
  | ⟨constant, []⟩ => some (BitVec.ofNat 32 constant)
  | _ => none

end Affine

/-- What is known of the registers and the argument segment at the start of a run. -/
structure Known where
  sgpr : Nat → Option Affine
  /-- The work-item id in lane 0. The other lanes follow in order. -/
  item : Nat
  /-- The word at a byte offset from the address in the first two scalar registers. -/
  argument : Nat → Option Affine
  product : Nat → Nat → Option Nat

structure Known.Holds (known : Known) (atoms : Nat → Word) (env : Env) : Prop where
  sgpr : ∀ index x, known.sgpr index = some x → env.regs.sgpr index = x.value atoms
  item : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (known.item + lane)
  argument : ∀ delta x, known.argument delta = some x →
    env.global.read ((pair (env.regs.sgpr 0) (env.regs.sgpr 1)).toNat + delta) = x.value atoms
  product : ∀ a b c, known.product a b = some c → atoms a * atoms b = atoms c

/-- An operation on linear forms. Beyond sums, multiples and shifts all operands have to be constants. -/
def LaneOp.affine (product : Nat → Nat → Option Nat) (op : LaneOp) (args : List Affine) : Option Affine :=
  match args.mapM Affine.constant? with
  | some words => some ⟨(op.eval words).toNat, []⟩
  | none =>
    match op, args with
    | .bin .add, [x, y] => some (x.add y)
    | .bin .mul, [x, y] => x.mul product y
    | .bin .shl, [x, ⟨amount, []⟩] => some (x.scale (2 ^ (amount % 2 ^ 32 % 32)))
    | .mad .low, [x, y, z, _] => (x.mul product y).map (·.add z)
    | _, _ => none

def Graph.isSgpr (G : Graph) (index : Nat) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.sgpr index', []⟩ => index' == index
  | _ => false

/-- The node is one bit of a mask. -/
def Graph.isBit (G : Graph) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.laneBit, [_, _]⟩ => true
  | _ => false

/-- The value of a node in one lane as a linear form. The first argument bounds the depth. -/
def Graph.affine (G : Graph) (known : Known) : Nat → Fin 64 → Id → Option Affine
  | 0, _, _ => none
  | depth + 1, lane, id =>
    match G.get id with
    | some ⟨.const value, []⟩ => some ⟨value, []⟩
    | some ⟨.sgpr index, []⟩ => known.sgpr index
    | some ⟨.vgpr 0, []⟩ => some ⟨known.item + lane, []⟩
    | some ⟨.atLane source, [a]⟩ => G.affine known depth source a
    | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
      if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 then known.argument delta else none
    | some ⟨.lanes .select, [condition, a, b]⟩ =>
      (G.affine known depth lane condition).bind fun x => x.constant?.bind fun word =>
        if word = 0 then G.affine known depth lane b else G.affine known depth lane a
    -- The low half of the sum does not depend on the high half of the addend, which may be any register.
    | some ⟨.lanes (.mad .low), [a, b, c, _]⟩ =>
      ([a, b, c].mapM (G.affine known depth lane)).bind fun values =>
        (LaneOp.mad .low).affine known.product (values ++ [⟨0, []⟩])
    -- A product leaves `SCC` as it is.
    | some ⟨.lanes (.carry .mulI32), [_, _, before]⟩ =>
      (G.affine known depth lane before).bind fun x => x.constant?.map fun word => ⟨(flag (word != 0)).toNat, []⟩
    -- A mask that a full one is joined with.
    | some ⟨.lanes (.bin .or), [bit, one]⟩ =>
      if G.isBit bit && G.const? one == some 1 then some ⟨1, []⟩
      else ([bit, one].mapM (G.affine known depth lane)).bind ((LaneOp.bin .or).affine known.product)
    | some ⟨.lanes op, args⟩ => (args.mapM (G.affine known depth lane)).bind (op.affine known.product)
    | _ => none

end AMDGPU.Symbolic
