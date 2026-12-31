import AMDGPU.Symbolic.Affine

/-!
Addresses of masked accesses. A kernel computes them as `if left < right then offset else outside`, where
the operands are linear forms with products such as `stride * (64 * group + row)`. `Graph.linear` extends
`Graph.affine` by those products and by nodes that are taken as atoms, such as a row count read through a
pointer. `Graph.masked` reads the guard and the offset of an address.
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

/-- Every coefficient is a multiple of `2 ^ bits`. -/
def aligned (bits : Nat) (x : Affine) : Bool := x.terms.all fun term => term.2 % 2 ^ bits == 0

/-- `x ||| y`, if one of them is a constant and both constants fit below the lowest bit of the atoms. -/
def disjointOr (x y : Affine) : Option Affine :=
  let join (constant : Nat) (z : Affine) : Option Affine :=
    if (List.range 32).any fun bits =>
        constant < 2 ^ bits && z.constant < 2 ^ bits && z.aligned bits then
      some ⟨z.constant ||| constant, z.terms⟩ else none
  match x, y with
  | ⟨constant, []⟩, y => join constant y
  | x, ⟨constant, []⟩ => join constant x
  | _, _ => none

end Affine

/-- What is known of a wave: the work-item id of lane 0, nodes with a value that is the same in all lanes,
and products of atoms. -/
structure Uniform where
  item : Nat
  node : Id → Option Affine
  product : Nat → Nat → Option Nat

structure Uniform.Holds (uniform : Uniform) (atoms : Nat → Word) (G : Graph) (env : Env) : Prop where
  item : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (uniform.item + lane)
  node : ∀ id x, uniform.node id = some x → ∀ lane, G.value env id lane = x.value atoms
  product : ∀ a b c, uniform.product a b = some c → atoms a * atoms b = atoms c

/-- An operation on linear forms. -/
def LaneOp.linear (product : Nat → Nat → Option Nat) (op : LaneOp) (args : List Affine) : Option Affine :=
  match args.mapM Affine.constant? with
  | some words => some ⟨(op.eval words).toNat, []⟩
  | none =>
  match op, args with
  | .bin .or, [x, y] | .sop2 .orB32, [x, y] => x.disjointOr y
  | .sop2 (.lshlAddU32 shift), [x, y] => some ((x.scale (2 ^ shift)).add y).tidy
  | .bin .mul, [x, y] => (x.expand product y).map Affine.tidy
  | .bin .sub, [x, y] => some (x.add (y.scale (2 ^ 32 - 1))).tidy
  | _, _ => op.affine product args

/-- The value of a node in one lane as a linear form. The first argument bounds the depth. -/
def Graph.linear (G : Graph) (uniform : Uniform) : Nat → Fin 64 → Id → Option Affine
  | 0, _, _ => none
  | depth + 1, lane, id =>
    match uniform.node id with
    | some x => some x
    | none =>
      match G.get id with
      | some ⟨.const value, []⟩ => some ⟨value, []⟩
      | some ⟨.vgpr 0, []⟩ => some ⟨uniform.item + lane, []⟩
      | some ⟨.atLane source, [a]⟩ => G.linear uniform depth source a
      | some ⟨.lanes op, args⟩ =>
        (args.mapM (G.linear uniform depth lane)).bind (op.linear uniform.product)
      | _ => none

/-- A condition of one lane. -/
inductive Guard where
  | const (holds : Bool)
  /-- Signed comparison. -/
  | less (left right : Affine)
  deriving DecidableEq, Repr

def Guard.holds (atoms : Nat → Word) : Guard → Bool
  | .const holds => holds
  | .less left right => (left.value atoms).slt (right.value atoms)

/-- A word whose bits are all the condition of one lane, which a kernel keeps as a half of a lane mask:
the lane and the condition. -/
def Graph.spread (G : Graph) (lane : Fin 64) (id : Id) : Option (Fin 64 × Id) :=
  let (lane, id) := match G.get id with
    | some ⟨.atLane source, [a]⟩ => (source, a)
    | _ => (lane, id)
  match G.get id with
  | some ⟨.lanes .select, [condition, ones, zeros]⟩ =>
    match G.get ones, G.get zeros with
    | some ⟨.const 0xffffffff, []⟩, some ⟨.const 0, []⟩ => some (lane, condition)
    | _, _ => none
  | _ => none

/-- The condition that a node holds as 1 or 0. -/
def Graph.guard (G : Graph) (uniform : Uniform) (depth : Nat) : Nat → Fin 64 → Id → Option Guard
  | 0, _, _ => none
  | fuel + 1, lane, id =>
    match (G.linear uniform depth lane id).bind Affine.constant? with
    | some word => if word = 1 then some (.const true) else if word = 0 then some (.const false) else none
    | none =>
      match G.get id with
      | some ⟨.lanes .slt, [a, b]⟩ =>
        (G.linear uniform depth lane a).bind fun x =>
          (G.linear uniform depth lane b).map fun y => .less x y
      | some ⟨.lanes (.scmp .ltI32), [a, b]⟩ | some ⟨.lanes (.scmp .gtI32), [b, a]⟩ =>
        (G.linear uniform depth lane a).bind fun x =>
          (G.linear uniform depth lane b).map fun y => .less x y
      -- `S_MUL_I32` keeps SCC.
      | some ⟨.lanes (.carry .mulI32), [_, _, old]⟩ => G.guard uniform depth fuel lane old
      | some ⟨.laneBit, [low, high]⟩ =>
        (G.spread lane (if lane.val < 32 then low else high)).bind fun (source, condition) =>
          G.guard uniform depth fuel source condition
      | some ⟨.lanes (.bin .and), [a, b]⟩ =>
        match G.guard uniform depth fuel lane a, G.guard uniform depth fuel lane b with
        | some (.const true), some y => some y
        | some x, some (.const true) => some x
        | some (.const false), some _ | some _, some (.const false) => some (.const false)
        | _, _ => none
      | _ => none

/-- An offset that counts if the guard holds. The other offset is `outside`. -/
structure Masked where
  guard : Guard
  offset : Affine
  outside : Word
  deriving DecidableEq, Repr

def Masked.value (atoms : Nat → Word) (masked : Masked) : Word :=
  if masked.guard.holds atoms then masked.offset.value atoms else masked.outside

def Graph.masked (G : Graph) (uniform : Uniform) (depth : Nat) (lane : Fin 64) (id : Id) : Option Masked :=
  match G.get id with
  | some ⟨.lanes .select, [condition, a, b]⟩ =>
    (G.guard uniform depth depth lane condition).bind fun guard =>
      (G.linear uniform depth lane a).bind fun offset =>
        ((G.linear uniform depth lane b).bind Affine.constant?).map fun outside =>
          ⟨guard, offset, outside⟩
  | _ => (G.linear uniform depth lane id).map fun offset => ⟨.const true, offset, 0⟩

end AMDGPU.Symbolic
