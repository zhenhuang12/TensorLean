import AMDGPU.Reconstruct.FootprintCert
import AMDGPU.Symbolic.Affine

/-!
Addresses of masked accesses, for all lanes of a wave at once. A kernel computes them as
`if left < right then offset else outside`, where the operands are linear forms with products such as
`stride * (64 * group + row)`. The strides, pointers and workgroup ids of a launch are atoms, and so are
nodes such as a row count read through a pointer.

`Graph.affine` evaluates a node for one lane at a time and follows shared nodes again and again, so the
kernel would spend minutes on a program. Here one form holds all 64 lanes, with each coefficient packed
as in `Lanes`, and `wides` computes every node once from the nodes before it. `MetaTheory.Wide` proves
that a form has the value of its node in every lane, and `MetaTheory.WideGuard` the same of guards.
-/

namespace AMDGPU.Symbolic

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

/-- A constant plus coefficients times atoms. The constant and each coefficient hold a word per lane.
The atoms ascend, and no coefficient is 0 in all lanes. -/
structure Wide where
  constant : Nat
  terms : List (Nat × Nat) := []
  deriving DecidableEq, Repr

namespace Wide

def insert (atom coefficient : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => bif coefficient.beq 0 then [] else [(atom, coefficient)]
  | (atom', coefficient') :: rest =>
    bif atom.beq atom' then
      bif (Lanes.add coefficient coefficient').beq 0 then rest
      else (atom, Lanes.add coefficient coefficient') :: rest
    else bif atom.blt atom' then
      bif coefficient.beq 0 then (atom', coefficient') :: rest
      else (atom, coefficient) :: (atom', coefficient') :: rest
    else (atom', coefficient') :: insert atom coefficient rest

def add (x y : Wide) : Wide where
  constant := Lanes.add x.constant y.constant
  terms := x.terms.foldr (fun term rest => insert term.1 term.2 rest) y.terms

/-- The form times a word of each lane. -/
def scale (factor : Nat) (x : Wide) : Wide where
  constant := Lanes.mul x.constant factor
  terms := x.terms.foldr (fun term rest => insert term.1 (Lanes.mul term.2 factor) rest) []

def sub (x y : Wide) : Wide := x.add (y.scale Lanes.full)

/-- An atom times a form, if the product of the atom with each atom of the form is an atom. -/
def timesAtom (product : Nat → Nat → Option Nat) (atom : Nat) (x : Wide) : Option Wide :=
  x.terms.foldr
    (fun term rest => rest.bind fun rest => (product atom term.1).map fun both =>
      add ⟨0, [(both, term.2)]⟩ rest)
    (some ⟨0, insert atom x.constant []⟩)

/-- The product of two forms, multiplied out. -/
def expand (product : Nat → Nat → Option Nat) (x y : Wide) : Option Wide :=
  x.terms.foldr
    (fun term rest => rest.bind fun rest => (y.timesAtom product term.1).map fun part =>
      add (part.scale term.2) rest)
    (some (y.scale x.constant))

/-- Every lane gets the form of one lane. -/
def broadcast (lane : Nat) (x : Wide) : Wide where
  constant := Lanes.lane x.constant lane * Lanes.ones
  terms := x.terms.map fun term => (term.1, Lanes.lane term.2 lane * Lanes.ones)

/-- The bits of a mask in every number of a form. -/
def mask (bits : Nat) (x : Wide) : Wide where
  constant := x.constant &&& bits
  terms := x.terms.foldr (fun term rest => insert term.1 (term.2 &&& bits) rest) []

/-- `x ||| constant`, if the constant fits below the lowest bit of the atoms. The bits of the form's own number
do not carry. -/
def orConstant (x : Wide) (constant : Nat) : Option Wide :=
  bif (List.range 32).any fun bits =>
      let low := (2 ^ bits - 1) * Lanes.ones
      let high := Lanes.full - low
      (constant &&& high).beq 0 && x.terms.all fun term => (term.2 &&& low).beq 0 then
    some ⟨x.constant ||| constant, x.terms⟩ else none

def disjointOr : Wide → Wide → Option Wide
  | ⟨constant, []⟩, y => orConstant y constant
  | x, ⟨constant, []⟩ => orConstant x constant
  | _, _ => none

/-- The numbers of forms without atoms. -/
def constants? : List Wide → Option (List Nat)
  | [] => some []
  | ⟨constant, []⟩ :: rest => (constants? rest).map (constant :: ·)
  | _ => none

/-- The form of a value that is the same in all lanes. -/
def same (x : Affine) : Wide where
  constant := x.constant % 2 ^ 32 * Lanes.ones
  terms := x.terms.map fun term => (term.1, term.2 % 2 ^ 32 * Lanes.ones)

/-- `next x`, where the kernel computes the numbers of `x` first. -/
def settle {α : Type} (x : Wide) (next : Wide → α) : α :=
  force x.constant fun constant => settleTerms x.terms fun terms => next ⟨constant, terms⟩
where
  settleTerms : List (Nat × Nat) → (List (Nat × Nat) → α) → α
    | [], next => next []
    | (atom, coefficient) :: rest, next => force atom fun atom => force coefficient fun coefficient =>
      settleTerms rest fun rest => next ((atom, coefficient) :: rest)

/-- The work-item ids of a wave. -/
def items (first : Nat) : Wide := ⟨Lanes.pack 64 fun lane => (first + lane) % 2 ^ 32, []⟩

/-- An operation on the lanes of forms with atoms. -/
def compute (product : Nat → Nat → Option Nat) : LaneOp → List Wide → Option Wide
  | .bin .add, [x, y] => some (x.add y)
  | .bin .sub, [x, y] => some (x.sub y)
  | .bin .mul, [x, y] => x.expand product y
  | .bin .shl, [x, ⟨amount, []⟩] => some (x.scale (Lanes.shl Lanes.ones amount))
  | .bin .or, [x, y] | .sop2 .orB32, [x, y] => x.disjointOr y
  | .sop2 (.lshlAddU32 shift), [x, y] => some ((x.scale (2 ^ shift % 2 ^ 32 * Lanes.ones)).add y)
  | _, _ => none

/-- All bits of the lanes where `on` is 1. -/
def chosen (on : Nat) : Nat := on * (2 ^ 32 - 1)

/-- `x` in the lanes where the condition is not 0 and `y` in the others. A side that no lane takes may be
unknown. A kernel that runs with a full `EXEC` mask merges every result with the old value of its register
under such a condition. -/
def choose (condition : Nat) (x y : Option Wide) : Option Wide :=
  let on := Lanes.nonzero condition
  bif on.beq Lanes.ones then x else bif on.beq 0 then y else
    x.bind fun x => y.map fun y =>
      (x.mask (chosen on)).add (y.mask (chosen (Lanes.ones ^^^ on)))

/-- The form of a node, given the forms of its operands. The low half of a multiply-add does not depend on the
high half of the addend, which may be unknown. -/
def node (uniform : Uniform) (id : Id) (node : Node) (args : List (Option Wide)) : Option Wide :=
  match uniform.node id with
  | some x => some (same x)
  | none =>
  match node.op, args with
  | .lanes .select, [some ⟨condition, []⟩, x, y] => choose condition x y
  | .lanes (.mad .low), [some x, some y, some z, _] => (x.expand uniform.product y).map fun both => both.add z
  | _, _ =>
    match args.mapM fun arg => arg with
    | none => none
    | some args =>
      match (bif Footprint.pure node.op then constants? args else none) with
      | some numbers => some ⟨Footprint.compute node.op numbers, []⟩
      | none =>
        match node.op, args with
        | .vgpr 0, [] => some (items uniform.item)
        | .atLane lane, [x] => some (x.broadcast lane)
        | .lanes op, args => compute uniform.product op args
        | _, _ => none

def record (index : Nat) (value : Option Wide) (next : Log (Option Wide) → Log (Option Wide))
    (log : Log (Option Wide)) : Log (Option Wide) :=
  match value with
  | none => next (log.push index none)
  | some value => settle value fun value => next (log.push index (some value))

end Wide

/-- The forms of all nodes, each computed from those before it. `form` gives the one of a node from its number
and the forms of its operands. -/
def Graph.tabulate (G : Graph) (form : Nat → Node → List (Option Wide) → Option Wide) : Log (Option Wide) :=
  (List.range G.size).foldr (fun index next log =>
    Wide.record index ((G.get index).bind fun node =>
      form index node (node.args.map fun arg => (log.get arg).join)) next log)
    (fun log => log) .empty

def Graph.wides (G : Graph) (uniform : Uniform) : Log (Option Wide) := G.tabulate (Wide.node uniform)

/-- A condition of every lane: `on` is 1 where the first part holds, and `test` is a signed `<` that has
to hold too. -/
structure WideGuard where
  on : Nat
  test : Option (Wide × Wide)
  deriving DecidableEq, Repr

namespace WideGuard

def broadcast (lane : Nat) (guard : WideGuard) : WideGuard where
  on := Lanes.lane guard.on lane * Lanes.ones
  test := guard.test.map fun test => (test.1.broadcast lane, test.2.broadcast lane)

/-- 1 in lanes 0 to 31. -/
def lower : Nat := Lanes.ones % 2 ^ 2048

/-- `x` in lanes 0 to 31 and `y` in the others. -/
def halves (x y : Wide) : Wide :=
  (x.mask (Wide.chosen lower)).add (y.mask (Wide.chosen (Lanes.ones - lower)))

def join (x y : WideGuard) : Option WideGuard :=
  let on := (x.on &&& Wide.chosen lower) ||| (y.on &&& Wide.chosen (Lanes.ones - lower))
  match x.test, y.test with
  | none, none => some ⟨on, none⟩
  | some (a, b), some (c, d) => some ⟨on, some (halves a c, halves b d)⟩
  | _, _ => none

def and (x y : WideGuard) : Option WideGuard :=
  match x.test, y.test with
  | none, test | test, none => some ⟨x.on &&& y.on, test⟩
  | _, _ => none

end WideGuard

/-- A word whose bits are all the condition of a lane, which a kernel keeps as a half of a lane mask. The
lane is given if it is the same for all. -/
def Graph.guardWord (G : Graph) (id : Id) : Option (Option (Fin 64) × Id) :=
  let (lane, id) := match G.get id with
    | some ⟨.atLane source, [a]⟩ => (some source, a)
    | _ => (none, id)
  match G.get id with
  | some ⟨.lanes .select, [condition, ones, zeros]⟩ =>
    match G.get ones, G.get zeros with
    | some ⟨.const 0xffffffff, []⟩, some ⟨.const 0, []⟩ => some (lane, condition)
    | _, _ => none
  | _ => none

/-- The condition that a node holds as 1 or 0. -/
def Graph.wideGuard (G : Graph) (log : Log (Option Wide)) : Nat → Id → Option WideGuard
  | 0, _ => none
  | fuel + 1, id =>
    match (log.get id).join with
    | some ⟨constant, []⟩ => bif (constant &&& Lanes.ones).beq constant then some ⟨constant, none⟩ else none
    | some _ => none
    | none =>
      let less (a b : Id) : Option WideGuard :=
        ((log.get a).join).bind fun x => ((log.get b).join).map fun y => ⟨Lanes.ones, some (x, y)⟩
      let side (id : Id) : Option WideGuard :=
        (G.guardWord id).bind fun half => (G.wideGuard log fuel half.2).map fun guard =>
          match half.1 with
          | some lane => guard.broadcast lane
          | none => guard
      match G.get id with
      | some ⟨.lanes .slt, [a, b]⟩ | some ⟨.lanes (.scmp .ltI32), [a, b]⟩
      | some ⟨.lanes (.scmp .gtI32), [b, a]⟩ => less a b
      | some ⟨.lanes (.carry .mulI32), [_, _, old]⟩ => G.wideGuard log fuel old
      | some ⟨.laneBit, [low, high]⟩ => (side low).bind fun x => (side high).bind x.join
      | some ⟨.lanes (.bin .and), [a, b]⟩ =>
        (G.wideGuard log fuel a).bind fun x => (G.wideGuard log fuel b).bind x.and
      | _ => none

/-- An offset that counts where the guard holds. Elsewhere the offset is `outside`. -/
structure WideMasked where
  guard : WideGuard
  offset : Wide
  outside : Nat
  deriving DecidableEq, Repr

def Graph.wideMasked (G : Graph) (log : Log (Option Wide)) (fuel : Nat) (id : Id) : Option WideMasked :=
  match G.get id with
  | some ⟨.lanes .select, [condition, a, b]⟩ =>
    (G.wideGuard log fuel condition).bind fun guard => ((log.get a).join).bind fun offset =>
      match (log.get b).join with
      | some ⟨outside, []⟩ => some ⟨guard, offset, outside⟩
      | _ => none
  | _ => none

namespace Wide

/-- Whether a form is 0 in the lanes where `on` is 1. -/
def vanishes (on : Nat) (x : Wide) : Bool :=
  (x.constant &&& chosen on).beq 0 && x.terms.all fun term => (term.2 &&& chosen on).beq 0

/-- Whether two forms are equal in the lanes where `on` is 1. -/
def agree (on : Nat) (x y : Wide) : Bool := vanishes on (x.sub y)

end Wide

end AMDGPU.Symbolic
