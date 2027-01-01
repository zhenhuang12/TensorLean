import AMDGPU.Symbolic.Simplify.Engine

/-!
Rules for 32-bit and 64-bit integer operations. Constants are folded and moved outward, so an
address ends as a sum with its constant last.
-/

namespace AMDGPU.Symbolic.Simplify

open Term (bin lit)

/-- The constants of a list of nodes. -/
def constants (G : Graph) : List Id → Option (List Nat)
  | [] => some []
  | id :: rest =>
    match G.const? id with
    | none => none
    | some value => match constants G rest with
      | none => none
      | some values => some (value :: values)

/-- Operations that are evaluated on constants. Floating point stays symbolic. -/
def foldable : LaneOp → Bool
  | .bin _ | .reverse | .eq | .slt | .nonzero | .select | .wide .. | .mad _ | .carry _ | .scmp _
  | .sop2 _ | .vop1 _ | .vop3 _ | .madSigned _ | .addCarry .. | .firstOne => true
  | .vop2 (.cvtPkBf16 _) => false
  | .vop2 _ => true
  | _ => false

def foldConstants : Rule
  | G, .lanes op, args =>
    bif foldable op then
      match constants G args with
      | some values => some (.app0 (.const (op.eval (values.map (BitVec.ofNat 32))).toNat))
      | none => none
    else none
  | _, _, _ => none

def commutes : LaneOp → Bool
  | .bin .add | .bin .mul | .bin .and | .bin .or | .bin .xor | .eq => true
  | _ => false

/-- Constants go to the right. -/
def constantRight : Rule
  | G, .lanes op, [a, b] =>
    bif commutes op then
      match G.const? a, G.const? b with
      | some _, none => some (.app2 (.lanes op) (.ref b) (.ref a))
      | _, _ => none
    else none
  | _, _, _ => none

/-- Operations with a neutral or absorbing constant. -/
def identities : Rule
  | G, .lanes (.bin op), [a, b] =>
    match G.const? b with
    | none => none
    | some c =>
      match op with
      | .add | .or => bif c.beq 0 then some (.ref a) else none
      | .mul => bif c.beq 1 then some (.ref a) else bif c.beq 0 then some (lit 0) else none
      | .and =>
        bif c.beq 0xffffffff then some (.ref a) else bif c.beq 0 then some (lit 0) else none
      | .shl | .shr | .xor | .sar => bif c.beq 0 then some (.ref a) else none
      -- A difference becomes a sum, so that its constant can move.
      | .sub => some (bin .add (.ref a) (lit (2 ^ 32 - c % 2 ^ 32)))
  | _, _, _ => none

/-- `(x op d) op' c` for constants `d` and `c`. -/
def chain (outer inner : BinOp) (x : Id) (d c : Nat) : Option Term :=
  match outer, inner with
  | .add, .add => some (bin .add (.ref x) (lit (d + c)))
  | .mul, .mul => some (bin .mul (.ref x) (lit (d * c)))
  | .and, .and => some (bin .and (.ref x) (lit (d &&& c)))
  | .or, .or => some (bin .or (.ref x) (lit (d ||| c)))
  | .shl, .shl =>
    bif (d + c).blt 32 then some (bin .shl (.ref x) (lit (d + c))) else none
  | .shr, .shr =>
    bif (d + c).blt 32 then some (bin .shr (.ref x) (lit (d + c))) else none
  | .shl, .add =>
    bif c.blt 32 then some (bin .add (bin .shl (.ref x) (lit c)) (lit (d <<< c))) else none
  | .mul, .add => some (bin .add (bin .mul (.ref x) (lit c)) (lit (d * c)))
  | _, _ => none

/-- An operation with a constant right operand. -/
def withConstant? (G : Graph) (id : Id) : Option (BinOp × Id × Nat) :=
  match G.get id with
  | some ⟨.lanes (.bin op), [x, y]⟩ =>
    match G.const? y with
    | some d => some (op, x, d)
    | none => none
  | _ => none

def chainConstants : Rule
  | G, .lanes (.bin outer), [a, b] =>
    match G.const? b, withConstant? G a with
    | some c, some (inner, x, d) => chain outer inner x d c
    | _, _ => none
  | _, _, _ => none

/-- Move the constant of a summand to the end of the sum. -/
def constantLast : Rule
  | G, .lanes (.bin .add), [a, b] =>
    match G.const? b with
    | some _ => none
    | none =>
      match withConstant? G a with
      | some (.add, x, d) => some (bin .add (bin .add (.ref x) (.ref b)) (lit d))
      | _ =>
        match withConstant? G b with
        | some (.add, y, d) => some (bin .add (bin .add (.ref a) (.ref y)) (lit d))
        | _ => none
  | _, _, _ => none

/-- Whether a node is 0 or 1 in every lane. -/
def isFlag (G : Graph) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.lanes .eq, _⟩ | some ⟨.lanes .slt, _⟩ | some ⟨.lanes .nonzero, _⟩
  | some ⟨.lanes (.carry _), _⟩ | some ⟨.lanes (.scmp _), _⟩ | some ⟨.lanes (.vcmp _), _⟩
  | some ⟨.lanes (.divScaled _), _⟩ | some ⟨.lanes (.flushScaled _), _⟩ | some ⟨.laneBit, _⟩ | some ⟨.scc, _⟩ => true
  | _ => false

def conditions : Rule
  | G, .lanes .nonzero, [a] => bif isFlag G a then some (.ref a) else none
  | G, .lanes .select, [c, a, b] =>
    bif a.beq b then some (.ref a)
    else match G.const? c with
      | some value => bif (value % 2 ^ 32).beq 0 then some (.ref b) else some (.ref a)
      | none =>
        match G.const? a, G.const? b with
        | some 1, some 0 => bif isFlag G c then some (.ref c) else none
        | _, _ => none
  | _, _, _ => none

/-- 64-bit operations that 32-bit operations can do. -/
def splitWide : Rule
  | G, .lanes (.wide .add high), [a0, a1, b0, b1] =>
    match high with
    | false => some (bin .add (.ref a0) (.ref b0))
    | true =>
      match G.const? b0 with
      | some 0 => some (bin .add (.ref a1) (.ref b1))
      | _ => none
  | G, .lanes (.wide .shl high), [a0, a1, b0, _] =>
    match G.const? b0 with
    | none => none
    | some c =>
      bif c.beq 0 then some (.ref (bif high then a1 else a0))
      else bif c.blt 32 then (bif high then none else some (bin .shl (.ref a0) (lit c)))
      else bif c.blt 64 then some (bif high then bin .shl (.ref a0) (lit (c - 32)) else lit 0)
      else none
  | G, .lanes (.wide .shr high), [a0, a1, b0, _] =>
    match G.const? b0 with
    | none => none
    | some c =>
      bif c.beq 0 then some (.ref (bif high then a1 else a0))
      else bif c.blt 32 then (bif high then some (bin .shr (.ref a1) (lit c)) else none)
      else bif c.blt 64 then some (bif high then lit 0 else bin .shr (.ref a1) (lit (c - 32)))
      else none
  | _, _, _ => none

/-- Whether a scalar operation leaves `SCC` as it is. The others do not read it. -/
def keepsCarry : SOp2 → Bool
  | .mulI32 | .mulHiU32 | .mulHiI32 | .bitset1B32 => true
  | _ => false

/-- `SCC` after a scalar operation, where the operands that decide it are constants. -/
def constantCarry : Rule
  | G, .lanes (.carry op), [a, b, scc] =>
    bif keepsCarry op then
      match G.const? scc with
      | some c => some (.app0 (.const (LaneOp.eval (.carry op) [0, 0, BitVec.ofNat 32 c]).toNat))
      | none => none
    else match G.const? a, G.const? b with
      | some x, some y =>
        some (.app0 (.const (LaneOp.eval (.carry op) [BitVec.ofNat 32 x, BitVec.ofNat 32 y, 0]).toNat))
      | _, _ => none
  | _, _, _ => none

/-- The rules for a word operation. -/
def wordRules : LaneOp → List Rule
  | .bin _ => [foldConstants, constantRight, identities, chainConstants, constantLast]
  | .select => [conditions]
  | .nonzero => [foldConstants, conditions]
  | .eq => [foldConstants, constantRight]
  | .wide .. => [foldConstants, splitWide]
  | .carry _ => [foldConstants, constantCarry]
  | op => bif foldable op then [foldConstants] else []

end AMDGPU.Symbolic.Simplify
