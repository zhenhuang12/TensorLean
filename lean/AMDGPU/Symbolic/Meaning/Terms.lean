import AMDGPU.Symbolic.Simplify.Engine

/-!
What the theorems about terms say: when a graph is well formed, when a rewrite rule is sound, and which
integer a term stands for. `MetaTheory.TermEval` and `MetaTheory.IntReading` contain the proofs.
-/

namespace AMDGPU.Symbolic

namespace Graph

/-- Operands come before the nodes that use them. -/
def Wf (G : Graph) : Prop := ∀ id node, G.get id = some node → ∀ arg ∈ node.args, arg < id

/-- `G'` has the nodes of `G` and possibly more. -/
structure Le (G G' : Graph) : Prop where
  size : G.size ≤ G'.size
  get : ∀ id < G.size, G'.get id = G.get id

/-- A valuation of the nodes that follows their operations. -/
def Consistent (env : Env) (G : Graph) (value : Id → LaneWord) : Prop :=
  ∀ id node, G.get id = some node → value id = node.op.eval env (node.args.map value)

/-- A node and the operation it stands for, after `G` was extended. -/
structure Added (env : Env) (G : Graph) (result : Graph × Id) (expected : LaneWord) : Prop where
  wf : result.1.Wf
  le : G.Le result.1
  bound : result.2 < result.1.size
  value : result.1.value env result.2 = expected

end Graph

/-- A rule keeps the value of the operation in every environment and lane, for every valuation that
follows the graph. -/
def Rule.Sound (rule : Rule) : Prop :=
  ∀ (env : Env) (G : Graph) (value : Id → LaneWord) (op : Op) (args : List Id) (result : Term),
    G.Consistent env value → rule G op args = some result →
      result.eval env value = op.eval env (args.map value)

/-- Replace symbols by terms. -/
def Term.subst (replace : Op → Option Term) : Term → Term
  | .ref id => .ref id
  | .app0 op => (replace op).getD (.app0 op)
  | .app1 op a => .app1 op (a.subst replace)
  | .app2 op a b => .app2 op (a.subst replace) (b.subst replace)
  | .app3 op a b c => .app3 op (a.subst replace) (b.subst replace) (c.subst replace)
  | .app4 op a b c d =>
    .app4 op (a.subst replace) (b.subst replace) (c.subst replace) (d.subst replace)

/-! ### Integers -/

/-- How a word is read. -/
inductive Reader | signed | unsigned
  deriving DecidableEq, Repr

namespace Reader

def read {width : Nat} (value : BitVec width) : Reader → Int
  | .signed => value.toInt
  | .unsigned => value.toNat

/-- The integers a reader can give. -/
def Fits (width : Nat) (value : Int) : Reader → Prop
  | .signed => -2 ^ (width - 1) ≤ value ∧ value < 2 ^ (width - 1)
  | .unsigned => 0 ≤ value ∧ value < 2 ^ width

instance (reader : Reader) (width : Nat) (value : Int) : Decidable (reader.Fits width value) := by
  cases reader <;> unfold Fits <;> infer_instance

def check (reader : Reader) (width : Nat) (value : Int) : Option Int :=
  if reader.Fits width value then some value else none

end Reader

namespace Term

section

variable (env : Env) (value : Id → LaneWord) (lane : Fin 64)

/-- The integer a term stands for in a lane, or none where a result does not fit its reader. Shifts
use the low five bits of their amount. -/
def toInt? (reader : Reader) : Term → Option Int
  | .app2 (.lanes (.bin op)) a b =>
    match op with
    | .add => (a.toInt? reader).bind fun x => (b.toInt? reader).bind fun y =>
        reader.check 32 (x + y)
    | .mul => (a.toInt? reader).bind fun x => (b.toInt? reader).bind fun y =>
        reader.check 32 (x * y)
    | .and => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
        reader.check 32 (x.toNat &&& y.toNat : Nat)
    | .or => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
        reader.check 32 (x.toNat ||| y.toNat : Nat)
    | .shl => (a.toInt? reader).bind fun x => (b.toInt? .unsigned).bind fun n =>
        reader.check 32 (x * 2 ^ (n.toNat % 32))
    | .shr => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun n =>
        reader.check 32 (x / 2 ^ (n.toNat % 32))
    | .xor => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
        reader.check 32 (x.toNat ^^^ y.toNat : Nat)
    | .sub => (a.toInt? reader).bind fun x => (b.toInt? reader).bind fun y =>
        reader.check 32 (x - y)
    | .sar => (a.toInt? .signed).bind fun x => (b.toInt? .unsigned).bind fun n =>
        reader.check 32 (x / 2 ^ (n.toNat % 32))
  | .app2 (.lanes (.divide op)) a b =>
    (a.toInt? .signed).bind fun x => (b.toInt? .signed).bind fun y =>
      reader.check 32 (match op with | .quotient => x.tdiv y | .remainder => x.tmod y)
  | .app2 (.lanes .eq) a b =>
    (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
      some (if x = y then 1 else 0)
  | .app2 (.lanes .slt) a b =>
    (a.toInt? .signed).bind fun x => (b.toInt? .signed).bind fun y => some (if x < y then 1 else 0)
  | .app1 (.lanes .nonzero) a => (a.toInt? .unsigned).bind fun x => some (if x = 0 then 0 else 1)
  | .app3 (.lanes .select) c a b =>
    (c.toInt? .unsigned).bind fun x => if x = 0 then b.toInt? reader else a.toInt? reader
  | term => some (reader.read (term.eval env value lane))

/-- The integer a term stands for if nothing wraps. -/
def toInt (reader : Reader) : Term → Int
  | .app2 (.lanes (.bin op)) a b =>
    match op with
    | .add => a.toInt reader + b.toInt reader
    | .mul => a.toInt reader * b.toInt reader
    | .and => ((a.toInt .unsigned).toNat &&& (b.toInt .unsigned).toNat : Nat)
    | .or => ((a.toInt .unsigned).toNat ||| (b.toInt .unsigned).toNat : Nat)
    | .shl => a.toInt reader * 2 ^ ((b.toInt .unsigned).toNat % 32)
    | .shr => a.toInt .unsigned / 2 ^ ((b.toInt .unsigned).toNat % 32)
    | .xor => ((a.toInt .unsigned).toNat ^^^ (b.toInt .unsigned).toNat : Nat)
    | .sub => a.toInt reader - b.toInt reader
    | .sar => a.toInt .signed / 2 ^ ((b.toInt .unsigned).toNat % 32)
  | .app2 (.lanes (.divide .quotient)) a b => (a.toInt .signed).tdiv (b.toInt .signed)
  | .app2 (.lanes (.divide .remainder)) a b => (a.toInt .signed).tmod (b.toInt .signed)
  | .app2 (.lanes .eq) a b => if a.toInt .unsigned = b.toInt .unsigned then 1 else 0
  | .app2 (.lanes .slt) a b => if a.toInt .signed < b.toInt .signed then 1 else 0
  | .app1 (.lanes .nonzero) a => if a.toInt .unsigned = 0 then 0 else 1
  | .app3 (.lanes .select) c a b =>
    if c.toInt .unsigned = 0 then b.toInt reader else a.toInt reader
  | term => reader.read (term.eval env value lane)

/-- Every result fits its reader. -/
def noWrap (reader : Reader) : Term → Prop
  | .app2 (.lanes (.bin op)) a b =>
    match op with
    | .add => a.noWrap reader ∧ b.noWrap reader ∧
        reader.Fits 32 (a.toInt env value lane reader + b.toInt env value lane reader)
    | .mul => a.noWrap reader ∧ b.noWrap reader ∧
        reader.Fits 32 (a.toInt env value lane reader * b.toInt env value lane reader)
    | .and => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        ((a.toInt env value lane .unsigned).toNat &&& (b.toInt env value lane .unsigned).toNat : Nat)
    | .or => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        ((a.toInt env value lane .unsigned).toNat ||| (b.toInt env value lane .unsigned).toNat : Nat)
    | .shl => a.noWrap reader ∧ b.noWrap .unsigned ∧ reader.Fits 32
        (a.toInt env value lane reader * 2 ^ ((b.toInt env value lane .unsigned).toNat % 32))
    | .shr => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        (a.toInt env value lane .unsigned / 2 ^ ((b.toInt env value lane .unsigned).toNat % 32))
    | .xor => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        ((a.toInt env value lane .unsigned).toNat ^^^ (b.toInt env value lane .unsigned).toNat : Nat)
    | .sub => a.noWrap reader ∧ b.noWrap reader ∧
        reader.Fits 32 (a.toInt env value lane reader - b.toInt env value lane reader)
    | .sar => a.noWrap .signed ∧ b.noWrap .unsigned ∧ reader.Fits 32
        (a.toInt env value lane .signed / 2 ^ ((b.toInt env value lane .unsigned).toNat % 32))
  | .app2 (.lanes (.divide op)) a b => a.noWrap .signed ∧ b.noWrap .signed ∧ reader.Fits 32
      (match op with
        | .quotient => (a.toInt env value lane .signed).tdiv (b.toInt env value lane .signed)
        | .remainder => (a.toInt env value lane .signed).tmod (b.toInt env value lane .signed))
  | .app2 (.lanes .eq) a b => a.noWrap .unsigned ∧ b.noWrap .unsigned
  | .app2 (.lanes .slt) a b => a.noWrap .signed ∧ b.noWrap .signed
  | .app1 (.lanes .nonzero) a => a.noWrap .unsigned
  | .app3 (.lanes .select) c a b => c.noWrap .unsigned ∧
      if c.toInt env value lane .unsigned = 0 then b.noWrap reader else a.noWrap reader
  | _ => True

/-- The bits of a pair of terms. -/
def pairBits (low high : Term) : BitVec 64 := pair (low.eval env value lane) (high.eval env value lane)

/-- The two halves of one 64-bit operation, with its operands. -/
def wide? (low high : Term) : Option (WideOp × (Term × Term) × (Term × Term)) :=
  match low, high with
  | .app4 (.lanes (.wide op false)) a0 a1 b0 b1, high =>
    if high = .app4 (.lanes (.wide op true)) a0 a1 b0 b1 then some (op, (a0, a1), (b0, b1)) else none
  | _, _ => none

/-- `toInt?` for a pair, low half first. A pair with a zero high half is read from its low half. The
depth bounds the nesting of 64-bit operations. Below it, bits are read. -/
def toInt64? : (depth : Nat) → Reader → Term → Term → Option Int
  | 0, reader, low, high => some (reader.read (pairBits env value lane low high))
  | depth + 1, reader, low, high =>
    match wide? low high with
    | some (.add, a, b) => (toInt64? depth reader a.1 a.2).bind fun x =>
        (toInt64? depth reader b.1 b.2).bind fun y => reader.check 64 (x + y)
    | some (.shl, a, b) => (toInt64? depth reader a.1 a.2).bind fun x =>
        (toInt64? depth .unsigned b.1 b.2).bind fun n => reader.check 64 (x * 2 ^ (n.toNat % 64))
    | some (.shr, a, b) => (toInt64? depth .unsigned a.1 a.2).bind fun x =>
        (toInt64? depth .unsigned b.1 b.2).bind fun n => reader.check 64 (x / 2 ^ (n.toNat % 64))
    | some (.sar, a, b) => (toInt64? depth .signed a.1 a.2).bind fun x =>
        (toInt64? depth .unsigned b.1 b.2).bind fun n => reader.check 64 (x / 2 ^ (n.toNat % 64))
    | none =>
      if high = .app0 (.const 0) then low.toInt? env value lane .unsigned
      else some (reader.read (pairBits env value lane low high))

/-- `toInt` for a pair. -/
def toInt64 : (depth : Nat) → Reader → Term → Term → Int
  | 0, reader, low, high => reader.read (pairBits env value lane low high)
  | depth + 1, reader, low, high =>
    match wide? low high with
    | some (.add, a, b) => toInt64 depth reader a.1 a.2 + toInt64 depth reader b.1 b.2
    | some (.shl, a, b) =>
      toInt64 depth reader a.1 a.2 * 2 ^ ((toInt64 depth .unsigned b.1 b.2).toNat % 64)
    | some (.shr, a, b) =>
      toInt64 depth .unsigned a.1 a.2 / 2 ^ ((toInt64 depth .unsigned b.1 b.2).toNat % 64)
    | some (.sar, a, b) =>
      toInt64 depth .signed a.1 a.2 / 2 ^ ((toInt64 depth .unsigned b.1 b.2).toNat % 64)
    | none =>
      if high = .app0 (.const 0) then low.toInt env value lane .unsigned
      else reader.read (pairBits env value lane low high)

/-- `noWrap` for a pair. -/
def noWrap64 : (depth : Nat) → Reader → Term → Term → Prop
  | 0, _, _, _ => True
  | depth + 1, reader, low, high =>
    match wide? low high with
    | some (.add, a, b) => noWrap64 depth reader a.1 a.2 ∧ noWrap64 depth reader b.1 b.2 ∧
        reader.Fits 64
          (toInt64 env value lane depth reader a.1 a.2 + toInt64 env value lane depth reader b.1 b.2)
    | some (.shl, a, b) => noWrap64 depth reader a.1 a.2 ∧ noWrap64 depth .unsigned b.1 b.2 ∧
        reader.Fits 64 (toInt64 env value lane depth reader a.1 a.2 *
          2 ^ ((toInt64 env value lane depth .unsigned b.1 b.2).toNat % 64))
    | some (.shr, a, b) => noWrap64 depth .unsigned a.1 a.2 ∧ noWrap64 depth .unsigned b.1 b.2 ∧
        reader.Fits 64 (toInt64 env value lane depth .unsigned a.1 a.2 /
          2 ^ ((toInt64 env value lane depth .unsigned b.1 b.2).toNat % 64))
    | some (.sar, a, b) => noWrap64 depth .signed a.1 a.2 ∧ noWrap64 depth .unsigned b.1 b.2 ∧
        reader.Fits 64 (toInt64 env value lane depth .signed a.1 a.2 /
          2 ^ ((toInt64 env value lane depth .unsigned b.1 b.2).toNat % 64))
    | none => high = .app0 (.const 0) → low.noWrap env value lane .unsigned

end

end Term

end AMDGPU.Symbolic
