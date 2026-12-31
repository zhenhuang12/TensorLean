import AMDGPU.Symbolic.SymTerm

/-!
The exact reading of a term. `Graph.value` gives the bits that the hardware computes.
`Graph.exact` reads the same term as binary32 values with exact arithmetic: sums, products and fused
products are not rounded. A choice and a move between lanes pass the exact value on. Conditions and
addresses are integers and keep the reading of their bits.
-/

namespace AMDGPU.Symbolic

/-- The sum before rounding. An exact zero is negative if both operands are. -/
def exactAdd : Value → Value → Value
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, _ | _, .inf a => .inf a
  | .finite a x, .finite b y =>
    let sum := F32.signed a x + F32.signed b y
    if sum = 0 then .finite (a && b) 0 else .finite (sum < 0) |sum|

/-- An operand with its bits and its exact value. -/
structure Reading where
  bits : LaneWord
  exact : Fin 64 → Value

def Op.exact (env : Env) (op : Op) (args : List Reading) : Fin 64 → Value :=
  match op, args with
  | .lanes .fadd, [a, b] => fun lane => exactAdd (a.exact lane) (b.exact lane)
  | .lanes .fmul, [a, b] => fun lane => F32.exactMul (a.exact lane) (b.exact lane)
  | .lanes .ffma, [a, b, c] => fun lane =>
    exactAdd (F32.exactMul (a.exact lane) (b.exact lane)) (c.exact lane)
  | .lanes .select, [c, a, b] => fun lane => if c.bits lane = 0 then b.exact lane else a.exact lane
  | .dpp select, [low, high, a] => fun lane =>
    if (maskOf (low.bits lane) (high.bits lane))[select.source lane] then
      a.exact (select.source lane)
    else F32.decode 0
  | .permute select, [a] => fun lane => a.exact (select.source lane)
  | .firstLane, [low, high, a] => fun lane =>
    a.exact (firstActive (maskOf (low.bits lane) (high.bits lane)))
  | .atLane k, [a] => fun _ => a.exact k
  | op, args => fun lane => F32.decode (op.eval env (args.map Reading.bits) lane)

/-- The exact value of a node. -/
def Graph.exact (env : Env) (G : Graph) (id : Id) : Fin 64 → Value :=
  match G.get id with
  | none => fun _ => F32.decode 0
  | some node => node.op.exact env (node.args.map fun arg =>
      if _ : arg < id then ⟨G.value env arg, G.exact env arg⟩ else ⟨fun _ => 0, fun _ => F32.decode 0⟩)
termination_by id

/-- The exact value of a tree, given both readings of the nodes it refers to. -/
def Term.exact (env : Env) (bits : Id → LaneWord) (refs : Id → Fin 64 → Value) :
    Term → Fin 64 → Value
  | .ref id => refs id
  | .app0 op => op.exact env []
  | .app1 op a => op.exact env [⟨a.eval env bits, a.exact env bits refs⟩]
  | .app2 op a b =>
    op.exact env [⟨a.eval env bits, a.exact env bits refs⟩, ⟨b.eval env bits, b.exact env bits refs⟩]
  | .app3 op a b c =>
    op.exact env [⟨a.eval env bits, a.exact env bits refs⟩, ⟨b.eval env bits, b.exact env bits refs⟩,
      ⟨c.eval env bits, c.exact env bits refs⟩]
  | .app4 op a b c d =>
    op.exact env [⟨a.eval env bits, a.exact env bits refs⟩, ⟨b.eval env bits, b.exact env bits refs⟩,
      ⟨c.eval env bits, c.exact env bits refs⟩, ⟨d.eval env bits, d.exact env bits refs⟩]

end AMDGPU.Symbolic
