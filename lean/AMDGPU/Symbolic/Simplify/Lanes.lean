import AMDGPU.Symbolic.Simplify.Engine

/-!
Rules for lane masks and for operations across lanes. The lane's bit of a mask that was computed
lane by lane becomes the condition it was computed from.
-/

namespace AMDGPU.Symbolic.Simplify

/-- Whether both halves of a mask enable every lane. -/
def allLanes (G : Graph) (low high : Id) : Bool :=
  match G.const? low, G.const? high with
  | some low, some high => low.beq 0xffffffff && high.beq 0xffffffff
  | _, _ => false

/-- Whether an operation acts on each bit alone. -/
def bitwise : BinOp → Bool
  | .and | .or | .xor => true
  | _ => false

/-- `laneBit` moved into the operation that made the mask. -/
def maskBit (G : Graph) (low high : Id) : Option Term :=
  match G.get low, G.get high with
  | some ⟨.const a, []⟩, some ⟨.const b, []⟩ =>
    bif a.beq 0xffffffff && b.beq 0xffffffff then some (.app0 (.const 1))
    else bif a.beq 0 && b.beq 0 then some (.app0 (.const 0))
    else none
  | some ⟨.mask false, [a]⟩, some ⟨.mask true, [b]⟩ =>
    bif a.beq b then some (.app1 (.lanes .nonzero) (.ref a)) else none
  | some ⟨.lanes (.bin op), [a, b]⟩, some ⟨.lanes (.bin op'), [a', b']⟩ =>
    bif bitwise op && decide (op = op') then
      some (.app2 (.lanes (.bin op)) (.app2 .laneBit (.ref a) (.ref a'))
        (.app2 .laneBit (.ref b) (.ref b')))
    else none
  | some ⟨.lanes .select, [c, a, b]⟩, some ⟨.lanes .select, [c', a', b']⟩ =>
    bif c.beq c' then
      some (.app3 (.lanes .select) (.ref c) (.app2 .laneBit (.ref a) (.ref a'))
        (.app2 .laneBit (.ref b) (.ref b')))
    else none
  | _, _ => none

/-- Whether a node is a leaf with the same word in every lane. -/
def uniformLeaf (G : Graph) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.const _, []⟩ | some ⟨.sgpr _, []⟩ | some ⟨.param _, []⟩ | some ⟨.scc, []⟩
  | some ⟨.atLane _, [_]⟩ | some ⟨.mask _, [_]⟩ => true
  | _ => false

/-- Whether evaluation shows that a term has the same word in every lane. -/
def uniform (G : Graph) : (depth : Nat) → Id → Bool
  | 0, id => uniformLeaf G id
  | depth + 1, id => uniformLeaf G id || match G.get id with
    | some ⟨.lanes _, args⟩ => args.all (uniform G depth)
    | _ => false

/-- How many writes of single lanes `laneSource` looks through. -/
def laneWrites : Nat := 64

/-- The node that holds what lane `k` of a register holds, past the writes of single lanes. The
compiler keeps scalar registers in the lanes of a vector register in this way. -/
def laneSource (G : Graph) (k : Nat) : (fuel : Nat) → Id → Id
  | 0, id => id
  | fuel + 1, id =>
    match G.get id with
    | some ⟨.lanes .select, [condition, value, old]⟩ =>
      match G.get condition with
      | some ⟨.lanes .eq, [lane, index]⟩ =>
        match G.get lane, G.const? index with
        | some ⟨.lane, []⟩, some written =>
          bif (written % 2 ^ 32).beq k then value else laneSource G k fuel old
        | _, _ => id
      | _ => id
    | _ => id

/-- Whether every lane has a source. -/
def everyLane : Dpp → Bool
  | .rowShr _ => false
  | _ => true

def acrossLanes : Rule
  | G, .laneBit, [low, high] => maskBit G low high
  | G, .dpp select, [low, high, a] =>
    bif allLanes G low high then some (.app1 (.permute select) (.ref a)) else none
  | G, .firstLane, [low, high, a] =>
    bif allLanes G low high then some (.app1 (.atLane 0) (.ref a)) else none
  | G, .permute select, [a] => bif everyLane select && uniform G 3 a then some (.ref a) else none
  | G, .pickLane, [index, a] =>
    match G.const? index with
    | some value => some (.app1 (.atLane (Fin.ofNat 64 (value % 2 ^ 32))) (.ref a))
    | none => bif uniform G 3 a then some (.ref a) else none
  | G, .atLane k, [a] =>
    let source := laneSource G k laneWrites a
    bif uniform G 3 source then some (.ref source)
    else match G.get source with
      | some ⟨.lane, []⟩ => some (.app0 (.const k))
      | some ⟨.lanes (.bin op), [x, y]⟩ =>
        some (.app2 (.lanes (.bin op)) (.app1 (.atLane k) (.ref x)) (.app1 (.atLane k) (.ref y)))
      | _ => bif source.beq a then none else some (.app1 (.atLane k) (.ref source))
  | _, _, _ => none

def laneRules : List Rule := [acrossLanes]

end AMDGPU.Symbolic.Simplify
