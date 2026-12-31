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

/-- `laneBit` moved into the operation that made the mask. -/
def maskBit (G : Graph) (low high : Id) : Option Term :=
  match G.get low, G.get high with
  | some ⟨.const a, []⟩, some ⟨.const b, []⟩ =>
    bif a.beq 0xffffffff && b.beq 0xffffffff then some (.app0 (.const 1))
    else bif a.beq 0 && b.beq 0 then some (.app0 (.const 0))
    else none
  | some ⟨.mask false, [a]⟩, some ⟨.mask true, [b]⟩ =>
    bif a.beq b then some (.app1 (.lanes .nonzero) (.ref a)) else none
  | some ⟨.lanes (.bin .and), [a, b]⟩, some ⟨.lanes (.bin .and), [a', b']⟩ =>
    some (.app2 (.lanes (.bin .and)) (.app2 .laneBit (.ref a) (.ref a'))
      (.app2 .laneBit (.ref b) (.ref b')))
  | some ⟨.lanes .select, [c, a, b]⟩, some ⟨.lanes .select, [c', a', b']⟩ =>
    bif c.beq c' then
      some (.app3 (.lanes .select) (.ref c) (.app2 .laneBit (.ref a) (.ref a'))
        (.app2 .laneBit (.ref b) (.ref b')))
    else none
  | _, _ => none

/-- Whether a node is a leaf with the same word in every lane. -/
def uniformLeaf (G : Graph) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.const _, []⟩ | some ⟨.sgpr _, []⟩ | some ⟨.param _, []⟩ | some ⟨.scc, []⟩ => true
  | _ => false

def acrossLanes : Rule
  | G, .laneBit, [low, high] => maskBit G low high
  | G, .dpp select, [low, high, a] =>
    bif allLanes G low high then some (.app1 (.permute select) (.ref a)) else none
  | G, .firstLane, [low, high, a] =>
    bif allLanes G low high then some (.app1 (.atLane 0) (.ref a)) else none
  | G, .permute _, [a] => bif uniformLeaf G a then some (.ref a) else none
  | G, .atLane k, [a] =>
    bif uniformLeaf G a then some (.ref a)
    else match G.get a with
      | some ⟨.lane, []⟩ => some (.app0 (.const k))
      | some ⟨.lanes (.bin op), [x, y]⟩ =>
        some (.app2 (.lanes (.bin op)) (.app1 (.atLane k) (.ref x)) (.app1 (.atLane k) (.ref y)))
      | _ => none
  | _, _, _ => none

def laneRules : List Rule := [acrossLanes]

end AMDGPU.Symbolic.Simplify
