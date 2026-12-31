import AMDGPU.Symbolic.SymTerm

/-! The leaves of trees of maxima and of sums. -/

namespace AMDGPU.Symbolic

/-- The operands of the maxima that lead to a node. -/
def Graph.maxLeaves (G : Graph) (target : AMDGPU.Target) : Nat → Id → List Id
  | 0, id => [id]
  | depth + 1, id => match G.get id with
    | some ⟨.lanes (.fop3 target' .max3), [a, b, c]⟩ => bif decide (target' = target) then
        G.maxLeaves target depth a ++ (G.maxLeaves target depth b ++ G.maxLeaves target depth c) else [id]
    | some ⟨.lanes (.fop2 target' .max), [a, b]⟩ => bif decide (target' = target) then
        G.maxLeaves target depth a ++ G.maxLeaves target depth b else [id]
    | _ => [id]

/-- The operands of the binary32 additions that lead to a node. -/
def Graph.sumLeaves (G : Graph) (target : AMDGPU.Target) : Nat → Id → List Id
  | 0, id => [id]
  | depth + 1, id => match G.get id with
    | some ⟨.lanes (.fadd target'), [a, b]⟩ => bif decide (target' = target) then
        G.sumLeaves target depth a ++ G.sumLeaves target depth b else [id]
    | _ => [id]

end AMDGPU.Symbolic
