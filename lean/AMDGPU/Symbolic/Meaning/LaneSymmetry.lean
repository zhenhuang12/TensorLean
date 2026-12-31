import AMDGPU.Symbolic.Affine

/-!
Nodes with the same value in two lanes. Compilers combine the two halves of a wave by exchanging them and
selecting operands by the lane number, so that lanes `l` and `l + 32` do the same calculation.
`Graph.agree` finds this by evaluation, and `MetaTheory.LaneSymmetry` proves it.
-/

namespace AMDGPU.Symbolic

/-- The value of a node that only depends on the lane number. The first argument bounds the depth. -/
def Graph.fixed (G : Graph) : Nat → Fin 64 → Id → Option Word
  | 0, _, _ => none
  | depth + 1, lane, id =>
    match G.get id with
    | some ⟨.const value, []⟩ => some (BitVec.ofNat 32 value)
    | some ⟨.lane, []⟩ => some (BitVec.ofNat 32 lane)
    | some ⟨.lanes op, args⟩ => (args.mapM (G.fixed depth lane)).map op.eval
    | _ => none

/-- Follow exchanges of the wave's halves and selections whose condition is a fixed number. -/
def Graph.resolve (G : Graph) : Nat → Fin 64 → Id → Fin 64 × Id
  | 0, lane, id => (lane, id)
  | depth + 1, lane, id =>
    match G.get id with
    | some ⟨.swapHalves, [a]⟩ => G.resolve depth (Fin.ofNat 64 (lane.val + 32)) a
    | some ⟨.lanes .select, [condition, a, b]⟩ =>
      match G.fixed depth lane condition with
      | some word => if word = 0 then G.resolve depth lane b else G.resolve depth lane a
      | none => (lane, id)
    | _ => (lane, id)

/-- `test` holds for the pairs of two lists of the same length. -/
def agreeAll (test : Id → Id → Bool) : List Id → List Id → Bool
  | [], [] => true
  | a :: rest, b :: rest' => test a b && agreeAll test rest rest'
  | _, _ => false

/-- Node `a` in lane `la` has the value of node `b` in lane `lb`. -/
def Graph.agree (G : Graph) : Nat → Fin 64 → Fin 64 → Id → Id → Bool
  | 0, _, _, _, _ => false
  | depth + 1, la, lb, a, b =>
    let x := G.resolve depth la a
    let y := G.resolve depth lb b
    x.2.beq y.2 && x.1.val.beq y.1.val ||
      match G.get x.2, G.get y.2 with
      | some ⟨.const u, []⟩, some ⟨.const v, []⟩ => u.beq v
      | some ⟨.lanes op, args⟩, some ⟨.lanes op', args'⟩ =>
        decide (op = op') && agreeAll (G.agree depth x.1 y.1) args args'
      | _, _ => false

end AMDGPU.Symbolic
