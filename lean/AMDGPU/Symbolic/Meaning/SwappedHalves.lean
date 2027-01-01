import AMDGPU.Symbolic.Affine
import AMDGPU.Symbolic.Meaning.LaneSymmetry

/-!
Nodes with the same value in two lanes, where the lanes combine the same numbers in a different order. A
compiler reduces over a wave by fetching the partial result of the other half, so lane `l` calculates
`max3 m x y` and lane `l + 32` calculates `max3 m y x`. The two agree bit for bit if the operands are no NaN.
`Graph.agreeNumbers` finds this by evaluation, and `MetaTheory.SwappedHalves` proves it.
-/

namespace AMDGPU.Symbolic

/-- The lane and node that a fetch with every lane enabled reads. -/
def Graph.fetched (G : Graph) (known : Known) (depth : Nat) (lane : Fin 64) (id : Id) : Fin 64 × Id :=
  match G.get id with
  | some ⟨.fetch delta, [low, high, address, a]⟩ =>
    match G.const? low, G.const? high, G.affine known depth lane address with
    | some all, some all', some ⟨value, []⟩ =>
      bif all.beq 0xffffffff && all'.beq 0xffffffff then
        (Fin.ofNat 64 (((BitVec.ofNat 32 value).toNat + delta) / 4), a)
      else (lane, id)
    | _, _, _ => (lane, id)
  | _ => (lane, id)

/-- Node `a` in lane `la` has the value of node `b` in lane `lb` if the nodes of `numbers` are no NaN. `given`
says of which nodes it is known that they have the same value in two lanes. -/
def Graph.agreeNumbers (G : Graph) (known : Known) (numbers : List Id) (given : Fin 64 → Fin 64 → Id → Bool) : Nat → Fin 64 → Fin 64 → Id → Id → Bool
  | 0, _, _, _, _ => false
  | depth + 1, la, lb, a, b =>
    let x := G.fetched known 60 la a
    let y := G.fetched known 60 lb b
    x.2.beq y.2 && (x.1.val.beq y.1.val || given x.1 y.1 x.2) ||
      match G.get x.2, G.get y.2 with
      | some ⟨.const u, []⟩, some ⟨.const v, []⟩ => u.beq v
      | some ⟨.lanes op, args⟩, some ⟨.lanes op', args'⟩ =>
        decide (op = op') &&
          (match op, args, args' with
            | .fop3 _ .max3, [m, a, b], [m', a', b'] =>
              (numbers.contains m && (numbers.contains a && numbers.contains b)) &&
                (G.agreeNumbers known numbers given depth x.1 y.1 a b' &&
                  (G.agreeNumbers known numbers given depth x.1 y.1 b a' &&
                    G.agreeNumbers known numbers given depth x.1 y.1 m m'))
            | .fadd _, [a, b], [a', b'] => numbers.contains x.2 &&
                (G.agreeNumbers known numbers given depth x.1 y.1 a b' &&
                  G.agreeNumbers known numbers given depth x.1 y.1 b a')
            | _, _, _ => false) ||
          decide (op = op') && agreeAll (G.agreeNumbers known numbers given depth x.1 y.1) args args'
      | _, _ => false

/-- A node of the list, in two lanes that agree on the list. -/
def isLink (la lb : Fin 64) (links : List Id) (x y : Fin 64) (id : Id) : Bool :=
  links.contains id && (x.val.beq la.val && y.val.beq lb.val || x.val.beq lb.val && y.val.beq la.val)

/-- Lanes `la` and `lb` agree on each node of the list, if they agree on those of `before`. A chain of partial
results is checked link by link, so that no link is expanded twice. -/
def Graph.agreeLinks (G : Graph) (known : Known) (numbers : List Id) (depth : Nat) (la lb : Fin 64)
    (before : List Id) : List Id → Bool
  | [] => true
  | id :: rest => G.agreeNumbers known numbers (isLink la lb before) depth la lb id id &&
      G.agreeLinks known numbers depth la lb (id :: before) rest

/-- The nodes of `numbers` are no NaN in any lane. -/
def Graph.Numbers (G : Graph) (numbers : List Id) (env : Env) : Prop :=
  ∀ id ∈ numbers, ∀ lane, F32.isNaN (G.value env id lane) = false

end AMDGPU.Symbolic
