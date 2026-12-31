import AMDGPU.Symbolic.SymTerm
import AMDGPU.Reconstruct.Numerics.TensorCoreSpec

/-!
Patterns and chains of matrix products. A pattern is a term whose references are named nodes. A chain adds
the products of several `mfma` instructions, each to the result of the one before.
-/

namespace AMDGPU.Symbolic

/-- The node is the tree `term`. -/
def Graph.matches (G : Graph) : Term → Id → Bool
  | .ref node, id => node.beq id
  | .app0 op, id => match G.get id with
    | some ⟨op', []⟩ => decide (op = op')
    | _ => false
  | .app1 op a, id => match G.get id with
    | some ⟨op', [x]⟩ => decide (op = op') && G.matches a x
    | _ => false
  | .app2 op a b, id => match G.get id with
    | some ⟨op', [x, y]⟩ => decide (op = op') && (G.matches a x && G.matches b y)
    | _ => false
  | .app3 op a b c, id => match G.get id with
    | some ⟨op', [x, y, z]⟩ => decide (op = op') && (G.matches a x && (G.matches b y && G.matches c z))
    | _ => false
  | .app4 op a b c d, id => match G.get id with
    | some ⟨op', [x, y, z, w]⟩ =>
      decide (op = op') && (G.matches a x && (G.matches b y && (G.matches c z && G.matches d w)))
    | _ => false

/-- The registers of both factors of one instruction. -/
abbrev FactorIds := List Id × List Id

/-- The node is register `reg` of a chain of `count` products over 32 x 32 x 16 that starts from `base`. -/
def Graph.chainOk (G : Graph) (target : AMDGPU.Target) (reg : Nat) (steps : Nat → FactorIds) (base : Id) :
    Nat → Id → Bool
  | 0, id => id.beq base
  | count + 1, id => match G.get id with
    | some ⟨.mfma target' .m32x32x16 reg', [a0, a1, a2, a3, b0, b1, b2, b3, prev]⟩ =>
      decide (target' = target) && (reg'.beq reg && (decide (steps count = ([a0, a1, a2, a3], [b0, b1, b2, b3])) &&
        G.chainOk target reg steps base count prev))
    | _ => false

/-- `chainOk` for products over 32 x 32 x 8, which gfx942 has. -/
def Graph.shortChainOk (G : Graph) (target : AMDGPU.Target) (reg : Nat) (steps : Nat → FactorIds) (base : Id) :
    Nat → Id → Bool
  | 0, id => id.beq base
  | count + 1, id => match G.get id with
    | some ⟨.mfma target' .m32x32x8 reg', [a0, a1, b0, b1, prev]⟩ =>
      decide (target' = target) && (reg'.beq reg && (decide (steps count = ([a0, a1], [b0, b1])) &&
        G.shortChainOk target reg steps base count prev))
    | _ => false

/-- Factor `k` of a row or a column that registers `ids` hold, as `MfmaShape.factor` lays it out. -/
def Graph.half (G : Graph) (env : Env) (ids : List Id) (line k : Nat) : Half :=
  (G.value env (ids.getD (k % 8 / 2) 0) (Fin.ofNat 64 (line + 32 * (k / 8)))).extractLsb' (16 * (k % 8 % 2)) 16

/-- Factor `k` of the 8 in a row or a column that two registers `ids` hold. -/
def Graph.shortHalf (G : Graph) (env : Env) (ids : List Id) (line k : Nat) : Half :=
  (G.value env (ids.getD (k % 4 / 2) 0) (Fin.ofNat 64 (line + 32 * (k / 4)))).extractLsb' (16 * (k % 4 % 2)) 16

def Graph.shortPairs (G : Graph) (env : Env) (step : FactorIds) (row column : Nat) : List (Half × Half) :=
  (List.range 8).map fun k => (G.shortHalf env step.1 row k, G.shortHalf env step.2 column k)

/-- The factors of one element in one step. -/
def Graph.pairs (G : Graph) (env : Env) (step : FactorIds) (row column : Nat) : List (Half × Half) :=
  (List.range 16).map fun k => (G.half env step.1 row k, G.half env step.2 column k)

end AMDGPU.Symbolic
