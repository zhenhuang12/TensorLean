import AMDGPU.Symbolic.Meaning.Terms
import AMDGPU.Symbolic.Rounding
import AMDGPU.Symbolic.ValueEval

/-!
Expected classification of operations that round. Where nothing below a node rounds, the bits that the
hardware computes hold the exact value.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Without a rounding below it, a node has the exact values of its bits, in every lane. -/
def NoRoundingExpected : Prop := ∀ (env : Env) (G : Graph), G.Wf → ∀ (id : Id) (lane : Fin 64),
  G.noRounding id = true → G.exact env id lane = .ofBits (G.value env id lane)

/-- A node counts as free of rounding if its operation is and all its operands are. -/
def NoRoundingRecursionExpected : Prop := ∀ (G : Graph), G.Wf → ∀ (id : Id) (node : Node),
  G.get id = some node →
    G.noRounding id = (!node.op.rounds && node.args.all fun arg => G.noRounding arg)

/-- The operations of floating-point arithmetic, the approximate functions, the steps of a division that
compute, the narrowing conversions and the matrix products round. -/
def RoundingOperationsExpected : Prop := ∀ (target : AMDGPU.Target) (op : ApproxOp) (math : MathOp)
    (shape : MfmaShape) (form : MatrixForm) (reg : Nat),
  ∀ rounded ∈ ([.lanes (.fadd target), .lanes (.fmul target), .lanes (.ffma target),
    .lanes (.approx target op), .lanes (.math target math), .lanes (.divFmas target),
    .lanes (.divFixup target), .lanes (.vop2 (.cvtPkBf16 target)), .lanes (.fop1 target .cvtF16F32),
    .mfma target shape reg, .matrix target form reg] : List Op), rounded.rounds = true

/-- The classification of a sum is needed: `1 + 2 ^ -24` is rounded to 1. -/
def RoundingWitnessExpected : Prop := ∀ target : AMDGPU.Target,
  (Exact.ofBits 0x3f800000).add (.ofBits 0x33800000) ≠
    .ofBits (F32.add target 0x3f800000 0x33800000)

end AMDGPU.Symbolic.Contracts
