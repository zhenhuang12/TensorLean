import AMDGPU.Symbolic.Run
import AMDGPU.Frontend.Decode
import Lean

/-!
Evaluation of symbolic runs. `evaluated% e` computes `e` with compiled code and stands for the
result as a literal. `by kernel_rfl` closes an equation by kernel evaluation alone. The compiled
result is only a candidate, because the kernel computes the equation again.
-/

namespace AMDGPU.Symbolic

open Lean Elab Term Meta

deriving instance ToExpr for SSrc
deriving instance ToExpr for SSrc64
deriving instance ToExpr for VSrc
deriving instance ToExpr for SOp2
deriving instance ToExpr for VOp1
deriving instance ToExpr for VOp2
deriving instance ToExpr for VOp3
deriving instance ToExpr for PkOp2
deriving instance ToExpr for Dpp
deriving instance ToExpr for Instr
deriving instance ToExpr for Queue
deriving instance ToExpr for BinOp
deriving instance ToExpr for WideOp
deriving instance ToExpr for LaneOp
deriving instance ToExpr for Op
deriving instance ToExpr for Node
deriving instance ToExpr for Term
deriving instance ToExpr for Tree
deriving instance ToExpr for Stack
deriving instance ToExpr for Table
deriving instance ToExpr for Graph
deriving instance ToExpr for SymRegs
deriving instance ToExpr for Address
deriving instance ToExpr for SymOp
deriving instance ToExpr for Dest
deriving instance ToExpr for SymPoint
deriving instance ToExpr for Event

/-- The elements of a successful result, or an error with the reason of the failure. -/
def orThrow {ε α : Type} [Repr ε] : Except ε α → Except String α
  | .ok value => .ok value
  | .error reason => .error (reprStr reason)

syntax (name := evaluated) "evaluated% " term : term

unsafe def evaluateUnsafe (e : Expr) : TermElabM Expr := do
  let quoted ← mkAppM ``toExpr #[e]
  evalExpr Expr (mkConst ``Expr) quoted

@[implemented_by evaluateUnsafe]
opaque evaluate (e : Expr) : TermElabM Expr

@[term_elab evaluated]
def elabEvaluated : TermElab := fun stx expected? => do
  let e ← elabTermEnsuringType stx[1] expected?
  synthesizeSyntheticMVarsNoPostponing
  evaluate (← instantiateMVars e)

/-- Close `a = b` by evaluating both sides in the kernel. -/
elab "kernel_rfl" : tactic => do
  let goal ← Tactic.getMainGoal
  goal.withContext do
    let some (type, lhs, _) := (← instantiateMVars (← goal.getType)).eq?
      | throwError "kernel_rfl: the goal is not an equation"
    let proof ← mkEqRefl lhs
    let statement ← instantiateMVars (← goal.getType)
    if statement.hasFVar || statement.hasMVar then
      throwError "kernel_rfl: the equation has free variables"
    let _ := type
    let name ← mkAuxLemma [] statement proof
    goal.assign (mkConst name)

end AMDGPU.Symbolic
