import AMDGPU.Symbolic.Run
import AMDGPU.Frontend.Decode
import Lean

/-!
Evaluation of symbolic runs. `evaluate_def` stores the result of a computation as a literal, and
`by kernel_rfl` proves an equation by kernel evaluation. The compiled result is only a candidate,
because the kernel computes the equation again.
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

/-- The type of a value that can be quoted. -/
def typeOf {α : Type} [ToExpr α] (_ : α) : Expr := toTypeExpr α

/-- The value of a successful result. A failure stops the evaluation with its reason. -/
def getOrThrow {ε α : Type} [Repr ε] : Except ε α → MetaM α
  | .ok value => pure value
  | .error reason => throwError "{reprStr reason}"

/-- `evaluate_def name := e` computes `e : Except ε α` with compiled code and defines `name : α` as
the literal of the successful result. -/
macro "evaluate_def " name:ident " := " value:term : command => do
  `(run_meta do
      let value ← getOrThrow $value
      let declaration : Lean.DefinitionVal := {
        name := (← Lean.getCurrNamespace) ++ $(quote name.getId)
        levelParams := []
        type := typeOf value
        value := Lean.toExpr value
        hints := .abbrev
        safety := .safe }
      Lean.addAndCompile (.defnDecl declaration))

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
