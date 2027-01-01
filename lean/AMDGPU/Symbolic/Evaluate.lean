import AMDGPU.Symbolic.Run
import AMDGPU.Symbolic.Wide
import AMDGPU.Frontend.DecodeMode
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
deriving instance ToExpr for FSrc
deriving instance ToExpr for VSrc64
deriving instance ToExpr for FSrc64
deriving instance ToExpr for PkSrc
deriving instance ToExpr for Cond
deriving instance ToExpr for AMDGPU.Target
deriving instance ToExpr for MfmaShape
deriving instance ToExpr for Fp8Kind
deriving instance ToExpr for MatrixFormat
deriving instance ToExpr for MatrixForm
deriving instance ToExpr for FOp1
deriving instance ToExpr for F64Op
deriving instance ToExpr for F16Op
deriving instance ToExpr for HalfSrc
deriving instance ToExpr for SOp2
deriving instance ToExpr for SOp64
deriving instance ToExpr for SOp1
deriving instance ToExpr for SaveOp
deriving instance ToExpr for SCmp
deriving instance ToExpr for FOp2
deriving instance ToExpr for FOp3
deriving instance ToExpr for Lowering.Ops.Compare
deriving instance ToExpr for VCmp
deriving instance ToExpr for VShift64
deriving instance ToExpr for AMDGPU.Address
deriving instance ToExpr for AMDGPU.Place
deriving instance ToExpr for NarrowLoad
deriving instance ToExpr for AtomicOp
deriving instance ToExpr for WideAtomicOp
deriving instance ToExpr for Rmw
deriving instance ToExpr for ApproxOp
deriving instance ToExpr for VOp1
deriving instance ToExpr for VOp2
deriving instance ToExpr for VOp3
deriving instance ToExpr for PkOp2
deriving instance ToExpr for Dpp
deriving instance ToExpr for SignSrc
deriving instance ToExpr for MixSrc
deriving instance ToExpr for Select
deriving instance ToExpr for SubSrc
deriving instance ToExpr for FlushOp
deriving instance ToExpr for FlushPk

instance {α β : Type} [ToExpr α] [ToExpr β] : ToExpr (α ⊕ β) where
  toTypeExpr := mkApp2 (mkConst ``Sum [Level.zero, Level.zero]) (toTypeExpr α) (toTypeExpr β)
  toExpr
    | .inl value => mkApp3 (mkConst ``Sum.inl [Level.zero, Level.zero]) (toTypeExpr α)
      (toTypeExpr β) (toExpr value)
    | .inr value => mkApp3 (mkConst ``Sum.inr [Level.zero, Level.zero]) (toTypeExpr α)
      (toTypeExpr β) (toExpr value)

deriving instance ToExpr for CacheOp
deriving instance ToExpr for Instr
deriving instance ToExpr for Queue
deriving instance ToExpr for BinOp
deriving instance ToExpr for WideOp
deriving instance ToExpr for MadPart
deriving instance ToExpr for MathOp
deriving instance ToExpr for DivOp
deriving instance ToExpr for LaneOp
deriving instance ToExpr for Op
deriving instance ToExpr for Node
deriving instance ToExpr for Term
deriving instance ToExpr for Tree
deriving instance ToExpr for Stack
deriving instance ToExpr for LogTree
deriving instance ToExpr for Log
deriving instance ToExpr for Code
deriving instance ToExpr for Table
deriving instance ToExpr for Graph
deriving instance ToExpr for SymRegs
deriving instance ToExpr for Address
deriving instance ToExpr for SymOp
deriving instance ToExpr for LdsUse
deriving instance ToExpr for Dest
deriving instance ToExpr for Check
deriving instance ToExpr for SymPoint
deriving instance ToExpr for Event
deriving instance ToExpr for Wide
deriving instance ToExpr for WideGuard

/-- The type of a value that can be quoted. -/
def typeOf {α : Type} [ToExpr α] (_ : α) : Expr := toTypeExpr α

/-- Replace numerals by raw literals, which the kernel compares and computes with directly. -/
def rawNumerals (value : Expr) : Expr :=
  value.replace fun
    | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) literal) _ => some literal
    | _ => none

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
        value := rawNumerals (Lean.toExpr value)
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
