import AMDGPU.Frontend.Load
import Lean

/-!
A loaded capture as a literal. `loaded_program% "kernel.hsaco"` loads the file while Lean elaborates and
writes the result down as constructors and numbers. The literal is not trusted: the module that defines it proves
`file.load = .ok literal`, which the kernel evaluates once. A certificate that imports the module then
reads kernel, table and structure from the literal and does not load or decode again.
-/

namespace AMDGPU.Frontend

deriving instance DecidableEq for Loaded

deriving instance Lean.ToExpr for Target
deriving instance Lean.ToExpr for SSrc
deriving instance Lean.ToExpr for SSrc64
deriving instance Lean.ToExpr for VSrc
deriving instance Lean.ToExpr for VSrc64
deriving instance Lean.ToExpr for FSrc
deriving instance Lean.ToExpr for FSrc64
deriving instance Lean.ToExpr for PkSrc
deriving instance Lean.ToExpr for SignSrc
deriving instance Lean.ToExpr for MixSrc
deriving instance Lean.ToExpr for Select
deriving instance Lean.ToExpr for SubSrc
deriving instance Lean.ToExpr for Cond
deriving instance Lean.ToExpr for SOp2
deriving instance Lean.ToExpr for SOp1
deriving instance Lean.ToExpr for SaveOp
deriving instance Lean.ToExpr for SOp64
deriving instance Lean.ToExpr for SCmp
deriving instance Lean.ToExpr for VOp1
deriving instance Lean.ToExpr for VOp2
deriving instance Lean.ToExpr for VOp3
deriving instance Lean.ToExpr for FOp1
deriving instance Lean.ToExpr for FOp2
deriving instance Lean.ToExpr for FOp3
deriving instance Lean.ToExpr for VShift64
deriving instance Lean.ToExpr for Lowering.Ops.Compare
deriving instance Lean.ToExpr for VCmp
deriving instance Lean.ToExpr for ApproxOp
deriving instance Lean.ToExpr for PkOp2
deriving instance Lean.ToExpr for FlushOp
deriving instance Lean.ToExpr for FlushPk
deriving instance Lean.ToExpr for F64Op
deriving instance Lean.ToExpr for F16Op
deriving instance Lean.ToExpr for HalfSrc
deriving instance Lean.ToExpr for Dpp
deriving instance Lean.ToExpr for Address
deriving instance Lean.ToExpr for Place
deriving instance Lean.ToExpr for NarrowLoad
deriving instance Lean.ToExpr for AtomicOp
deriving instance Lean.ToExpr for WideAtomicOp
deriving instance Lean.ToExpr for MfmaShape
deriving instance Lean.ToExpr for Fp8Kind
deriving instance Lean.ToExpr for MatrixFormat
deriving instance Lean.ToExpr for MatrixForm
deriving instance Lean.ToExpr for Sum
deriving instance Lean.ToExpr for CacheOp
deriving instance Lean.ToExpr for Instr
deriving instance Lean.ToExpr for TargetId
deriving instance Lean.ToExpr for Launch.Allocation
deriving instance Lean.ToExpr for Descriptor
deriving instance Lean.ToExpr for Param
deriving instance Lean.ToExpr for Metadata
deriving instance Lean.ToExpr for Kernel
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Loaded
deriving instance Lean.ToExpr for Section
deriving instance Lean.ToExpr for Segment
deriving instance Lean.ToExpr for Symbol
deriving instance Lean.ToExpr for Container

open Lean Elab Term in
/-- The value of `file.load` for the file at a path relative to this Lean source. -/
elab "loaded_program% " path:str : term => do
  match (← readCodeObject path.getString).load with
  | .ok program => return toExpr program
  | .error message => throwError "{path.getString}: {message}"

open Lean Elab Term in
/-- The value of `file.container` for the file at a path relative to this Lean source. -/
elab "loaded_container% " path:str : term => do
  match (← readCodeObject path.getString).container with
  | .ok container => return toExpr container
  | .error message => throwError "{path.getString}: {message}"

/-- `result = .ok value`, decided by one comparison. -/
def Result.isValue {α : Type} [DecidableEq α] (result : Result α) (value : α) : Bool :=
  match result with
  | .ok found => decide (found = value)
  | .error _ => false

theorem Result.eq_of_isValue {α : Type} [DecidableEq α] {result : Result α} {value : α}
    (same : result.isValue value = true) : result = .ok value := by
  cases result with
  | ok found => exact congrArg _ (of_decide_eq_true same)
  | error => cases same

end AMDGPU.Frontend
