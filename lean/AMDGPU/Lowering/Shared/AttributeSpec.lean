import AMDGPU.Lowering.Shared.AttributeCases

/-!
Expected behaviour of `@[kernel "name" in "file"]`: which source kernels a marked specification
is the specification of. Written from the attribute's meaning without importing proofs.
-/

namespace AMDGPU.Shared

open Spec

/-- A mark without a file accepts every file. A mark with a file accepts that file, and every file
below it when it names a directory. A kernel of unknown file matches no mark with a file. -/
def CompiledFromExpected : Prop :=
  ∀ (name marked file : String),
    (∀ anyFile, (SrcKernel.mk name none).compiledFrom anyFile = true) ∧
    (SrcKernel.mk name (some marked)).compiledFrom none = false ∧
    ((SrcKernel.mk name (some marked)).compiledFrom (some file) = true ↔
      file = marked ∨ (∃ parent, marked.toList = parent ++ ['/']) ∧ marked.toList <+: file.toList)

/-- A kernel is shown as the attribute writes it. -/
def SrcKernelTextExpected : Prop :=
  ∀ name file : String,
    toString (SrcKernel.mk name none) = name.quote ∧
    toString (SrcKernel.mk name (some file)) = name.quote ++ " in " ++ file.quote

section
open Lean Elab Term

private def specsOf (srcName : String) (file : Option String) : TermElabM Expr := do
  let found := specsOfKernel (← getEnv) { srcName, file }
  return toExpr (found.map (·.toString) |>.qsort (· < ·)).toList

/-- The specifications found for a source kernel of unknown file, by name. -/
elab "specs_of% " name:str : term => specsOf name.getString none

/-- The specifications found for a source kernel compiled from `file`, by name. -/
elab "specs_of% " name:str " in " file:str : term => specsOf name.getString (some file.getString)

end

/-- The attribute records its arguments, and the lookup returns exactly the marked specifications
of the kernel compiled from the given file. -/
def KernelAttributeExpected : Prop :=
  (specs_of% "attn_fwd") = ["AMDGPU.Shared.AttributeCases.byName"] ∧
  (specs_of% "attn_fwd" in "any/file.py") = ["AMDGPU.Shared.AttributeCases.byName"] ∧
  (specs_of% "kernel" in "ops/first/gemm.cu") = ["AMDGPU.Shared.AttributeCases.byFile"] ∧
  (specs_of% "kernel" in "ops/second/conv.cu") = ["AMDGPU.Shared.AttributeCases.byDirectory"] ∧
  (specs_of% "kernel" in "ops/first/gemm.cu.bak") = [] ∧
  (specs_of% "kernel") = [] ∧
  (specs_of% "unmarked") = []

end AMDGPU.Shared
