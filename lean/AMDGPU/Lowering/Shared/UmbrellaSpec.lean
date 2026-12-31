import Spec
import AMDGPU.Lowering.Shared.Reflect

/-!
Expected contents of `import Spec`: the whole backend-neutral vocabulary, and no backend.
-/

namespace AMDGPU.Shared

/-- The modules a specification may use after `import Spec`. -/
def UmbrellaExpected : Prop :=
  (module_imports% Spec) = [
    "Spec.Assert", "Spec.Attribute", "Spec.Lowering.Layout", "Spec.Numerics.FloatFormat",
    "Spec.Numerics.InputRange", "Spec.Numerics.Quant", "Spec.Numerics.Round",
    "Spec.SpecDefinition", "Spec.Syntax", "Spec.TensorOps.Indexing", "Spec.TensorOps.Linalg",
    "Spec.TensorOps.NN", "Spec.TensorOps.Pointwise", "Spec.TensorOps.Random",
    "Spec.TensorOps.Reduction", "Spec.TensorOps.Sorting", "Spec.TensorOps.Tensor"]

/-- A declaration named at the type it is ascribed. -/
structure Available {α : Sort*} (declaration : α) : Prop where

open Spec Spec.Tensor Spec.Numerics in
/-- One declaration of each module above, as terms. A replay of the compiled files also fails when a
module or its declaration is gone. The list of imports itself is no term, nor is the absence of a
backend. -/
def UmbrellaDeclarations : Prop :=
  Available (Spec.src : String → ℤ) ∧
  Available (SrcKernel.compiledFrom : SrcKernel → Option String → Bool) ∧
  Available (Layout.Expr.toString : Layout.Expr → String) ∧
  Available (FloatFormat.emin : FloatFormat → ℤ) ∧
  Available (sigmaRange : ℚ) ∧
  Available (pow2ScaleUp : ℚ → ℚ → ℤ) ∧
  Available (roundEven : ℚ → ℤ) ∧
  Available (@KernelSpec.f_math : ∀ {In Out State : Type}, KernelSpec In Out State → State → In → Out) ∧
  Available Spec.callNamedArg ∧
  Available (cdiv : ℕ → ℕ → ℕ) ∧
  Available (fun x y : Tensor ℚ [2, 2] => x @ y) ∧
  Available (rotate : ℚ → ℚ → Tensor ℚ [2] → Tensor ℚ [2]) ∧
  Available (fun x : Tensor ℚ [2] => relu x) ∧
  Available (philox : ℕ → BitVec 64 → (Fin 4 → BitVec 32) → Fin 4 → BitVec 32) ∧
  Available (fun x : Tensor ℚ [2] => Tensor.sum x) ∧
  Available (fun x : Tensor ℚ [2] => argsort x) ∧
  Available (Tensor ℚ [2, 3])

/-- `import Spec` brings neither the PTX backend nor an AMD module other than this statement's. -/
def UmbrellaNeutral : Prop :=
  ∀ root ∈ ["PtxSem", "PtxSemSemantics", "Frontend", "Reconstruct", "ProofCore"],
    root ∉ (imported_roots%)

end AMDGPU.Shared
