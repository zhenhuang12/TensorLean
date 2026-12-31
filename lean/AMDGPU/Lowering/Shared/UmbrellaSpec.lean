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

/-- `import Spec` brings neither the PTX backend nor an AMD module other than this statement's. -/
def UmbrellaNeutral : Prop :=
  ∀ root ∈ ["PtxSem", "PtxSemSemantics", "Frontend", "Reconstruct", "ProofCore"],
    root ∉ (imported_roots%)

end AMDGPU.Shared
