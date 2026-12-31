import Spec.Attribute
import Spec.SpecDefinition

/-! Specifications marked with source kernels, for `AttributeSpec`. An importing module reads them. -/

namespace AMDGPU.Shared.AttributeCases

open Spec

@[kernel "attn_fwd"]
def byName : KernelSpec Unit Unit := {}

@[kernel "kernel" in "ops/first/gemm.cu"]
def byFile : KernelSpec Unit Unit := {}

@[kernel "kernel" in "ops/second/"]
def byDirectory : KernelSpec Unit Unit := {}

def unmarked : KernelSpec Unit Unit := {}

end AMDGPU.Shared.AttributeCases
