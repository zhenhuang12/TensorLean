import AMDGPU.Semantics
import AMDGPU.Frontend
import Spec
import AMDGPU.Lowering.Binding
import AMDGPU.Lowering.FloatFormat
import AMDGPU.Lowering.Instr.Ops
import AMDGPU.Lowering.Instr.OpsProof
import AMDGPU.Lowering.Launch
import AMDGPU.Lowering.Lower
import AMDGPU.Lowering.LoweredSimp
import AMDGPU.Lowering.LoweredSpec
import AMDGPU.Lowering.MemSpec
import AMDGPU.Reconstruct.Commute
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Numerics.Approximate
import AMDGPU.Reconstruct.Numerics.BwdPreprocessDot
import AMDGPU.Reconstruct.Numerics.Division
import AMDGPU.Reconstruct.Numerics.DivisionCode
import AMDGPU.Reconstruct.Numerics.DotProduct
import AMDGPU.Reconstruct.Numerics.Dyadic
import AMDGPU.Reconstruct.Numerics.Exponential
import AMDGPU.Reconstruct.Numerics.Fold
import AMDGPU.Reconstruct.Numerics.Gemm
import AMDGPU.Reconstruct.Numerics.Perturbation
import AMDGPU.Reconstruct.Numerics.SignCopy
import AMDGPU.Reconstruct.Numerics.StandardModel
import AMDGPU.Reconstruct.Numerics.TargetFormats
import AMDGPU.Reconstruct.Numerics.TensorCore
import AMDGPU.Reconstruct.Numerics.Widening
import AMDGPU.Reconstruct.Plan
import AMDGPU.Reconstruct.Refute
import AMDGPU.Reconstruct.Run
import AMDGPU.Reconstruct.Schedule
import AMDGPU.Reconstruct.Sound
import AMDGPU.Reconstruct.Spacing
import AMDGPU.Reconstruct.Waits

/-! What a certificate may rest on: the semantics, the reader of captured code objects, the
specifications with their lowering, and the replay of certificates.

Of `Lowering.Instr`, only `Ops` and `OpsProof` are here. The other modules declare `Computes` or
`Placed` in the namespace `AMDGPU.Lowering`, as `LoweredSpec` and `MemSpec` do, and Lean refuses to
import both. -/
