import AMDGPU.Lowering.Shared.Reflect
import AMDGPU.ProofCore

/-!
Expected contents of the modules a certificate imports, the counterparts of `Frontend.lean`,
`PtxSemSemantics.lean` and `ProofCore.lean`. No proofs of the captured kernels are imported.
-/

namespace AMDGPU.Frontend

/-- `import AMDGPU.Frontend` brings the whole reader of code objects. -/
def FrontendUmbrellaExpected : Prop :=
  (module_imports% AMDGPU.Frontend) = [
    "AMDGPU.Frontend.AssertedSource", "AMDGPU.Frontend.CodeObject", "AMDGPU.Frontend.Decode",
    "AMDGPU.Frontend.Descriptor", "AMDGPU.Frontend.Elf", "AMDGPU.Frontend.Kernel",
    "AMDGPU.Frontend.Launch", "AMDGPU.Frontend.LaunchAbi", "AMDGPU.Frontend.LineInfo",
    "AMDGPU.Frontend.Load", "AMDGPU.Frontend.MessagePack", "AMDGPU.Frontend.Metadata",
    "AMDGPU.Frontend.Registers", "AMDGPU.Frontend.SourceAsserts", "AMDGPU.Frontend.Structured",
    "AMDGPU.Frontend.Targets", "AMDGPU.Frontend.Translate"]

/-- `import AMDGPU.Semantics` brings the whole semantics. -/
def SemanticsUmbrellaExpected : Prop :=
  (module_imports% AMDGPU.Semantics) = [
    "AMDGPU.Semantics.Accuracy", "AMDGPU.Semantics.Arith",
    "AMDGPU.Semantics.Atomic", "AMDGPU.Semantics.Device",
    "AMDGPU.Semantics.Float32", "AMDGPU.Semantics.FloatArith",
    "AMDGPU.Semantics.FloatCode", "AMDGPU.Semantics.FloatCodeIdioms",
    "AMDGPU.Semantics.FloatOps", "AMDGPU.Semantics.FloatRound",
    "AMDGPU.Semantics.Instr", "AMDGPU.Semantics.Machine",
    "AMDGPU.Semantics.MachineBehaviour", "AMDGPU.Semantics.MachineLaunch",
    "AMDGPU.Semantics.MachineRun", "AMDGPU.Semantics.Matrix",
    "AMDGPU.Semantics.MemoryBytes", "AMDGPU.Semantics.Ops",
    "AMDGPU.Semantics.VectorCopy", "AMDGPU.Semantics.WaitStates",
    "AMDGPU.Semantics.Wave", "AMDGPU.Target"]

/-- `import AMDGPU.ProofCore` brings both, the specifications, the lowering and the replay.
The modules of `Lowering.Instr` that cannot be imported next to `LoweredSpec` and `MemSpec` are
missing, so this is not yet all a certificate needs. -/
def ProofCoreUmbrellaExpected : Prop :=
  (module_imports% AMDGPU.ProofCore) = [
    "AMDGPU.Frontend", "AMDGPU.Lowering.Binding",
    "AMDGPU.Lowering.FloatFormat", "AMDGPU.Lowering.Instr.Ops",
    "AMDGPU.Lowering.Instr.OpsProof", "AMDGPU.Lowering.Launch",
    "AMDGPU.Lowering.Lower", "AMDGPU.Lowering.LoweredSimp",
    "AMDGPU.Lowering.LoweredSpec", "AMDGPU.Lowering.MemSpec",
    "AMDGPU.Reconstruct.Certified", "AMDGPU.Reconstruct.Commute",
    "AMDGPU.Reconstruct.Frame", "AMDGPU.Reconstruct.Loads",
    "AMDGPU.Reconstruct.Numerics.Approximate", "AMDGPU.Reconstruct.Numerics.BwdPreprocessDot",
    "AMDGPU.Reconstruct.Numerics.Division", "AMDGPU.Reconstruct.Numerics.DivisionCode",
    "AMDGPU.Reconstruct.Numerics.DotProduct", "AMDGPU.Reconstruct.Numerics.Dyadic",
    "AMDGPU.Reconstruct.Numerics.Exponential", "AMDGPU.Reconstruct.Numerics.Fold",
    "AMDGPU.Reconstruct.Numerics.Gemm", "AMDGPU.Reconstruct.Numerics.Perturbation",
    "AMDGPU.Reconstruct.Numerics.SignCopy", "AMDGPU.Reconstruct.Numerics.StandardModel",
    "AMDGPU.Reconstruct.Numerics.TargetFormats", "AMDGPU.Reconstruct.Numerics.TensorCore",
    "AMDGPU.Reconstruct.Numerics.Widening", "AMDGPU.Reconstruct.Plan",
    "AMDGPU.Reconstruct.Refute", "AMDGPU.Reconstruct.Run",
    "AMDGPU.Reconstruct.Schedule", "AMDGPU.Reconstruct.Sequential",
    "AMDGPU.Reconstruct.Sound", "AMDGPU.Reconstruct.Spacing",
    "AMDGPU.Reconstruct.Sums", "AMDGPU.Reconstruct.Waits",
    "AMDGPU.Semantics", "Spec"]

/-- None of them brings a PTX module or an SMT solver, also not through another module. -/
def UmbrellasNeutral : Prop :=
  ∀ root ∈ ["PtxSem", "PtxSemSemantics", "Frontend", "Reconstruct", "ProofCore", "Check", "Smt",
      "Auto", "cvc5"],
    root ∉ (imported_roots%)

end AMDGPU.Frontend
