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
    "AMDGPU.Frontend.Anchors", "AMDGPU.Frontend.AssertedSource", "AMDGPU.Frontend.CodeObject",
    "AMDGPU.Frontend.DecodeMode", "AMDGPU.Frontend.Descriptor", "AMDGPU.Frontend.Elf",
    "AMDGPU.Frontend.Kernel", "AMDGPU.Frontend.Launch", "AMDGPU.Frontend.LaunchAbi",
    "AMDGPU.Frontend.LineInfo", "AMDGPU.Frontend.Load", "AMDGPU.Frontend.Memory",
    "AMDGPU.Frontend.MessagePack", "AMDGPU.Frontend.Metadata", "AMDGPU.Frontend.Program",
    "AMDGPU.Frontend.Registers", "AMDGPU.Frontend.SourceAsserts", "AMDGPU.Frontend.Structured",
    "AMDGPU.Frontend.Targets", "AMDGPU.Frontend.Translate"]

/-- `import AMDGPU.Semantics` brings the whole semantics. -/
def SemanticsUmbrellaExpected : Prop :=
  (module_imports% AMDGPU.Semantics) = [
    "AMDGPU.Semantics.Accuracy", "AMDGPU.Semantics.Arith", "AMDGPU.Semantics.Atomic",
    "AMDGPU.Semantics.Device", "AMDGPU.Semantics.DevicePremises",
    "AMDGPU.Semantics.DevicePremisesSatisfiable", "AMDGPU.Semantics.Float32",
    "AMDGPU.Semantics.Float32NaN", "AMDGPU.Semantics.Float32Same", "AMDGPU.Semantics.Float32Value",
    "AMDGPU.Semantics.FloatArith", "AMDGPU.Semantics.FloatCode",
    "AMDGPU.Semantics.FloatCodeIdioms", "AMDGPU.Semantics.FloatCodeIdiomsField",
    "AMDGPU.Semantics.FloatConvert", "AMDGPU.Semantics.FloatFormat", "AMDGPU.Semantics.FloatOps",
    "AMDGPU.Semantics.FloatRound", "AMDGPU.Semantics.Instr", "AMDGPU.Semantics.Machine",
    "AMDGPU.Semantics.MachineBehaviour", "AMDGPU.Semantics.MachineLaunch",
    "AMDGPU.Semantics.MachineRun", "AMDGPU.Semantics.Matrix", "AMDGPU.Semantics.MemoryBytes",
    "AMDGPU.Semantics.Ops", "AMDGPU.Semantics.SameNumber", "AMDGPU.Semantics.VectorCopy",
    "AMDGPU.Semantics.WaitStates", "AMDGPU.Semantics.WaitStatesNear", "AMDGPU.Semantics.Wave",
    "AMDGPU.Target"]

/-- `import AMDGPU.ProofCore` brings both, the specifications, the lowering with every instruction row,
and the replay. -/
def ProofCoreUmbrellaExpected : Prop :=
  (module_imports% AMDGPU.ProofCore) = [
    "AMDGPU.Frontend", "AMDGPU.Lowering.Binding", "AMDGPU.Lowering.Descriptor",
    "AMDGPU.Lowering.Instr.Access", "AMDGPU.Lowering.Instr.Among",
    "AMDGPU.Lowering.Instr.AnnouncedRun", "AMDGPU.Lowering.Instr.ArithmeticRows",
    "AMDGPU.Lowering.Instr.ArriveRow", "AMDGPU.Lowering.Instr.AsyncCopy",
    "AMDGPU.Lowering.Instr.BarRow", "AMDGPU.Lowering.Instr.BitRows", "AMDGPU.Lowering.Instr.Bulk",
    "AMDGPU.Lowering.Instr.ByteFloat", "AMDGPU.Lowering.Instr.ClusterRows",
    "AMDGPU.Lowering.Instr.ClusterSync", "AMDGPU.Lowering.Instr.Collective",
    "AMDGPU.Lowering.Instr.ControlRows", "AMDGPU.Lowering.Instr.ConversionRows",
    "AMDGPU.Lowering.Instr.ConvertCell", "AMDGPU.Lowering.Instr.ConvertFloat",
    "AMDGPU.Lowering.Instr.ConvertFloatSpec", "AMDGPU.Lowering.Instr.ConvertOnce",
    "AMDGPU.Lowering.Instr.ConvertSat", "AMDGPU.Lowering.Instr.Copy",
    "AMDGPU.Lowering.Instr.CopyGroups", "AMDGPU.Lowering.Instr.CountBarrier",
    "AMDGPU.Lowering.Instr.CountBarrierSpec", "AMDGPU.Lowering.Instr.CountRun",
    "AMDGPU.Lowering.Instr.CountRunSpec", "AMDGPU.Lowering.Instr.CrossGroup",
    "AMDGPU.Lowering.Instr.Diverge", "AMDGPU.Lowering.Instr.Divide",
    "AMDGPU.Lowering.Instr.DivideDouble", "AMDGPU.Lowering.Instr.DivideFloat",
    "AMDGPU.Lowering.Instr.Double", "AMDGPU.Lowering.Instr.DoubleIntegers",
    "AMDGPU.Lowering.Instr.DoubleOrder", "AMDGPU.Lowering.Instr.DoubleRows",
    "AMDGPU.Lowering.Instr.ElementArithmetic", "AMDGPU.Lowering.Instr.ElementRows",
    "AMDGPU.Lowering.Instr.Encodable", "AMDGPU.Lowering.Instr.ExactDivide",
    "AMDGPU.Lowering.Instr.ExactDivideRow", "AMDGPU.Lowering.Instr.ExactValue",
    "AMDGPU.Lowering.Instr.FairRow", "AMDGPU.Lowering.Instr.FieldRows",
    "AMDGPU.Lowering.Instr.FloatRows", "AMDGPU.Lowering.Instr.Gather",
    "AMDGPU.Lowering.Instr.GroupProduct", "AMDGPU.Lowering.Instr.GroupValue",
    "AMDGPU.Lowering.Instr.Groups", "AMDGPU.Lowering.Instr.GuardLoop",
    "AMDGPU.Lowering.Instr.Half", "AMDGPU.Lowering.Instr.HalfOrder", "AMDGPU.Lowering.Instr.Ideal",
    "AMDGPU.Lowering.Instr.Integer", "AMDGPU.Lowering.Instr.LaneSteps",
    "AMDGPU.Lowering.Instr.LaunchRows", "AMDGPU.Lowering.Instr.Layout",
    "AMDGPU.Lowering.Instr.MagnitudeRows", "AMDGPU.Lowering.Instr.MathNear",
    "AMDGPU.Lowering.Instr.MathRows", "AMDGPU.Lowering.Instr.MathRowsSpec",
    "AMDGPU.Lowering.Instr.MatrixOrder", "AMDGPU.Lowering.Instr.MatrixOrderSpec",
    "AMDGPU.Lowering.Instr.MatrixRows", "AMDGPU.Lowering.Instr.Max3Rows",
    "AMDGPU.Lowering.Instr.Memory", "AMDGPU.Lowering.Instr.MemoryRows",
    "AMDGPU.Lowering.Instr.MixedFma", "AMDGPU.Lowering.Instr.Move",
    "AMDGPU.Lowering.Instr.NamedBarrier", "AMDGPU.Lowering.Instr.NamedBarrierSpec",
    "AMDGPU.Lowering.Instr.Narrow", "AMDGPU.Lowering.Instr.OcpBytes",
    "AMDGPU.Lowering.Instr.OnceRows", "AMDGPU.Lowering.Instr.OnceSides",
    "AMDGPU.Lowering.Instr.OnceValue", "AMDGPU.Lowering.Instr.Ops",
    "AMDGPU.Lowering.Instr.OpsProof", "AMDGPU.Lowering.Instr.PairMath",
    "AMDGPU.Lowering.Instr.PairMathSpec", "AMDGPU.Lowering.Instr.PairRows",
    "AMDGPU.Lowering.Instr.Phase", "AMDGPU.Lowering.Instr.Poll",
    "AMDGPU.Lowering.Instr.PredicateRows", "AMDGPU.Lowering.Instr.Product",
    "AMDGPU.Lowering.Instr.ProductRows", "AMDGPU.Lowering.Instr.Quad",
    "AMDGPU.Lowering.Instr.QuadBitRows", "AMDGPU.Lowering.Instr.QuadBits",
    "AMDGPU.Lowering.Instr.QuadFloat", "AMDGPU.Lowering.Instr.QuadHigh",
    "AMDGPU.Lowering.Instr.QuadInteger", "AMDGPU.Lowering.Instr.ReduceFloatRows",
    "AMDGPU.Lowering.Instr.Rendezvous", "AMDGPU.Lowering.Instr.ReturnRow",
    "AMDGPU.Lowering.Instr.Round", "AMDGPU.Lowering.Instr.RoundCell",
    "AMDGPU.Lowering.Instr.RoundFacts", "AMDGPU.Lowering.Instr.RoundOnce",
    "AMDGPU.Lowering.Instr.ScanRows", "AMDGPU.Lowering.Instr.Sequence",
    "AMDGPU.Lowering.Instr.SharedPoll", "AMDGPU.Lowering.Instr.SharedPollSpec",
    "AMDGPU.Lowering.Instr.ShiftRows", "AMDGPU.Lowering.Instr.ShuffleRows",
    "AMDGPU.Lowering.Instr.SiteRows", "AMDGPU.Lowering.Instr.Sites",
    "AMDGPU.Lowering.Instr.Spaced", "AMDGPU.Lowering.Instr.SpacedMemory",
    "AMDGPU.Lowering.Instr.Stages", "AMDGPU.Lowering.Instr.Straight",
    "AMDGPU.Lowering.Instr.SumSide", "AMDGPU.Lowering.Instr.SwapField",
    "AMDGPU.Lowering.Instr.SwapLoop", "AMDGPU.Lowering.Instr.Sync",
    "AMDGPU.Lowering.Instr.SyncRow", "AMDGPU.Lowering.Instr.TensorReduce",
    "AMDGPU.Lowering.Instr.TensorRow", "AMDGPU.Lowering.Instr.TileMove",
    "AMDGPU.Lowering.Instr.Transfer", "AMDGPU.Lowering.Instr.TransferArrive",
    "AMDGPU.Lowering.Instr.TransferArriveSpec", "AMDGPU.Lowering.Instr.UnaryRows",
    "AMDGPU.Lowering.Instr.VoteRows", "AMDGPU.Lowering.Instr.Walk",
    "AMDGPU.Lowering.Instr.WarpBarrier", "AMDGPU.Lowering.Instr.WarpProduct",
    "AMDGPU.Lowering.Instr.WarpProductHalf", "AMDGPU.Lowering.Instr.WarpWords",
    "AMDGPU.Lowering.Instr.WideAtom", "AMDGPU.Lowering.Instr.WideReduce", "AMDGPU.Lowering.Launch",
    "AMDGPU.Lowering.Lower", "AMDGPU.Lowering.LoweredSimp", "AMDGPU.Lowering.LoweredSpec",
    "AMDGPU.Lowering.MemSpec", "AMDGPU.Lowering.Unsupported", "AMDGPU.Reconstruct.BarrierMemory",
    "AMDGPU.Reconstruct.BarrierMemorySpec", "AMDGPU.Reconstruct.Certified",
    "AMDGPU.Reconstruct.Commute", "AMDGPU.Reconstruct.CountRunEnds",
    "AMDGPU.Reconstruct.CountRunEndsSpec", "AMDGPU.Reconstruct.Frame", "AMDGPU.Reconstruct.Loads",
    "AMDGPU.Reconstruct.NoincArriveEnds", "AMDGPU.Reconstruct.NoincArriveEndsSpec",
    "AMDGPU.Reconstruct.NumberedRun", "AMDGPU.Reconstruct.NumberedRunEnds",
    "AMDGPU.Reconstruct.NumberedRunEndsSpec", "AMDGPU.Reconstruct.NumberedRunSpec",
    "AMDGPU.Reconstruct.Numerics.Aligned", "AMDGPU.Reconstruct.Numerics.Approximate",
    "AMDGPU.Reconstruct.Numerics.BwdPreprocessDot", "AMDGPU.Reconstruct.Numerics.Division",
    "AMDGPU.Reconstruct.Numerics.DivisionCode", "AMDGPU.Reconstruct.Numerics.DotProduct",
    "AMDGPU.Reconstruct.Numerics.Dyadic", "AMDGPU.Reconstruct.Numerics.Exponential",
    "AMDGPU.Reconstruct.Numerics.Fold", "AMDGPU.Reconstruct.Numerics.Gemm",
    "AMDGPU.Reconstruct.Numerics.Perturbation", "AMDGPU.Reconstruct.Numerics.SignCopy",
    "AMDGPU.Reconstruct.Numerics.StandardModel", "AMDGPU.Reconstruct.Numerics.TargetFormats",
    "AMDGPU.Reconstruct.Numerics.TensorCore", "AMDGPU.Reconstruct.Numerics.Widening",
    "AMDGPU.Reconstruct.PlainCode", "AMDGPU.Reconstruct.Plan", "AMDGPU.Reconstruct.Refute",
    "AMDGPU.Reconstruct.Run", "AMDGPU.Reconstruct.Schedule", "AMDGPU.Reconstruct.Sequential",
    "AMDGPU.Reconstruct.Sound", "AMDGPU.Reconstruct.Spacing", "AMDGPU.Reconstruct.StraightLine",
    "AMDGPU.Reconstruct.StraightLineMemory", "AMDGPU.Reconstruct.StraightLineTrace",
    "AMDGPU.Reconstruct.StraightLineValue", "AMDGPU.Reconstruct.Sums", "AMDGPU.Reconstruct.Waits",
    "AMDGPU.Semantics", "Spec"]

/-- None of them brings a PTX module or an SMT solver, also not through another module. -/
def UmbrellasNeutral : Prop :=
  ∀ root ∈ ["PtxSem", "PtxSemSemantics", "Frontend", "Reconstruct", "ProofCore", "Check", "Smt",
      "Auto", "cvc5"],
    root ∉ (imported_roots%)

end AMDGPU.Frontend
