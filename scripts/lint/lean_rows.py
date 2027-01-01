"""The reviewed statements about the Lean modules and the specifications of PTX."""

# PTX module: the statements about its AMD counterpart, by the module that defines them.
LEAN_ROWS = {
    "lean/Frontend/Lex.lean": {
        "AMDGPU/Frontend/LexSpec.lean": (
            "Frontend.FieldExpected",
            "Frontend.ReadExpected",
            "Frontend.ListsExpected",
            "Frontend.SliceExpected",
            "Frontend.PatchExpected",
            "Frontend.CapturedFilesExpected",
            "Frontend.WrongFilesExpected",
        ),
        "AMDGPU/Frontend/LexFormsSpec.lean": (
            "Frontend.HeaderExpected",
            "Frontend.SectionCheckExpected",
            "Frontend.SectionFormsExpected",
            "Frontend.SegmentFormsExpected",
        ),
        "AMDGPU/Frontend/LineProgramSpec.lean": (
            "Frontend.LineProgramExpected",
            "Frontend.LineTableExpected",
            "Frontend.AttributeFormsExpected",
            "Frontend.UnitExpected",
        ),
        "AMDGPU/Frontend/LineInfoSpec.lean": (
            "Frontend.RangesExpected",
            "Frontend.LocationExpected",
            "Frontend.SitesExpected",
            "Frontend.WordsAtLineExpected",
            "Frontend.CapturedLinesExpected",
            "Frontend.CapturedCallsExpected",
            "Frontend.WrongLinesExpected",
        ),
        "AMDGPU/Frontend/ContainerSpec.lean": (
            "Frontend.WrongSectionsExpected",
            "Frontend.UnsupportedSectionsExpected",
            "Frontend.WrongSegmentsExpected",
            "Frontend.WrongDynamicExpected",
            "Frontend.WrongSymbolsExpected",
            "Frontend.WrongStaticExpected",
        ),
    },
    "lean/Frontend/Env.lean": {
        "AMDGPU/Frontend/EnvSpec.lean": (
            "Frontend.SymbolExpected",
            "Frontend.SymbolMessagesExpected",
            "Frontend.TargetsExpected",
            "Frontend.TargetMessagesExpected",
            "Frontend.EntryMessagesExpected",
            "Frontend.RegisterMessagesExpected",
            "Frontend.NamedReadsExpected",
            "Frontend.NamedWritesExpected",
            "Frontend.NamedMemoryExpected",
            "Frontend.ArgumentExpected",
            "Frontend.ArgumentMessagesExpected",
            "Frontend.CapturedBranchesExpected",
            "Frontend.WrongBranchesExpected",
            "Frontend.WrongArgumentsExpected",
        ),
        "AMDGPU/Frontend/DescriptorSpec.lean": (
            "Frontend.RegistersExpected",
            "Frontend.SpecialRegistersExpected",
            "Frontend.WrongRegistersExpected",
        ),
        "AMDGPU/Frontend/ContainerSpec.lean": (
            "Frontend.TwoKernelContainersExpected",
            "Frontend.WrongPairsExpected",
        ),
    },
    "lean/Frontend/AssertedPtx.lean": {
        "AMDGPU/Frontend/AssertedSourceSpec.lean": (
            "Frontend.RecoverExpected",
            "Frontend.MarksExpected",
            "Frontend.RecoverCompleteExpected",
            "Frontend.PlainExpected",
            "Frontend.SourceLineExpected",
            "Frontend.ExampleLinesExpected",
            "Frontend.WrongRecoversExpected",
            "Frontend.WrongCopiesExpected",
        ),
    },
    "lean/PtxSem/Semantics/Structured/Syntax.lean": {
        "AMDGPU/Reconstruct/RunSpec.lean": (
            "Plan.ConditionalExpected",
            "Plan.LoopExpected",
            "Plan.CountedLoopExpected",
        ),
    },
    "lean/Reconstruct/DlfDrf/BarSyncLoopDrf.lean": {
        "AMDGPU/Reconstruct/WalkSpec.lean": (
            "Timeline.WalkExpected",
            "Timeline.FlowExpected",
            "Timeline.FlowsExpected",
        ),
        "AMDGPU/Reconstruct/CrossingSpec.lean": (
            "Timeline.CrossedExpected",
            "Timeline.OlderExpected",
            "Timeline.CarriesExpected",
            "Timeline.EventsExpected",
        ),
        "AMDGPU/Reconstruct/LoopedLdsSpec.lean": ("Timeline.LoopedExpected",),
        "AMDGPU/Reconstruct/BarrierLoopsSpec.lean": ("Timeline.LoopsExpected",),
        "AMDGPU/Reconstruct/WalkCasesSpec.lean": (
            "Timeline.Turns.TurnsExpected",
            "Timeline.Turns.TurnsCheckedExpected",
        ),
    },
    "lean/Reconstruct/DlfDrf/MbarSyncReplay.lean": {
        "AMDGPU/Reconstruct/SeparationSpec.lean": (
            "Separation.RunsExpected",
            "Separation.DecisionExpected",
        ),
        "AMDGPU/Reconstruct/LoopedGlobalSpec.lean": (
            "Timeline.PassesExpected",
            "Timeline.LoopedGlobalExpected",
        ),
        "AMDGPU/Reconstruct/LoopedGlobalCasesSpec.lean": (
            "Timeline.Rows.RowsExpected",
            "Timeline.Rows.RowsCheckedExpected",
        ),
    },
    "lean/Reconstruct/DlfDrf/TileModeDrf.lean": {
        "AMDGPU/Reconstruct/SeparationSpec.lean": (
            "Separation.RegionsExpected",
            "Separation.CheckExpected",
            "Separation.RoutesExpected",
            "Separation.DecisionExpected",
            "Separation.LaunchUniformExpected",
            "Separation.RunsExpected",
        ),
        "AMDGPU/Reconstruct/LoopedGlobalSpec.lean": ("Timeline.LoopedGlobalExpected",),
    },
}

# PTX specification: the namespace of its registered theorems, the module that defines the statements, and the statements.
SPEC_ROWS = {
    "specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/common/types.lean": (
        "GemmTypes",
        "AMDGPU/Shared/KernelGemmSpec.lean",
        (
            "Gemm.GemmTypeExpected",
            "Gemm.GemmExpected",
            "Gemm.WrittenExpected",
            "Gemm.StoredExpected",
            "Gemm.GroupStartExpected",
            "Gemm.ValidExpected",
            "Gemm.WithinExpected",
            "Gemm.MagnitudesExpected",
            "Gemm.IfAccumExpected",
        ),
    ),
    "specs/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/epilogue/operators.lean": (
        "Epilogue",
        "AMDGPU/Shared/KernelGemmSpec.lean",
        ("Gemm.EpilogueExpected", "Gemm.Sm100OperandsExpected"),
    ),
}
