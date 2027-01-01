"""The reviewed statements of the Lean modules that have their own AMD counterpart."""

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
    "lean/Reconstruct/GridBridge.lean": {
        "AMDGPU/Reconstruct/FrameSpec.lean": (
            "Machine.PostExpected",
            "Machine.FrameExpected",
            "Machine.ChangedExpected",
            "Machine.FinalUniqueExpected",
        ),
        "AMDGPU/Symbolic/Contracts/GridSoundValSpec.lean": (
            "Symbolic.Contracts.GridExpected",
            "Symbolic.Contracts.ComposedGridExpected",
        ),
        "AMDGPU/Reconstruct/SummarySpec.lean": (
            "Summary.SummaryExpected",
            "Summary.ElementExpected",
        ),
        "AMDGPU/Reconstruct/FlowGridSpec.lean": (
            "Timeline.PathsGridExpected",
            "Timeline.PathsMeetsExpected",
            "Timeline.FlowGridExpected",
            "Timeline.FlowMeetsExpected",
            "Timeline.ContentExpected",
            "Timeline.LeavesExpected",
            "Timeline.LdsLeavesExpected",
            "Timeline.PathStoresExpected",
        ),
        "AMDGPU/Reconstruct/LoopedGridCasesSpec.lean": (
            "Timeline.Rows.RowsGridExpected",
            "Timeline.Rows.WholeCheckedExpected",
        ),
    },
    "lean/Reconstruct/Summary.lean": {
        "AMDGPU/Reconstruct/SummarySpec.lean": (
            "Summary.SummaryExpected",
            "Summary.WritesExpected",
            "Summary.FinalMemoryExpected",
            "Summary.ElementExpected",
        ),
        "AMDGPU/Reconstruct/FlowGridSpec.lean": (
            "Timeline.PathStoresExpected",
            "Timeline.LeavesExpected",
            "Timeline.PathsMeetsExpected",
        ),
        "AMDGPU/Reconstruct/SeparationSpec.lean": ("Separation.RunElementExpected",),
        "AMDGPU/Reconstruct/LoopedGridCasesSpec.lean": (
            "Timeline.Rows.RowsGridExpected",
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
    "lean/Reconstruct/DlfDrf/NestedBarLoopDrf.lean": {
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
        "AMDGPU/Reconstruct/WalkCasesSpec.lean": (
            "Timeline.Inner.InnerExpected",
            "Timeline.Inner.InnerCheckedExpected",
        ),
        "AMDGPU/Reconstruct/CarrySpec.lean": ("Plan.CarryRaceExpected",),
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
    "lean/Reconstruct/DlfDrf/PipeDlf.lean": {
        "AMDGPU/Reconstruct/PipelineGearSpec.lean": (
            "Pipeline.TrainExpected",
            "Pipeline.TrainFinishesExpected",
            "Pipeline.TrainCasesExpected",
            "Pipeline.GearedExpected",
            "Pipeline.GearedEndsExpected",
            "Pipeline.GearedCasesExpected",
        ),
        "AMDGPU/Reconstruct/PipelineBytesSpec.lean": (
            "Pipeline.BytesExpected",
            "Pipeline.SpreadExpected",
            "Pipeline.BytesCasesExpected",
        ),
        "AMDGPU/Reconstruct/PipelinePeriodSpec.lean": ("Pipeline.PeriodExpected",),
        "AMDGPU/Reconstruct/PipelineCheckSpec.lean": ("Pipeline.ListingExpected",),
        "AMDGPU/Reconstruct/PipelineSpec.lean": (
            "Pipeline.FinishesExpected",
            "Pipeline.CircularExpected",
            "Pipeline.LappingExpected",
        ),
        "AMDGPU/Semantics/MachineSpec.lean": (
            "Machine.NoStuckExpected",
            "Machine.TerminationExpected",
        ),
    },
    "lean/Reconstruct/DlfDrf/MqaPipe.lean": {
        "AMDGPU/Reconstruct/PipelineLoopSpec.lean": (
            "Pipeline.RoutineExpected",
            "Pipeline.RoutineEndsExpected",
            "Pipeline.OneWriterExpected",
            "Pipeline.RingLoopExpected",
        ),
        "AMDGPU/Reconstruct/PipelineSpec.lean": ("Pipeline.TransportExpected",),
    },
    "lean/Reconstruct/DlfDrf/FwdPipe2D.lean": {
        "AMDGPU/Reconstruct/PipelineRowsSpec.lean": ("Pipeline.FwdPipe2DExpected",),
    },
    "lean/Reconstruct/DlfDrf/MqaPipeModel.lean": {
        "AMDGPU/Reconstruct/PipelineRowsSpec.lean": ("Pipeline.MqaPipeModelExpected",),
    },
    "lean/Reconstruct/DlfDrf/Mqa2LoopModel.lean": {
        "AMDGPU/Reconstruct/PipelineRowsSpec.lean": ("Pipeline.Mqa2LoopModelExpected",),
        "AMDGPU/Reconstruct/StreamsSpec.lean": ("Pipeline.NestExpected",),
    },
}
