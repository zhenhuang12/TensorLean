import AMDGPU.Reconstruct.PipelineRowsSpec
import AMDGPU.Reconstruct.PipelineTiles
import AMDGPU.Reconstruct.StreamKernels

/-! Proofs of the statements in `PipelineRowsSpec`. -/

namespace AMDGPU.Pipeline

theorem pipeline_row {ι : Type} [Fintype ι] [DecidableEq ι] {S : Streams ι} (valid : S.Valid) : PipelineRow S := by
  obtain ⟨rank, ordered⟩ := streams_expected ι S valid
  have scheduled := rings_expected ι S.program rank ordered
  obtain ⟨open_, ends⟩ := finishes_expected ι S.program.model S.program.plan scheduled
  exact ⟨scheduled, open_, ends, ⟨rank, ordered⟩, tiles_pass_expected ι S valid, tiles_run_expected ι S⟩

theorem fwd_pipe2_d_expected : FwdPipe2DExpected := fun P C T N hP hC hN =>
  ⟨pipeline_row (kernels_expected.1 P C T N hP hC).1, (kernels_expected.1 P C T N hP hC).2 hN⟩

theorem mqa_pipe_model_expected : MqaPipeModelExpected := fun G C T change hG hC =>
  ⟨pipeline_row (kernels_expected.2.1 G C T change hG hC).1, (kernels_expected.2.1 G C T change hG hC).2⟩

theorem mqa2_loop_model_expected : Mqa2LoopModelExpected :=
  ⟨fun C N K hC => ⟨pipeline_row (kernels_expected.2.2 C N K hC).1, (kernels_expected.2.2 C N K hC).2⟩, nest_expected⟩

end AMDGPU.Pipeline
