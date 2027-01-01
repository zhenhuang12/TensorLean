import AMDGPU.Reconstruct.PipelineRowsSpec
import AMDGPU.Reconstruct.PipelineTiles
import AMDGPU.Reconstruct.StreamKernels

/-! Proofs of the statements in `PipelineRowsSpec`. -/

namespace AMDGPU.Pipeline

theorem pipeline_row {ι : Type} [Fintype ι] [DecidableEq ι] {S : Streams ι} (valid : S.Valid) : PipelineRow S := by
  obtain ⟨rank, ordered⟩ := streams_expected ι S valid
  have scheduled := rings_expected ι S.program rank ordered
  obtain ⟨open_, ends⟩ := finishes_expected ι S.program.model S.program.plan scheduled
  exact ⟨scheduled, Rings.rings_numbered_expected ι S.program rank ordered, open_, fun run n => bounded_expected ι S.program.model run n, ends, ⟨rank, ordered⟩,
    tiles_pass_expected ι S valid, tiles_run_expected ι S⟩

theorem fwd_pipe2_d_expected : FwdPipe2DExpected := fun P C T N hP hC hN =>
  ⟨pipeline_row (kernels_expected.1 P C T N hP hC).1, (kernels_expected.1 P C T N hP hC).2 hN⟩

theorem mqa_pipe_model_expected : MqaPipeModelExpected := fun G C T change hG hC =>
  ⟨pipeline_row (kernels_expected.2.1 G C T change hG hC).1, (kernels_expected.2.1 G C T change hG hC).2.1, (kernels_expected.2.1 G C T change hG hC).2.2,
    fun first s _ => by
      refine Nat.lt_of_lt_of_le ?_ (Nat.count_monotone _ (Nat.succ_le_succ (Nat.zero_le s)))
      rw [Nat.count_succ, Nat.count_zero, ite_eq_left first]; exact Nat.one_pos⟩

theorem mqa2_loop_model_expected : Mqa2LoopModelExpected :=
  ⟨fun C N K hC => ⟨pipeline_row (kernels_expected.2.2 C N K hC).1, (kernels_expected.2.2 C N K hC).2⟩, nest_expected⟩

theorem same_size {A B : Type} [Fintype A] [Fintype B] (same : Fintype.card A = Fintype.card B) : Nonempty (A ≃ B) := ⟨Fintype.equivOfCardEq same⟩

theorem fwd_pipe2_d_delivers_expected : FwdPipe2DDeliversExpected := by
  refine ⟨same_size (by decide), fun T N parts P some_ small few room site content => ?_⟩
  have card : Fintype.card (Fin 2 ⊕ Fin 2 × Fin 2) = 6 := by decide
  obtain ⟨valid, totals⟩ := kernels_expected.1 2 2 T N (by decide) (by decide)
  refine delivers_expected _ _ valid 6 site parts 2 (T * N) P 512 0 content (by rw [card]; decide) (fun r ring => ⟨?_, ?_, small r ring⟩) (by decide) (by decide) (show 4 * (3 * max 6 2 ^ 2 + 3 * 2 + 1) ≤ 512 by decide)
    (by rw [card]; change 512 + 256 * (6 * 2 * 6 * P) ≤ 2 ^ 32; omega) (by rw [card]; change 0 + 256 * (6 * (T * N) * 6 * 7 * P) ≤ 2 ^ 64; rw [show 6 * (T * N) * 6 * 7 * P = 252 * (T * N * P) by ring]; omega)
  · unfold hopper; dsimp only; split <;> decide
  · have row := congrArg (·[r]?) (totals some_)
    change r < 6 at ring
    have least : T ≤ T * N := Nat.le_mul_of_pos_right T some_
    have less : T * (N - 1) ≤ T * N := Nat.mul_le_mul_left T (Nat.sub_le N 1)
    interval_cases r <;> simp at row <;> omega

theorem mqa_pipe_model_delivers_expected : MqaPipeModelDeliversExpected := by
  refine ⟨same_size (by decide), fun T change parts P small few room site content => ?_⟩
  have card : Fintype.card (Fin 4 ⊕ Fin 4 × Fin 2) = 12 := by decide
  obtain ⟨valid, first, others⟩ := kernels_expected.2.1 4 2 T change (by decide) (by decide)
  refine delivers_expected _ _ valid 12 site parts 3 T P 512 0 content (by rw [card]; decide) (fun r ring => ⟨le_rfl, ?_, small r ring⟩) (by decide) (by decide) (show 4 * (3 * max 5 3 ^ 2 + 3 * 0 + 1) ≤ 512 by decide)
    (by rw [card]; change 512 + 256 * (5 * 3 * 12 * P) ≤ 2 ^ 32; omega) (by rw [card]; change 0 + 256 * (5 * T * 12 * 13 * P) ≤ 2 ^ 64; rw [show 5 * T * 12 * 13 * P = 780 * (T * P) by ring]; omega)
  cases r with
  | zero => rw [first]; exact Nat.count_le _
  | succ r => exact (others r).le

theorem mqa2_loop_model_delivers_expected : Mqa2LoopModelDeliversExpected := by
  refine ⟨same_size (by decide), fun N K M parts P queries_ blocks small few room site content => ?_⟩
  have card : Fintype.card (Option (Fin 2)) = 3 := by decide
  obtain ⟨valid, first, second⟩ := kernels_expected.2.2 2 N K (by decide)
  refine delivers_expected _ _ valid 3 site parts 3 M P 256 0 content (by rw [card]; decide) (fun r ring => ⟨le_rfl, ?_, small r ring⟩) (by decide) (by decide) (show 4 * (3 * max 2 3 ^ 2 + 3 * 0 + 1) ≤ 256 by decide)
    (by rw [card]; change 256 + 256 * (2 * 3 * 3 * P) ≤ 2 ^ 32; omega) (by rw [card]; change 0 + 256 * (2 * M * 3 * 4 * P) ≤ 2 ^ 64; rw [show 2 * M * 3 * 4 * P = 24 * (M * P) by ring]; omega)
  change r < 2 at ring
  interval_cases r
  · exact first.le.trans queries_
  · exact second.le.trans blocks

end AMDGPU.Pipeline
