import AMDGPU.Lowering.Shared.TensorSpec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace AMDGPU.Shared

open Spec Spec.Tensor

theorem call_syntax_expected : CallSyntaxExpected := fun _ _ _ => ⟨rfl, rfl⟩

theorem complement_expected : ComplementExpected := fun _ _ _ => rfl

theorem spec_defaults_expected : SpecDefaultsExpected :=
  fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => rfl, rfl, rfl⟩

theorem spec_fields_expected : SpecFieldsExpected := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem indexing_expected : IndexingExpected := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem nan_to_num_expected : NanToNumExpected := by
  intro α m n x v i j
  constructor
  · intro bottom
    simp [nan_to_num, bottom]
  · intro a value
    simp [nan_to_num, value]

theorem memo_expected : MemoExpected := fun _ _ _ => ⟨rfl, rfl⟩

theorem optional_expected : OptionalExpected := by
  intro α p _ a
  simp

theorem matmul_expected : MatmulExpected := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem transpose_expected : TransposeExpected := fun _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem inverse_expected : InverseExpected := by
  intro n x regular i j
  have unit : IsUnit (Matrix.of x).det := isUnit_iff_ne_zero.mpr regular
  constructor
  · have := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of x) unit) i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  · have := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of x) unit) i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this

theorem matmul_rejects_transposed : MatmulRejectsTransposed := by
  refine ⟨![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]], fun same => ?_⟩
  have entry := congrFun (congrFun same 0) 1
  rw [(matmul_expected 2 2 2 0 0 0 _ _ 0 0).2.2.2.1, (matmul_expected 2 2 2 0 0 0 _ _ 0 0).2.2.2.1]
    at entry
  simp [mT, MT.mT, Fin.sum_univ_two] at entry

theorem philox_expected : PhiloxExpected := by
  unfold PhiloxExpected
  decide +kernel

theorem philox_zero_rounds : PhiloxZeroRounds := fun _ _ => rfl

end AMDGPU.Shared
