import AMDGPU.Lowering.Contract.LoweredSimp
import AMDGPU.OfficialLayouts.DotDoOSpec

namespace AMDGPU.OfficialLayouts

open AMDGPU.Lowering AMDGPU.Lowering.Contract Spec Spec.Numerics
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-- What `amd_lowered_simp` leaves of a stored real is `StoredReal`. -/
theorem storedReal_iff (format : FloatFormat) (bytes : ℕ) (memory : Memory) {address place : ℤ}
    (same : address = place) (x : ℝ) :
    (0 ≤ address ∧ ∃ value, floatValue format (loadNat memory address.toNat bytes) = some value ∧
      value.cast = ExtReal.ofReal x) ↔ StoredReal format bytes memory place x := by
  subst same
  rw [stored_real, StoredReal]

namespace DotDoO

theorem tileRow_cast (i d : ℕ) : (tileRow i d : ℤ) =
    (i : ℤ).tdiv 64 * 64 + (((i : ℤ).tmod 64).tdiv 16).tmod 2 +
      2 * ((d : ℤ).tdiv 8).tmod (Int.tdiv 8 2) + 8 * (d : ℤ).tmod 2 +
      16 * (((i : ℤ).tmod 64).tdiv 8).tmod 2 + 32 * ((i : ℤ).tmod 64).tdiv (16 * 2) := by
  simp only [tileRow, Nat.cast_add, Nat.cast_mul, Int.ofNat_tdiv, Int.ofNat_tmod, Nat.cast_ofNat]
  rfl

theorem tileColumn_cast (i d : ℕ) : (tileColumn i d : ℤ) =
    4 * ((i : ℤ).tmod 64).tmod 8 + ((d : ℤ).tdiv 2).tmod 4 +
      32 * (d : ℤ).tdiv (8 * Int.tdiv 8 2) := by
  simp only [tileColumn, Nat.cast_add, Nat.cast_mul, Int.ofNat_tdiv, Int.ofNat_tmod,
    Nat.cast_ofNat]
  rfl

set_option maxHeartbeats 1000000 in
theorem batched_exit_expected : BatchedExitExpected := by
  intro B H D rows L memory state input padded heads width
  amd_lowered_simp [flash_bwd_dot_do_o_kernel_spec, batched, shared, dqAccumRow, dqAccumCol]
  refine and_congr (forall_congr' fun b => forall_congr' fun h => forall_congr' fun i => ?_)
    (forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_)
  · exact storedReal_iff _ _ _ (by simp only [pointer, padded, heads, arg32]; push_cast; ring) _
  · refine storedReal_iff _ _ _ ?_ _
    rw [tileRow_cast, tileColumn_cast]
    simp only [pointer, padded, heads, width, arg32]
    push_cast
    ring

theorem firstRow_eq (L : Dispatch) (memory : Memory) (b : ℕ) :
    loadInt memory ((loadNat L.kernarg 112 8 : ℤ) + (b : ℤ) * ((4 : ℕ) : ℤ)).toNat .w32 true =
      firstRow L memory b := by
  unfold firstRow
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem varlen_exit_expected : VarlenExitExpected := by
  intro B H D rows L memory state input heads width padded given
  have given : ¬(loadNat L.kernarg 112 8 : ℤ) = 0 := given
  amd_lowered_simp [flash_bwd_dot_do_o_kernel_spec, varlen, shared, dqAccumRow, dqAccumCol]
  simp only [given, not_false_eq_true, true_implies, false_implies, true_and, firstRow_eq]
  refine and_congr (forall_congr' fun b => forall_congr' fun h => forall_congr' fun i => ?_)
    (forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_)
  · exact storedReal_iff _ _ _ (by simp only [pointer, padded, arg32]; push_cast; ring) _
  · refine storedReal_iff _ _ _ ?_ _
    rw [tileRow_cast, tileColumn_cast]
    simp only [pointer, heads, width, arg32]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
theorem batched_launch_expected : BatchedLaunchExpected := by
  intro B H D rows L memory state input padded heads channels width length strides
  amd_lowered_simp [flash_bwd_dot_do_o_kernel_spec, batched, shared, dqAccumRow, dqAccumCol]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl (and_congr ?_
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_)))))))))))))))))
  · refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_
    exact storedReal_iff _ _ _ (by simp only [pointer, arg64]; push_cast; ring) _
  · refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_
    exact storedReal_iff _ _ _ (by simp only [pointer, arg64]; push_cast; ring) _
  · cases input.Clear_dQaccum <;> simp
  · simp only [width, channels, arg32]
    split_ifs with small <;> simp [small]
  · simp only [pointer, padded, heads, width, arg32]
    norm_num
    constructor <;> intro below <;> linarith
  · simp only [strides, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, arg64]
  · simp only [strides, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, arg64]
  · exact stored_real _ _
  · simp only [length, heads, arg32]
    rw [show ∀ rows : ℤ, rows + 64 - 1 = rows + 63 by intro; ring]
  · simp only [channels, arg32]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro large <;> omega
  · constructor <;> rintro ⟨x, y, z⟩ <;> omega
  · refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_
    refine storedReal_iff _ _ _ ?_ _
    rw [tileRow_cast, tileColumn_cast]
    simp only [pointer, padded, heads, width, arg32]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
theorem varlen_launch_expected : VarlenLaunchExpected := by
  intro B H D rows L memory state input first batch heads channels width length total last strides given
  have given : ¬(loadNat L.kernarg 112 8 : ℤ) = 0 := given
  amd_lowered_simp [flash_bwd_dot_do_o_kernel_spec, varlen, shared, dqAccumRow, dqAccumCol]
  simp only [given, not_false_eq_true, true_implies, false_implies, true_and, firstRow_eq]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl (and_congr ?_
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_
    (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))))))))))))))))
  · refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_
    exact storedReal_iff _ _ _ (by simp only [first, pointer, arg64]; push_cast; ring) _
  · refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_
    exact storedReal_iff _ _ _ (by simp only [first, pointer, arg64]; push_cast; ring) _
  · cases input.Clear_dQaccum <;> simp
  · simp only [width, channels, arg32]
    split_ifs with small <;> simp [small]
  · have place : (loadNat L.kernarg 112 8 : ℤ) + loadInt L.kernarg 36 .w32 true * ((4 : ℕ) : ℤ) = last := by
      simp only [last, batch, pointer, arg32]; push_cast; ring
    rw [place, not_lt]
    exact and_congr_right fun inside => by simp only [inside, true_implies]; rfl
  · simp only [last, batch, pointer, arg32]
    norm_num
    constructor <;> intro below <;> linarith
  · simp only [pointer, total, batch, heads, width, arg32]
    norm_num
    constructor <;> intro below <;> linarith
  · simp only [strides, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, arg64]
  · simp only [strides, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, arg64]
  · exact stored_real _ _
  · simp only [length, batch, heads, arg32]
    rw [show ∀ rows : ℤ, rows + 64 - 1 = rows + 63 by intro; ring]
  · simp only [channels, arg32]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro large <;> omega
  · constructor <;> rintro ⟨x, y, z⟩ <;> omega
  · refine forall_congr' fun b => forall_congr' fun i => forall_congr' fun h => forall_congr' fun d => ?_
    refine storedReal_iff _ _ _ ?_ _
    rw [tileRow_cast, tileColumn_cast]
    simp only [first, pointer, heads, width, arg32]
    push_cast
    ring

end DotDoO
end AMDGPU.OfficialLayouts
