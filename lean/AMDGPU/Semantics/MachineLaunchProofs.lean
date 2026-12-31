import AMDGPU.Semantics.MachineLaunchSpec
import Mathlib.Tactic.Ring

/-! Proofs of the expected initial state. -/

namespace AMDGPU.Dispatch

theorem position_expected : PositionExpected := by
  rintro ⟨a, b, c⟩
  constructor
  · intro k small
    simp only [Dim3.size] at small
    have posA : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at small)
    have posB : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at small)
    refine ⟨⟨Nat.mod_lt _ posA, Nat.mod_lt _ posB, ?_⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul small
    · simp only [Dim3.index, Dim3.position, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp only at hx hy hz
    have inner : y + b * z < b * c := by
      calc y + b * z < b + b * z := by omega
        _ = b * (z + 1) := by ring
        _ ≤ b * c := Nat.mul_le_mul_left _ hz
    constructor
    · simp only [Dim3.index, Dim3.size]
      calc x + a * (y + b * z) < a + a * (y + b * z) := by omega
        _ = a * (y + b * z + 1) := by ring
        _ ≤ a * (b * c) := Nat.mul_le_mul_left _ inner
        _ = a * b * c := by ring
    · have posA : 0 < a := by omega
      have posB : 0 < b := by omega
      simp only [Dim3.index, Dim3.position, ← Nat.div_div_eq_div_mul, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ posA, Nat.add_mul_div_left _ _ posB, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.zero_add]

theorem work_item_expected : WorkItemExpected := by
  refine fun d => ⟨fun _ _ => Iff.rfl, fun k small => ?_⟩
  have wave : k / 64 < d.waves := by unfold waves; omega
  refine ⟨(⟨k / 64, wave⟩, ⟨k % 64, Nat.mod_lt _ (by omega)⟩), ⟨?_, ?_⟩, ?_⟩
  · simp only [Active, item]; omega
  · simp only [item]; omega
  · rintro ⟨i, lane⟩ ⟨-, same⟩
    simp only [item] at same
    have := lane.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only <;> omega

theorem two_le_start (d : Dispatch) : 2 ≤ d.preloadStart := by
  unfold preloadStart; split <;> omega

theorem start_le_count (d : Dispatch) : d.preloadStart ≤ d.userCount := Nat.le_add_right _ _

theorem halves_append (value : BitVec 64) :
    value.extractLsb' 32 32 ++ value.extractLsb' 0 32 = value := by
  apply BitVec.eq_of_getElem_eq
  intro bit bound
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega

theorem kernarg_expected : KernargExpected := by
  intro d supported rest g i
  refine ⟨?_, fun id enabled => ?_, fun on k small => ?_⟩
  · simp only [Regs.pair, regs, Nat.zero_add, ite_true, one_ne_zero, ite_false]
    exact halves_append _
  · have start : d.preloadStart = 4 := by simp [preloadStart, enabled]
    have low : (d.regs rest g i).sgpr 2 = id.extractLsb' 0 32 := by
      simp only [regs, start, enabled, Option.getD_some]; rfl
    have high : (d.regs rest g i).sgpr (2 + 1) = id.extractLsb' 32 32 := by
      simp only [regs, start, enabled, Option.getD_some]; rfl
    rw [Regs.pair, low, high]
    exact halves_append _
  · have := d.two_le_start
    have : d.preloadStart + k < d.userCount := Nat.add_lt_add_left small _
    simp only [regs, on, ite_true, SReg]
    split_ifs <;> first | omega | contradiction | rw [Nat.add_sub_cancel_left]

theorem exec_expected : ExecExpected := by
  intro d supported rest g i lane
  have user := supported.user
  have := d.start_le_count
  have pair : (d.regs rest g i).pair execReg = d.execMask i := by
    have low : (d.regs rest g i).sgpr execReg = (d.execMask i).extractLsb' 0 32 := by
      simp only [regs, execReg, SReg]
      split_ifs <;> first | omega | contradiction | rfl
    have high : (d.regs rest g i).sgpr (execReg + 1) = (d.execMask i).extractLsb' 32 32 := by
      simp only [regs, execReg, SReg]
      split_ifs <;> first | omega | contradiction | rfl
    rw [Regs.pair, low, high]
    exact halves_append _
  simp only [Regs.exec, pair, execMask, Fin.getElem_fin, Vector.getElem_ofFn]
  simp

theorem identifier_expected : IdentifierExpected := by
  intro d supported rest g i
  obtain ⟨user, -, ⟨gx, gy, gz⟩, wx, wy, wz⟩ := supported
  have := d.two_le_start
  have := d.start_le_count
  obtain ⟨insideX, insideY, insideZ⟩ := ((position_expected d.grid).1 g g.isLt).1
  refine ⟨?_, ?_, ?_, ?_⟩
  iterate 3
    · simp only [regs, SReg]
      split_ifs <;> first | omega | contradiction | (rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
  · intro lane active
    obtain ⟨itemX, itemY, itemZ⟩ := ((position_expected d.workgroup).1 _ active).1
    have value : ((d.regs rest g i).vgpr 0)[lane] =
        d.packedId (d.workgroup.position (d.item i lane)) := by
      simp only [regs, ite_true, Fin.getElem_fin, Vector.getElem_ofFn]
      exact ite_eq_left active
    simp only [value, packedId, BitVec.toNat_ofNat]
    generalize d.workgroup.position (d.item i lane) = position at *
    refine ⟨?_, fun two => ?_, fun three => ?_⟩
    · split <;> split <;> omega
    · simp only [two, ite_true]; split <;> omega
    · simp only [three, show 0 < d.itemDims by omega, ite_true]; omega

theorem start_expected : StartExpected := fun _ _ _ =>
  ⟨⟨fun _ _ h => (nomatch h), fun _ _ => rfl, fun _ _ _ _ h => h⟩, rfl⟩

end AMDGPU.Dispatch
