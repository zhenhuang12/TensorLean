import AMDGPU.Lowering.Instr.DivergeSpec
import AMDGPU.Lowering.Instr.Groups

/-! Proofs for divergent branches and for lanes that end. -/

namespace AMDGPU.Lowering.Rows

theorem away_from (dst low : Nat) (apart : dst + 1 < low ∨ low + 1 < dst) :
    low ∉ [dst, dst + 1] ∧ low + 1 ∉ [dst, dst + 1] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem diverge_expected : DivergeExpected := by
  intro saved p live r savedLow pLow liveLow pApart liveApart
  obtain ⟨a, runA, copied, keepsA⟩ := copy_exec r saved
  obtain ⟨r₁, runB, both, keepsB⟩ := and_pair a execReg saved p
  have p₁ : ∀ lane, r₁.mask p lane = r.mask p lane := fun lane => by
    rw [keepsB.sameMask p (away_from execReg p (by omega)).1 (away_from execReg p (by omega)).2,
      keepsA.sameMask p (away_from saved p (by omega)).1 (away_from saved p (by omega)).2]
  have saved₁ : ∀ lane : Fin 64, r₁.mask saved lane = r.exec[lane] := fun lane => by
    rw [keepsB.sameMask saved (away_from execReg saved (by omega)).1 (away_from execReg saved (by omega)).2,
      copied, exec_mask]
  have exec₁ : ∀ lane : Fin 64, r₁.exec[lane] = (r.exec[lane] && r.mask p lane) := fun lane => by
    rw [exec_mask, both, copied, ← exec_mask,
      keepsA.sameMask p (away_from saved p (by omega)).1 (away_from saved p (by omega)).2]
  refine ⟨r₁, runA.append runB, exec₁, fun r₂ kept₂ => ?_⟩
  obtain ⟨r₃, runC, rest, keepsC⟩ := without_pair r₂ execReg saved p
  have exec₃ : ∀ lane : Fin 64, r₃.exec[lane] = (r.exec[lane] && !r.mask p lane) := fun lane => by
    rw [exec_mask, rest, (kept₂ lane).1, (kept₂ lane).2, saved₁, p₁]
  refine ⟨r₃, runC, exec₃, fun r₄ kept₄ => ?_⟩
  obtain ⟨r₅, runD, joined, keepsD⟩ := and_pair r₄ execReg saved live
  refine ⟨r₅, runD, fun lane => ?_, keepsD, fun own₂ own₄ lane index => ?_⟩
  · rw [exec_mask, joined, (kept₄ lane).1,
      keepsC.sameMask saved (away_from execReg saved (by omega)).1 (away_from execReg saved (by omega)).2,
      (kept₂ lane).1, saved₁]
  · have first : r₁.vgpr index = r.vgpr index := (keepsB.1 index (by simp)).trans (keepsA.1 index (by simp))
    have between : r₃.vgpr index = r₂.vgpr index := keepsC.1 index (by simp)
    rw [keepsD.1 index (by simp)]
    have on₁ := exec₁ lane
    have on₃ := exec₃ lane
    cases active : r.exec[lane] with
    | false =>
      rw [active, Bool.false_and] at on₁ on₃
      rw [own₄ lane index on₃, between, own₂ lane index on₁, first]
      rfl
    | true =>
      cases side : r.mask p lane with
      | true =>
        rw [active, side] at on₃
        rw [own₄ lane index on₃, between]
        rfl
      | false => rfl

theorem end_lanes_expected : EndLanesExpected := by
  intro temp live p r tempLow liveLow pLow apart
  obtain ⟨a, runA, ending, keepsA⟩ := and_pair r temp p execReg
  obtain ⟨b, runB, rest, keepsB⟩ := without_pair a live live temp
  obtain ⟨c, runC, left, flag, keepsC⟩ := without_lanes b execReg execReg temp
  have temp₂ : ∀ lane, b.mask temp lane = (r.mask p lane && r.mask execReg lane) := fun lane => by
    rw [keepsB.sameMask temp (away_from live temp (by omega)).1 (away_from live temp (by omega)).2, ending]
  have exec₂ : ∀ lane, b.mask execReg lane = r.mask execReg lane := fun lane => by
    rw [keepsB.sameMask execReg (away_from live execReg (by omega)).1 (away_from live execReg (by omega)).2,
      keepsA.sameMask execReg (away_from temp execReg (by omega)).1 (away_from temp execReg (by omega)).2]
  have active : ∀ lane : Fin 64, c.exec[lane] = (b.mask execReg lane && !b.mask temp lane) := fun lane => by
    rw [exec_mask, left]
  refine ⟨c, (runA.append runB).append runC, fun lane => ?_, fun lane => ?_, ?_,
    ((keepsA.append keepsB).append keepsC).mono (by simp) (by simp)⟩
  · rw [active, temp₂, exec₂, exec_mask]
    cases r.mask execReg lane <;> simp
  · rw [keepsC.sameMask live (away_from execReg live (by omega)).1 (away_from execReg live (by omega)).2, rest,
      keepsA.sameMask live (away_from temp live (by omega)).1 (away_from temp live (by omega)).2, ending,
      exec_mask, Bool.and_comm (r.mask p lane)]
  · rw [flag]
    exact exists_congr fun lane => by rw [active]

end AMDGPU.Lowering.Rows
