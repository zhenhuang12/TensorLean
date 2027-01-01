import AMDGPU.AITER.AttnFwdCausalProof
import AMDGPU.AITER.AttnFwdRows
import AMDGPU.Reconstruct.Outcome

/-! The contract of `attn_fwd` without the log-sum-exp of some rows is weaker than `Verified` in these rows only. -/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open AMDGPU.Lowering

theorem outside_expected : OutsideExpected := by
  intro S free target program entry
  constructor
  · rintro ⟨supported, satisfiable, correct⟩
    refine ⟨supported, satisfiable, fun firmware L before pre waves start starts => ?_⟩
    exact Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => id) (fun _ _ _ => id)
      (fun after holds => ⟨⟨after, fun _ _ => rfl, holds.1⟩, holds.2⟩) (correct firmware L before pre waves start starts)
  · rintro none ⟨supported, satisfiable, correct⟩
    refine ⟨supported, satisfiable, fun firmware L before pre waves start starts => ?_⟩
    refine Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => id) (fun _ _ _ => id) ?_
      (correct firmware L before pre waves start starts)
    rintro after ⟨⟨accepted, same, holds⟩, frame⟩
    obtain rfl : accepted = after := funext fun byte => same byte (none L before pre byte)
    exact ⟨holds, frame⟩

theorem Causal.rows_served_expected : Causal.RowsServedExpected := by
  intro build privateBytes L before sizes state input holds some few b i
  refine ⟨⟨0, some⟩, ((Causal.mask_expected build privateBytes L before sizes state input holds).2.2 b i _).mpr ?_⟩
  simp only [Nat.cast_zero]
  omega

end AMDGPU.AITER.AttnFwd
