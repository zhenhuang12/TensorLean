import AMDGPU.AITER.AttentionGoalProof
import AMDGPU.AITER.BwdNoncausalGoal

/-! `Certified` implies the statement of every declaration. -/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausal.Goal

open AMDGPU.Lowering
open AttentionGoal (Fits Safe AllDirect)

theorem direct : AllDirect (memSpec ℝ) := by
  rintro L ⟨B, Hk, G, D, Lq, Lk⟩ layout given
  obtain rfl := Option.some.inj given
  clear given
  constructor <;> repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  all_goals first
    | exact fun _ member => nomatch member
    | refine ⟨?_, rfl, ?_⟩
      · first
          | exact fun _ => rfl
          | rintro ⟨axis, _⟩; fin_cases axis <;> rfl
      · rintro name ⟨⟩
        try exact Sample.unsized rfl

section

variable {target : Target} {words descriptor : List ℕ} {kernargs : List (ℕ × ℕ)} {num_warps shared : ℕ}
  {entries : List (Option (Instr × ℕ))}
  (fits : Fits (memSpec ℝ) arguments target words descriptor kernargs num_warps shared entries)

include fits

section

variable (meets : ∀ firmware L before, (memSpec ℝ).pre ℝ L before →
    ∀ waves (start : Machine L.Group waves), L.Starts abi firmware 0 before start →
    start.Meets target (Decode.program entries) ((memSpec ℝ).access ℝ L before) (fun _ => False)
      ((memSpec ℝ).frame ℝ L before) (fun _ _ number => number = .bits))

include meets

theorem data_race_free : SharedDataRaceFree target words descriptor kernargs num_warps shared :=
  AttentionGoal.data_race_free fits fun _ _ _ pre _ _ starts => .of_meets (meets _ _ _ pre _ _ starts)

theorem terminates : Terminates target words descriptor kernargs num_warps shared :=
  AttentionGoal.terminates fits fun _ _ _ pre _ _ starts => .of_meets (meets _ _ _ pre _ _ starts)

theorem reads_land : ReadsLand target words descriptor kernargs num_warps shared :=
  AttentionGoal.reads_land fits (fun _ _ _ pre _ _ starts => .of_meets (meets _ _ _ pre _ _ starts)) direct

theorem frame_and_footprint : FrameAndFootprint target words descriptor kernargs num_warps shared :=
  AttentionGoal.frame_and_footprint fits (fun _ _ _ pre _ _ starts => .of_meets (meets _ _ _ pre _ _ starts)) direct

end

theorem write_errors_fit (verified : AttnFwd.Goal.DeviceFacts target →
      (toleranceMemSpec ℝ).Verified ℝ target (Decode.program entries) 0) :
    WriteErrorsFit target words descriptor kernargs num_warps shared := fun facts =>
  AttentionGoal.results_fit
    { satisfiable := (verified facts).satisfiable
      kernargs := fits.kernargs
      groupSize := fits.groupSize
      descriptor := fits.descriptor
      decoded := fits.decoded } (verified facts)

end

end AMDGPU.AITER.BwdNoncausal.Goal

end
