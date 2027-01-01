import AMDGPU.AITER.AttentionGoalProof
import AMDGPU.AITER.AttnFwdBuildsProof
import AMDGPU.AITER.AttnFwdGoal

/-! What a certificate of `attn_fwd` proves about its build implies the statement of every declaration. -/

noncomputable section

namespace AMDGPU.AITER.AttnFwd.Goal

open AMDGPU.Lowering
open AttentionGoal (Safe Fits NoRace AllDirect)

theorem direct (build : Build) (privateBytes : ℕ) : AllDirect (build.privateSpec privateBytes ℝ) := by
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

/-- What the certificate of one code object proves. -/
structure Certified (build : Build) (target : Target) (words descriptor : List ℕ) (kernargs : List (ℕ × ℕ))
    (num_warps shared : ℕ) (entries : List (Option (Instr × ℕ))) : Prop where
  fits : Fits (build.privateSpec (descriptor.getD 1 0) ℝ) arguments
    target words descriptor kernargs num_warps shared entries
  safe : ∀ firmware L before, (build.privateSpec (descriptor.getD 1 0) ℝ).pre ℝ L before →
    ∀ waves (start : Machine L.Group waves), L.Starts (build.privateSpec (descriptor.getD 1 0) ℝ).abi firmware
      0 before start →
      Safe (build.privateSpec (descriptor.getD 1 0) ℝ) target (Decode.program entries) NoRace L before waves start
  verified : DeviceFacts target → (build.privateSpec (descriptor.getD 1 0) ℝ).Verified
    ℝ target (Decode.program entries) 0

section

variable {build : Build} {target : Target} {words descriptor : List ℕ} {kernargs : List (ℕ × ℕ)}
  {num_warps shared : ℕ} {entries : List (Option (Instr × ℕ))}
  (certified : Certified build target words descriptor kernargs num_warps shared entries)

include certified

section

variable (listed : build ∈ builds)

include listed

theorem data_race_free : DataRaceFree target words descriptor kernargs num_warps shared :=
  ⟨build, listed, AttentionGoal.data_race_free certified.fits certified.safe⟩

theorem terminates : Terminates target words descriptor kernargs num_warps shared :=
  ⟨build, listed, AttentionGoal.terminates certified.fits certified.safe⟩

theorem writes_land : WritesLand target words descriptor kernargs num_warps shared :=
  ⟨build, listed, AttentionGoal.writes_land certified.fits certified.safe (direct build _)⟩

theorem frame_and_footprint : FrameAndFootprint target words descriptor kernargs num_warps shared :=
  ⟨build, listed, AttentionGoal.frame_and_footprint certified.fits certified.safe (direct build _)⟩

theorem write_errors_fit : WriteErrorsFit target words descriptor kernargs num_warps shared := fun facts =>
  ⟨build, listed, AttentionGoal.results_fit certified.fits (certified.verified facts)⟩

end

namespace Even

variable (square : build = .square)

include square

theorem data_race_free : Even.DataRaceFree target words descriptor kernargs num_warps shared :=
  ⟨build, by simp [square], AttentionGoal.data_race_free certified.fits certified.safe⟩

theorem terminates : Even.Terminates target words descriptor kernargs num_warps shared :=
  ⟨build, by simp [square], AttentionGoal.terminates certified.fits certified.safe⟩

theorem writes_land : Even.WritesLand target words descriptor kernargs num_warps shared :=
  ⟨build, by simp [square], AttentionGoal.writes_land certified.fits certified.safe (direct build _)⟩

theorem frame_and_footprint : Even.FrameAndFootprint target words descriptor kernargs num_warps shared :=
  ⟨build, by simp [square], AttentionGoal.frame_and_footprint certified.fits certified.safe (direct build _)⟩

theorem write_errors_fit : Even.WriteErrorsFit target words descriptor kernargs num_warps shared := fun facts =>
  ⟨build, by simp [square], AttentionGoal.results_fit certified.fits (certified.verified facts)⟩

end Even

end

end AMDGPU.AITER.AttnFwd.Goal

end
