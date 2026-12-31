import AMDGPU.AITER.AttnFwdSplit

/-! The two parts of the domain of `attn_fwd` cover it. -/

noncomputable section

namespace AMDGPU.AITER.AttnFwd.Split

open AMDGPU.Shared AMDGPU.Shared.Flash2
open CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template

theorem parts_expected : PartsExpected := by
  intro B Hk G D seqlen_q seqlen_k input spec
  have value (b h i) := (forward_expected B Hk G D seqlen_q seqlen_k input b i h).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← and_or_left]
    refine (and_iff_left ?_).symm
    by_cases served : Served input
    · exact .inl served
    · refine .inr ?_
      simpa only [Served, Exceeded, not_forall, not_exists] using served
  · rintro ⟨served, b, i, none⟩
    obtain ⟨j, sees⟩ := served b i
    exact none j sees
  · intro served b h i
    exact ⟨_, (value b h i).trans (ite_eq_left (served b i))⟩
  · rintro ⟨b, i, none⟩
    exact ⟨b, i, fun h => (value b h i).trans (ite_eq_right (not_exists.mpr none))⟩

theorem empty_sequence_expected : EmptySequenceExpected := by
  intro B Hk G D seqlen_q seqlen_k input b some none
  exact ⟨b, ⟨0, some⟩, fun j => absurd j.isLt (by omega)⟩

/-- Zero tensors with scale 1 and no window. -/
def zeros {B Hk G D : ℕ} (seqlen_q seqlen_k : Fin B → ℕ) : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k where
  q _ _ _ _ := 0
  k _ _ _ _ := 0
  v _ _ _ _ := 0
  scale_softmax := 1
  window_size_left := -1
  window_size_right := -1
  softcap := 0
  alibi_slopes := none

theorem zeros_pre {B Hk G D : ℕ} {seqlen_q seqlen_k : Fin B → ℕ} (few : ∀ b, seqlen_k b ≤ 2 ^ 17) :
    (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k).Pre () (zeros seqlen_q seqlen_k) := by
  refine (forward_pre_expected B Hk G D seqlen_q seqlen_k _).mpr ⟨?_, ?_, ?_, ?_, few⟩
  · intro _ _ _ _; simp [zeros]
  · intro _ _ _ _; simp [zeros]
  · intro _ _ _ _; simp [zeros]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [zeros]

theorem inhabited_expected : InhabitedExpected := by
  refine ⟨⟨zeros _ _, zeros_pre fun _ => by norm_num, fun b i => ⟨⟨0, by norm_num⟩, ?_⟩⟩,
    ⟨zeros _ _, zeros_pre fun _ => by norm_num,
      empty_sequence_expected 1 2 1 128 _ _ _ 0 (by norm_num) rfl⟩⟩
  constructor <;> intro wide <;> exact absurd (show (0 : ℤ) ≤ -1 from wide) (by decide)

theorem domain_expected : DomainExpected := ⟨parts_expected, empty_sequence_expected, inhabited_expected⟩

end AMDGPU.AITER.AttnFwd.Split
