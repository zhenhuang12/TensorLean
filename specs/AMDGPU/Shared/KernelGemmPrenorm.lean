import AMDGPU.Shared.KernelGemmPrenormSpec
import AMDGPU.Shared.KernelLayoutTactic

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_tf32_hc_prenorm_gemm sm100_tf32_hc_prenorm_gemm

open Classical in
/-- A sum over the rows of a segment is the sum over all rows, restricted to it. -/
theorem sum_segment {α : Type} [AddCommMonoid α] {S K : ℕ} (split : Tensor.Varlen S K) (s : Fin S)
    (value : Fin K → α) :
    ∑ i : Fin (split.len s), value (split.row s i) = ∑ k, if InSplit split s k then value k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => split.row s i) (fun i _ => ?_) (fun i _ j _ same => ?_)
    (fun k inside => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, Nat.add_lt_of_lt_sub' i.isLt⟩
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val same))
  · obtain ⟨-, low, high⟩ := Finset.mem_filter.mp inside
    exact ⟨⟨k - split.cu s.castSucc, Nat.sub_lt_sub_right low high⟩, Finset.mem_univ _,
      Fin.ext (Nat.add_sub_cancel' low)⟩

theorem prenorm_values {𝕜 : Type} [Field 𝕜] {M N K S : ℕ} (input : HcPrenormIn 𝕜 M N K S) :
    PrenormValues input (hcPrenormGemm input) := by
  intro s m
  refine ⟨fun n => sum_segment input.kSplit s fun k => input.a m k * input.b n k, ?_⟩
  refine Eq.trans ?_ (sum_segment input.kSplit s fun k => input.a m k * input.a m k)
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => pow_two (input.a m (input.kSplit.row s i))

theorem prenorm_expected : PrenormExpected := fun _ _ _ _ _ _ _ input =>
  ⟨prenorm_values input, prenorm_values input⟩

/-- Increasing bounds from `0` to `K` leave every `k` between exactly one pair of neighbours. -/
theorem one_segment {S K : ℕ} (bound : Fin (S + 1) → ℕ) (increasing : Monotone bound)
    (first : bound 0 = 0) (last : bound (Fin.last S) = K) (k : Fin K) :
    ∃! s : Fin S, bound s.castSucc ≤ k ∧ (k : ℕ) < bound s.succ := by
  have reach : ∀ edge : Fin (S + 1), (k : ℕ) < bound edge →
      ∃ s : Fin S, bound s.castSucc ≤ k ∧ (k : ℕ) < bound s.succ := by
    intro edge
    induction edge using Fin.induction with
    | zero => intro below; omega
    | succ s before =>
      intro below
      by_cases earlier : (k : ℕ) < bound s.castSucc
      · exact before earlier
      · exact ⟨s, by omega, below⟩
  obtain ⟨s, low, high⟩ := reach (Fin.last S) (by have := k.isLt; omega)
  refine ⟨s, ⟨low, high⟩, fun other ⟨low', high'⟩ => ?_⟩
  rcases lt_trichotomy other s with less | same | more
  · have := increasing (show other.succ ≤ s.castSucc from Nat.succ_le_of_lt less)
    omega
  · exact same
  · have := increasing (show s.succ ≤ other.castSucc from Nat.succ_le_of_lt more)
    omega

theorem prenorm_cover_expected : PrenormCoverExpected := fun _ _ _ _ _ _ input valid k =>
  one_segment input.kSplit.cu input.kSplit.mono valid.2.1 valid.2.2 k

theorem min_of_lt (x y : ℤ) : (if x < y then x else y) = min x y := by
  rw [min_def]
  split_ifs <;> omega

/-- The bounds of the splits, computed with a condition for each minimum. -/
theorem split_start_eq (s share extra block size : ℤ) :
    (if (if (s * share + if (if s < extra then (1 : ℤ) else 0) ≠ 0 then s else extra) * block < size
        then (1 : ℤ) else 0) ≠ 0
      then (s * share + if (if s < extra then (1 : ℤ) else 0) ≠ 0 then s else extra) * block
      else size) = min ((s * share + min s extra) * block) size := by
  simp only [flag_iff, min_of_lt]

theorem split_offset_eq (splits row column stride split splitStride : ℤ) :
    (if (if splits = 1 then (1 : ℤ) else 0) ≠ 0 then row * stride + column
      else column + row * stride + split * splitStride) =
      column + row * stride + if splits = 1 then 0 else split * splitStride := by
  simp only [flag_iff]
  split_ifs <;> ring

theorem prenorm_magnitudes {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {M N K S : ℕ}
    (input : HcPrenormIn 𝕜 M N K S) : PrenormValues input.abs (hcPrenormGemm input.abs) :=
  prenorm_values input.abs

/-- The layout of either prenorm kernel. -/
macro "prenorm_layout" : tactic =>
  `(tactic| (
    refine ⟨_, rfl, rfl, ?_⟩
    intro env input m n k s edge
    refine ⟨by passes_at 3, by passes_at 4, by passes_at 5, by passes_at 6, ?_, ?_, ?_, ?_, ?_⟩
    · reads_at 0; rfl
    · reads_at 1; rfl
    · derives_at 2
      exact split_start_eq _ _ _ _ _
    · writes_at 0 scaled by (prenorm_magnitudes input s m).1 n
      exact split_offset_eq _ _ _ _ _ _
    · writes_at 1 scaled by (prenorm_values input s m).2))

theorem prenorm_layout_expected : PrenormLayoutExpected := by
  intro 𝕜 _ _ M N K S
  constructor <;> prenorm_layout

/-- The launch of either prenorm kernel. -/
macro "prenorm_launch" : tactic =>
  `(tactic| (
    refine ⟨_, rfl, fun env input => ?_⟩
    expand_launch
    refine and_congr (forall_congr' fun edge => Iff.of_eq (congrArg (· = (input.kSplit.cu edge : ℤ)) ?_)) ?_
    · simp only [exprValue]
      exact split_start_eq _ _ _ _ _
    · simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
      read_conditions
      compare_conditions))

theorem prenorm_launch_expected : PrenormLaunchExpected := by
  intro 𝕜 _ _ M N K S
  constructor <;> prenorm_launch

theorem prenorm_input_expected : PrenormInputExpected := by
  intro 𝕜 _ _ M N K S input
  constructor <;> exact ⟨fun ⟨⟨split, first, last⟩, rest⟩ => ⟨split, first, last, rest⟩,
    fun ⟨split, first, last, rest⟩ => ⟨⟨split, first, last⟩, rest⟩⟩

end AMDGPU.Shared.Gemm
