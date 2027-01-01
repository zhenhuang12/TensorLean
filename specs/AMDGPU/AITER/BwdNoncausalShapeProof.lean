import AMDGPU.AITER.AttnFwdShapeProof
import AMDGPU.AITER.BwdNoncausalLayout

/-!
The launches of the certified build of `bwd_kernel_fused_noncausal` are those of `ShapeServed`, and what else the
build fixes is an option or an argument that the FlashAttention-2 gradients of these goals do not have, or the
address space. The premise on the probabilities is `Flash2.ProbabilityServed`.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausal

open Spec AMDGPU.Lowering AMDGPU.Shared
open AttnFwd (Compiled)

/-- Arguments of the launch that the shape leaves open. -/
structure Rest (B Hk G D Lq Lk : ℕ) (input : Inputs ℝ B Hk G D Lq Lk) (env : SourceEnv) : Prop where
  sizes : Hk * G = 2 ∧ Hk = 2 ∧ D = 128
  plain : input.alibi_slopes.isSome = false ∧ input.window_size_left = -1 ∧ input.window_size_right = -1
  options : Unused env ["USE_SLIDING_WINDOW", "IS_FP8", "USE_ALIBI", "ENABLE_DROPOUT"]
  windows : env.value "WINDOW_SIZE_LEFT" = -1 ∧ env.value "WINDOW_SIZE_RIGHT" = -1
  grid : env.value "BLOCK_N1" = 64 ∧
    GridIs env 2 (tileCount (if (Lq : ℤ) < Lk then (Lk : ℤ) else Lq) 64) B
  addresses : ∀ pointer ∈ ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"], env.value pointer < 2 ^ 48
  unused : ∀ stride ∈ ["dropoutb", "dropouth", "dropoutm", "dropoutn", "az", "ah"],
    16 ∣ env.value ("stride_" ++ stride)

theorem constants_eq : AttnFwd.constants vars =
    [("stride_qd", 1), ("stride_kd", 1), ("stride_vd", 1), ("stride_dqd", 1), ("stride_dkd", 1), ("stride_dvd", 1),
      ("stride_lse_m", 1), ("stride_delta_m", 1), ("stride_dod", 1), ("HQ", 2), ("HK", 2),
      ("ACTUAL_HEAD_DIM_QK", 128), ("ACTUAL_HEAD_DIM_V", 128), ("WINDOW_SIZE_LEFT", -1), ("WINDOW_SIZE_RIGHT", -1),
      ("USE_SLIDING_WINDOW", 0), ("IS_VARLEN", 0), ("IS_FP8", 0), ("USE_ALIBI", 0), ("ENABLE_DROPOUT", 0),
      ("BLOCK_N1", 64)] := rfl

theorem launches_served (B Hk G D Lq Lk : ℕ) :
    ∃ layout, (spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout ∧
      ∀ (env : SourceEnv) (input), Compiled vars divisibleBy env ∧ Launches layout env () input ↔
        ShapeServed B Lq Lk env ∧ Rest B Hk G D Lq Lk input env := by
  obtain ⟨layout, given, -, launches⟩ := launch_expected B Hk G D Lq Lk
  refine ⟨layout, given, fun env input => ?_⟩
  rw [launches, Compiled, constants_eq]
  simp only [divisibleBy, Shared.Flag]
  constructor
  · rintro ⟨⟨fixed, divides⟩, flag, left, right, heads, keyHeads, dim, dim', queries, keys, grid, off, strides,
      storages, addresses⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at fixed
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20⟩ := fixed
    have lengths : (16 : ℤ) ∣ Lq ∧ (16 : ℤ) ∣ Lk :=
      queries ▸ keys ▸ ⟨divides ("max_seqlen_q", 16) (by simp), divides ("max_seqlen_k", 16) (by simp)⟩
    simp at divides
    obtain rfl : D = 128 := by omega
    rw [f9, f10] at storages
    rw [f10, queries, keys, f20] at grid
    have even : Hk * G = 2 := Int.ofNat.inj (heads.symm.trans f9)
    have key : Hk = 2 := Int.ofNat.inj (keyHeads.symm.trans f10)
    have plain : input.alibi_slopes.isSome = false := by
      cases given : input.alibi_slopes.isSome
      · rfl
      · exact absurd (f18.symm.trans (given ▸ flag)) (by decide)
    refine ⟨⟨⟨f9, f10⟩, ⟨f11, f12⟩, ⟨queries, keys, lengths⟩, f16, ?_, ?_, ?_, ?_⟩,
      ⟨⟨even, key, rfl⟩, ⟨plain, by omega, by omega⟩, ?_, ⟨f13, f14⟩, ⟨f20, grid⟩, addresses, ?_⟩⟩
    case refine_4 =>
      obtain ⟨q, k, v, dq, dk, dv, dout, sums, delta⟩ := storages
      simp only [show (2 : ℤ) - 1 = 1 from rfl, one_mul] at q k v dq dk dv dout sums delta
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨q, dq, dout⟩, ⟨k, v, dk, dv⟩, sums, delta⟩
    all_goals clear storages grid
    all_goals simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      String.reduceAppend, Unused] at strides ⊢
    all_goals simp [*]
  · rintro ⟨⟨⟨f9, f10⟩, ⟨f11, f12⟩, ⟨queries, keys, even, even'⟩, f16, contiguous, strides, aligned, storages⟩,
      ⟨⟨two, rfl, rfl⟩, ⟨plain, left, right⟩, options, ⟨f13, f14⟩, ⟨f20, grid⟩, addresses, unused⟩⟩
    refine ⟨⟨?_, ?_⟩, ?_, f13.trans left.symm, f14.trans right.symm, by rw [two, f9]; rfl, f10, f11, f12, queries,
      keys, by rw [f10, queries, keys, f20]; exact grid, ?_, ?_, ?_, addresses⟩
    case refine_6 =>
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at storages
      obtain ⟨⟨q, dq, dout⟩, ⟨k, v, dk, dv⟩, sums, delta⟩ := storages
      simp only [f9, f10, show (2 : ℤ) - 1 = 1 from rfl, one_mul]
      exact ⟨q, k, v, dq, dk, dv, dout, sums, delta⟩
    all_goals clear storages grid
    all_goals simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      String.reduceAppend, Unused] at contiguous strides aligned options unused ⊢
    all_goals simp [*]

/-- The premise of the tolerance is the one on the FlashAttention-2 input. -/
theorem probability_served {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) :
    input.ProbabilityInRange ↔ Flash2.ProbabilityServed input.flash := by
  simp only [Inputs.ProbabilityInRange, Flash2.ProbabilityServed, Flash2.probability_eq]

end AMDGPU.AITER.BwdNoncausal

end
