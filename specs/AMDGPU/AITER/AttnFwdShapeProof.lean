import AMDGPU.AITER.AttnFwdBuilds
import AMDGPU.AITER.AttnFwdLayout

/-!
The launches of the certified builds of `attn_fwd` are those of `HeadsAndLengths.Served`, and what else they fix is an option
or an argument that the FlashAttention-2 forward does not have, or the address space.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open Spec AMDGPU.Lowering AMDGPU.Shared

/-- The source variables have the values that a build compiles in and the divisibility that it assumes. -/
def Compiled (vars : List (String × SrcVar)) (divisibleBy : List (String × ℕ)) (env : SourceEnv) : Prop :=
  (∀ entry ∈ constants vars, env.value entry.1 = entry.2) ∧ ∀ entry ∈ divisibleBy, (entry.2 : ℤ) ∣ env.value entry.1

/-- The certified builds with the shapes of the page. -/
def certified : List (Build × HeadsAndLengths) :=
  [(.square, ⟨2, 2, 128, 128, true⟩), (.tiled, ⟨2, 2, 201, 330, false⟩), (.sharedHeads, ⟨2, 1, 201, 330, false⟩)]

theorem certified_shapes : certified.map Prod.snd = shapes ∧ ∀ entry ∈ certified, entry.1.scale = servedScale := by
  refine ⟨rfl, ?_⟩
  simp [certified, Build.square, Build.tiled, Build.sharedHeads, servedScale]

/-- Arguments of the launch that the shape leaves open. -/
structure Rest (B Hk G D Lq Lk : ℕ) (shape : HeadsAndLengths) (input : Inputs ℝ B Hk G D Lq Lk) (env : SourceEnv) : Prop where
  sizes : Hk * G = shape.heads ∧ Hk = shape.keyHeads ∧ D = 128 ∧ Lq = shape.queries ∧ Lk = shape.keys
  plain : input.alibi_slopes.isSome = false ∧ input.window_size_left = -1 ∧ input.window_size_right = -1
  options : Unused env ["IS_CAUSAL", "USE_SLIDING_WINDOW", "IS_FP8", "USE_ALIBI", "USE_BIAS", "ENABLE_DROPOUT",
    "RETURN_SCORES"]
  windows : env.value "WINDOW_SIZE_LEFT" = -1 ∧ env.value "WINDOW_SIZE_RIGHT" = -1
  grid : env.value "BLOCK_M" = 128 ∧ GridIs env shape.heads (tileCount shape.queries 128) B
  addresses : ∀ pointer ∈ ["Q", "K", "V", "LSE", "Out"], env.value pointer < 2 ^ 48
  unused : ∀ stride ∈ ["bz", "bh", "bm", "bn", "az", "ah", "sz", "sh", "sm", "sn"],
    16 ∣ env.value ("stride_" ++ stride)

/-- The constants of a certified build. -/
def HeadsAndLengths.constants (shape : HeadsAndLengths) : List (String × ℤ) :=
  [("stride_qk", 1), ("stride_kk", 1), ("stride_vn", 1), ("stride_on", 1), ("stride_lse_m", 1),
    ("HQ", shape.heads), ("HK", shape.keyHeads), ("ACTUAL_BLOCK_DMODEL_QK", 128), ("ACTUAL_BLOCK_DMODEL_V", 128),
    ("MAX_SEQLENS_Q", shape.queries), ("MAX_SEQLENS_K", shape.keys), ("WINDOW_SIZE_LEFT", -1),
    ("WINDOW_SIZE_RIGHT", -1), ("IS_CAUSAL", 0), ("USE_SLIDING_WINDOW", 0), ("IS_VARLEN", 0), ("IS_FP8", 0),
    ("USE_ALIBI", 0), ("USE_BIAS", 0), ("ENABLE_DROPOUT", 0), ("RETURN_SCORES", 0), ("BLOCK_M", 128)]

theorem constants_eq : ∀ entry ∈ certified, AttnFwd.constants entry.1.vars = entry.2.constants := by
  intro entry member
  simp only [certified, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

/-- Splits a statement about the members of a list, and closes each part from the arithmetic in scope. -/
macro "each_entry" : tactic =>
  `(tactic| (
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      String.reduceAppend] at *
    (repeat' apply And.intro) <;> first | assumption | omega | (intros; omega)))

theorem launches_served (entry) (member : entry ∈ certified) (B Hk G D Lq Lk : ℕ) :
    ∃ layout, (spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout ∧
      ∀ (env : SourceEnv) (input), Compiled entry.1.vars entry.1.divisibleBy env ∧ Launches layout env () input ↔
        entry.2.Served B env ∧ Rest B Hk G D Lq Lk entry.2 input env := by
  obtain ⟨layout, given, -, launches⟩ := launch_expected B Hk G D Lq Lk
  refine ⟨layout, given, fun env input => ?_⟩
  rw [launches, Compiled, constants_eq entry member]
  simp only [certified, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals
    simp only [HeadsAndLengths.constants, Build.divisibleBy, Build.square, Build.tiled, Build.sharedHeads,
      divisibleBy, Shared.Flag]
    constructor
    · rintro ⟨⟨fixed, divides⟩, flag, left, right, heads, keyHeads, dim, dim', queries, keys, grid, off, -, strides,
        storages, addresses⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at fixed
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21⟩ :=
        fixed
      simp at divides
      obtain rfl : D = 128 := by omega
      obtain rfl : Lq = _ := Int.ofNat.inj (queries.symm.trans f9)
      obtain rfl : Lk = _ := Int.ofNat.inj (keys.symm.trans f10)
      rw [f5, f6] at storages
      rw [f5, f9, f21] at grid
      have even : Hk * G = _ := Int.ofNat.inj (heads.symm.trans f5)
      have key : Hk = _ := Int.ofNat.inj (keyHeads.symm.trans f6)
      have plain : input.alibi_slopes.isSome = false := by
        cases given : input.alibi_slopes.isSome
        · rfl
        · exact absurd (f17.symm.trans (given ▸ flag)) (by decide)
      refine ⟨⟨⟨f5, f6⟩, ⟨f7, f8⟩, ⟨f9, f10⟩, f15, ?_, ?_, ?_, ?_, storages⟩,
        ⟨⟨even, key, rfl, rfl, rfl⟩, ⟨plain, by omega, by omega⟩, ?_, ⟨f11, f12⟩, ⟨f21, grid⟩, addresses, ?_⟩⟩
      all_goals clear storages grid
      all_goals simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        String.reduceAppend, Unused] at strides ⊢
      all_goals simp [*]
    · rintro ⟨⟨⟨f5, f6⟩, ⟨f7, f8⟩, ⟨f9, f10⟩, f15, contiguous, strides, sums, aligned, storages⟩,
        ⟨⟨even, rfl, rfl, rfl, rfl⟩, ⟨plain, left, right⟩, options, ⟨f11, f12⟩, ⟨f21, grid⟩, addresses, unused⟩⟩
      refine ⟨⟨?_, ?_⟩, ?_, f11.trans left.symm, f12.trans right.symm, by rw [even, f5], f6, f7, f8, f9, f10,
        by rw [f5, f9, f21]; exact grid, ?_, by rw [f6, f10]; decide, ?_, by rw [f5, f6]; exact storages, addresses⟩
      all_goals clear storages grid
      all_goals simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
        String.reduceAppend, Unused] at contiguous strides sums aligned options unused ⊢
      all_goals simp [*]

end AMDGPU.AITER.AttnFwd

end
