import AMDGPU.AITER.AttnFwdLayout
import AMDGPU.AITER.SampleLaunch

/-!
A launch of `attn_fwd` meets every precondition of its specification: one batch of two heads, 128
queries and 128 keys, with zeros in every tensor.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Lowering.Contract Sample
open private i32 tensorAt from AMDGPU.AITER.AttnFwd

/-- `Q`, `K` and `V` at 1, 2 and 3 MiB, `Out` at 4 and `LSE` at 5, all contiguous. -/
def sampleKernarg : Memory := segment
  [0x100000, 0, 0x200000, 0, 0x300000, 0, 0x500000, 0, 0x400000, 0, 32768, 16384, 128, 32768, 16384, 128,
    32768, 16384, 128, 32768, 16384, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 128]

def sampleLaunch : Lowering.Dispatch :=
  { groups := ⟨2, 1, 1⟩, groupSize := ⟨256, 1, 1⟩, kernargBase := 65536, kernarg := sampleKernarg }

def sampleMemory : Memory := launchMemory 168 sampleKernarg

theorem sample_legal : sampleLaunch.Legal abi := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, by decide, by decide, by decide, by simp [abi]⟩
  · intro axis; cases axis <;> decide
  · intro axis; cases axis <;> decide

theorem sample_kernarg : sampleLaunch.KernargIn abi sampleMemory := by
  intro k inside
  have inside : k < 168 := inside
  change launchMemory 168 sampleKernarg (65536 + k) = sampleKernarg k
  unfold launchMemory
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- The arguments' values. -/
theorem sample_arguments :
    loadNat sampleLaunch.kernarg 0 8 = 0x100000 ∧ loadNat sampleLaunch.kernarg 8 8 = 0x200000 ∧
      loadNat sampleLaunch.kernarg 16 8 = 0x300000 ∧ loadNat sampleLaunch.kernarg 24 8 = 0x500000 ∧
      loadNat sampleLaunch.kernarg 32 8 = 0x400000 ∧
      loadInt sampleLaunch.kernarg 40 .w32 true = 32768 ∧ loadInt sampleLaunch.kernarg 44 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 48 .w32 true = 128 ∧ loadInt sampleLaunch.kernarg 52 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 56 .w32 true = 16384 ∧ loadInt sampleLaunch.kernarg 60 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 64 .w32 true = 32768 ∧ loadInt sampleLaunch.kernarg 68 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 72 .w32 true = 128 ∧ loadInt sampleLaunch.kernarg 76 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 80 .w32 true = 16384 ∧ loadInt sampleLaunch.kernarg 84 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 128 .w32 true = 256 ∧ loadInt sampleLaunch.kernarg 132 .w32 true = 128 := by
  decide +kernel

theorem sample_divisible : ∀ entry ∈ divisibleBy,
    DivisibleAt ℝ (.ofVars vars) sampleLaunch entry.1 entry.2 := by
  simp only [divisibleBy, List.map_cons, List.map_nil, List.forall_mem_cons]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | exact fun _ member => nomatch member
    | exact ⟨_, _, rfl, rfl, by decide +kernel⟩

/-- What `sampleLaunch` holds at any sizes. -/
def SampleHolds {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) : Prop :=
  LaunchHolds ℝ (spec B Hk G D Lq Lk) (.ofVars vars) sampleLaunch () input sampleMemory

set_option maxHeartbeats 1600000 in
theorem sample_sizes {B Hk G D Lq Lk : ℕ} {input : Inputs ℝ B Hk G D Lq Lk}
    (held : SampleHolds input) : B = 1 ∧ Hk * G = 2 ∧ Hk = 2 ∧ D = 128 ∧ Lq = 128 ∧ Lk = 128 := by
  unfold SampleHolds at held
  amd_lowered_simp [spec, vars, i32, tensorAt] at held
  obtain ⟨-, -, -, -, -, -, -, -, -, heads, keyHeads, headDim, -, queries, keys, grid, -⟩ := held
  exact ⟨grid.symm, heads, keyHeads, headDim, queries, keys⟩

set_option maxHeartbeats 1600000 in
theorem sample_holds {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) (batch : B = 1)
    (keyHeads : Hk = 2) (heads : Hk * G = 2) (headDim : D = 128) (queries : Lq = 128) (keys : Lk = 128)
    (scale : input.scale_softmax = 11863283 / 134217728) (softcap : input.softcap = 0)
    (alibi : input.alibi_slopes = none) (left : input.window_size_left = -1)
    (right : input.window_size_right = -1) (q : ∀ b i h d, input.q b i h d = 0)
    (k : ∀ b j g d, input.k b j g d = 0) (v : ∀ b j g d, input.v b j g d = 0) : SampleHolds input := by
  unfold SampleHolds
  amd_lowered_simp [spec, vars, i32, tensorAt]
  simp only [sample_arguments, scale, softcap, alibi, left, right, q, k, v, sampleMemory]
  refine ⟨?_, fun b i h d => zero_stored ?_ (by decide +kernel), fun b i h d => zero_stored ?_ (by decide +kernel),
    fun b i h d => zero_stored ?_ (by decide +kernel), ?_⟩
  · subst keys
    norm_num [sigmaRange]
  · push_cast; omega
  · push_cast; omega
  · push_cast; omega
  · subst batch queries keys headDim keyHeads
    obtain rfl : G = 1 := by omega
    norm_num [sampleLaunch, SrcValue.Same]

/-- Where a cell is: its address by the arguments, and its width. -/
local macro "locate" cell:ident : tactic => `(tactic| (
  obtain ⟨-, target, place, width⟩ := $cell
  amd_lowered_simp [vars, i32, tensorAt, sample_arguments] at place
  simp only [Option.some.injEq, SrcValue.pointer.injEq] at place
  obtain ⟨here, same⟩ := place
  subst same
  subst here
  first
    | have stored := width_eq (known := .w16) width (by rfl)
      subst stored
    | have stored := width_eq (known := .w32) width (by rfl)
      subst stored
  push_cast))

set_option maxHeartbeats 3200000 in
theorem sample_placed {B Hk G D Lq Lk : ℕ} (batch : B = 1) (keyHeads : Hk = 2) (heads : Hk * G = 2)
    (headDim : D = 128) (queries : Lq = 128) (keys : Lk = 128) (layout)
    (given : (spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout) :
    Placed ℝ (.ofVars vars) sampleLaunch sampleMemory layout abi {} := by
  obtain rfl := Option.some.inj given
  clear given
  refine placed (split := 0x400000) (size := 0x100000) ?_ ?_ ?_ (by norm_num) (by norm_num) (by simp)
    (by decide)
  · repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    all_goals first
      | exact fun _ member => nomatch member
      | exact unplaced rfl rfl rfl fun _ => rfl
      | exact unplaced rfl rfl rfl (by rintro ⟨axis, _⟩; fin_cases axis <;> rfl)
      | refine ⟨⟨by rintro ⟨_, _, _, _, _⟩; rfl, rfl, fun name named => ?_⟩, ?_⟩
    all_goals first
      | (obtain rfl := Option.some.inj named; exact unsized (by decide))
      | (rintro ⟨b, i, h, d, ⟨⟩⟩ a w cell
         locate cell
         simp only [Width.bytes]
         omega)
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun _ member => nomatch member⟩⟩
    · refine ⟨⟨by rintro ⟨_, _, _, _, _⟩; rfl, rfl, fun name named => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj named
        exact unsized (by decide)
      · rintro ⟨b, i, h, d, ⟨⟩⟩ ⟨b', i', h', d', ⟨⟩⟩ a w a' w' one two different
        locate one
        locate two
        by_cases same : b = b' ∧ i = i' ∧ h = h' ∧ d = d'
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := same
          exact absurd rfl different
        · simp only [Fin.ext_iff] at same
          simp only [Apart, Width.bytes]
          omega
    · refine ⟨⟨by rintro ⟨_, _, _, _⟩; rfl, rfl, fun name named => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj named
        exact unsized (by decide)
      · rintro ⟨b, h, i, ⟨⟩⟩ ⟨b', h', i', ⟨⟩⟩ a w a' w' one two different
        locate one
        locate two
        by_cases same : b = b' ∧ h = h' ∧ i = i'
        · obtain ⟨rfl, rfl, rfl⟩ := same
          exact absurd rfl different
        · simp only [Fin.ext_iff] at same
          simp only [Apart, Width.bytes]
          omega
  · rintro (_ | _ | k) view found <;> cases found
    · rintro ⟨b, i, h, d, ⟨⟩⟩ a w cell
      locate cell
      simp only [Width.bytes]
      omega
    · rintro ⟨b, h, i, ⟨⟩⟩ a w cell
      locate cell
      simp only [Width.bytes]
      omega

theorem satisfiable_expected : SatisfiableExpected := by
  refine ⟨sampleLaunch, sampleMemory, rfl, sample_legal, sample_divisible, sample_kernarg,
    ⟨⟨1, 2, 1, 128, 128, 128⟩, (), sampleInput, ?_⟩, ?_⟩
  · exact sample_holds sampleInput rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  · rintro ⟨B, Hk, G, D, Lq, Lk⟩ ⟨⟩ input held layout given
    obtain ⟨batch, heads, keyHeads, headDim, queries, keys⟩ := sample_sizes (input := input) held
    exact sample_placed batch keyHeads heads headDim queries keys layout given

theorem target_satisfiable_expected : TargetSatisfiableExpected := by
  intro target
  have same : ∀ L before, (targetMemSpec target ℝ).pre ℝ L before ↔ (memSpec ℝ).pre ℝ L before := by
    intro L before
    cases target
    · rfl
    · constructor <;> exact fun held =>
        { held with
          legal := { held.legal with }
          placed := fun sizes state input holds layout given =>
            { held.placed sizes state input holds layout given with } }
  obtain ⟨L, before, held⟩ := satisfiable_expected
  refine ⟨fun L before => ⟨same L before, ?_, fun after => ?_⟩, L, before, (same L before).mpr held⟩
  · cases target <;> rfl
  · cases target <;> exact ⟨Iff.rfl, Iff.rfl⟩

end AMDGPU.AITER.AttnFwd
