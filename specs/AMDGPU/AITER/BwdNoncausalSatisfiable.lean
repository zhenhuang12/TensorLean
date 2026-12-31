import AMDGPU.AITER.BwdNoncausalLayout
import AMDGPU.AITER.SampleLaunch

/-!
A launch of `bwd_kernel_fused_noncausal` meets every precondition of its specification, and those of the
certificate of its results: one batch of two heads, 128 queries and 128 keys, with zeros in every tensor.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausal

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Lowering.Contract AMDGPU.Shared.Flash2 Sample
open private i32 tensorAt from AMDGPU.AITER.BwdNoncausal

/-- `Q`, `K`, `V`, `DO`, `M` and `Delta` at 1 to 6 MiB and `DQ`, `DK` and `DV` at 7 to 9, all contiguous.
The scale is `128 ** -0.5` in fp32. -/
def sampleKernarg : Memory := segment
  [0x100000, 0, 0x200000, 0, 0x300000, 0, 0x3db504f3, 0, 0x400000, 0, 0x700000, 0, 0x800000, 0,
    0x900000, 0, 0x500000, 0, 0x600000, 0, 32768, 16384, 128, 32768, 16384, 128, 32768, 16384, 128, 32768,
    16384, 128, 32768, 16384, 128, 32768, 16384, 128, 256, 128, 256, 128, 32768, 16384, 128, 0, 0, 0, 0, 0,
    0, 128, 128]

def sampleLaunch : Lowering.Dispatch :=
  { groups := ⟨2, 2, 1⟩, groupSize := ⟨256, 1, 1⟩, kernargBase := 65536, kernarg := sampleKernarg }

def sampleMemory : Memory := launchMemory 232 sampleKernarg

theorem sample_legal : sampleLaunch.Legal abi := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, by decide, by decide, by decide, by simp [abi]⟩
  · intro axis; cases axis <;> decide
  · intro axis; cases axis <;> decide

theorem sample_kernarg : sampleLaunch.KernargIn abi sampleMemory := by
  intro k inside
  have inside : k < 232 := inside
  change launchMemory 232 sampleKernarg (65536 + k) = sampleKernarg k
  unfold launchMemory
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- The arguments' values. -/
theorem sample_arguments :
    loadNat sampleLaunch.kernarg 0 8 = 0x100000 ∧ loadNat sampleLaunch.kernarg 8 8 = 0x200000 ∧
      loadNat sampleLaunch.kernarg 16 8 = 0x300000 ∧ loadNat sampleLaunch.kernarg 32 8 = 0x400000 ∧
      loadNat sampleLaunch.kernarg 40 8 = 0x700000 ∧ loadNat sampleLaunch.kernarg 48 8 = 0x800000 ∧
      loadNat sampleLaunch.kernarg 56 8 = 0x900000 ∧ loadNat sampleLaunch.kernarg 64 8 = 0x500000 ∧
      loadNat sampleLaunch.kernarg 72 8 = 0x600000 ∧
      loadInt sampleLaunch.kernarg 80 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 84 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 88 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 92 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 96 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 100 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 104 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 108 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 112 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 116 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 120 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 124 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 128 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 132 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 136 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 140 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 144 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 148 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 152 .w32 true = 256 ∧
      loadInt sampleLaunch.kernarg 156 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 160 .w32 true = 256 ∧
      loadInt sampleLaunch.kernarg 164 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 168 .w32 true = 32768 ∧
      loadInt sampleLaunch.kernarg 172 .w32 true = 16384 ∧
      loadInt sampleLaunch.kernarg 176 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 204 .w32 true = 128 ∧
      loadInt sampleLaunch.kernarg 208 .w32 true = 128 := by
  decide +kernel

theorem sample_scale : floatValue .fp32 (loadNat sampleLaunch.kernarg 24 4) =
    some (.ofReal (11863283 / 134217728)) := by decide +kernel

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
  simp only [sample_arguments] at held
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, heads, keyHeads, headDim, -, queries, keys, grid, -⟩ := held
  exact ⟨grid.symm, heads, keyHeads, headDim, by omega, by omega⟩

/-- Zeros in the tensors of one batch. -/
def zeroInput : Inputs ℝ 1 2 1 128 128 128 where
  toBatchAttn := AttnFwd.sampleInput
  dout _ _ _ _ := 0
  softmax_lse _ _ _ := 0
  delta _ _ _ := 0

/-- Every score is 0, and so is the stored log-sum-exp. -/
theorem zero_probability : zeroInput.ProbabilityInRange := by
  intro b h i j
  obtain ⟨sees, value⟩ := AttnFwd.sample_score b h i j
  have one : probability zeroInput b h i j = Real.exp (0 - 0) := by
    rw [probability, ite_eq_left (show Sees (zeroInput.problem b) i j from sees)]
    exact congrArg (fun x => Real.exp (x - 0)) value
  rw [probability_eq, one, sub_zero, Real.exp_zero]
  norm_num

set_option maxHeartbeats 1600000 in
theorem sample_holds {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) (batch : B = 1)
    (keyHeads : Hk = 2) (heads : Hk * G = 2) (headDim : D = 128) (queries : Lq = 128) (keys : Lk = 128)
    (scale : input.scale_softmax = 11863283 / 134217728) (softcap : input.softcap = 0)
    (alibi : input.alibi_slopes = none) (left : input.window_size_left = -1)
    (right : input.window_size_right = -1) (q : ∀ b i h d, input.q b i h d = 0)
    (k : ∀ b j g d, input.k b j g d = 0) (v : ∀ b j g d, input.v b j g d = 0)
    (dout : ∀ b i h d, input.dout b i h d = 0) (lse : ∀ b h i, input.softmax_lse b h i = 0)
    (delta : ∀ b h i, input.delta b h i = 0) : SampleHolds input := by
  unfold SampleHolds
  amd_lowered_simp [spec, vars, i32, tensorAt]
  simp only [sample_arguments, scale, softcap, alibi, left, right, q, k, v, dout, lse, delta, sampleMemory]
  refine ⟨?_, fun b i h d => zero_stored ?_ (by decide +kernel),
    fun b i h d => zero_stored ?_ (by decide +kernel), fun b i h d => zero_stored ?_ (by decide +kernel),
    fun b i h d => zero_stored ?_ (by decide +kernel), fun b h i => zero_stored ?_ (by decide +kernel),
    fun b h i => zero_stored ?_ (by decide +kernel), ⟨_, sample_scale, ?_⟩, ?_⟩
  · subst queries keys
    norm_num [sigmaRange]
  · push_cast; omega
  · push_cast; omega
  · push_cast; omega
  · push_cast; omega
  · push_cast; omega
  · push_cast; omega
  · exact congrArg ExtReal.ofReal (by norm_num)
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
  refine placed (split := 0x700000) (size := 0x100000) ?_ ?_ ?_ (by norm_num) (by norm_num) (by simp)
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
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨?_, fun _ member => nomatch member⟩⟩⟩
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
  · rintro (_ | _ | _ | k) view found <;> cases found <;>
    · rintro ⟨b, i, h, d, ⟨⟩⟩ a w cell
      locate cell
      simp only [Width.bytes]
      omega

theorem zero_holds : (memSpec ℝ).Holds ℝ sampleLaunch sampleMemory ⟨1, 2, 1, 128, 128, 128⟩ () zeroInput :=
  sample_holds zeroInput rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl

theorem zero_placed (sizes state input)
    (held : (memSpec ℝ).Holds ℝ sampleLaunch sampleMemory sizes state input) (layout)
    (given : ((memSpec ℝ).spec sizes).Layout = some layout) :
    Placed ℝ (memSpec ℝ).binding sampleLaunch sampleMemory layout (memSpec ℝ).abi (memSpec ℝ).stateViews := by
  obtain ⟨B, Hk, G, D, Lq, Lk⟩ := sizes
  obtain ⟨batch, heads, keyHeads, headDim, queries, keys⟩ := sample_sizes (input := input) held
  exact sample_placed batch keyHeads heads headDim queries keys layout given

/-- The preconditions of `memSpec` hold of some launch. -/
theorem satisfiable : ∃ L before, (memSpec ℝ).pre ℝ L before :=
  ⟨sampleLaunch, sampleMemory, rfl, sample_legal, sample_divisible, sample_kernarg, ⟨_, _, _, zero_holds⟩,
    zero_placed⟩

/-- So do those of the certificate of the results. -/
theorem tolerance_satisfiable : ∃ L before, (toleranceMemSpec ℝ).pre ℝ L before := by
  refine ⟨sampleLaunch, sampleMemory, rfl, sample_legal, sample_divisible, sample_kernarg,
    ⟨⟨1, 2, 1, 128, 128, 128⟩, (), zeroInput, ⟨zero_holds.1, zero_probability⟩, zero_holds.2⟩, ?_⟩
  intro sizes state input held
  exact zero_placed sizes state input ⟨held.1.1, held.2⟩

end AMDGPU.AITER.BwdNoncausal
