import AMDGPU.AITER.AttentionSelect
import AMDGPU.AITER.AttnFwdLayout
import AMDGPU.AITER.BwdNoncausalLayout

/-! The launches of the PTX attention kernels divide as `AttentionSelect` says. -/

noncomputable section

namespace AMDGPU.AITER.AttentionSelect

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Shared
open BwdPreprocess.Select (IntKind PointerKind)

theorem parts (select : Call → Option Variant) (captures : List Variant) (call : Call) :
    Parts select captures call := by
  unfold Parts Served Uncaptured Rejected
  cases select call with
  | none => simp
  | some variant => by_cases captured : variant ∈ captures <;> simp [captured]

theorem forward_covers_expected : ForwardCoversExpected := by
  intro B Hk G D seqlen_q seqlen_k input call same
  refine ⟨parts _ _ _, ?_, fun variant selected => ?_⟩
  · rw [Rejected, forward, ← same.softcap]
    split <;> simp_all
  · unfold forward at selected
    split at selected
    · cases selected
    · exact (Option.some.inj selected).symm

theorem backward_covers_expected : BackwardCoversExpected := by
  intro B Hk G D Lk Nsplit seqlen_q seqlen_k input call same
  refine ⟨parts _ _ _, ?_, fun variant selected => ?_⟩
  · simp [Rejected, backward, same.softcap]
  · unfold backward at selected
    split at selected
    · cases selected
    · exact (Option.some.inj selected).symm

/-! ### The captured variants -/

/-- Names paired with their values are the given pairs. -/
theorem pairs_eq_iff {α : Type} (value : String → α) (names : List String) (pairs : List (String × α)) :
    (names.map fun name => (name, value name)) = pairs ↔
      names = pairs.map Prod.fst ∧ ∀ pair ∈ pairs, value pair.1 = pair.2 := by
  constructor
  · rintro rfl
    simp [Function.comp_def]
  · rintro ⟨rfl, same⟩
    rw [List.map_map]
    refine (List.map_congr_left fun pair member => ?_).trans (List.map_id pairs)
    exact Prod.ext rfl (same pair member)

theorem pointer_kind_iff (call : Call) (name : String) :
    call.pointerKind name = ⟨true, true⟩ ↔ call.AlignedSmall name := by
  simp [Call.pointerKind, PointerKind.of, Call.AlignedSmall]

theorem integer_kind_iff (call : Call) (ones multiples : List String) (name : String) :
    IntKind.of (call.env.value name) =
        (if name ∈ ones then .one else .int32 (decide (name ∈ multiples))) ↔
      call.IntegerAs ones multiples name := by
  unfold Call.IntegerAs IntKind.of
  by_cases one : name ∈ ones <;> by_cases unit : call.env.value name = 1
  · simp [one, unit]
  · rw [ite_eq_right unit, ite_eq_left one, ite_eq_left one]
    split_ifs <;> simp [unit]
  · simp [one, unit]
  · rw [ite_eq_right unit, ite_eq_right one, ite_eq_right one]
    split_ifs with fits
    · rw [and_iff_right unit, and_iff_right fits, IntKind.int32.injEq, decide_eq_decide]
    · simp only [false_iff]
      exact fun kind => fits kind.2.1

/-- What a call that selects a captured variant passes. -/
theorem variant_eq_iff (call : Call) (kernel : Kernel) (constants : List (String × ℤ)) (scale : Option ℚ)
    (pointers ones multiples integers : List String) :
    call.variant kernel =
        ⟨kernel, .bf16, constants, scale, alignedSmall pointers, integerKinds ones multiples integers⟩ ↔
      call.format = .bf16 ∧
      (kernel.constants = constants.map Prod.fst ∧ ∀ entry ∈ constants, call.env.value entry.1 = entry.2) ∧
      (if kernel = .attnFwd then some call.scale else none) = scale ∧
      (kernel.pointers.filter (· ∈ call.given) = pointers ∧ ∀ name ∈ pointers, call.AlignedSmall name) ∧
      kernel.integers.filter (· ∈ call.given) = integers ∧
        ∀ name ∈ integers, call.IntegerAs ones multiples name := by
  simp only [Call.variant, Variant.mk.injEq, true_and, pairs_eq_iff, alignedSmall, integerKinds,
    List.map_map, List.forall_mem_map, pointer_kind_iff, integer_kind_iff]
  simp only [Function.comp_def, List.map_id']

theorem forward_capture_iff (build : AttnFwd.Build) (call : Call) :
    forward call = some (forwardCapture build) ↔
      call.softcapped = false ∧ call.variant .attnFwd = forwardCapture build := by
  unfold forward
  constructor
  · intro selected
    split at selected
    · cases selected
    · next accepted => exact ⟨by simpa using (not_or.mp accepted).1, Option.some.inj selected⟩
  · rintro ⟨plain, same⟩
    have dense : call.env.value "IS_VARLEN" = 0 :=
      ((variant_eq_iff _ _ _ _ _ _ _ _).mp same).2.1.2 ("IS_VARLEN", 0) (by simp)
    rw [ite_eq_right (by simp [plain, Call.EmptyVarlen, dense]), same]

theorem backward_capture_iff (call : Call) :
    backward call = some backwardCapture ↔
      call.softcapped = false ∧ call.causal = false ∧ call.variant .bwdNoncausal = backwardCapture := by
  unfold backward
  cases call.softcapped <;> cases causal : call.causal <;> simp
  intro same
  exact absurd (congrArg Variant.kernel same) (by simp [Call.variant, backwardCapture])

theorem forward_served_expected : ForwardServedExpected := by
  intro build call
  rw [forward_capture_iff, forwardCapture, variant_eq_iff]
  have names : Kernel.attnFwd.integers.drop 3 =
    ["stride_qz", "stride_qh", "stride_qm", "stride_qk", "stride_kz", "stride_kh", "stride_kn", "stride_kk",
      "stride_vz", "stride_vh", "stride_vk", "stride_vn", "stride_oz", "stride_oh", "stride_om",
      "stride_on", "stride_bz", "stride_bh", "stride_bm", "stride_bn", "stride_az", "stride_ah",
      "stride_sz", "stride_sh", "stride_sm", "stride_sn", "stride_lse_z", "stride_lse_h", "stride_lse_m",
      "philox_seed", "philox_offset_base"] := rfl
  rw [names]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [ite_eq_left rfl, Option.some.injEq,
    and_iff_right (a := Kernel.attnFwd.constants = List.map Prod.fst _) rfl]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  tauto

theorem backward_served_expected : BackwardServedExpected := by
  intro call
  rw [backward_capture_iff, backwardCapture, variant_eq_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [and_iff_right (a := Kernel.bwdNoncausal.constants = List.map Prod.fst _) rfl,
    and_iff_right (a := (if Kernel.bwdNoncausal = .attnFwd then some call.scale else none) = none) rfl]
  have pointers : Kernel.bwdNoncausal.pointers.take 9 =
    ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"] := rfl
  have integers : Kernel.bwdNoncausal.integers.filter
        (· ∉ ["stride_descale_q_z", "stride_descale_k_z", "stride_descale_v_z", "philox_seed",
          "philox_offset_base"]) =
    ["stride_qb", "stride_qh", "stride_qm", "stride_qd", "stride_kb", "stride_kh", "stride_kn", "stride_kd",
      "stride_vb", "stride_vh", "stride_vn", "stride_vd", "stride_dqb", "stride_dqh", "stride_dqm",
      "stride_dqd", "stride_dkb", "stride_dkh", "stride_dkn", "stride_dkd", "stride_dvb", "stride_dvh",
      "stride_dvn", "stride_dvd", "stride_lse_b", "stride_lse_h", "stride_lse_m", "stride_delta_b",
      "stride_delta_h", "stride_delta_m", "stride_dob", "stride_doh", "stride_dom", "stride_dod",
      "stride_dropoutb", "stride_dropouth", "stride_dropoutm", "stride_dropoutn", "stride_az", "stride_ah",
      "max_seqlen_q", "max_seqlen_k"] := by decide
  dsimp only
  rw [pointers, integers]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  tauto

/-! ### The contracts of the captured variants -/

/-- The value that a binding fixes is one of `fixed`. -/
def FixedIn (fixed : List (String × ℤ)) (entry : String × SrcVar) : Prop :=
  match entry.2 with
  | .compileTime value => (entry.1, value) ∈ fixed
  | _ => True

instance (fixed : List (String × ℤ)) (entry : String × SrcVar) : Decidable (FixedIn fixed entry) := by
  unfold FixedIn
  split <;> infer_instance

/-- The divisor is 16, of a pointer or of an integer that is a multiple of it. -/
def DividesKnown (pointers ones multiples integers : List String) (entry : String × ℕ) : Prop :=
  entry.2 = 16 ∧ (entry.1 ∈ pointers ∨ entry.1 ∈ integers ∧ entry.1 ∉ ones ∧ entry.1 ∈ multiples)

instance (pointers ones multiples integers : List String) (entry : String × ℕ) :
    Decidable (DividesKnown pointers ones multiples integers entry) := by
  unfold DividesKnown
  infer_instance

theorem meets {call : Call} {vars : List (String × SrcVar)} {divisibleBy : List (String × ℕ)}
    {fixed : List (String × ℤ)} {pointers ones multiples integers : List String}
    (values : ∀ entry ∈ fixed, call.env.value entry.1 = entry.2)
    (addresses : ∀ name ∈ pointers, 0 ≤ call.env.value name ∧ call.AlignedSmall name)
    (kinds : ∀ name ∈ integers, call.IntegerAs ones multiples name)
    (covered : ∀ entry ∈ vars, FixedIn fixed entry)
    (known : ∀ entry ∈ divisibleBy, DividesKnown pointers ones multiples integers entry) :
    Meets call vars divisibleBy := by
  constructor
  · rintro ⟨name, bound⟩ member value rfl
    exact values _ (covered _ member)
  · rintro ⟨name, divisor⟩ member
    obtain ⟨rfl, pointer | ⟨integer, plain, multiple⟩⟩ := known _ member
    · obtain ⟨positive, aligned, -⟩ := addresses _ pointer
      dsimp only at positive aligned ⊢
      omega
    · have kind := kinds _ integer
      rw [Call.IntegerAs, ite_eq_right plain] at kind
      exact Int.dvd_of_emod_eq_zero (kind.2.2.mpr multiple)

/-- A tensor in a storage of at most `2 ^ 31 - 1` bytes. -/
theorem small_storage {elements bytes : ℤ} {storage : ℕ} (holds : elements * bytes ≤ storage)
    (small : storage ≤ 2 ^ 31 - 1) : AttnFwd.SmallStorage elements bytes := by
  unfold AttnFwd.SmallStorage
  omega

theorem without_slopes {env : SourceEnv} {given : Bool} (flag : Flag (env.value "USE_ALIBI") given)
    (off : env.value "USE_ALIBI" = 0) : given = false := by
  cases given
  · rfl
  · rw [Shared.Flag, off] at flag
    simp at flag

/-- Each build has keys, and a scale between `2 ^ -126` and 1. -/
theorem builds_in_range : ∀ build ∈ forwardBuilds, 0 < build.keys ∧ 0 < build.keyHeads ∧
    (1 / 2 ^ 126 : ℚ) ≤ build.scale ∧ build.scale ≤ 1 := by
  simp only [forwardBuilds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    AttnFwd.Build.square, AttnFwd.Build.tiled, AttnFwd.Build.sharedHeads]
  norm_num

theorem forward_contract_expected : ForwardContractExpected := by
  intro build member B Hk G D Lq Lk input call layout given same host selected
  obtain ⟨plain, variant⟩ := (forward_capture_iff build call).mp selected
  obtain ⟨-, ⟨-, values⟩, scale, ⟨-, pointers⟩, -, integers⟩ := (variant_eq_iff _ _ _ _ _ _ _ _).mp variant
  have value (name : String) (number : ℤ) (listed : (name, number) ∈ (forwardCapture build).constants) :
      call.env.value name = number := values _ listed
  obtain ⟨keys, keyHeads, normal, below⟩ := builds_in_range build member
  have uncapped : input.softcap = 0 := by
    by_contra capped
    rw [same.softcap.mpr capped] at plain
    cases plain
  have slopes := without_slopes same.slopes (value _ _ (by simp [forwardCapture]))
  have fixedScale : input.scale_softmax = build.scale := by
    rw [← same.scale, Option.some.inj scale]
  have small (name : String) (listed : name ∈ ["Q", "K", "V", "LSE", "Out"]) := (pointers name listed).2
  refine ⟨?_, ?_, uncapped, fixedScale, ?_⟩
  · obtain ⟨other, found, -, launches⟩ := AttnFwd.launch_expected B Hk G D Lq Lk
    obtain rfl := Option.some.inj (given.symm.trans found)
    have holds := host.holds
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at holds
    refine (launches _ _).mpr ⟨same.slopes, same.window.1, ?_, same.heads.1, same.heads.2,
      same.headDim _ (by simp [Kernel.headDims]), same.headDim _ (by simp [Kernel.headDims]),
      host.lengths.1, host.lengths.2, ?_, ?_, ⟨?_, ?_⟩, host.strides,
      ⟨small_storage holds.1 (small _ (by simp)), small_storage holds.2.1 (small _ (by simp)),
        small_storage holds.2.2.1 (small _ (by simp)), small_storage holds.2.2.2 (small _ (by simp)),
        small_storage host.sumsHold (small _ (by simp))⟩,
      fun pointer listed => (host.addresses pointer listed).2⟩
    · have causal := same.causal rfl
      rw [value "IS_CAUSAL" 0 (by simp [forwardCapture])] at causal
      have acausal : call.causal = false := by
        cases found : call.causal
        · rfl
        · rw [Shared.Flag, found] at causal
          simp at causal
      simpa [acausal] using same.window.2
    · rw [host.tile]
      exact host.grid
    · intro name listed
      refine value name 0 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [forwardCapture]
    · rw [value "MAX_SEQLENS_K" build.keys (by simp [forwardCapture])]
      exact_mod_cast keys
    · rw [value "HK" build.keyHeads (by simp [forwardCapture])]
      exact_mod_cast keyHeads
  · refine meets (fixed := (forwardCapture build).constants ++ [("BLOCK_M", 128), ("stride_qk", 1),
        ("stride_kk", 1), ("stride_vn", 1), ("stride_on", 1), ("stride_lse_m", 1)])
      (fun entry listed => ?_) (fun name listed => ⟨(host.addresses name listed).1, pointers name listed⟩)
      integers ?_ ?_
    · rcases List.mem_append.mp listed with constant | other
      · exact values _ constant
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
        rcases other with rfl | rfl | rfl | rfl | rfl | rfl
        · exact host.tile
        all_goals exact (ite_eq_left (by simp)).mp (integers _ (by simp))
    · simp only [forwardBuilds, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    · simp only [forwardBuilds, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
  · rw [AttnFwd.domain_expected]
    refine and_iff_left ⟨⟨?_, ?_⟩, by rw [uncapped]; norm_num, .inl uncapped, fun slope found => ?_⟩
    · have lower := (Rat.cast_le (K := ℝ)).mpr normal
      push_cast at lower
      rwa [fixedScale]
    · have upper := (Rat.cast_le (K := ℝ)).mpr below
      push_cast at upper
      rwa [fixedScale]
    · rw [found] at slopes
      cases slopes

theorem backward_contract_expected : BackwardContractExpected := by
  intro B Hk G D Lq Lk input call layout given keys same host selected
  obtain ⟨plain, acausal, variant⟩ := (backward_capture_iff call).mp selected
  obtain ⟨-, ⟨-, values⟩, -, ⟨-, pointers⟩, -, integers⟩ := (variant_eq_iff _ _ _ _ _ _ _ _).mp variant
  have value (name : String) (number : ℤ) (listed : (name, number) ∈ backwardCapture.constants) :
      call.env.value name = number := values _ listed
  have uncapped : input.softcap = 0 := by
    by_contra capped
    rw [same.softcap.mpr capped] at plain
    cases plain
  have slopes : input.alibi_slopes.isSome = false :=
    without_slopes same.slopes (value _ _ (by simp [backwardCapture]))
  have small (name : String) (listed : name ∈ ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"]) :=
    (pointers name listed).2
  refine ⟨?_, ?_, uncapped, (BwdNoncausal.domain_expected B Hk G D Lq Lk input uncapped
    (Option.isNone_iff_eq_none.mp (by simpa using slopes))).symm⟩
  · obtain ⟨other, found, -, launches⟩ := BwdNoncausal.launch_expected B Hk G D Lq Lk
    obtain rfl := Option.some.inj (given.symm.trans found)
    have holds := host.holds
    have sums := host.sumsHold
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at holds sums
    refine (launches _ _).mpr ⟨same.slopes, same.window.1, ?_, same.heads.1, same.heads.2,
      same.headDim _ (by simp [Kernel.headDims]), same.headDim _ (by simp [Kernel.headDims]),
      host.lengths.1, host.lengths.2, ?_, ?_, ⟨?_, ?_⟩, host.strides,
      ⟨small_storage holds.1 (small _ (by simp)), small_storage holds.2.1 (small _ (by simp)),
        small_storage holds.2.2.1 (small _ (by simp)), small_storage holds.2.2.2.1 (small _ (by simp)),
        small_storage holds.2.2.2.2.1 (small _ (by simp)),
        small_storage holds.2.2.2.2.2.1 (small _ (by simp)),
        small_storage holds.2.2.2.2.2.2 (small _ (by simp)), small_storage sums.1 (small _ (by simp)),
        small_storage sums.2 (small _ (by simp))⟩, fun pointer listed => (host.addresses pointer listed).2⟩
    · exact (ite_eq_right (by simp [acausal])).symm.trans same.window.2
    · rw [host.tile, show (if call.env.value "max_seqlen_q" < call.env.value "max_seqlen_k" then
        call.env.value "max_seqlen_k" else call.env.value "max_seqlen_q") =
          max (call.env.value "max_seqlen_q") (call.env.value "max_seqlen_k") by
        split_ifs <;> omega]
      exact host.grid
    · intro name listed
      refine value name 0 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> simp [backwardCapture]
    · rw [host.lengths.2]
      exact_mod_cast keys
    · rw [value "HK" 2 (by simp [backwardCapture])]
      norm_num
  · refine meets (fixed := backwardCapture.constants ++ [("BLOCK_N1", 64), ("stride_qd", 1),
        ("stride_kd", 1), ("stride_vd", 1), ("stride_dqd", 1), ("stride_dkd", 1), ("stride_dvd", 1),
        ("stride_lse_m", 1), ("stride_delta_m", 1), ("stride_dod", 1)])
      (fun entry listed => ?_) (fun name listed => ⟨(host.addresses name listed).1, pointers name listed⟩)
      integers (by decide) (by decide)
    rcases List.mem_append.mp listed with constant | other
    · exact values _ constant
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
      rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact host.tile
      all_goals exact (ite_eq_left (by simp)).mp (integers _ (by simp))

/-! ### Samples -/

instance (select : Call → Option Variant) (captures : List Variant) (call : Call) :
    Decidable (Served select captures call) := by
  unfold Served
  infer_instance

/-- A call that AITER accepts selects a variant that is not captured, unless it is one of the captured. -/
theorem uncaptured_iff (select : Call → Option Variant) (captures : List Variant) (call : Call) :
    Uncaptured select captures call ↔ ∃ variant ∈ (select call).toList, variant ∉ captures := by
  simp [Uncaptured, and_comm]

theorem forward_boundary_expected : ForwardBoundaryExpected := by
  simp only [ForwardBoundaryExpected, uncaptured_iff, Rejected]
  decide +kernel

theorem backward_boundary_expected : BackwardBoundaryExpected := by
  simp only [BackwardBoundaryExpected, uncaptured_iff, Rejected]
  decide +kernel

theorem configs_expected : ConfigsExpected := by
  refine ⟨by decide, fun target tune => ?_, fun target => ?_⟩
  · cases target <;> cases tune <;> decide
  · cases target <;> decide

end AMDGPU.AITER.AttentionSelect

end
