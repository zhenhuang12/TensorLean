import AMDGPU.AITER.BwdPreprocessSelect

/-! The list of compiled variants covers the domain, and each one is reached. -/

namespace AMDGPU.AITER.BwdPreprocess.Select

theorem variants_length : variants.length = 1440 := by decide +kernel

theorem headDim?_isSome {value : Nat} (range : 96 < value ∧ value ≤ 128 ∧ value % 8 = 0) :
    ∃ headDim, headDim? value = some headDim := by
  obtain ⟨low, high, multiple⟩ := range
  have : value = 104 ∨ value = 112 ∨ value = 120 ∨ value = 128 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> decide

theorem mem_variants {variant : Variant}
    (possible : variant.lengths ∈ lengthsFor variant.outDivisible variant.dOutDivisible) :
    variant ∈ variants := by
  obtain ⟨headDim, out, dOut, delta, outDivisible, dOutDivisible, lengths⟩ := variant
  simp only [variants, List.mem_flatMap, List.mem_map]
  exact ⟨headDim, by cases headDim <;> decide, out, mem_bools _, dOut, mem_bools _, delta, mem_bools _,
    outDivisible, mem_bools _, dOutDivisible, mem_bools _, lengths, possible, rfl⟩

theorem lengths_possible (call : Call) :
    call.lengths ∈ lengthsFor call.arguments.outStrides.divisible
      call.arguments.dOutStrides.divisible := by
  unfold Call.lengths
  split
  · simp only [lengthsFor, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inr ⟨_, mem_bools _, _, mem_bools _, _, mem_bools _, rfl⟩
  · dsimp only
    split
    · simp [lengthsFor]
    · split
      · simp [lengthsFor]
      · split
        · rename_i narrow
          simp [lengthsFor, narrow.1, narrow.2.1]
        · simp [lengthsFor]

theorem covers : Covers := by
  refine ⟨fun call domain _ => ?_, ?_⟩
  · obtain ⟨headDim, found⟩ := headDim?_isSome domain.headDim
    have selected := congrArg (Option.map fun headDim => ({
      headDim
      outWithin2GB := (PointerKind.of call.out).within2GB
      dOutWithin2GB := (PointerKind.of call.dOut).within2GB
      deltaWithin2GB := (PointerKind.of call.delta).within2GB
      outDivisible := call.arguments.outStrides.divisible
      dOutDivisible := call.arguments.dOutStrides.divisible
      lengths := call.lengths } : Variant)) found
    exact ⟨_, mem_variants (lengths_possible call), selected⟩
  · intro target cuCount tune config member
    cases target <;> cases tune <;> simp only [configs] at member <;> (try split at member) <;>
      revert config <;> decide

/-- A call that selects the variant. -/
def example' (variant : Variant) : Call :=
  let pointer (within : Bool) : Pointer := ⟨0, if within then 0 else 2 ^ 31⟩
  let strides (divisible : Bool) : Strides := if divisible then ⟨0, 0, 0⟩ else ⟨0, 8, 0⟩
  let sizes : Nat × Nat × Option (Nat × Pointer) := match variant.lengths with
    | .single => (1, 1, none)
    | .oneQuery => (2, 1, none)
    | .general => (1, 2, none)
    | .multiple => (1, 16, none)
    | .packed oneRow oneLongest within =>
      (1, if oneLongest then 1 else 2, some (if oneRow then 1 else 2, pointer within))
  { batch := 1, heads := sizes.1, headDim := variant.headDim.value, longest := sizes.2.1
    packed := sizes.2.2, out := pointer variant.outWithin2GB, dOut := pointer variant.dOutWithin2GB
    delta := pointer variant.deltaWithin2GB, outStrides := strides variant.outDivisible
    dOutStrides := strides variant.dOutDivisible }

theorem select_example : ∀ variant ∈ variants, select (example' variant) = some variant := by
  decide +kernel

theorem example_grid (variant : Variant) : 0 < (example' variant).batch ∧
    0 < (example' variant).heads ∧ 0 < (example' variant).longest := by
  obtain ⟨_, _, _, _, _, _, lengths⟩ := variant
  rcases lengths with _ | _ | _ | _ | ⟨_ | _, _ | _, _⟩ <;>
    exact ⟨Nat.one_pos, by simp [example'], by simp [example']⟩

theorem example_fits (variant : Variant) : (example' variant).arguments.Fit := by
  obtain ⟨_, _, _, _, out, dOut, lengths⟩ := variant
  unfold Arguments.Fit
  rcases lengths with _ | _ | _ | _ | ⟨_ | _, _ | _, _⟩ <;> cases out <;> cases dOut <;>
    simp [example', Call.arguments]

theorem tight : Tight := by
  intro variant member
  refine ⟨example' variant, ⟨?_, example_grid variant, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩,
    example_fits variant, select_example variant member⟩
  · obtain ⟨headDim, _⟩ := variant
    cases headDim <;> simp [example', HeadDim.value]
  all_goals
    obtain ⟨_, _, _, _, out, dOut, _⟩ := variant
    cases out <;> cases dOut <;> simp [example']

theorem wide_strides_are_large : WideStridesAreLarge := by
  intro stride size storageBytes many wide holds fits
  have : (1 : Int) ≤ (size : Int) - 1 := by omega
  have : stride ≤ ((size : Int) - 1) * stride := by nlinarith
  omega

end AMDGPU.AITER.BwdPreprocess.Select
