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
  refine ⟨fun call domain => ?_, ?_⟩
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

theorem reachable_length : reachable.length = 1120 := by decide +kernel

theorem served_length : served.length = 180 := by decide +kernel

theorem of_eq_one {value : Int} : IntKind.of value = .one ↔ value = 1 := by
  unfold IntKind.of
  split
  · simp_all
  · split <;> simp_all

/-- One row per head and fewer than `2^16` batches and heads leave `Delta` small. -/
theorem oneRow_small {call : Call} (domain : InPtxDomain call) (one : call.lengths.oneRow = true) :
    call.delta.storageBytes ≤ 2 ^ 31 - 1 := by
  rw [domain.allocated]
  have limits := domain.gridLimit
  unfold Call.lengths at one
  unfold Call.deltaElements
  cases packing : call.packed with
  | none =>
    simp only [packing, Call.arguments] at one ⊢
    split at one
    · rename_i single
      have product : call.heads * call.longest = 1 := by exact_mod_cast of_eq_one.mp single
      rw [Nat.mul_assoc, product]
      omega
    · split at one
      · cases one
      · split at one <;> cases one
  | some packed =>
    simp only [packing, Call.arguments] at one ⊢
    by_cases row : IntKind.of (packed.1 : Int) = .one
    · have : packed.1 = 1 := by exact_mod_cast of_eq_one.mp row
      rw [this]
      omega
    · simp only [row, decide_false, Lengths.oneRow] at one
      cases one

theorem select_reachable {call : Call} (domain : InPtxDomain call) {variant : Variant} (selected : select call = some variant) : variant ∈ reachable := by
  obtain ⟨other, member, same⟩ := covers.1 call domain.toInDomain
  cases Option.some.inj (selected.symm.trans same)
  refine List.mem_filter.mpr ⟨member, ?_⟩
  unfold select at selected
  obtain ⟨headDim, _, rfl⟩ := Option.map_eq_some_iff.mp selected
  dsimp only
  cases one : call.lengths.oneRow
  · simp
  · have small : call.delta.storageBytes ≤ 2147483647 := oneRow_small domain one
    simp [PointerKind.of, small]

/-- A call in the PTX domain that selects the variant, with `Delta` as AITER allocates it. The inputs
are views with strides 0 or 8, which may lie in a larger storage. -/
def ptxExample (variant : Variant) : Call :=
  let large := !variant.deltaWithin2GB
  let pointer (within : Bool) : Pointer := ⟨0, if within then 2 ^ 21 else 2 ^ 31⟩
  let strides (divisible : Bool) : Strides := if divisible then ⟨0, 0, 0⟩ else ⟨0, 8, 0⟩
  -- batches, heads, longest sequence, rows of a varlen batch
  let sizes : Nat × Nat × Nat × Option (Nat × Pointer) := match variant.lengths with
    | .single => (1, 1, 1, none)
    | .oneQuery => if large then (65535, 65535, 1, none) else (1, 2, 1, none)
    | .general => (1, 1, if large then 2 ^ 29 + 1 else 2, none)
    | .multiple => (1, 1, if large then 2 ^ 29 else 16, none)
    | .packed oneRow oneLongest within =>
      (1, 1, if oneLongest then 1 else 2, some
        (if oneRow then 1 else if large then 2 ^ 29 else 2, pointer within))
  let elements := match sizes.2.2.2 with
    | none => sizes.1 * sizes.2.1 * sizes.2.2.1
    | some (rows, _) => sizes.2.1 * rows
  { batch := sizes.1, heads := sizes.2.1, headDim := variant.headDim.value, longest := sizes.2.2.1
    packed := sizes.2.2.2, out := pointer variant.outWithin2GB, dOut := pointer variant.dOutWithin2GB
    delta := ⟨0, 4 * elements⟩, outStrides := strides variant.outDivisible
    dOutStrides := strides variant.dOutDivisible }

instance (call : Call) (pointer : Pointer) (strides : Strides) :
    Decidable (call.Holds pointer strides) := by
  unfold Call.Holds; split <;> infer_instance

instance (a : Arguments) : Decidable a.Fit := by unfold Arguments.Fit; infer_instance

instance (a : Arguments) : Decidable a.LengthsFit := by unfold Arguments.LengthsFit; infer_instance

/-- `InPtxDomain` as one decidable statement. -/
def ptxDomainHolds (call : Call) : Bool :=
  decide (96 < call.headDim ∧ call.headDim ≤ 128 ∧ call.headDim % 8 = 0) &&
  decide (0 < call.batch ∧ 0 < call.heads ∧ 0 < call.longest) &&
  decide (call.out.address % 16 = 0 ∧ call.dOut.address % 16 = 0 ∧ call.delta.address % 16 = 0) &&
  decide (∀ s ∈ [call.outStrides.batch, call.outStrides.head, call.outStrides.query],
    0 ≤ s ∧ s % 8 = 0) &&
  decide (∀ s ∈ [call.dOutStrides.batch, call.dOutStrides.head, call.dOutStrides.query],
    0 ≤ s ∧ s % 8 = 0) &&
  decide (call.batch < 2 ^ 16 ∧ call.heads < 2 ^ 16) &&
  decide (call.longest < 2 ^ 31 ∧ ∀ packed ∈ call.packed, packed.1 < 2 ^ 31) &&
  decide (call.delta.storageBytes = 4 * call.deltaElements) &&
  decide (call.Holds call.out call.outStrides) && decide (call.Holds call.dOut call.dOutStrides) &&
  decide (∀ packed ∈ call.packed, 4 * (call.batch + 1) ≤ packed.2.storageBytes)

theorem ptxDomain_of_holds {call : Call} (holds : ptxDomainHolds call = true) : InPtxDomain call := by
  simp only [ptxDomainHolds, Bool.and_eq_true, decide_eq_true_eq] at holds
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨head, grid⟩, aligned⟩, out⟩, dOut⟩, limit⟩, lengths⟩, allocated⟩, outHolds⟩, dOutHolds⟩,
    offsets⟩ := holds
  exact ⟨⟨head, grid, aligned, out, dOut⟩, limit, lengths, allocated, outHolds, dOutHolds, offsets⟩

theorem ptxExample_works : ∀ variant ∈ reachable,
    (ptxDomainHolds (ptxExample variant) && decide (ptxExample variant).arguments.Fit &&
      decide (select (ptxExample variant) = some variant)) = true := by
  decide +kernel

theorem reachable_exact : ReachableExact := by
  refine fun variant => ⟨fun member => ?_, fun ⟨call, domain, _, selected⟩ =>
    select_reachable domain selected⟩
  have works := ptxExample_works variant member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at works
  exact ⟨_, ptxDomain_of_holds works.1.1, works.1.2, works.2⟩

theorem served_exact : ServedExact := by
  intro call domain variant selected
  have member := select_reachable domain selected
  unfold select at selected
  obtain ⟨headDim, _, rfl⟩ := Option.map_eq_some_iff.mp selected
  refine ⟨fun within => ?_, fun within => List.mem_filter.mpr ⟨member, ?_⟩⟩
  · simpa [PointerKind.of, and_assoc] using (List.mem_filter.mp within).2
  · simpa [PointerKind.of, and_assoc] using within

end AMDGPU.AITER.BwdPreprocess.Select
