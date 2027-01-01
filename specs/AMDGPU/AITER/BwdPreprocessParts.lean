import AMDGPU.AITER.BwdPreprocessGoalProof
import AMDGPU.AITER.BwdPreprocessPlacedGoal
import AMDGPU.AITER.BwdPreprocessSample

/-!
`Serves` implies the statement of every declaration of the four Goals on the part of the domain with
storages of at most `2^31 - 1` bytes. `PartAt.of_serves` is used for each variant and config of a code object.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware)
open AMDGPU.Reconstruct.Numerics (unit32 eta32 numberOf product)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-! ### The error of a reduction -/

theorem depth_operands (x y : ℕ → Word) (tree : DotTree) :
    (Source.operandsOf x y tree).depth = tree.roundings := by
  induction tree <;>
    simp only [Source.operandsOf, Reconstruct.Numerics.DotTree.depth, DotTree.roundings, *] <;> omega

/-- Any order with at most ten roundings on a path is within ten roundings of the magnitudes. -/
theorem Reduces.error {tree : DotTree} (reduces : Reduces tree) (target : Target) {x y : ℕ → Word} {p q : ℕ → ℚ}
    (left : ∀ d < 128, F32.number? (x d) = some (p d)) (right : ∀ d < 128, F32.number? (y d) = some (q d))
    (small : ∀ d < 128, |p d| ≤ 6 ∧ |q d| ≤ 6) :
    ∃ result, F32.number? (tree.eval target x y) = some result ∧
      |result - ∑ d ∈ Finset.range 128, p d * q d| ≤
        (10 + 1 / 1000) / 2 ^ 24 * ∑ d ∈ Finset.range 128, |p d * q d| + 1 / 2 ^ 142 := by
  set given := Source.operandsOf x y tree with operands
  have sums (f : Word × Word → ℚ) : (given.pairs.map f).sum = ∑ d ∈ Finset.range 128, f (x d, y d) := by
    rw [operands, Source.operandsOf_pairs, List.map_map, (reduces.once.map _).sum_eq, Finset.sum_range,
      Source.sum_range]
    rfl
  have products (d : ℕ) (inside : d ∈ Finset.range 128) : product (x d, y d) = p d * q d := by
    have inside := Finset.mem_range.mp inside
    simp only [product, numberOf, left d inside, right d inside, Option.getD_some]
  have exact : given.exact = ∑ d ∈ Finset.range 128, p d * q d := by
    rw [Reconstruct.Numerics.DotTree.exact, sums]
    exact Finset.sum_congr rfl products
  have magnitude : given.magnitude = ∑ d ∈ Finset.range 128, |p d * q d| := by
    rw [Reconstruct.Numerics.DotTree.magnitude, sums]
    exact Finset.sum_congr rfl fun d inside => by rw [products d inside]
  have positive : (0 : ℚ) < unit32 := Reconstruct.Numerics.unit32_pos
  have underflowing : (0 : ℚ) < eta32 := Reconstruct.Numerics.eta32_pos
  have growth : given.growth ≤ (1 + unit32) ^ 10 := by
    rw [Reconstruct.Numerics.DotTree.growth, operands, depth_operands]
    exact pow_le_pow_right₀ (by linarith) reduces.depth
  have grows : 0 ≤ given.growth := by
    rw [Reconstruct.Numerics.DotTree.growth]; positivity
  have length : given.pairs.length = 128 := by
    rw [operands, Source.operandsOf_pairs, List.length_map, reduces.once.length_eq, List.length_range]
  have underflow : given.underflow ≤ (1 + unit32) ^ 10 * 128 * eta32 := by
    rw [Reconstruct.Numerics.DotTree.underflow, length]
    push_cast
    gcongr
  have low : 0 ≤ given.underflow := by
    rw [Reconstruct.Numerics.DotTree.underflow]; positivity
  have nonneg : 0 ≤ ∑ d ∈ Finset.range 128, |p d * q d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bounded : ∑ d ∈ Finset.range 128, |p d * q d| ≤ 4608 := by
    calc ∑ d ∈ Finset.range 128, |p d * q d| ≤ ∑ _d ∈ Finset.range 128, (36 : ℚ) :=
          Finset.sum_le_sum fun d inside => by
            have small := small d (Finset.mem_range.mp inside)
            rw [abs_mul]
            calc |p d| * |q d| ≤ 6 * 6 := mul_le_mul small.1 small.2 (abs_nonneg _) (by norm_num)
              _ = 36 := by norm_num
      _ = 4608 := by simp; norm_num
  have finite : given.FiniteOperands := by
    intro pair member
    rw [operands, Source.operandsOf_pairs, List.mem_map] at member
    obtain ⟨d, inside, rfl⟩ := member
    have bound : d < 128 := List.mem_range.mp (reduces.once.mem_iff.mp inside)
    exact ⟨Option.isSome_of_eq_some (left d bound), Option.isSome_of_eq_some (right d bound)⟩
  have range : given.InRange := by
    have scaled : given.growth * given.magnitude ≤ (1 + unit32) ^ 10 * 4608 := by
      rw [magnitude]; exact mul_le_mul growth bounded nonneg (by positivity)
    have top : (1 + unit32) ^ 10 * 4608 + (1 + unit32) ^ 10 * 128 * eta32 < 4609 := by
      norm_num [unit32, eta32]
    have low : 0 ≤ given.growth * given.magnitude + given.underflow := by
      rw [magnitude]; positivity
    rw [Reconstruct.Numerics.DotTree.InRange, F32.NoOverflow, F32.maxFinite_eq, abs_of_nonneg low]
    refine lt_of_le_of_lt (by linarith) (lt_trans top ?_)
    norm_num
  obtain ⟨result, value, close⟩ := Reconstruct.Numerics.forward_error_expected target given finite range
  rw [operands, Source.operandsOf_value] at value
  rw [exact, magnitude] at close
  refine ⟨result, value, close.trans (add_le_add ?_ ?_)⟩
  · refine mul_le_mul_of_nonneg_right ((sub_le_sub_right growth 1).trans ?_) nonneg
    norm_num [unit32]
  · refine underflow.trans ?_
    norm_num [unit32, eta32]

/-- The first `n` of 128 terms, if the others are 0. -/
theorem sum_first {n : ℕ} (few : n ≤ 128) (f : Fin n → ℚ) :
    ∑ d ∈ Finset.range 128, (if h : d < n then f ⟨d, h⟩ else 0) = ∑ d, f d := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr few) fun d _ outside =>
    dite_eq_right (Finset.mem_range.not.mp outside), Finset.sum_range]
  exact Finset.sum_congr rfl fun d _ => dite_eq_left d.isLt

theorem number_zero : F32.number? 0 = some 0 := by decide +kernel

/-- The error of an entry, for the elements of a row in memory. -/
theorem Launch.entry_error (l : Launch) (few : l.call.headDim ≤ 128) {tree : DotTree} (reduces : Reduces tree)
    (target : Target) (t : Launch.Row) (p q : Fin l.call.headDim → ℚ)
    (left : ∀ k : Fin l.call.headDim, F32.number? (bf16 l.memory (l.outAddress t + 2 * k)) = some (p k))
    (right : ∀ k : Fin l.call.headDim, F32.number? (bf16 l.memory (l.dOutAddress t + 2 * k)) = some (q k))
    (small : ∀ k, |p k| ≤ Spec.Numerics.sigmaRange ∧ |q k| ≤ Spec.Numerics.sigmaRange) :
    ∃ result, F32.number? (tree.eval target (l.element (l.outAddress t)) (l.element (l.dOutAddress t))) =
        some result ∧
      |result - ∑ k, p k * q k| ≤ (10 + 1 / 1000) / 2 ^ 24 * ∑ k, |p k * q k| + 1 / 2 ^ 142 ∧
      |result - ∑ k, p k * q k| ≤ ptxRelative * |∑ k, p k * q k| + ptxAbsolute := by
  simp only [Spec.Numerics.sigmaRange] at small
  let n := l.call.headDim
  let extend (f : Fin n → ℚ) (d : ℕ) : ℚ := if h : d < n then f ⟨d, h⟩ else 0
  have number (address : ℕ) (f : Fin n → ℚ)
      (known : ∀ k : Fin n, F32.number? (bf16 l.memory (address + 2 * k)) = some (f k)) :
      ∀ d < 128, F32.number? (l.element address d) = some (extend f d) := by
    intro d _
    unfold Launch.element
    by_cases inside : d < n
    · rw [ite_eq_left inside, known ⟨d, inside⟩]
      simp only [extend, inside, dite_true]
    · rw [ite_eq_right inside, number_zero]
      simp only [extend, inside, dite_false]
  have range (d : ℕ) : |extend p d| ≤ 6 ∧ |extend q d| ≤ 6 := by
    by_cases inside : d < n
    · simp only [extend, inside, dite_true]; exact small ⟨d, inside⟩
    · simp [extend, inside]
  have sums (f : ℚ → ℚ) (zero : f 0 = 0) :
      ∑ d ∈ Finset.range 128, f (extend p d * extend q d) = ∑ k, f (p k * q k) := by
    rw [← sum_first few fun k => f (p k * q k)]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases inside : d < l.call.headDim
    · simp only [extend, n, inside, dite_true]
    · simp only [extend, n, inside, dite_false, mul_zero, zero]
  obtain ⟨result, value, close⟩ := reduces.error target (number _ p left) (number _ q right) fun d _ => range d
  rw [sums (fun x => x) rfl, sums (fun x => |x|) abs_zero] at close
  refine ⟨result, value, close, close.trans ?_⟩
  have bounded : ∑ k, |p k * q k| ≤ 4608 := by
    calc ∑ k, |p k * q k| ≤ ∑ _k : Fin n, (36 : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          calc |p k| * |q k| ≤ 6 * 6 := mul_le_mul (small k).1 (small k).2 (abs_nonneg _) (by norm_num)
            _ = 36 := by norm_num
      _ ≤ 4608 := by
        have : (n : ℚ) ≤ 128 := by exact_mod_cast few
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
  have relative : 0 ≤ ptxRelative * |∑ k, p k * q k| :=
    mul_nonneg (by norm_num [ptxRelative]) (abs_nonneg _)
  have constant : (10 + 1 / 1000) / 2 ^ 24 * 4608 + 1 / 2 ^ 142 ≤ ptxAbsolute := by norm_num [ptxAbsolute]
  linarith [mul_le_mul_of_nonneg_left bounded (show (0 : ℚ) ≤ (10 + 1 / 1000) / 2 ^ 24 by norm_num)]

/-! ### The declarations -/

/-- An access covers the bytes of its entries. -/
theorem access_covers {op : Pending} {space : Space} {index byte : Nat} {x : Nat × Word}
    {address : Nat} {value : BitVec 128} (stored : (op.stores space)[index]? = some x)
    (found : op.access? index = some (address, value)) (low : x.1 ≤ byte) (high : byte < x.1 + op.size) :
    address ≤ byte ∧ byte < address + op.width := by
  unfold Pending.access? at found
  split at found
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · cases here.symm.trans stored
      exact ⟨low, by simpa [Pending.size, Pending.width] using high⟩
    · simp at stored
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · cases here.symm.trans stored
      exact ⟨low, high⟩
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨first, here, second, next, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · simp only [Pending.size, Pending.width] at high ⊢
      rcases Nat.mod_two_eq_zero_or_one index with even | odd
      · rw [show index / 2 * 2 = index by omega] at here
        cases here.symm.trans stored
        omega
      · rw [show index / 2 * 2 + 1 = index by omega] at next
        cases next.symm.trans stored
        omega
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨first, here, second, next, third, after, last, final, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · simp only [Pending.size, Pending.width] at high ⊢
      have cases : index % 4 = 0 ∨ index % 4 = 1 ∨ index % 4 = 2 ∨ index % 4 = 3 := by omega
      rcases cases with rest | rest | rest | rest
      · rw [show index / 4 * 4 = index by omega] at here
        cases here.symm.trans stored; omega
      · rw [show index / 4 * 4 + 1 = index by omega] at next
        cases next.symm.trans stored; omega
      · rw [show index / 4 * 4 + 2 = index by omega] at after
        cases after.symm.trans stored; omega
      · rw [show index / 4 * 4 + 3 = index by omega] at final
        cases final.symm.trans stored; omega
    · simp at stored
  · cases found

/-- What the machine admits is what the declarations admit. -/
theorem benign_of_sameWord {a b : Pending} {space : Space} {byte : Nat} (conflict : a.Conflicts b space byte)
    (same : space = .lds ∧ ∃ number, number = .fp32 ∧ a.SameWord b byte number) : Benign a b space byte := by
  obtain ⟨rfl, _, rfl, same⟩ := same
  obtain ⟨⟨x, hx, lowX, highX⟩, other, -⟩ := conflict
  obtain ⟨y, hy, lowY, highY⟩ := other.resolve_left same.silent.2
  rw [(Pending.plain_land same.plain.1).2 .lds] at hx
  rw [(Pending.plain_land same.plain.2).2 .lds] at hy
  obtain ⟨i, _, foundX⟩ := List.getElem_of_mem hx
  obtain ⟨j, _, foundY⟩ := List.getElem_of_mem hy
  have foundX := List.getElem?_eq_some_iff.mpr ⟨_, foundX⟩
  have foundY := List.getElem?_eq_some_iff.mpr ⟨_, foundY⟩
  obtain ⟨address, v, w, left, right, value⟩ := same.same i j x y foundX foundY lowX highX lowY highY
  have covered := access_covers foundX left lowX highX
  exact ⟨rfl, same.silent.1, same.silent.2, same.width, i, j, address, v, w, left, right, covered.1, covered.2,
    value⟩

/-- The declarations of a Goal for the launches of one variant and config. -/
structure PartAt (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) (variant : Variant) (config : Config) : Prop where
  drf_holds : PlacedGoal.EveryLaunch DataRaceFree target words descriptor kernargs num_warps shared variant config
  dlf_all_ctas : PlacedGoal.EveryLaunch Terminates target words descriptor kernargs num_warps shared variant config
  writes_land : PlacedGoal.EveryLaunch WritesLand target words descriptor kernargs num_warps shared variant config
  frame_and_footprint :
    PlacedGoal.EveryLaunch FrameAndFootprint target words descriptor kernargs num_warps shared variant config
  final_values : ∃ trees, (∀ query, Reduces (trees query)) ∧
    PlacedGoal.EveryLaunch (HoldsTree trees) target words descriptor kernargs num_warps shared variant config
  write_fits : PlacedGoal.EveryLaunch WriteErrorsFit target words descriptor kernargs num_warps shared variant config

theorem PartAt.of_serves {variant : Variant} {config : Config} {target : Target} {words descriptor : List Nat}
    {kernargs : List (Nat × Nat)} {shared : Nat}
    (serves : Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared)
    (some : ∀ abi, launchAbi descriptor shared = .ok abi → ∀ firmware,
      ∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group config.numWarps),
        Applies Launch.Within2GB variant abi firmware kernargs l start) :
    PartAt target words descriptor kernargs config.numWarps shared variant config := by
  obtain ⟨-, entries, abi, trees, decoded, launchable, reduces, runs⟩ := serves
  have every (property : Property)
      (implied : ∀ (firmware : Firmware) (l : Launch) (start : Machine (l.grid config.preBlock).Group config.numWarps)
        (bound : Nat), Applies Launch.Within2GB variant abi firmware kernargs l start → start.Launched →
        start.CorrectWith (Decode.program entries) (l.access abi.kernargBytes shared) (fun _ => False)
          (l.IsResult target trees) bound (fun _ _ number => number = .fp32) →
        property ⟨target, Decode.program entries, l, l.access abi.kernargBytes shared, _, start⟩) :
      PlacedGoal.EveryLaunch property target words descriptor kernargs config.numWarps shared variant config :=
    ⟨rfl, entries, abi, decoded, launchable,
      fun firmware => ⟨some abi launchable firmware, fun l start applies => by
        obtain ⟨bound, meets⟩ := (runs firmware).2.2 l start applies.selects applies.pre applies.limit
          applies.global applies.starts
        exact implied firmware l start bound applies (Goal.launched applies.starts) meets.correct⟩⟩
  exact {
    drf_holds := every DataRaceFree fun _ _ _ _ _ _ correct m reachable =>
      ⟨fun g i h j different a inA b inB space byte same conflict =>
        benign_of_sameWord conflict ((correct.races m reachable g i h j different a inA b inB space byte same
          conflict).resolve_left (·.2.1)),
        correct.progress m reachable⟩
    dlf_all_ctas := every Terminates fun _ _ _ bound _ _ correct =>
      ⟨⟨bound, correct.terminates⟩, fun m reachable =>
        Machine.finishes_of_bound correct.progress correct.terminates reachable⟩
    writes_land := every WritesLand fun _ l _ _ applies launched correct m reachable g i op inside entry written
        part small => by
      obtain ⟨aligned, writable⟩ := (((Plan.outcome_frame_expected _ _ _ _ _ _ _ _ _ launched correct).1 m
        reachable).1 g i op inside).2.1 entry written
      obtain ⟨t, active, low, high⟩ := writable (4 * part) small
      have delta := applies.pre.domain.aligned.2.2
      have sizes := op.size_cases
      refine ⟨t, active, ?_⟩
      dsimp only
      unfold Launch.deltaAddress at low high ⊢
      rcases sizes with size | size | size | size <;> rw [size] at aligned small ⊢ <;> omega
    frame_and_footprint := every FrameAndFootprint fun _ l start _ _ launched correct m reachable => by
      obtain ⟨inside, -, -⟩ :=
        (Plan.outcome_frame_expected _ _ _ _ _ _ _ _ _ launched correct).1 m reachable
      refine ⟨correct.no_fault m reachable, inside, fun memory left => ?_⟩
      have kept (byte : Nat) (outside : ¬l.Written byte) : memory byte = start.global byte :=
        Machine.kept_of_no_fault launched correct.no_fault reachable left outside
      refine ⟨kept, fun accumulator count apart k small => ?_⟩
      have byte (j : Nat) (lt : j < 4) := kept (accumulator + 4 * k + j) (apart _ (by omega) (by omega))
      simp only [Memory.read, byte 3 (by omega), byte 2 (by omega), byte 1 (by omega),
        show memory (accumulator + 4 * k) = _ from byte 0 (by omega), Nat.add_zero]
    final_values := ⟨trees, reduces, every (HoldsTree trees) fun _ _ _ _ _ _ correct m reachable done memory left =>
      (correct.leaves m reachable done memory left).1⟩
    write_fits := every WriteErrorsFit fun _ l _ _ applies _ correct m reachable done memory leaves t active p q left right
        small => Goal.fits_of_eq ((correct.leaves m reachable done memory leaves).1 t active)
      (l.entry_error applies.pre.domain.headDim.2.1 (reduces _) target t p q left right small) }

/-- **All declarations of a Goal** for one code object of the served part. -/
theorem Part.of_at {variant : Variant} {config : Config} {target : Target} {words descriptor : List Nat}
    {kernargs : List (Nat × Nat)} {num_warps shared : Nat} (member : variant ∈ served)
    (listed : config ∈ allConfigs target)
    (part : PartAt target words descriptor kernargs num_warps shared variant config) :
    Part Launch.Within2GB target words descriptor kernargs num_warps shared := by
  have every {property : Property} (holds : PlacedGoal.EveryLaunch property target words descriptor kernargs
      num_warps shared variant config) :
      EveryLaunch Launch.Within2GB property target words descriptor kernargs num_warps shared :=
    ⟨variant, List.mem_of_mem_filter member, config, listed, holds⟩
  obtain ⟨trees, reduces, holds⟩ := part.final_values
  exact ⟨every part.drf_holds, every part.dlf_all_ctas, every part.writes_land, every part.frame_and_footprint,
    ⟨trees, reduces, every holds⟩, every part.write_fits⟩

end AMDGPU.AITER.BwdPreprocess.Shared
