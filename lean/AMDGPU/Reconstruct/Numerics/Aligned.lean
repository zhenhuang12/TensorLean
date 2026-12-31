import AMDGPU.Reconstruct.Numerics.TensorCoreSpec
import AMDGPU.Reconstruct.Numerics.DotProduct

/-! Error of products added in aligned groups (`AMDGPU.alignedGroups`), for exact products. -/

namespace AMDGPU.Reconstruct.Numerics

/-! ### One group before rounding -/

/-- What a product counts in the bounds. -/
def termSize (term : ℚ × ℤ) : ℚ := if term.1 = 0 then 0 else max |term.1| (2 ^ term.2)

def termSum (terms : List (ℚ × ℤ)) : ℚ := (terms.map Prod.fst).sum
def termSizes (terms : List (ℚ × ℤ)) : ℚ := (terms.map termSize).sum

theorem termSize_nonneg (term : ℚ × ℤ) : 0 ≤ termSize term := by
  unfold termSize
  split_ifs
  · rfl
  · exact (abs_nonneg _).trans (le_max_left _ _)

theorem abs_le_termSize (term : ℚ × ℤ) : |term.1| ≤ termSize term := by
  unfold termSize
  split_ifs with zero
  · simp [zero]
  · exact le_max_left _ _

theorem termSizes_nonneg (terms : List (ℚ × ℤ)) : 0 ≤ termSizes terms :=
  List.sum_nonneg fun x member => by
    obtain ⟨term, _, rfl⟩ := List.mem_map.mp member
    exact termSize_nonneg term

theorem abs_termSum_le (terms : List (ℚ × ℤ)) : |termSum terms| ≤ termSizes terms := by
  induction terms with
  | nil => simp [termSum, termSizes]
  | cons term rest ih =>
    simp only [termSum, termSizes, List.map_cons, List.sum_cons] at ih ⊢
    exact (abs_add_le _ _).trans (add_le_add (abs_le_termSize term) ih)

theorem termSize_le_sizes {term : ℚ × ℤ} {terms : List (ℚ × ℤ)} (member : term ∈ terms) :
    termSize term ≤ termSizes terms :=
  List.single_le_sum (fun x h => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact termSize_nonneg t) _ (List.mem_map_of_mem member)

theorem floorTo_error (grid : ℤ) (value : ℚ) : |floorTo grid value - value| ≤ 2 ^ grid := by
  have pos : (0 : ℚ) < 2 ^ grid := by positivity
  have low := Int.floor_le (value / (2 : ℚ) ^ grid)
  have high := Int.lt_floor_add_one (value / (2 : ℚ) ^ grid)
  rw [le_div_iff₀ pos] at low
  rw [div_lt_iff₀ pos] at high
  unfold floorTo
  rw [abs_le]
  constructor <;> linarith

theorem truncateTo_error (grid : ℤ) (value : ℚ) : |truncateTo grid value - value| ≤ 2 ^ grid := by
  have error := floorTo_error grid |value|
  unfold floorTo at error
  unfold truncateTo
  dsimp only
  split_ifs with negative
  · rw [abs_of_neg negative] at error ⊢
    rwa [show ∀ x : ℚ, -x - value = -(x - -value) by intro x; ring, abs_neg]
  · rwa [abs_of_nonneg (not_lt.mp negative)] at error ⊢

theorem truncateTo_zero (grid : ℤ) : truncateTo grid 0 = 0 := by simp [truncateTo]

/-- Truncation costs one last place for each product. -/
theorem truncated_error (grid : ℤ) (terms : List (ℚ × ℤ)) :
    |(terms.map fun term => truncateTo grid term.1).sum - termSum terms| ≤ terms.length * 2 ^ grid := by
  induction terms with
  | nil => simp [termSum]
  | cons term rest ih =>
    simp only [termSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have first := truncateTo_error grid term.1
    push_cast
    rw [show ∀ a b c d : ℚ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
    refine (abs_add_le _ _).trans ?_
    linarith

theorem partialSum_none {places : ℤ} {terms : List (ℚ × ℤ)} (h : partialSum places terms = none) :
    termSum terms = 0 := by
  simp only [partialSum, Option.map_eq_none_iff, List.max?_eq_none_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff] at h
  refine List.sum_eq_zero fun x member => ?_
  obtain ⟨term, inside, rfl⟩ := List.mem_map.mp member
  simpa using h term inside

theorem partialSum_some {places : ℤ} {terms : List (ℚ × ℤ)} {part : ℚ × ℤ} (short : terms.length ≤ 8)
    (h : partialSum places terms = some part) :
    |part.1 - termSum terms| ≤ 8 * 2 ^ (-places) * termSizes terms ∧
      (2 : ℚ) ^ part.2 ≤ termSizes terms := by
  simp only [partialSum, Option.map_eq_some_iff] at h
  obtain ⟨largest, isMax, rfl⟩ := h
  have member := List.max?_mem isMax
  obtain ⟨term, inside, rfl⟩ := List.mem_map.mp member
  rw [List.mem_filter] at inside
  have reached : (2 : ℚ) ^ term.2 ≤ termSizes terms := by
    refine le_trans ?_ (termSize_le_sizes inside.1)
    have : term.1 ≠ 0 := by simpa using inside.2
    rw [termSize, ite_eq_right this]
    exact le_max_right _ _
  refine ⟨(truncated_error _ terms).trans ?_, reached⟩
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
  have count : (terms.length : ℚ) ≤ 8 := by exact_mod_cast short
  have pos : (0 : ℚ) < 2 ^ (-places) := by positivity
  have pos' : (0 : ℚ) < 2 ^ term.2 := by positivity
  calc (terms.length : ℚ) * (2 ^ term.2 * 2 ^ (-places))
      ≤ 8 * (termSizes terms * 2 ^ (-places)) := by gcongr
    _ = _ := by ring

/-- The partial sums, each floored to a common grid. -/
theorem parts_error (places grid : ℤ) (parts : List (List (ℚ × ℤ)))
    (short : ∀ part ∈ parts, part.length ≤ 8) :
    |(((parts.filterMap (partialSum places)).map fun part => floorTo grid part.1).sum) -
        (parts.map termSum).sum| ≤
      parts.length * 2 ^ grid + 8 * 2 ^ (-places) * (parts.map termSizes).sum := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    have ih := ih fun p h => short p (List.mem_cons_of_mem _ h)
    have pos : (0 : ℚ) < 2 ^ grid := by positivity
    have pos' : (0 : ℚ) < 2 ^ (-places) := by positivity
    have sizes := termSizes_nonneg part
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    cases h : partialSum places part with
    | none =>
      rw [List.filterMap_cons_none h, partialSum_none h, zero_add]
      have : 0 ≤ 8 * 2 ^ (-places) * termSizes part := by positivity
      linarith
    | some sum =>
      rw [List.filterMap_cons_some h, List.map_cons, List.sum_cons]
      have error := (partialSum_some (short part List.mem_cons_self) h).1
      have floored := floorTo_error grid sum.1
      have here := abs_sub_le (floorTo grid sum.1) sum.1 (termSum part)
      rw [show ∀ a b c d : ℚ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
      refine (abs_add_le _ _).trans ?_
      linarith

theorem sum_split {α : Type} (keep : α → Bool) (f : α → ℚ) (items : List α) :
    ((items.filter keep).map f).sum + ((items.filter fun x => !keep x).map f).sum =
      (items.map f).sum := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    cases h : keep item <;> simp [h, ← ih] <;> ring

/-- Even or odd positions of at most 16 items are at most 8. -/
theorem parity_length {α : Type} (items : List α) (short : items.length ≤ 16) (parity : ℕ)
    (bit : parity < 2) : (items.zipIdx.filter (·.2 % 2 = parity)).length ≤ 8 := by
  have positions : (items.zipIdx.filter (·.2 % 2 = parity)).length =
      ((List.range items.length).filter (· % 2 = parity)).length := by
    have : List.range items.length = items.zipIdx.map Prod.snd := by
      rw [List.zipIdx_map_snd, List.range_eq_range']
    rw [this, List.filter_map, List.length_map]
    rfl
  rw [positions]
  have table : ∀ n ≤ 16, ∀ p < 2, ((List.range n).filter (· % 2 = p)).length ≤ 8 := by decide
  exact table _ short _ bit

/-- The partial sums hold every product once. -/
theorem split_parts (grouping : Grouping) (terms : List (ℚ × ℤ)) (short : terms.length ≤ grouping.size) :
    (∀ part ∈ grouping.split terms, part.length ≤ 8) ∧ (grouping.split terms).length ≤ 2 ∧
    ((grouping.split terms).map termSum).sum = termSum terms ∧
    ((grouping.split terms).map termSizes).sum = termSizes terms := by
  cases grouping with
  | whole => simpa [Grouping.split, Grouping.size] using short
  | halves =>
    simp only [Grouping.size] at short
    refine ⟨?_, by simp [Grouping.split], ?_, ?_⟩
    · intro part member
      simp only [Grouping.split, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact (List.length_take_le _ _)
      · rw [List.length_drop]; omega
    all_goals
      simp only [Grouping.split, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        termSum, termSizes]
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  | parity =>
    simp only [Grouping.size] at short
    have both (f : ℚ × ℤ → ℚ) :
        (((terms.zipIdx.filter (·.2 % 2 = 0)).map Prod.fst).map f).sum +
          (((terms.zipIdx.filter (·.2 % 2 = 1)).map Prod.fst).map f).sum = (terms.map f).sum := by
      have odd : (fun x : (ℚ × ℤ) × ℕ => decide (x.2 % 2 = 1)) = fun x => !decide (x.2 % 2 = 0) := by
        funext x
        rcases Nat.mod_two_eq_zero_or_one x.2 with h | h <;> simp [h]
      rw [odd, List.map_map, List.map_map, sum_split, ← List.map_map, List.zipIdx_map_fst]
    refine ⟨?_, by simp [Grouping.split], ?_, ?_⟩
    · intro part member
      simp only [Grouping.split, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rw [List.length_map]
      · exact parity_length terms short 0 (by omega)
      · exact parity_length terms short 1 (by omega)
    · simpa [Grouping.split, termSum] using both Prod.fst
    · simpa [Grouping.split, termSizes] using both termSize

theorem alignedSum_error (grouping : Grouping) (terms : List (ℚ × ℤ)) (addend : ℚ)
    (short : terms.length ≤ grouping.size) :
    |alignedSum grouping terms addend - (addend + termSum terms)| ≤
      addendLoss * |addend| + productLoss grouping * termSizes terms := by
  obtain ⟨lengths, count, sums, sizes⟩ := split_parts grouping terms short
  have sizeNonneg := termSizes_nonneg terms
  have loss : 0 ≤ addendLoss * |addend| := by unfold addendLoss; positivity
  have lossTerms : 0 ≤ productLoss grouping * termSizes terms := by unfold productLoss; positivity
  unfold alignedSum
  dsimp only
  split
  · next none =>
    rw [List.max?_eq_none_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff] at none
    have zero : termSum terms = 0 := by
      rw [← sums]
      refine List.sum_eq_zero fun x member => ?_
      obtain ⟨part, inside, rfl⟩ := List.mem_map.mp member
      exact partialSum_none (none part inside)
    rw [zero, add_zero, sub_self, abs_zero]
    positivity
  · next largest isMax =>
    -- the largest exponent belongs to a product, so its power is at most the products' size
    have reached : (2 : ℚ) ^ largest ≤ termSizes terms := by
      obtain ⟨sum, inside, rfl⟩ := List.mem_map.mp (List.max?_mem isMax)
      obtain ⟨part, member, value⟩ := List.mem_filterMap.mp inside
      refine (partialSum_some (lengths part member) value).2.trans ?_
      rw [← sizes]
      exact List.single_le_sum (fun x h => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
        exact termSizes_nonneg p) _ (List.mem_map_of_mem member)
    have gridSize : (2 : ℚ) ^ (largest - 24) ≤ 2 ^ (-24 : ℤ) * termSizes terms := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), mul_comm]
      gcongr
    have gridPos : (0 : ℚ) < 2 ^ (largest - 24) := by positivity
    have products := parts_error grouping.places (largest - 24) (grouping.split terms) lengths
    rw [sums, sizes] at products
    have twice : ((grouping.split terms).length : ℚ) * 2 ^ (largest - 24) ≤
        2 * 2 ^ (largest - 24) := by
      have : ((grouping.split terms).length : ℚ) ≤ 2 := by exact_mod_cast count
      gcongr
    set sum := (((grouping.split terms).filterMap (partialSum grouping.places)).map
      fun part => floorTo (largest - 24) part.1).sum
    have productBound : |sum - termSum terms| ≤
        2 * (2 ^ (-24 : ℤ) * termSizes terms) + 8 * 2 ^ (-grouping.places) * termSizes terms := by
      linarith
    split_ifs with zero dropped
    · rw [zero, zero_add, abs_zero, mul_zero, zero_add]
      unfold productLoss
      have : 0 ≤ 2 ^ (-24 : ℤ) * termSizes terms := by positivity
      linarith
    all_goals
      set leading := Int.log 2 |addend|
      set coarse := max (largest - 24) (leading - 31) with coarseDef
      have addendPos : 0 < |addend| := abs_pos.mpr zero
      have low : (2 : ℚ) ^ leading ≤ |addend| := by
        exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) addendPos
      have coarseSize : (2 : ℚ) ^ coarse ≤ 2 ^ (-24 : ℤ) * termSizes terms + 2 ^ (-31 : ℤ) * |addend| := by
        have right : (2 : ℚ) ^ (leading - 31) ≤ 2 ^ (-31 : ℤ) * |addend| := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), mul_comm]
          gcongr
        have rightPos : (0 : ℚ) < 2 ^ (leading - 31) := by positivity
        rcases max_choice (largest - 24) (leading - 31) with h | h <;> rw [coarseDef, h] <;> linarith
      have floored := floorTo_error coarse sum
      have split := abs_sub_le (floorTo coarse sum) sum (termSum terms)
      have half : (2 : ℚ) ^ (-30 : ℤ) = 2 * 2 ^ (-31 : ℤ) := by norm_num
      unfold productLoss addendLoss
      rw [half]
    · -- the dropped addend is below the last place
      have high : |addend| < (2 : ℚ) ^ (leading + 1) := by
        exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |addend|
      have below : (2 : ℚ) ^ (leading + 1) ≤ 2 ^ coarse :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [add_zero, show ∀ a b c : ℚ, a - (b + c) = (a - c) + -b by intros; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith
    · have addendError := floorTo_error coarse addend
      rw [show ∀ a b c d : ℚ, a + b - (c + d) = (a - d) + (b - c) by intros; ring]
      refine (abs_add_le _ _).trans ?_
      linarith
/-! ### Growth through the groups -/

theorem addendGrowth_ge : 1 ≤ addendGrowth := by norm_num [addendGrowth, addendLoss, unit32]

theorem productLoss_nonneg (grouping : Grouping) : 0 ≤ productLoss grouping := by
  unfold productLoss; positivity

theorem productGrowth_ge (grouping : Grouping) : 1 ≤ productGrowth grouping := by
  have := productLoss_nonneg grouping
  have := unit32_pos
  unfold productGrowth
  nlinarith

theorem alignedError_nonneg (grouping : Grouping) (groups : ℕ) {start products : ℚ}
    (startNonneg : 0 ≤ start) (productsNonneg : 0 ≤ products) :
    0 ≤ alignedError grouping groups start products := by
  have growth : 1 ≤ addendGrowth ^ groups := one_le_pow₀ addendGrowth_ge
  have product := productGrowth_ge grouping
  have := eta32_pos
  have first : 0 ≤ addendGrowth ^ groups - 1 := by linarith
  have second : 0 ≤ productGrowth grouping - 1 := by linarith
  unfold alignedError
  positivity

/-- One more group: its addend grows by `addendGrowth`, its products by `productGrowth`. -/
theorem alignedError_step (grouping : Grouping) (groups : ℕ) {start products more : ℚ}
    (moreNonneg : 0 ≤ more) :
    addendGrowth * (start + products + alignedError grouping groups start products) +
        productGrowth grouping * more + eta32 ≤
      start + (products + more) + alignedError grouping (groups + 1) start (products + more) := by
  have growth : 1 ≤ addendGrowth ^ (groups + 1) := one_le_pow₀ addendGrowth_ge
  have product := productGrowth_ge grouping
  have etaTerm : eta32 ≤ addendGrowth ^ (groups + 1) * eta32 :=
    le_mul_of_one_le_left eta32_pos.le growth
  have moreTerm : productGrowth grouping * more ≤
      productGrowth grouping * more * addendGrowth ^ (groups + 1) :=
    le_mul_of_one_le_right (by positivity) growth
  unfold alignedError
  rw [pow_succ] at etaTerm moreTerm ⊢
  push_cast
  nlinarith

theorem alignedError_mono (grouping : Grouping) {groups groups' : ℕ} {start products products' : ℚ}
    (startNonneg : 0 ≤ start) (productsNonneg : 0 ≤ products) (more : groups ≤ groups')
    (larger : products ≤ products') :
    alignedError grouping groups start products ≤ alignedError grouping groups' start products' := by
  have growth : 1 ≤ addendGrowth ^ groups := one_le_pow₀ addendGrowth_ge
  have power : addendGrowth ^ groups ≤ addendGrowth ^ groups' := pow_le_pow_right₀ addendGrowth_ge more
  have product := productGrowth_ge grouping
  have count : (groups : ℚ) ≤ groups' := by exact_mod_cast more
  have := eta32_pos
  have first : 0 ≤ addendGrowth ^ groups' - 1 := by linarith
  have second : 0 ≤ productGrowth grouping - 1 := by linarith
  have both : 0 ≤ (productGrowth grouping - 1) * addendGrowth ^ groups' :=
    mul_nonneg second (by linarith)
  unfold alignedError
  gcongr

/-! ### Groups on registers -/

/-- `bits` holds `exact` within the error of `groups` groups. -/
def Within (grouping : Grouping) (groups : ℕ) (start products exact : ℚ) (bits : Word) : Prop :=
  |exact| ≤ start + products ∧ ∃ r, F32.number? bits = some r ∧
    |r - exact| ≤ alignedError grouping groups start products

/-- Every product is a number, and `terms` are their numbers and exponents. -/
def Terms (products : List (Value × ℤ)) (terms : List (ℚ × ℤ)) : Prop :=
  products.map (fun product => product.1.number?.map (·, product.2)) = terms.map some

theorem Terms.mapM {products : List (Value × ℤ)} {terms : List (ℚ × ℤ)} (h : Terms products terms) :
    products.mapM (fun product => product.1.number?.map (·, product.2)) = some terms := by
  induction products generalizing terms with
  | nil => cases terms <;> simp_all [Terms]
  | cons product rest ih =>
    cases terms with
    | nil => simp [Terms] at h
    | cons term others =>
      simp only [Terms, List.map_cons, List.cons.injEq] at h
      rw [List.mapM_cons, h.1, ih h.2]
      rfl

theorem Terms.length {products : List (Value × ℤ)} {terms : List (ℚ × ℤ)} (h : Terms products terms) :
    products.length = terms.length := by simpa using congrArg List.length h

theorem Terms.chunk {products : List (Value × ℤ)} {terms : List (ℚ × ℤ)} (h : Terms products terms)
    (skip count : ℕ) : Terms ((products.drop skip).take count) ((terms.drop skip).take count) := by
  unfold Terms at h ⊢
  rw [List.map_take, List.map_drop, h, List.map_take, List.map_drop]

theorem alignedGroup_within {grouping : Grouping} {groups : ℕ} {start size exact : ℚ} {addend : Word}
    {products : List (Value × ℤ)} {terms : List (ℚ × ℤ)} (before : Within grouping groups start size exact addend)
    (values : Terms products terms) (short : terms.length ≤ grouping.size)
    (range : F32.NoOverflow (start + (size + termSizes terms) +
      alignedError grouping (groups + 1) start (size + termSizes terms))) :
    Within grouping (groups + 1) start (size + termSizes terms) (exact + termSum terms)
      (alignedGroup grouping addend products) := by
  obtain ⟨exactSize, c, number, error⟩ := before
  have termNonneg := termSizes_nonneg terms
  have step := alignedError_step grouping groups (start := start) (products := size) termNonneg
  have aligned := alignedSum_error grouping terms c short
  set unrounded := alignedSum grouping terms c with unroundedDef
  have group : alignedGroup grouping addend products = F32.ofExact unrounded false := by
    have start : (F32.decode addend).number? = some c := number
    unfold alignedGroup
    rw [values.mapM, start]
  have cSize : |c| ≤ start + size + alignedError grouping groups start size := by
    have := abs_sub_abs_le_abs_sub c exact
    linarith
  have unitPos := unit32_pos
  have lossNonneg := productLoss_nonneg grouping
  have growthNonneg : 0 ≤ addendGrowth := by linarith [addendGrowth_ge]
  have total : |unrounded| ≤ (1 + addendLoss) * |c| + (1 + productLoss grouping) * termSizes terms := by
    have := abs_sub_abs_le_abs_sub unrounded (c + termSum terms)
    have := abs_add_le c (termSum terms)
    have := abs_termSum_le terms
    linarith
  have scaled := mul_le_mul_of_nonneg_left total unitPos.le
  have grown := mul_le_mul_of_nonneg_left cSize growthNonneg
  have expand : unit32 * ((1 + addendLoss) * |c| + (1 + productLoss grouping) * termSizes terms) =
      addendGrowth * |c| + productGrowth grouping * termSizes terms -
        ((1 + addendLoss) * |c| + (1 + productLoss grouping) * termSizes terms) := by
    unfold addendGrowth productGrowth; ring
  have fits : F32.NoOverflow unrounded := noOverflow_mono range (by
    have : 0 ≤ unit32 * |unrounded| := by positivity
    linarith [eta32_pos])
  have value : F32.number? (F32.ofExact unrounded false) = some (Spec.Numerics.FloatFormat.fp32.round unrounded) :=
    F32.number?_of_rounded (F32.decode_ofExact _ _) fits
  have rounding := round_error unrounded
  refine ⟨?_, _, by rw [group]; exact value, ?_⟩
  · have := abs_add_le exact (termSum terms)
    have := abs_termSum_le terms
    linarith
  · have first := abs_sub_le (Spec.Numerics.FloatFormat.fp32.round unrounded) unrounded (exact + termSum terms)
    have second : |unrounded - (exact + termSum terms)| ≤
        |unrounded - (c + termSum terms)| + |c - exact| := by
      have := abs_add_le (unrounded - (c + termSum terms)) (c - exact)
      rwa [show unrounded - (c + termSum terms) + (c - exact) = unrounded - (exact + termSum terms) by ring]
        at this
    -- only the growth beyond the addend itself is an error
    have extra := mul_le_mul_of_nonneg_left cSize (by linarith [addendGrowth_ge] : 0 ≤ addendGrowth - 1)
    linarith

theorem termSum_take (terms : List (ℚ × ℤ)) (skip count : ℕ) :
    termSum (terms.take (skip + count)) = termSum (terms.take skip) + termSum ((terms.drop skip).take count) ∧
    termSizes (terms.take (skip + count)) =
      termSizes (terms.take skip) + termSizes ((terms.drop skip).take count) := by
  simp [List.take_add, termSum, termSizes]

theorem termSizes_take_le (terms : List (ℚ × ℤ)) (count : ℕ) :
    termSizes (terms.take count) ≤ termSizes terms := by
  have split : termSizes terms = termSizes (terms.take count) + termSizes (terms.drop count) := by
    rw [termSizes, termSizes, termSizes, ← List.sum_append, ← List.map_append, List.take_append_drop]
  linarith [termSizes_nonneg (terms.drop count)]

/-- A whole list of products, whose length is a multiple of the group size. -/
theorem alignedGroups_within {grouping : Grouping} {groups : ℕ} {start size exact : ℚ} {addend : Word}
    {products : List (Value × ℤ)} {terms : List (ℚ × ℤ)} (startNonneg : 0 ≤ start) (sizeNonneg : 0 ≤ size)
    (before : Within grouping groups start size exact addend) (values : Terms products terms)
    (whole : grouping.size ∣ terms.length)
    (range : F32.NoOverflow (start + (size + termSizes terms) +
      alignedError grouping (groups + terms.length / grouping.size) start (size + termSizes terms))) :
    Within grouping (groups + terms.length / grouping.size) start (size + termSizes terms)
      (exact + termSum terms) (alignedGroups grouping products addend) := by
  have sizePos : 0 < grouping.size := by cases grouping <;> decide
  have count : (products.length + grouping.size - 1) / grouping.size = terms.length / grouping.size := by
    obtain ⟨k, length⟩ := whole
    rw [values.length, length, Nat.mul_div_cancel_left _ sizePos,
      show grouping.size * k + grouping.size - 1 = grouping.size * k + (grouping.size - 1) by omega,
      Nat.mul_add_div sizePos, Nat.div_eq_of_lt (by omega), add_zero]
  have total : grouping.size * (terms.length / grouping.size) = terms.length := Nat.mul_div_cancel' whole
  have prefixes : ∀ done ≤ terms.length / grouping.size,
      Within grouping (groups + done) start (size + termSizes (terms.take (grouping.size * done)))
        (exact + termSum (terms.take (grouping.size * done)))
        (((List.range done).map fun group =>
          (products.drop (grouping.size * group)).take grouping.size).foldl (alignedGroup grouping) addend) := by
    intro done
    induction done with
    | zero => intro _; simpa [termSizes, termSum] using before
    | succ done ih =>
      intro le
      obtain ⟨sums, sizes⟩ := termSum_take terms (grouping.size * done) grouping.size
      rw [Nat.mul_succ, sums, sizes, List.range_succ, List.map_append, List.foldl_append, ← add_assoc,
        ← add_assoc, ← add_assoc]
      have nonneg := termSizes_nonneg (terms.take (grouping.size * done))
      have chunkNonneg := termSizes_nonneg ((terms.drop (grouping.size * done)).take grouping.size)
      have bounded := termSizes_take_le terms (grouping.size * done + grouping.size)
      rw [sizes] at bounded
      refine alignedGroup_within (ih (by omega)) (values.chunk _ _)
        (by rw [List.length_take]; exact min_le_left _ _) (noOverflow_mono range ?_)
      have error := alignedError_mono grouping (groups := groups + done + 1)
        (groups' := groups + terms.length / grouping.size) startNonneg
        (products := size + termSizes (terms.take (grouping.size * done)) +
          termSizes ((terms.drop (grouping.size * done)).take grouping.size))
        (products' := size + termSizes terms) (by linarith) (by omega) (by linarith)
      rw [abs_of_nonneg (add_nonneg (by linarith) (alignedError_nonneg _ _ startNonneg (by linarith)))]
      linarith
  have result := prefixes _ le_rfl
  rw [total, List.take_length] at result
  simpa only [alignedGroups, count] using result

end AMDGPU.Reconstruct.Numerics
