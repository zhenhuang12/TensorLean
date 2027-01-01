import AMDGPU.Reconstruct.Numerics.Aligned
import AMDGPU.Reconstruct.Numerics.Fold
import AMDGPU.Semantics.FloatCode
import AMDGPU.Semantics.FloatOps

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-! ### Codes -/

/-- `codeValue` is the decoder of `AMDGPU.FloatCode`. -/
theorem codeValue_eq (F : FloatFormat) (code : BitVec (FloatCode.width F)) :
    codeValue F code.toNat = FloatCode.decode F code := by
  have sign : code.toNat / 2 ^ (F.ebits + F.mbits) % 2 = code.toNat / 2 ^ (F.mbits + F.ebits) := by
    rw [add_comm F.ebits]
    apply Nat.mod_eq_of_lt
    apply Nat.div_lt_of_lt_mul
    rw [← pow_succ, ← FloatCode.width_eq]
    exact code.isLt
  rw [codeValue, FloatCode.decode, FloatCode.valueOf, sign]
  dsimp only
  generalize code.toNat / 2 ^ F.mbits % 2 ^ F.ebits = e
  generalize code.toNat % 2 ^ F.mbits = f
  have magnitude : ((if e = 0 then f else f + 2 ^ F.mbits : ℕ) : ℚ) *
      2 ^ ((max e 1 : ℕ) - F.bias - F.mbits : ℤ) = FloatCode.magnitudeOf F e f := by
    unfold FloatCode.magnitudeOf FloatFormat.emin
    split_ifs with zero
    · simp [zero]
    · rw [Nat.max_eq_left (by omega : 1 ≤ e)]
      push_cast
      rfl
  rw [magnitude]
  cases F.nonFinite <;> simp
  all_goals split_ifs <;> simp_all

theorem codeNumber?_word (bits : Word) : codeNumber? .fp32 bits.toNat = F32.number? bits :=
  congrArg Value.number? ((codeValue_eq .fp32 bits).trans (FloatCode.register_formats_expected.1 bits))

theorem codeNumber?_half (bits : Half) :
    codeNumber? .bf16 bits.toNat = F32.number? (F32.ofBf16 bits) :=
  congrArg Value.number? ((codeValue_eq .bf16 bits).trans
    ((FloatCode.register_formats_expected.2 bits).trans (F32.decode_ofBf16 bits).symm))

theorem codeNumber?_codeNumber {F : FloatFormat} {code : ℕ} (h : (codeNumber? F code).isSome) :
    codeNumber? F code = some (codeNumber F code) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  rw [codeNumber, hx]
  rfl

/-- A code's exponent is that of its number, or the smallest normal one. -/
theorem codeExponent_le {F : FloatFormat} {code : ℕ} (h : (codeNumber? F code).isSome) :
    (2 : ℚ) ^ codeExponent F code ≤ |codeNumber F code| ∨ codeExponent F code = F.emin := by
  have value := codeNumber?_codeNumber h
  unfold codeNumber? codeValue at value
  dsimp only at value
  set e := code / 2 ^ F.mbits % 2 ^ F.ebits with he
  by_cases zero : e = 0
  · right
    simp [codeExponent, ← he, zero, FloatFormat.emin]
  · left
    split_ifs at value with nan inf
    · simp [Value.number?] at value
    · simp [Value.number?] at value
    · simp only [Value.number?, Option.some.injEq] at value
      rw [← value, F32.abs_signed (by positivity), codeExponent, ← he, sub_eq_add_neg _ (F.mbits : ℤ),
        zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast]
      have pos : (0 : ℚ) < 2 ^ F.mbits := by positivity
      push_cast
      rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ pos, mul_comm]
      gcongr
      linarith [(Nat.cast_nonneg (code % 2 ^ F.mbits) : (0 : ℚ) ≤ _)]

theorem product_size_expected : ProductSizeExpected := by
  intro F G a b ha hb
  have left := codeExponent_le ha
  have right := codeExponent_le hb
  set x := codeNumber F a
  set y := codeNumber G b
  have xNonneg := abs_nonneg x
  have yNonneg := abs_nonneg y
  have eF : (0 : ℚ) < 2 ^ F.emin := by positivity
  have eG : (0 : ℚ) < 2 ^ G.emin := by positivity
  have power : (2 : ℚ) ^ (codeExponent F a + codeExponent G b) =
      2 ^ codeExponent F a * 2 ^ codeExponent G b := zpow_add₀ two_ne_zero _ _
  refine ⟨?_, fun normalX normalY => ?_, ?_⟩
  · unfold productSize
    dsimp only
    split_ifs with zero
    · rw [zero, abs_zero]
    · exact le_max_left _ _
  · unfold productSize
    dsimp only
    split_ifs with zero
    · rw [zero, abs_zero]
    · have hx := normalX.resolve_left (left_ne_zero_of_mul zero)
      have hy := normalY.resolve_left (right_ne_zero_of_mul zero)
      have first : (2 : ℚ) ^ codeExponent F a ≤ |x| := left.elim id fun h => by rw [h]; exact hx
      have second : (2 : ℚ) ^ codeExponent G b ≤ |y| := right.elim id fun h => by rw [h]; exact hy
      rw [max_eq_left]
      rw [power, abs_mul]
      gcongr
  · have first : (2 : ℚ) ^ codeExponent F a ≤ |x| + 2 ^ F.emin :=
      left.elim (fun h => by linarith) fun h => by rw [h]; linarith
    have second : (2 : ℚ) ^ codeExponent G b ≤ |y| + 2 ^ G.emin :=
      right.elim (fun h => by linarith) fun h => by rw [h]; linarith
    unfold productSize
    dsimp only
    split_ifs with zero
    · positivity
    · refine max_le ?_ ?_
      · rw [abs_mul]; gcongr <;> linarith
      · rw [power]; gcongr

/-! ### Products as terms of the aligned groups -/

/-- The exact product of a pair of codes with its exponent. -/
def term (F G : FloatFormat) (pair : ℕ × ℕ) : ℚ × ℤ :=
  (codeNumber F pair.1 * codeNumber G pair.2, codeExponent F pair.1 + codeExponent G pair.2)

theorem termSize_term (F G : FloatFormat) (pair : ℕ × ℕ) :
    termSize (term F G pair) = productSize F G pair.1 pair.2 := rfl

theorem codeProduct_term {F G : FloatFormat} {pair : ℕ × ℕ} (ha : (codeNumber? F pair.1).isSome)
    (hb : (codeNumber? G pair.2).isSome) (range : |(term F G pair).1| < 2 ^ 128) :
    (codeProduct F G pair.1 pair.2).1.number?.map (·, (codeProduct F G pair.1 pair.2).2) =
      some (term F G pair) := by
  have number {F : FloatFormat} {code : ℕ} (h : (codeNumber? F code).isSome) :
      ∃ s m, codeValue F code = .finite s m ∧ codeNumber F code = F32.signed s m := by
    have value := codeNumber?_codeNumber h
    unfold codeNumber? at value
    cases eq : codeValue F code <;> rw [eq] at value <;> simp [Value.number?] at value
    exact ⟨_, _, rfl, value.symm⟩
  obtain ⟨s, x, valueA, numberA⟩ := number ha
  obtain ⟨t, y, valueB, numberB⟩ := number hb
  have product : codeNumber F pair.1 * codeNumber G pair.2 = F32.signed (s ^^ t) (x * y) := by
    rw [numberA, numberB, F32.signed_mul]
  have small : ¬ 2 ^ 128 ≤ x * y := by
    rw [not_le]
    have magnitude : |x * y| = |(term F G pair).1| := by
      rw [term, product]
      cases s <;> cases t <;> simp [F32.signed]
    exact (le_abs_self _).trans_lt (by rwa [magnitude])
  simp only [codeProduct, valueA, valueB, F32.exactMul, small, ite_false, Value.number?,
    Option.map_some, term, product, codeExponent]

/-- The products of a list of finite codes, none of which overflows. -/
theorem terms_of_codes {F G : FloatFormat} {pairs : List (ℕ × ℕ)}
    (finite : ∀ pair ∈ pairs, (codeNumber? F pair.1).isSome ∧ (codeNumber? G pair.2).isSome)
    (range : termSizes (pairs.map (term F G)) < 2 ^ 128) :
    Terms (pairs.map fun pair => codeProduct F G pair.1 pair.2) (pairs.map (term F G)) := by
  unfold Terms
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun pair member => ?_
  refine codeProduct_term (finite pair member).1 (finite pair member).2 (lt_of_le_of_lt ?_ range)
  exact (abs_le_termSize _).trans (termSize_le_sizes (List.mem_map_of_mem member))

theorem size_lt_of_range {start size error : ℚ} (startNonneg : 0 ≤ start) (sizeNonneg : 0 ≤ size)
    (errorNonneg : 0 ≤ error) (range : F32.NoOverflow (start + size + error)) : size < 2 ^ 128 := by
  unfold F32.NoOverflow at range
  rw [abs_of_nonneg (by positivity), F32.maxFinite_eq] at range
  norm_num at range ⊢
  linarith

/-! ### Chains -/

theorem chainPairs_succ {α : Type} (steps : ℕ → List α) (count : ℕ) :
    chainPairs steps (count + 1) = chainPairs steps count ++ steps count := by
  simp [chainPairs, List.range_succ]

theorem chain_length {α : Type} {steps : ℕ → List α} {size : ℕ} {count : ℕ}
    (whole : ∀ k < count, size ∣ (steps k).length) : size ∣ (chainPairs steps count).length := by
  induction count with
  | zero => simp [chainPairs]
  | succ count ih =>
    rw [chainPairs_succ, List.length_append]
    exact dvd_add (ih fun k hk => whole k (by omega)) (whole count (by omega))

/-- Steps whose results have the values of aligned groups. `codes` reads the codes of a factor pair. -/
theorem aligned_chain {α : Type} (F G : FloatFormat) (grouping : Grouping) (codes : α → ℕ × ℕ)
    (step : ℕ → Word → Word) (steps : ℕ → List α) (init : Word) (start : ℚ) (count : ℕ)
    (rule : ∀ k < count, ∀ sum, F32.decode (step k sum) = F32.decode (alignedGroups grouping
      ((steps k).map fun pair => codeProduct F G (codes pair).1 (codes pair).2) sum))
    (whole : ∀ k < count, grouping.size ∣ (steps k).length) (hinit : F32.number? init = some start)
    (finite : ∀ pair ∈ chainPairs steps count,
      (codeNumber? F (codes pair).1).isSome ∧ (codeNumber? G (codes pair).2).isSome)
    (range : F32.NoOverflow (|start| + termSizes ((chainPairs steps count).map (term F G ∘ codes)) +
      alignedError grouping ((chainPairs steps count).length / grouping.size) |start|
        (termSizes ((chainPairs steps count).map (term F G ∘ codes))))) :
    Within grouping ((chainPairs steps count).length / grouping.size) |start|
      (termSizes ((chainPairs steps count).map (term F G ∘ codes)))
      (start + termSum ((chainPairs steps count).map (term F G ∘ codes))) (chain step init count) := by
  have sizePos : 0 < grouping.size := by cases grouping <;> decide
  have startNonneg := abs_nonneg start
  induction count with
  | zero =>
    refine ⟨by simp [chainPairs, termSizes, termSum], start, hinit, ?_⟩
    simp [chainPairs, termSizes, termSum, alignedError]
  | succ count ih =>
    set before := (chainPairs steps count).map (term F G ∘ codes) with beforeDef
    set last := (steps count).map (term F G ∘ codes) with lastDef
    have beforeNonneg := termSizes_nonneg before
    have lastNonneg := termSizes_nonneg last
    have sizes : termSizes (before ++ last) = termSizes before + termSizes last := by simp [termSizes]
    have sums : termSum (before ++ last) = termSum before + termSum last := by simp [termSum]
    have groups : (chainPairs steps (count + 1)).length / grouping.size =
        (chainPairs steps count).length / grouping.size + last.length / grouping.size := by
      rw [chainPairs_succ, List.length_append, lastDef, List.length_map]
      exact Nat.add_div_of_dvd_right (chain_length fun k hk => whole k (by omega))
    rw [groups]
    rw [groups] at range
    rw [chainPairs_succ, List.map_append, ← beforeDef, ← lastDef, sizes] at range
    rw [chainPairs_succ, List.map_append, ← beforeDef, ← lastDef, sizes, sums, ← add_assoc start]
    have errorNonneg := alignedError_nonneg grouping ((chainPairs steps count).length / grouping.size +
      last.length / grouping.size) startNonneg (add_nonneg beforeNonneg lastNonneg)
    have allFinite : ∀ pair ∈ chainPairs steps count ++ steps count,
        (codeNumber? F (codes pair).1).isSome ∧ (codeNumber? G (codes pair).2).isSome := by
      rwa [← chainPairs_succ]
    have earlier := ih (fun k hk => rule k (by omega)) (fun k hk => whole k (by omega))
      (fun pair member => allFinite pair (List.mem_append_left _ member)) (noOverflow_mono range (by
        have smaller := alignedError_mono grouping (groups := (chainPairs steps count).length / grouping.size)
          (groups' := (chainPairs steps count).length / grouping.size + last.length / grouping.size)
          startNonneg beforeNonneg (Nat.le_add_right _ _) (le_add_of_nonneg_right lastNonneg)
        rw [abs_of_nonneg (add_nonneg (by linarith) (alignedError_nonneg _ _ startNonneg beforeNonneg))]
        linarith))
    have small := size_lt_of_range startNonneg (add_nonneg beforeNonneg lastNonneg) errorNonneg range
    have values := terms_of_codes (F := F) (G := G) (pairs := (steps count).map codes)
      (fun pair member => by
        obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
        exact allFinite item (List.mem_append_right _ inside))
      (by rw [List.map_map]; linarith)
    rw [List.map_map, List.map_map] at values
    obtain ⟨exactSize, r, number, error⟩ := alignedGroups_within startNonneg beforeNonneg earlier values
      (by rw [List.length_map]; exact whole count (by omega)) range
    refine ⟨exactSize, r, ?_, error⟩
    rw [F32.number?, chain, rule count (by omega)]
    exact number

/-! ### BF16 -/

theorem halfProduct_eq (pair : Half × Half) :
    (term .bf16 .bf16 (pair.1.toNat, pair.2.toNat)).1 = halfProduct pair := by
  simp only [term, codeNumber, codeNumber?_half, halfProduct, numberOf]

theorem chain_expected : ChainExpected := by
  intro device aligned steps init start count pairs lengths hinit finite range
  have sums : termSum (pairs.map (term .bf16 .bf16 ∘ fun pair => (pair.1.toNat, pair.2.toNat))) =
      exactSum pairs := by
    simp only [termSum, exactSum, List.map_map]
    congr 1
    exact List.map_congr_left fun pair _ => halfProduct_eq pair
  have sizes : termSizes (pairs.map (term .bf16 .bf16 ∘ fun pair => (pair.1.toNat, pair.2.toNat))) =
      sizeSum pairs := by
    simp only [termSizes, sizeSum, List.map_map]
    rfl
  have result := aligned_chain .bf16 .bf16 .whole (fun pair : Half × Half => (pair.1.toNat, pair.2.toNat))
    (fun k => device.dot (steps k)) steps init start count
    (fun k hk sum => aligned (steps k) sum (lengths k hk))
    (fun k hk => by
      have := lengths k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h <;> rw [h] <;> decide)
    hinit (fun pair member => by
      rw [codeNumber?_half, codeNumber?_half]
      exact finite pair member)
    (by rw [sizes]; exact range)
  rw [sizes, sums] at result
  exact result.2

theorem matrix_element_expected : MatrixElementExpected := by
  intro device aligned pairs addend start length hstart finite range
  have single : chainPairs (fun _ => pairs) 1 = pairs := by simp [chainPairs]
  have := chain_expected device aligned (fun _ => pairs) addend start 1
  rw [single] at this
  exact this (fun _ _ => length) hstart finite range

theorem matrix_product_expected : MatrixProductExpected := by
  intro target aligned shape a b c reg lane start pairs hstart finite range
  have length : pairs.length = shape.depth := by simp [pairs, factors]
  have := matrix_element_expected (device target) aligned pairs _ start
    (by rw [length]; cases shape <;> decide) hstart finite (by rwa [length])
  rw [length] at this
  have element : (shape.result (device target).dot a b c reg)[lane] = (device target).dot pairs (c reg)[lane] := by
    simp only [MfmaShape.result, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    rfl
  rwa [element]

theorem sizeSum_nonneg (pairs : List (Half × Half)) : 0 ≤ sizeSum pairs :=
  List.sum_nonneg fun x member => by
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
    exact termSize_nonneg (term .bf16 .bf16 (pair.1.toNat, pair.2.toNat))

/-! ### Binary32 -/

/-- One fused step of the binary32 matrix core. -/
def fuse (target : Target) (sum : Word) (pair : Word × Word) : Word := F32.fma target pair.1 pair.2 sum

theorem fold_error (target : Target) (pairs : List (Word × Word)) (init : Word) (start : ℚ)
    (hinit : F32.number? init = some start)
    (finite : ∀ pair ∈ pairs, (F32.number? pair.1).isSome ∧ (F32.number? pair.2).isSome)
    (range : F32.NoOverflow (|start| + (pairs.map fun pair => |product pair|).sum +
      accumulationError pairs.length (|start| + (pairs.map fun pair => |product pair|).sum))) :
    ∃ r, F32.number? (pairs.foldl (fuse target) init) = some r ∧
      |r - (start + (pairs.map product).sum)| ≤
        accumulationError pairs.length (|start| + (pairs.map fun pair => |product pair|).sum) := by
  let left (k : ℕ) : Word := (pairs.getD k (0, 0)).1
  let right (k : ℕ) : Word := (pairs.getD k (0, 0)).2
  -- the loop and the sums over indices are the fold and the sums over the list
  have prefixes : ∀ n ≤ pairs.length,
      fmaLoop target left right init n = (pairs.take n).foldl (fuse target) init ∧
      ∑ k ∈ Finset.range n, numberOf (left k) * numberOf (right k) = ((pairs.take n).map product).sum ∧
      ∑ k ∈ Finset.range n, |numberOf (left k) * numberOf (right k)| =
        ((pairs.take n).map fun pair => |product pair|).sum := by
    intro n
    induction n with
    | zero => intro _; simp [fmaLoop]
    | succ n ih =>
      intro le
      obtain ⟨loop, sum, size⟩ := ih (by omega)
      have next : pairs.take (n + 1) = pairs.take n ++ [pairs.getD n (0, 0)] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, sum, size, next]
      refine ⟨by rw [fmaLoop, loop, List.foldl_append]; rfl, ?_, ?_⟩
      · simp [product, left, right]
      · simp [product, left, right]
  obtain ⟨loop, sum, size⟩ := prefixes pairs.length le_rfl
  rw [List.take_length] at loop sum size
  have operands : ∀ k < pairs.length, F32.number? (left k) = some (numberOf (left k)) ∧
      F32.number? (right k) = some (numberOf (right k)) := by
    intro k hk
    have member : pairs.getD k (0, 0) ∈ pairs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      exact List.getElem_mem hk
    exact ⟨number?_numberOf (finite _ member).1, number?_numberOf (finite _ member).2⟩
  have result := fma_loop_expected target pairs.length left right init (fun k => numberOf (left k))
    (fun k => numberOf (right k)) start hinit operands
  rw [loop, sum, size] at result
  refine result ?_
  convert range using 1
  unfold accumulationError roundings
  ring

/-- A fused step depends on the value of the sum only. -/
theorem fold_congr (target : Target) (pairs : List (Word × Word)) {sum sum' : Word}
    (same : F32.decode sum = F32.decode sum') :
    F32.decode (pairs.foldl (fun sum pair => F32.addValue
      (F32.exactMul (F32.decode pair.1) (F32.decode pair.2)) (F32.decode sum)) sum) =
      F32.decode (pairs.foldl (fuse target) sum') := by
  induction pairs generalizing sum sum' with
  | nil => exact same
  | cons pair rest ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih ?_
    rw [fuse, F32.decode_fma, same]

theorem fused_chain {target : Target} (aligned : AlignedMatrix target target.small) {form : MatrixForm}
    (format : form.format = .f32) (steps : ℕ → List (Word × Word)) (init : Word) (count : ℕ)
    (lengths : ∀ k < count, (steps k).length = form.depth) :
    F32.decode (chain (fun k => (device target).matrix form.format (steps k)) init count) =
      F32.decode ((chainPairs steps count).foldl (fuse target) init) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [chain, aligned form _ _ (lengths count (by omega)) (by simp [format]), chainPairs_succ, List.foldl_append]
    have before := ih fun k hk => lengths k (by omega)
    simp only [matrixDot, format]
    rw [format] at before
    exact fold_congr target _ before

/-! ### All formats -/

theorem Factors.abs_product_le_size (target : Target) (format : MatrixFormat) (pair : Word × Word) :
    |Factors.product target format pair| ≤ Factors.size target format pair := by
  unfold Factors.size
  split
  · exact le_rfl
  · exact abs_le_termSize (term (Factors.left target format) (Factors.right target format)
      (pair.1.toNat, pair.2.toNat))

theorem Factors.sizeSum_nonneg (target : Target) (format : MatrixFormat) (pairs : List (Word × Word)) :
    0 ≤ Factors.sizeSum target format pairs :=
  List.sum_nonneg fun x member => by
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
    exact (abs_nonneg _).trans (Factors.abs_product_le_size target format pair)

theorem Factors.error_nonneg (target : Target) (format : MatrixFormat) (count : ℕ) {start products : ℚ}
    (startNonneg : 0 ≤ start) (productsNonneg : 0 ≤ products) :
    0 ≤ Factors.error target format count start products := by
  unfold Factors.error
  split
  · have growth : 1 ≤ roundings count := one_le_pow₀ (by linarith [unit32_pos])
    have first : 0 ≤ roundings count - 1 := by linarith
    have := eta32_pos
    unfold accumulationError
    positivity
  · exact alignedError_nonneg _ _ startNonneg productsNonneg

theorem depth_whole (form : MatrixForm) (target : Target) (grouping : Grouping)
    (h : Factors.grouping target form.format = some grouping) : grouping.size ∣ form.depth := by
  obtain ⟨format, large, deep⟩ := form
  cases format <;> cases target <;> cases large <;> cases deep <;>
    simp only [Factors.grouping, smallGrouping, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> norm_num [MatrixForm.depth, MatrixForm.perLane, MatrixForm.side, Grouping.size]

theorem format_chain_expected : FormatChainExpected := by
  intro target aligned form kept real steps init start count pairs size error lengths hinit finite range
  cases hg : Factors.grouping target form.format with
  | none =>
    have format : form.format = .f32 := by
      cases h : form.format <;> simp [h, Factors.grouping] at hg kept real ⊢
    have number (word : Word) : codeNumber .fp32 word.toNat = numberOf word := by
      rw [codeNumber, codeNumber?_word]; rfl
    have products : Factors.product target form.format = product := by
      funext pair
      simp only [Factors.product, Factors.left, Factors.right, format, number, product]
    have sizes : size = (pairs.map fun pair => |product pair|).sum := by
      simp only [size, Factors.sizeSum]
      congr 1
      refine List.map_congr_left fun pair _ => ?_
      rw [Factors.size, hg, products]
    have errorEq : error = accumulationError pairs.length (|start| + size) := by
      simp only [error, Factors.error, hg]
    rw [errorEq, sizes] at range ⊢
    have result := fold_error target pairs init start hinit (fun pair member => by
      have := finite pair member
      simp only [Factors.left, Factors.right, format, codeNumber?_word] at this
      exact this) range
    rw [Factors.exactSum, products, F32.number?, fused_chain aligned format steps init count lengths]
    exact result
  | some grouping =>
    have rule : ∀ k < count, ∀ sum, F32.decode ((device target).matrix form.format (steps k) sum) =
        F32.decode (alignedGroups grouping ((steps k).map fun pair =>
          codeProduct (Factors.left target form.format) (Factors.right target form.format)
            pair.1.toNat pair.2.toNat) sum) := by
      intro k hk sum
      rw [aligned form _ _ (lengths k hk) kept]
      cases h : form.format <;> rw [h] at hg <;>
        simp only [Factors.grouping, Option.some.injEq, reduceCtorEq] at hg <;> subst hg <;> rfl
    have sizes : termSizes (pairs.map (term (Factors.left target form.format)
        (Factors.right target form.format) ∘ fun pair => (pair.1.toNat, pair.2.toNat))) = size := by
      simp only [termSizes, size, Factors.sizeSum, List.map_map]
      congr 1
      refine List.map_congr_left fun pair _ => ?_
      rw [Factors.size, hg]
      rfl
    have sums : termSum (pairs.map (term (Factors.left target form.format)
        (Factors.right target form.format) ∘ fun pair => (pair.1.toNat, pair.2.toNat))) =
        Factors.exactSum target form.format pairs := by
      simp only [termSum, Factors.exactSum, List.map_map]
      rfl
    have errorEq : error = alignedError grouping (pairs.length / grouping.size) |start| size := by
      simp only [error, Factors.error, hg]
    rw [errorEq] at range ⊢
    have result := aligned_chain (Factors.left target form.format) (Factors.right target form.format)
      grouping (fun pair : Word × Word => (pair.1.toNat, pair.2.toNat))
      (fun k => (device target).matrix form.format (steps k)) steps init start count rule
      (fun k hk => by rw [lengths k hk]; exact depth_whole form target grouping hg) hinit finite
      (by rw [sizes]; exact range)
    rw [sizes, sums] at result
    exact result.2

theorem format_element_expected : FormatElementExpected := by
  intro target aligned form kept real pairs addend start size error length hstart finite range
  have single : chainPairs (fun _ => pairs) 1 = pairs := by simp [chainPairs]
  have := format_chain_expected target aligned form kept real (fun _ => pairs) addend start 1 (fun _ _ => length)
    hstart
  rw [single, length] at this
  exact this finite range

theorem format_product_expected : FormatProductExpected := by
  intro target aligned form kept real a b c reg lane start pairs size error hstart finite range
  have length : pairs.length = form.depth := by simp [pairs, formFactors]
  have := format_element_expected target aligned form kept real pairs _ start length hstart finite range
  have element : (form.result ((device target).matrix form.format) a b c reg)[lane] =
      (device target).matrix form.format pairs (c reg)[lane] := by
    simp only [MatrixForm.result, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    rfl
  rwa [element]

end AMDGPU.Reconstruct.Numerics
