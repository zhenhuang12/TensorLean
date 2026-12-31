import AMDGPU.Reconstruct.Numerics.TensorCoreSpec
import AMDGPU.Reconstruct.Numerics.Fold

namespace AMDGPU.Reconstruct.Numerics

/-- One fused step of the matrix core. -/
def fuse (sum : Word) (pair : Half × Half) : Word :=
  F32.fma (F32.ofBf16 pair.1) (F32.ofBf16 pair.2) sum

theorem fold_error (pairs : List (Half × Half)) (init : Word) (start : ℚ)
    (hinit : F32.number? init = some start) (finite : FiniteHalves pairs)
    (range : F32.NoOverflow (accumulationSize pairs.length (|start| + magnitudeSum pairs))) :
    ∃ r, F32.number? (pairs.foldl fuse init) = some r ∧
      |r - (start + exactSum pairs)| ≤
        accumulationError pairs.length (|start| + magnitudeSum pairs) := by
  let left (k : ℕ) : Word := F32.ofBf16 (pairs.getD k (0, 0)).1
  let right (k : ℕ) : Word := F32.ofBf16 (pairs.getD k (0, 0)).2
  -- the loop and the sums over indices are the fold and the sums over the list
  have prefixes : ∀ n ≤ pairs.length,
      fmaLoop left right init n = (pairs.take n).foldl fuse init ∧
      ∑ k ∈ Finset.range n, numberOf (left k) * numberOf (right k) = exactSum (pairs.take n) ∧
      ∑ k ∈ Finset.range n, |numberOf (left k) * numberOf (right k)| =
        magnitudeSum (pairs.take n) := by
    intro n
    induction n with
    | zero => intro _; simp [fmaLoop, exactSum, magnitudeSum]
    | succ n ih =>
      intro le
      obtain ⟨loop, sum, size⟩ := ih (by omega)
      have next : pairs.take (n + 1) = pairs.take n ++ [pairs.getD n (0, 0)] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, sum, size, next]
      refine ⟨by rw [fmaLoop, loop, List.foldl_append]; rfl, ?_, ?_⟩
      · simp [exactSum, halfProduct, left, right]
      · simp [magnitudeSum, halfProduct, left, right]
  obtain ⟨loop, sum, size⟩ := prefixes pairs.length le_rfl
  rw [List.take_length] at loop sum size
  have operands : ∀ k < pairs.length, F32.number? (left k) = some (numberOf (left k)) ∧
      F32.number? (right k) = some (numberOf (right k)) := by
    intro k hk
    have member : pairs.getD k (0, 0) ∈ pairs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      exact List.getElem_mem hk
    exact ⟨number?_numberOf (finite _ member).1, number?_numberOf (finite _ member).2⟩
  have result := fma_loop_expected pairs.length left right init (fun k => numberOf (left k))
    (fun k => numberOf (right k)) start hinit operands
  rw [loop, sum, size] at result
  exact result range

/-- Reordering the products changes neither sum. -/
theorem reorder {ordered pairs : List (Half × Half)} (perm : ordered.Perm pairs) :
    ordered.length = pairs.length ∧ exactSum ordered = exactSum pairs ∧
      magnitudeSum ordered = magnitudeSum pairs ∧ (FiniteHalves pairs → FiniteHalves ordered) :=
  ⟨perm.length_eq, (perm.map _).sum_eq, (perm.map _).sum_eq,
    fun finite pair member => finite pair (perm.mem_iff.mp member)⟩

/-- The device adds the products of some rearrangement of the list one after the other. -/
theorem dot_eq_fold {device : Device} (fused : FusedDot device) (pairs : List (Half × Half)) :
    ∃ ordered : List (Half × Half), ordered.Perm pairs ∧
      ∀ addend, device.dot pairs addend = ordered.foldl fuse addend := by
  obtain ⟨order, perm, value⟩ := fused
  refine ⟨(order pairs.length).map pairs.get, ?_, fun addend => value pairs addend⟩
  have := (perm pairs.length).map pairs.get
  rwa [List.map_get_finRange] at this

theorem chain_eq_fold {device : Device} (fused : FusedDot device)
    (steps : ℕ → List (Half × Half)) (init : Word) (count : ℕ) :
    ∃ ordered : List (Half × Half), ordered.Perm (chainPairs steps count) ∧
      chain device steps init count = ordered.foldl fuse init := by
  induction count with
  | zero => exact ⟨[], .nil, rfl⟩
  | succ n ih =>
    obtain ⟨before, permBefore, value⟩ := ih
    obtain ⟨last, permLast, step⟩ := dot_eq_fold fused (steps n)
    refine ⟨before ++ last, ?_, by rw [chain, step, value, List.foldl_append]⟩
    rw [chainPairs, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact permBefore.append permLast

theorem chain_expected : ChainExpected := by
  intro device fused steps init start count pairs hinit finite range
  obtain ⟨ordered, perm, value⟩ := chain_eq_fold fused steps init count
  obtain ⟨length, sum, size, finite'⟩ := reorder perm
  have := fold_error ordered init start hinit (finite' finite) (by rwa [length, size])
  rwa [← value, length, sum, size] at this

theorem matrix_element_expected : MatrixElementExpected := by
  intro device fused pairs addend start hstart finite range
  obtain ⟨ordered, perm, value⟩ := dot_eq_fold fused pairs
  obtain ⟨length, sum, size, finite'⟩ := reorder perm
  have := fold_error ordered addend start hstart (finite' finite) (by rwa [length, size])
  rwa [← value, length, sum, size] at this

theorem matrix_product_expected : MatrixProductExpected := by
  intro target fused shape a b c reg lane start pairs hstart finite range
  have length : pairs.length = shape.depth := by simp [pairs, factors]
  have := matrix_element_expected (device target) fused pairs _ start hstart finite
    (by rwa [length])
  rw [length] at this
  have element : (shape.result (device target).dot a b c reg)[lane] = (device target).dot pairs (c reg)[lane] := by
    simp only [MfmaShape.result, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    rfl
  rwa [element]

end AMDGPU.Reconstruct.Numerics
