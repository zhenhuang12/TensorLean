import AMDGPU.Frontend.CodeObject
import Mathlib.Data.List.Forall2

/-! What a successful `mapM` says of its results. -/

namespace AMDGPU.Frontend

theorem mapM_pairs {α β : Type} {step : α → Result β} : ∀ {list : List α} {found : List β},
    list.mapM step = .ok found → List.Forall₂ (fun a b => step a = .ok b) list found := by
  intro list
  induction list with
  | nil => intro found made; cases made; exact .nil
  | cons first rest ih =>
    intro found made
    rw [List.mapM_cons] at made
    obtain ⟨own, here, made⟩ := Result.bind_ok made
    obtain ⟨later, tail, made⟩ := Result.bind_ok made
    cases made
    exact .cons here (ih tail)

/-- The results for the numbers below `count`, by their position. -/
theorem mapM_range {β : Type} {step : Nat → Result β} {count : Nat} {found : List β}
    (made : (List.range count).mapM step = .ok found) :
    found.length = count ∧ ∀ index value, found[index]? = some value → step index = .ok value := by
  have all := mapM_pairs made
  have same := all.length_eq
  rw [List.length_range] at same
  refine ⟨same.symm, fun index value here => ?_⟩
  obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.1 here
  have := List.forall₂_iff_get.1 all
  have := this.2 index (by simpa [same] using small) small
  simpa using this

end AMDGPU.Frontend
