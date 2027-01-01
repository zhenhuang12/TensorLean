import AMDGPU.Symbolic.Linear
import AMDGPU.Symbolic.MetaTheory.Wide

/-! Products of linear forms have the value of the product. -/

namespace AMDGPU.Symbolic

namespace Affine

variable {atoms : Nat → Word} {product : Nat → Nat → Option Nat}

theorem value_timesAtom (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c)
    {atom : Nat} {x z : Affine} (h : x.timesAtom product atom = some z) :
    z.value atoms = atoms atom * x.value atoms := by
  obtain ⟨constant, terms⟩ := x
  unfold timesAtom at h
  dsimp only at h
  induction terms generalizing z with
  | nil =>
    cases h
    rw [value_term]
    change _ = _ * BitVec.ofNat 32 constant
    ring
  | cons head rest ih =>
    rw [List.foldr_cons] at h
    obtain ⟨part, before, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨both, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [value_add, ih before, value_term, value_cons, ← products _ _ _ found]
    ring

theorem value_expand (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c)
    {x y z : Affine} (h : x.expand product y = some z) :
    z.value atoms = x.value atoms * y.value atoms := by
  obtain ⟨constant, terms⟩ := x
  unfold expand at h
  dsimp only at h
  induction terms generalizing z with
  | nil => cases h; rw [value_scale]; rfl
  | cons head rest ih =>
    rw [List.foldr_cons] at h
    obtain ⟨part, before, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨times, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [value_add, value_scale, ih before, value_timesAtom products found, value_cons]
    ring

theorem value_tidy (x : Affine) : x.tidy.value atoms = x.value atoms := by
  have scaled := value_scale atoms 1 x
  have same : x.scale 1 = x.tidy := by simp [scale, tidy]
  rw [same] at scaled
  rw [scaled]
  simp

end Affine

end AMDGPU.Symbolic
