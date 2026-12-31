import AMDGPU.Symbolic.Softmax.Accumulate
import AMDGPU.Symbolic.Softmax.Factors

/-!
Matrix products that start at `-∞`. The gfx942 kernels hide the keys behind the end of a sequence this way. No
finite product changes the start, so the score stays `-∞`.
-/

namespace AMDGPU.Symbolic

open Reconstruct.Numerics

/-- Products of bf16 numbers that are added to `-∞` in steps of `depth` leave `-∞`. -/
def ChainHides (device : Device) (depth : ℕ) : Prop :=
  ∀ (count : ℕ) (a b : ℕ → ℕ → Half) (x y : ℕ → ℕ → ℝ) (init : Word), F32.decode init = .inf true →
    (∀ s < count, ∀ k < depth, IsCode (a s k) (x s k) ∧ |x s k| ≤ 2 ^ (50 : ℕ)) →
    (∀ s < count, ∀ k < depth, IsCode (b s k) (y s k) ∧ |y s k| ≤ 2 ^ (50 : ℕ)) →
    F32.decode (chain (fun s => device.dot ((List.range depth).map fun k => (a s k, b s k))) init count) = .inf true

/-- A group of finite products returns an infinite addend. -/
theorem alignedGroup_inf {grouping : Grouping} {addend : Word} {negative : Bool} {products : List (Value × ℤ)}
    (start : F32.decode addend = .inf negative) (finite : ∀ product ∈ products, product.1.number?.isSome) :
    alignedGroup grouping addend products = addend := by
  have none_ : (products.map Prod.fst).filter (fun value => value.number?.isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro value member
    obtain ⟨product, there, rfl⟩ := List.mem_map.mp member
    have := finite product there
    cases found : product.1.number? <;> simp_all
  unfold alignedGroup
  rw [start, none_]
  simp only [Value.number?]
  split
  · rename_i equal; cases equal
  · rfl

theorem alignedGroups_inf {grouping : Grouping} {addend : Word} {negative : Bool} {products : List (Value × ℤ)}
    (start : F32.decode addend = .inf negative) (finite : ∀ product ∈ products, product.1.number?.isSome) :
    alignedGroups grouping products addend = addend := by
  unfold alignedGroups
  dsimp only
  refine List.foldlRecOn (motive := fun sum => sum = addend) _ _ rfl fun sum same group member => ?_
  subst same
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp member
  exact alignedGroup_inf start fun product there => finite product (List.mem_of_mem_drop (List.mem_of_mem_take there))

/-- The rounding rule measured on both targets keeps `-∞`. -/
theorem chainHides_of_aligned {device : Device} (aligned : AlignedDot device) {depth : ℕ}
    (shape : depth ∈ [8, 16]) : ChainHides device depth := by
  intro count a b x y init start left right
  induction count with
  | zero => exact start
  | succ count ih =>
    have before := ih (fun s hs => left s (Nat.lt_succ_of_lt hs)) (fun s hs => right s (Nat.lt_succ_of_lt hs))
    rw [chain, aligned _ _ (by simpa using shape), alignedDot, alignedGroups_inf before]
    · exact before
    · intro product member
      obtain ⟨pair, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp listed
      obtain ⟨⟨p, hp, px⟩, xSize⟩ := left count (Nat.lt_succ_self _) k (List.mem_range.mp hk)
      obtain ⟨⟨q, hq, qy⟩, ySize⟩ := right count (Nat.lt_succ_self _) k (List.mem_range.mp hk)
      rw [← codeNumber?_half] at hp hq
      have pSize : |p| ≤ 2 ^ (50 : ℕ) := by rw [← px] at xSize; exact_mod_cast xSize
      have qSize : |q| ≤ 2 ^ (50 : ℕ) := by rw [← qy] at ySize; exact_mod_cast ySize
      have found := codeProduct_term (F := .bf16) (G := .bf16) (pair := ((a count k).toNat, (b count k).toNat))
        (by rw [hp]; rfl) (by rw [hq]; rfl) (by
          simp only [term, codeNumber, hp, hq, Option.getD_some, abs_mul]
          exact (mul_le_mul pSize qSize (abs_nonneg _) (by norm_num)).trans_lt (by norm_num))
      cases number : (codeProduct .bf16 .bf16 (a count k).toNat (b count k).toNat).1.number? with
      | none => rw [number] at found; cases found
      | some => rfl

end AMDGPU.Symbolic
