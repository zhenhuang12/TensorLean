import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The splits of the keys in `flash_fwd_splitkv_kernel` and in Composable Kernel's `FmhaFwdSplitKVKernel`
(`docs/amdgpu/differences/forward-splits.md`).
-/

namespace AMDGPU.Shared

/-- The least number of parts of `part` that hold `total`. -/
def partsOf (total part : ℕ) : ℕ := (total + part - 1) / part

/-- The rows of a split in PTX: the blocks of the cache's `capacity` rows, shared among the splits. -/
def ptxSplitRows (blockRows capacity splits : ℕ) : ℕ :=
  partsOf (partsOf capacity blockRows) splits * blockRows

/-- The rows of a split in Composable Kernel: the sequence's own `length`, shared among the splits. -/
def officialSplitRows (length splits : ℕ) : ℕ := max 1 (partsOf length splits)

/-- Row `j` of the keys is in split `s` when each split has `rows` of them. -/
def InSplit (rows s j : ℕ) : Prop := s * rows ≤ j ∧ j < (s + 1) * rows

/-- The numbers of splits that the Composable Kernel backend of FlashAttention launches. -/
def SplitsServed (splits : ℕ) : Prop := 1 ≤ splits ∧ splits ≤ 8

/-- Each key is in exactly one split of Composable Kernel, so all splits together see what the PTX splits see. -/
theorem officialSplitRows_covers {length splits j : ℕ} (several : 0 < splits) (key : j < length) :
    ∃! s, s < splits ∧ InSplit (officialSplitRows length splits) s j := by
  have positive : 0 < officialSplitRows length splits := lt_of_lt_of_le one_pos (le_max_left _ _)
  have cover : length ≤ officialSplitRows length splits * splits := by
    have quotient := Nat.lt_div_mul_add (a := length + splits - 1) several
    have least : partsOf length splits * splits ≤ officialSplitRows length splits * splits :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    unfold partsOf at least
    omega
  generalize officialSplitRows length splits = rows at positive cover
  refine ⟨j / rows, ⟨?_, Nat.div_mul_le_self j rows, ?_⟩, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul positive).mpr (by nlinarith)
  · rw [Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add positive
  · rintro s ⟨-, lower, upper⟩
    exact (Nat.div_eq_of_lt_le lower upper).symm

end AMDGPU.Shared
