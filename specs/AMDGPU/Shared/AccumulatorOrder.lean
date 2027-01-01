import Mathlib.Tactic.FinCases

/-!
Where the 16-bit assembly backward of AITER on gfx950 keeps dQ until `fmha_bwd_hd128_dq_shuffle` has run
(`docs/amdgpu/differences/accumulator-order.md`). The accumulator has whole blocks of 16 rows and 128 columns, and
every block holds its own elements in another order.
-/

namespace AMDGPU.Shared

/-- The row and the column, in its block of the accumulator, of the element of dQ at row `i` and column `d` of the
block. -/
def accumulatorCell (i d : ℕ) : ℕ × ℕ :=
  (2 * (d / 2 / 8) + d / 2 % 2, 32 * (d / 2 / 2 % 4) + 2 * i + d % 2)

/-- The element of dQ that a cell of the block holds. -/
def accumulatorElement (row column : ℕ) : ℕ × ℕ :=
  (column % 32 / 2, 2 * (8 * (row / 2) + 2 * (column / 32) + row % 2) + column % 2)

theorem accumulatorCell_lt {i d : ℕ} (hi : i < 16) (hd : d < 128) :
    (accumulatorCell i d).1 < 16 ∧ (accumulatorCell i d).2 < 128 := by
  simp only [accumulatorCell]; omega

theorem accumulatorElement_cell {i d : ℕ} (hi : i < 16) :
    accumulatorElement (accumulatorCell i d).1 (accumulatorCell i d).2 = (i, d) := by
  simp only [accumulatorElement, accumulatorCell, Prod.mk.injEq]; omega

theorem accumulatorCell_element {row column : ℕ} (hc : column < 128) :
    accumulatorCell (accumulatorElement row column).1 (accumulatorElement row column).2 = (row, column) := by
  simp only [accumulatorElement, accumulatorCell, Prod.mk.injEq]; omega

/-- `accumulator` holds `dq` in the order of `fmha_bwd_hd128_bf16_a16_psskddv`. -/
def AccumulatorHolds {α : Type} (accumulator dq : ℕ → ℕ → α) (rows d : ℕ) : Prop :=
  ∀ i < rows, ∀ e < d,
    accumulator (16 * (i / 16) + (accumulatorCell (i % 16) e).1) (accumulatorCell (i % 16) e).2 = dq i e

end AMDGPU.Shared
