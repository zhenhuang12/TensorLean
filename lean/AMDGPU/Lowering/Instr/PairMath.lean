import AMDGPU.Lowering.Instr.MathRows
import AMDGPU.Lowering.Instr.PairMathSpec

/-! Proof for the functions of `.f32x2`. -/

namespace AMDGPU.Lowering.Rows

theorem pair_math_expected : PairMathExpected := by
  intro target op temp p free dst sources r count outside _ _
  have apart : dst < temp ∨ temp + 6 ≤ dst := by
    by_contra inside
    exact outside (List.mem_map.mpr ⟨dst - temp, List.mem_range.mpr (by omega), by omega⟩)
  match sources, count with
  | [a], _ => exact math_element_expected target op .f32 false dst a temp p r nofun (fun _ => rfl) free apart

end AMDGPU.Lowering.Rows
