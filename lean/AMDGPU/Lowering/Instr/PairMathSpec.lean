import AMDGPU.Lowering.Instr.MathRowsSpec
import AMDGPU.Lowering.Instr.PairRowsSpec

/-! `exp`, `lg2`, `log`, `sqrt`, `rsqrt` and `tanh` of `.f32x2`, by the row of `.f32` on each word. -/

namespace AMDGPU.Lowering.Rows

/-- The premise of `PairRowExpected`, which then gives the row of `.f32x2`. -/
def PairMathExpected : Prop :=
  ∀ (target : Target) (op : MathRow) (temp p : Nat), p + 4 ≤ execReg →
    WordRow (fun dst sources => mathCode target op .f32 false dst (sources.getD 0 (.scalar (.lit 0))) temp p) 1
      ((List.range 6).map (temp + ·)) ((List.range 4).map (p + ·))
      fun operands value => MathValue target op .f32 false (operands.getD 0 0) value

end AMDGPU.Lowering.Rows
