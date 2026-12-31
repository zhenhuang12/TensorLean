import AMDGPU.Symbolic.SymTerm

/-!
The integer sequence with which LLVM packs two binary32 numbers into bf16 halves on gfx942, which has no
`V_CVT_PK_BF16_F32`. `MetaTheory.PackHalves` proves that it gives the bits of that instruction for numbers.
-/

namespace AMDGPU.Symbolic

/-- One number rounded to bf16, in the lower half. An operand that is a NaN gives `0x7fff`, a NaN of bf16. -/
def roundHalfTerm (x : Term) : Term :=
  let shift (value : Term) : Term := .app2 (.lanes (.bin .shr)) value (.app0 (.const 16))
  .app3 (.lanes .select) (.app2 (.lanes (.vcmp .ordF32)) x x)
    (shift (.app2 (.lanes (.bin .add))
      (.app2 (.lanes (.bin .add)) x (.app2 (.lanes (.bin .and)) (shift x) (.app0 (.const 1))))
      (.app0 (.const 0x7fff))))
    (.app0 (.const 0x7fff))

/-- `low` in the lower half and `high` in the upper half, both rounded. -/
def packHalvesTerm (low high : Term) : Term :=
  .app3 (.lanes (.vop3 .perm)) (roundHalfTerm high) (roundHalfTerm low) (.app0 (.const 0x05040100))

end AMDGPU.Symbolic
