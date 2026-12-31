import AMDGPU.Semantics.Float32
import AMDGPU.Target

/-!
Results the ISA manuals leave open. `device` is opaque, so nothing can be proved about these
values without a hypothesis that states what is assumed. `AMDGPU.Semantics.Accuracy` defines the
hypotheses. The targets have separate values, because nothing says that they agree.
-/

namespace AMDGPU

abbrev Half := BitVec 16

structure Device where
  /-- `V_EXP_F32`, `V_LOG_F32` and `V_RCP_F32`, documented as 1 ULP with denormals flushed. -/
  exp2 : Word → Word
  log2 : Word → Word
  recip : Word → Word
  /-- `V_DIV_SCALE_F32` of a value, denominator and numerator where the pseudocode is unclear. -/
  divScale : Word → Word → Word → Word × Bool
  /-- `V_DIV_FMAS_F32` whose sum is denormal. The manual allows flushing it. -/
  fmasDenormal : (scale : Bool) → Word → Word → Word → Word
  /-- `UNDERFLOW_F32` of `V_DIV_FIXUP_F32`, which the manual does not define. -/
  divUnderflow : (negative : Bool) → Word
  /-- One element of a BF16 matrix product: the factor pairs in order of `k`, and the addend. The
  manual promises fused multiply-add, but not the order in which the matrix core adds. -/
  dot : List (Half × Half) → Word → Word
  /-- The lane and 16-bit item that `DS_READ_B64_TR_B16` moves to an item of a lane. The manual only
  says that the data is transposed. -/
  transpose16 : Fin 64 → Fin 4 → Fin 64 × Fin 4

instance : Inhabited Device where
  default :=
    { exp2 := id, log2 := id, recip := id, divScale := fun value _ _ => (value, false)
      fmasDenormal := fun _ value _ _ => value, divUnderflow := fun _ => 0
      dot := fun _ addend => addend, transpose16 := fun lane item => (lane, item) }

opaque device : Target → Device

end AMDGPU
