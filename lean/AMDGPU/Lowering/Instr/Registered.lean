import AMDGPU.Lowering.Instr.BitRows
import AMDGPU.Lowering.Instr.ControlRows
import AMDGPU.Lowering.Instr.Diverge
import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.Move
import AMDGPU.Lowering.Instr.PredicateRows
import AMDGPU.Lowering.Instr.RegisteredSpec
import AMDGPU.Lowering.Instr.ShiftRows
import AMDGPU.Lowering.Instr.Sync

/-!
One theorem for each statement of a registered PTX instruction. Several instructions share a statement, and
the sign-off counts a theorem for one row only, so each row states its own.
-/

namespace AMDGPU.Lowering.Rows

namespace CvtaToGlobal
theorem mov_expected : MovExpected := Rows.mov_expected
end CvtaToGlobal

namespace CvtaParam
theorem mov_expected : MovExpected := Rows.mov_expected
end CvtaParam

namespace CvtaToShared
theorem cvta_to_shared_expected : CvtaToSharedExpected := Rows.cvta_to_shared_expected
end CvtaToShared

namespace Mov
theorem mov_expected : MovExpected := Rows.mov_expected
theorem predicate_expected : PredicateExpected := Rows.predicate_expected
theorem predicate_constant_expected : PredicateConstantExpected := Rows.predicate_constant_expected
end Mov

namespace Pack
theorem pack_expected : PackExpected := Rows.pack_expected
theorem mov_expected : MovExpected := Rows.mov_expected
end Pack

namespace Unpack
theorem unpack_expected : UnpackExpected := Rows.unpack_expected
theorem mov_expected : MovExpected := Rows.mov_expected
end Unpack

namespace Lop3
theorem table_expected : TableExpected := Rows.table_expected
end Lop3

namespace Prmt
theorem permute_bytes_expected : PermuteBytesExpected := Rows.permute_bytes_expected
end Prmt

namespace Addx2
theorem half_sums_expected : HalfSumsExpected := Rows.half_sums_expected
end Addx2

namespace Shf
theorem funnel_shift_expected : FunnelShiftExpected := Rows.funnel_shift_expected
end Shf

namespace Pbin
theorem predicate_expected : PredicateExpected := Rows.predicate_expected
end Pbin

namespace Pnot
theorem predicate_expected : PredicateExpected := Rows.predicate_expected
end Pnot

namespace Ret
theorem return_everywhere_expected : ReturnEverywhereExpected := fun _ _ _ => return_expected
theorem guard_lanes_expected : GuardLanesExpected := Rows.guard_lanes_expected
theorem end_lanes_expected : EndLanesExpected := Rows.end_lanes_expected
end Ret

end AMDGPU.Lowering.Rows
