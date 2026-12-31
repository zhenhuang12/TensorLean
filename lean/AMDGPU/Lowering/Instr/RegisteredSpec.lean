import AMDGPU.Lowering.Instr.SyncSpec

namespace AMDGPU.Lowering.Rows

/-- `ReturnExpected` for every grid. -/
def ReturnEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), ReturnExpected Group waves

end AMDGPU.Lowering.Rows
