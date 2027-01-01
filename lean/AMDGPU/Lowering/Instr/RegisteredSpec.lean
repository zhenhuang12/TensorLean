import AMDGPU.Lowering.Instr.AccessSpec
import AMDGPU.Lowering.Instr.AsyncCopySpec
import AMDGPU.Lowering.Instr.ClusterRowsSpec
import AMDGPU.Lowering.Instr.CopyGroupsSpec
import AMDGPU.Lowering.Instr.CopySpec
import AMDGPU.Lowering.Instr.GroupProductSpec
import AMDGPU.Lowering.Instr.LaunchRowsSpec
import AMDGPU.Lowering.Instr.LayoutSpec
import AMDGPU.Lowering.Instr.MatrixOrderSpec
import AMDGPU.Lowering.Instr.MatrixRowsSpec
import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Lowering.Instr.MemorySpec
import AMDGPU.Lowering.Instr.SyncSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-! The statements of registered instructions that hold for a grid, stated for every grid. -/

namespace AMDGPU.Lowering.Rows

/-- `AsyncCopyExpected` for every grid. -/
def AsyncCopyEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), AsyncCopyExpected Group waves

/-- `CopyWordsExpected` for every grid. -/
def CopyWordsEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), CopyWordsExpected Group waves

/-- `FillByteExpected` for every grid. -/
def FillByteEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), FillByteExpected Group waves

/-- `GroupWaitExpected` for every grid. -/
def GroupWaitEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), GroupWaitExpected Group waves

/-- `GroupedCompleteExpected` for every grid. -/
def GroupedCompleteEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), GroupedCompleteExpected Group waves

/-- `GroupProductExpected` for every grid. -/
def GroupProductEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), GroupProductExpected Group waves

/-- `LoadConvertedExpected` for every grid. -/
def LoadConvertedEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), LoadConvertedExpected Group waves

/-- `LoadMatrixRowExpected` for every grid. -/
def LoadMatrixRowEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), LoadMatrixRowExpected Group waves

/-- `LoadNarrowConvertedExpected` for every grid. -/
def LoadNarrowConvertedEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), LoadNarrowConvertedExpected Group waves

/-- `LoadNarrowExpected` for every grid. -/
def LoadNarrowEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), LoadNarrowExpected Group waves

/-- `LoadParamExpected` for every grid. -/
def LoadParamEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), LoadParamExpected Group waves

/-- `LoadWordsExpected` for every grid. -/
def LoadWordsEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), LoadWordsExpected Group waves

/-- `MatrixLoadExpected` for every grid. -/
def MatrixLoadEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), MatrixLoadExpected Group waves

/-- `MatrixOrderExpected` for every grid. -/
def MatrixOrderEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), MatrixOrderExpected Group waves

/-- `SharedAfterWaitExpected` for every grid. -/
def SharedAfterWaitEverywhereExpected : Prop :=
  ∀ (Group : Type) (waves : Nat), SharedAfterWaitExpected Group waves

/-- `StoreConvertedExpected` for every grid. -/
def StoreConvertedEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), StoreConvertedExpected Group waves

/-- `StoreMatrixRowExpected` for every grid. -/
def StoreMatrixRowEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), StoreMatrixRowExpected Group waves

/-- `StoreNarrowExpected` for every grid. -/
def StoreNarrowEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), StoreNarrowExpected Group waves

/-- `StoreWordsExpected` for every grid. -/
def StoreWordsEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), StoreWordsExpected Group waves

/-- `WalkReachableExpected` for every grid. -/
def WalkReachableEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), WalkReachableExpected Group waves

/-- `WarpSyncExpected` for every grid. -/
def WarpSyncEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), WarpSyncExpected Group waves

/-- `ExtentRegisterExpected` for every grid. -/
def ExtentRegisterEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), ExtentRegisterExpected Group waves

/-- `ClusterCountExpected` for every grid. -/
def ClusterCountEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), ClusterCountExpected Group waves

/-- `ReturnExpected` for every grid. -/
def ReturnEverywhereExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat), ReturnExpected Group waves

end AMDGPU.Lowering.Rows
