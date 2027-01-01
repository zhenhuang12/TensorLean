import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Wave0
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Wave1
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Wave2
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Wave3

/-! The checks of `Ways.Data` for the ways through the kernel that leave out a loop. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Footprint Symbolic.Replay.Loops942

theorem ways_brief : ∀ way ∈ [[(idle', idleUses)], [(noQueries', noQueriesUses)], [(noKeys', noKeysUses)], keysWay,
    queriesWay], briefWay way = true :=
  List.all_eq_true.mp (by kernel_rfl)

theorem straight_checked : ∀ way ∈ [[(idle', idleUses)], [(noQueries', noQueriesUses)], [(noKeys', noKeysUses)]],
    checkWay way [1] = true :=
  List.all_eq_true.mp (by kernel_rfl)

theorem keys_checked : ∀ count < 3, checkWay keysWay [1, count, 1, 1] = true := by
  have all : (List.range 3).all (fun count => checkWay keysWay [1, count, 1, 1]) = true := by kernel_rfl
  exact fun count small => List.all_eq_true.mp all count (List.mem_range.mpr small)

theorem queries_checked : ∀ count < 3, checkWay queriesWay [1, count, 1, 1] = true := by
  have all : (List.range 3).all (fun count => checkWay queriesWay [1, count, 1, 1]) = true := by kernel_rfl
  exact fun count small => List.all_eq_true.mp all count (List.mem_range.mpr small)

end AMDGPU.Timeline.BwdFused942
