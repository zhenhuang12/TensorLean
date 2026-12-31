import AMDGPU.Symbolic.MetaTheory.GridSoundVal
import AMDGPU.Symbolic.Replay.Code.BwdPreprocess950
import AMDGPU.Symbolic.Replay.Code.BwdPreprocess942

/-!
Symbolic execution of the captured `_bwd_preprocess` kernels of gfx950 and gfx942, from their first
instruction to `s_endpgm`. This reduces the grid to the events of one run. It does not prove these
events, so it is no certificate of the kernel.
-/

namespace AMDGPU.Symbolic.Replay.BwdPreprocess950

set_option maxRecDepth 1000000

/-- Every register is a symbol, `EXEC` included, so partial waves are covered. -/
def start : SymPoint := { regs := .launch [], pc := 64 }

evaluate_def result := run code [] 1000 [] start

theorem ran : run code [] 1000 [] start = .ok result := by kernel_rfl

theorem finished : result.1.finished = true := by kernel_rfl

/-- The grid is correct for every plan in which the events of the run hold and which has no other
changes of memory. -/
theorem grid {Group : Type} [Fintype Group] [DecidableEq Group] {waves : Nat}
    {P : Plan Group waves} {access : Access} {machine : Machine Group waves}
    (launch : Launched P machine 64 [])
    (valid : ∀ g i, Machine.Runs machine g i → ∀ event ∈ result.2,
      event.Holds P access g i (launchEnv P machine g i) result.1.regs.graph)
    (covered : Covered P (issuedBy P machine result.1.regs.graph result.2) fun _ =>
      result.1.interval) :
    ∃ bound, machine.Correct (Decode.program entries) access P.globalEnd bound :=
  grid_of_run (code_eq ▸ Code.of_entries entries) ran finished launch valid covered

end AMDGPU.Symbolic.Replay.BwdPreprocess950

namespace AMDGPU.Symbolic.Replay.BwdPreprocess942

set_option maxRecDepth 1000000

/-- Every register is a symbol, `EXEC` included, so partial waves are covered. -/
def start : SymPoint := { regs := .launch [], pc := 64 }

evaluate_def result := run code [] 1000 [] start

theorem ran : run code [] 1000 [] start = .ok result := by kernel_rfl

theorem finished : result.1.finished = true := by kernel_rfl

/-- The grid is correct for every plan in which the events of the run hold and which has no other
changes of memory. -/
theorem grid {Group : Type} [Fintype Group] [DecidableEq Group] {waves : Nat}
    {P : Plan Group waves} {access : Access} {machine : Machine Group waves}
    (launch : Launched P machine 64 [])
    (valid : ∀ g i, Machine.Runs machine g i → ∀ event ∈ result.2,
      event.Holds P access g i (launchEnv P machine g i) result.1.regs.graph)
    (covered : Covered P (issuedBy P machine result.1.regs.graph result.2) fun _ =>
      result.1.interval) :
    ∃ bound, machine.Correct (Decode.program entries) access P.globalEnd bound :=
  grid_of_run (code_eq ▸ Code.of_entries entries) ran finished launch valid covered

end AMDGPU.Symbolic.Replay.BwdPreprocess942
