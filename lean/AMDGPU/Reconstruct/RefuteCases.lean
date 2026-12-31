import AMDGPU.Reconstruct.Refute

/-!
Checks that the machine detects each kind of defect. The programs are test inputs of the verifier
and correspond to no kernel.
-/

namespace AMDGPU.Machine.Cases

/-- Lane 0 is active. Every other register is zero. -/
def regs : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr _ := Vector.replicate 64 0
  scc := false

def launch (waves : Nat) : Machine Unit waves where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs, pc := 0 }

def code (list : List Instr) : Program := fun pc => list[pc]?.map (·, 1)

def access : Access := ⟨fun _ => True, fun _ => False, 64⟩

/-- A register used before its load completes. -/
example : ¬∃ final bound, (launch 1).Correct
    (code [.dsRead32 1 0 0, .vop1 .mov 2 (.vgpr 1), .endpgm]) access final bound ∧ True :=
  refutation_expected Unit 1 _ _ (fun _ => True) _ _ [.issue () 0] rfl
    (.faulty ⟨(), 0, rfl, .inl ⟨_, List.mem_singleton.mpr rfl, rfl⟩⟩)

/-- Two waves store to one LDS address without a barrier. -/
example : ¬∃ final bound, (launch 2).Correct
    (code [.dsWrite64 0 0 0, .endpgm]) access final bound ∧ True := by
  refine refutation_expected Unit 2 _ _ (fun _ => True) _ _ [.issue () 0, .issue () 1] rfl (.race ?_)
  refine ⟨(), 0, (), 1, by simp, _, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, .lds, 0,
    fun _ => rfl, ?_, .inl ?_⟩ <;> exact ⟨(0, 0), by decide, by decide, by decide⟩

/-- Execution runs past the program. -/
example : ¬∃ final bound, (launch 1).Correct (code [.nop 1]) access final bound ∧ True :=
  refutation_expected Unit 1 _ _ (fun _ => True) _ _ [.issue () 0] rfl (.faulty ⟨(), 0, rfl, trivial⟩)

/-- The launch finishes without the required output. -/
example : ¬∃ final bound, (launch 1).Correct (code [.endpgm]) access final bound ∧ final 0 = 1 :=
  refutation_expected Unit 1 _ _ (fun final => final 0 = 1) _ _ [.issue () 0] rfl
    (.wrong (fun _ i => match i with | 0 => rfl) (by decide))

/-- A loop without an exit. -/
example : ¬∃ final bound, (launch 1).Correct (code [.branch (-1)]) access final bound := by
  refine cycle_expected Unit 1 _ _ _ (launch 1) [] [.issue () 0] rfl ?_ (by simp)
  have same : (launch 1).setWave () 0 ((launch 1).wave () 0) = launch 1 := by
    simp [setWave, Function.update_eq_self]
  exact congrArg some same

/-- A barrier opens for the wave that waits after the other one has ended. -/
example : ∃ m, ({ launch 2 with wave := fun _ i => { regs, pc := i } } : Machine Unit 2).run?
    (code [.barrier, .endpgm]) [.issue () 1, .issue () 0, .barrier (), .issue () 0] = some m ∧
      m.Finished :=
  ⟨_, rfl, fun _ i => match i with | 0 => rfl | 1 => rfl⟩

/-- It does not open while a wave still runs. -/
example : (launch 2).run? (code [.barrier, .endpgm]) [.issue () 0, .barrier ()] = none := rfl

end AMDGPU.Machine.Cases
