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
    fun _ => rfl, ?_, .inr ⟨?_, by simp [Pending.atomic]⟩⟩ <;>
    exact ⟨(0, 0), by decide, by decide, by decide⟩

/-- Two waves with one operation outstanding each. -/
def pair (first second : Pending) : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs, pc := 0, vm := [if i = 0 then first else second] }

/-- Two waves may add to one word at the same time. -/
example : ¬(pair (.rmw .global .add [(0, 1)]) (.rmw .global .add [(0, 2)])).Race := by
  rintro ⟨g, i, h, j, -, a, ha, b, hb, space, byte, -, -, read | ⟨-, unlike⟩⟩
  · obtain ⟨entry, member, -⟩ := read
    simp only [pair, Wave.outstanding, List.append_nil, List.mem_singleton] at hb
    subst hb
    split at member <;> simp [Pending.reads] at member
  · simp only [pair, Wave.outstanding, List.append_nil, List.mem_singleton] at ha hb
    subst ha hb
    apply unlike
    by_cases first : i = 0 <;> by_cases second : j = 0 <;> simp [first, second, Pending.atomic]

/-- Adding and taking a maximum at the same time is a race. -/
example : (pair (.rmw .global .add [(0, 1)]) (.rmw .global .umax [(0, 2)])).Race :=
  ⟨(), 0, (), 1, by simp, _, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, .global, 0,
    fun _ => rfl, ⟨(0, 1), by simp [Pending.written], by simp, by simp⟩,
    .inr ⟨⟨(0, 2), by simp [Pending.written], by simp, by simp⟩, by simp [Pending.atomic]⟩⟩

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

/-- A DPP move that follows the write of its source too soon refutes a certificate, although the
machine finishes. -/
example : ¬∃ final bound, (launch 1).Certified .gfx950
    (code [.pk2 .add 2 2 4, .movDpp 4 2 .rowHalfMirror, .endpgm]) access final bound ∧ True :=
  certificate_refutation_expected Unit 1 _ _ _ (fun _ => True) _ _
    [.issue () 0, .issue () 0, .issue () 0] rfl (.inr ⟨(), 0, rfl⟩)

/-- Two words from address 8 on, and the bytes before them. -/
example : let memory := Memory.array (fun _ => 0) 8 [5, 7]
    memory.read 8 = 5 ∧ memory.read 12 = 7 ∧ memory.read 4 = 0 := by
  decide

end AMDGPU.Machine.Cases
