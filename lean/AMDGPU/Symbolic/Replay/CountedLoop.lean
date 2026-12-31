import AMDGPU.Symbolic.Evaluate
import AMDGPU.Symbolic.MetaTheory.LoopSound

/-!
A test of the loop rule on three instructions, which are no kernel: `s0 += 1`, `s1 += 3` and a branch
back. One symbolic run covers any number of iterations. The present instruction set has no conditional
branch, so the loop has no exit and the test ends at the loop head.
-/

namespace AMDGPU.Symbolic.Replay.CountedLoop

set_option maxRecDepth 100000

def entries : List (Option (Instr × Nat)) :=
  [some (.sop2 .addI32 0 (.reg 0) (.lit 1), 1), some (.sop2 .addI32 1 (.reg 1) (.lit 3), 1),
    some (.branch (-3), 1)]

def head : SymPoint := { regs := .launch [], pc := 0 }

evaluate_def result := run (.ofEntries entries) [0] 10 [] head

theorem ran : run (.ofEntries entries) [0] 10 [] head = .ok result := by kernel_rfl

theorem wf : result.1.regs.graph.Wf := Graph.check_sound (by kernel_rfl)

/-- One iteration adds 1 to `s0` and 3 to `s1`. -/
theorem iteration (env : Env) :
    (result.1.after env).regs.sgpr 0 = env.regs.sgpr 0 + 1 ∧
      (result.1.after env).regs.sgpr 1 = env.regs.sgpr 1 + 3 := by
  have first := Graph.value_eq env wf (depth := 2) (id := 3)
    (term := .app2 (.lanes (.bin .add)) (.app0 (.sgpr 0)) (.app0 (.const 1))) (by kernel_rfl)
  have second := Graph.value_eq env wf (depth := 2) (id := 7)
    (term := .app2 (.lanes (.bin .add)) (.app0 (.sgpr 1)) (.app0 (.const 3))) (by kernel_rfl)
  exact ⟨congrFun first 0, congrFun second 0⟩

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {access : Access} {g : Group}
  {i : Fin waves}

/-- After `n` iterations, for every `n`, the wave is at the loop head with these registers. -/
theorem loop {env : Env} (memory : env.Matches P g) (n : Nat) :
    Reaches P (Decode.program entries) access g i head env [] head (result.1.iterate env n) ∧
      (result.1.iterate env n).regs.sgpr 0 = env.regs.sgpr 0 + BitVec.ofNat 32 n ∧
      (result.1.iterate env n).regs.sgpr 1 = env.regs.sgpr 1 + 3 * BitVec.ofNat 32 n := by
  have silent : result.2 = [] := by kernel_rfl
  constructor
  · have all := Reaches.loop_run (access := access) (i := i) (last := result.1) (events := result.2)
      (Code.of_entries entries) memory ran rfl (by kernel_rfl) n (fun k _ => launch_describes [] (by simp))
      (fun k _ event member => absurd (silent ▸ member) List.not_mem_nil)
    have none : (List.range n).flatMap (fun k =>
        operations (result.1.iterate env k) result.1.regs.graph result.2) = [] := by
      rw [silent]; simp [operations]
    rw [none] at all
    exact all
  · induction n with
    | zero => simp [SymPoint.iterate]
    | succ n ih =>
      have next : BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1 := BitVec.ofNat_add ..
      have one := iteration (result.1.iterate env n)
      simp only [SymPoint.iterate, one, ih, next]
      constructor
      · exact BitVec.add_assoc ..
      · grind

end AMDGPU.Symbolic.Replay.CountedLoop
