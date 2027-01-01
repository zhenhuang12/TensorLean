import AMDGPU.Symbolic.MetaTheory.Chunks
import AMDGPU.Symbolic.Replay.BwdFused950Causal
import AMDGPU.Symbolic.Replay.BwdFused950Passes
import AMDGPU.Symbolic.Replay.BwdFused950Words

/-!
From the symbol of the fused backward kernel of gfx950 to its main code, and the wait states of the program. Plain
firmware starts at the symbol, where the first 64 words load the arguments that other firmware has put in registers.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

open Timeline

set_option maxRecDepth 1000000

evaluate_def prologue := run BwdFused950.code [64] 10000 [] (fresh 0)

theorem prologue_ran : run BwdFused950.code [64] 10000 [] (fresh 0) = .ok prologue := by kernel_rfl
theorem prologue_ends : prologue.1.continuesAt (fresh 64) = true := by kernel_rfl

evaluate_def prologueBounds := (.ok (boundsOf prologue) : Except Unit (List Nat))
theorem prologue_causal : causal prologueBounds prologue = true := by kernel_rfl
theorem prologue_interval : prologue.1.interval = 0 := by kernel_rfl

private def argumentTerm (offset : Nat) : Term :=
  .app3 (.readGlobal false offset) (.app0 (.sgpr 0)) (.app0 (.sgpr 1)) (.app0 (.const 0))

/-- Registers 2 to 15 hold the first 14 argument words. -/
theorem prologue_loads : ((List.range 14).all fun word => match prologue.1.regs.sgpr.get (2 + word) with
    | some id => prologue.1.regs.graph.term 4 id == argumentTerm (4 * word)
    | none => false) = true := by kernel_rfl

/-- The other registers that the main code reads keep their values. -/
theorem prologue_keeps : (([0, 1, 16, 17, 18, 126, 127].all fun index => match prologue.1.regs.sgpr.get index with
      | some id => prologue.1.regs.graph.isSgpr index id
      | none => true) && (prologue.1.regs.vgpr.get 0).isNone) = true := by kernel_rfl

/-- The prologue only loads arguments. -/
theorem prologue_events : (prologue.2.all fun event => match event with
    | .access _ (.sload _ low high delta count) => prologue.1.regs.graph.isSgpr 0 low &&
      (prologue.1.regs.graph.isSgpr 1 high && ((delta % 4).beq 0 && (delta + 4 * count).ble 232))
    | _ => false) = true := by kernel_rfl

variable {env : Env}

theorem loaded_argument {word : Nat} (small : word < 14) :
    (prologue.1.after env).regs.sgpr (2 + word) = argument env (4 * word) := by
  have wf := (run_formed prologue_ran).1
  have here := List.all_eq_true.mp prologue_loads word (List.mem_range.mpr small)
  show (prologue.1.regs.values env).sgpr (2 + word) = _
  simp only [SymRegs.values]
  split at here
  · rename_i id found
    rw [found]
    dsimp only
    rw [Graph.value_eq env wf (beq_iff_eq.mp here)]
    simp only [argumentTerm, Term.eval, Op.eval, argument, Env.globalAt]
    rfl
  · cases here

theorem kept_scalar {index : Nat} (listed : index ∈ [0, 1, 16, 17, 18, 126, 127]) :
    (prologue.1.after env).regs.sgpr index = env.regs.sgpr index := by
  have wf := (run_formed prologue_ran).1
  have keeps := prologue_keeps
  rw [Bool.and_eq_true] at keeps
  have here := List.all_eq_true.mp keeps.1 index listed
  show (prologue.1.regs.values env).sgpr index = _
  simp only [SymRegs.values]
  split
  · rename_i id found
    rw [found] at here
    exact Graph.isSgpr_value env wf here 0
  · rfl

theorem kept_items : (prologue.1.after env).regs.vgpr 0 = env.regs.vgpr 0 := by
  have keeps := prologue_keeps
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at keeps
  show (prologue.1.regs.values env).vgpr 0 = _
  simp only [SymRegs.values, keeps.2]

/-! ### Wait states -/

/-- The program has 3888 words. -/
theorem length_eq : BwdFused950.entries.length = 3888 := by kernel_rfl

private theorem unspaced_code : Instr.unspaced .gfx950 (fun pc => (BwdFused950.code.get pc).join) 3888 = [] := by
  refine unspaced_of_chunks 324 12 (by kernel_rfl) fun k small => ?_
  match k, small with
  | 0, _ => show _ = true; kernel_rfl
  | 1, _ => show _ = true; kernel_rfl
  | 2, _ => show _ = true; kernel_rfl
  | 3, _ => show _ = true; kernel_rfl
  | 4, _ => show _ = true; kernel_rfl
  | 5, _ => show _ = true; kernel_rfl
  | 6, _ => show _ = true; kernel_rfl
  | 7, _ => show _ = true; kernel_rfl
  | 8, _ => show _ = true; kernel_rfl
  | 9, _ => show _ = true; kernel_rfl
  | 10, _ => show _ = true; kernel_rfl
  | 11, _ => show _ = true; kernel_rfl

theorem unspaced : Instr.unspaced .gfx950 (Decode.program BwdFused950.entries) 3888 = [] := by
  have program_eq : Decode.program BwdFused950.entries = fun pc => (BwdFused950.code.get pc).join := by
    funext pc
    rw [← BwdFused950.code_eq, Code.get_entries]
    rfl
  rw [program_eq]
  exact unspaced_code

theorem outside (pc : Nat) (out : 3888 ≤ pc) : Decode.program BwdFused950.entries pc = none := by
  simp [Decode.program, List.getElem?_eq_none (length_eq ▸ out)]

end AMDGPU.Symbolic.Replay.Loops950
