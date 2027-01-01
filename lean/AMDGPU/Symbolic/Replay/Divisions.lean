import AMDGPU.Symbolic.MetaTheory.ReadDivision
import AMDGPU.Symbolic.Replay.BwdFused950
import AMDGPU.Symbolic.Replay.BwdFused942

/-!
The signed divisions of the captured `bwd_kernel_fused_noncausal` kernels. Every arithmetic right shift
of the runs from launch to the first loop that is not itself a step of a division is a quotient by a
power of two, and so is the remainder that each kernel takes.
-/

namespace AMDGPU.Symbolic.Replay.Divisions

set_option maxRecDepth 1000000

/-- The nodes that compute an arithmetic shift by less than 31. A shift by 31 gives the sign. -/
def shifts (G : Graph) : List Id :=
  (List.range G.size).filter fun id =>
    match G.get id with
    | some ⟨.lanes (.bin .sar), [_, count]⟩ => G.const? count != some 31
    | _ => false

/-- What a node computes, with divisions in place of the compiled sequences. -/
def reads (G : Graph) (id : Id) : Term := (G.term 9 id).readDivision

/-- The divisor if a term is a division by a constant. -/
def divisor? (op : DivOp) : Term → Option Nat
  | .app2 (.lanes (.divide op')) _ (.app0 (.const d)) => if op' = op then some d else none
  | _ => none

def graph950 : Graph := Loops950.enter.1.regs.graph
def graph942 : Graph := Loops942.enter.1.regs.graph

theorem shifts950 : shifts graph950 = [17, 685] := by kernel_rfl
theorem shifts942 : shifts graph942 = [23, 946] := by kernel_rfl

theorem quotients950 :
    [17, 685].map (fun id => divisor? .quotient (reads graph950 id)) = [some 8, some 64] := by
  kernel_rfl

theorem quotients942 :
    [23, 946].map (fun id => divisor? .quotient (reads graph942 id)) = [some 8, some 64] := by
  kernel_rfl

/-- The operand of the first quotient and of the remainder is `s16` at launch. -/
theorem remainder950 :
    reads graph950 25 = .app2 (.lanes (.divide .remainder)) (.app0 (.sgpr 16)) (.app0 (.const 8)) := by
  kernel_rfl

theorem remainder942 :
    reads graph942 28 = .app2 (.lanes (.divide .remainder)) (.app0 (.sgpr 16)) (.app0 (.const 8)) := by
  kernel_rfl

/-- The registers hold these divisions, bit for bit, in every environment. -/
theorem reads_value (env : Env) {G : Graph} (wf : G.Wf) (id : Id) :
    G.value env id = (reads G id).eval env (G.value env) := by
  rw [reads, Term.eval_readDivision, Graph.eval_term env wf]

end AMDGPU.Symbolic.Replay.Divisions
