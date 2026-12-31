import AMDGPU.Symbolic.MetaTheory.GridSoundVal
import AMDGPU.Symbolic.MetaTheory.ReadExp
import AMDGPU.Symbolic.Replay.Code.AttnFwd950

/-!
The captured `attn_fwd` kernel of gfx950 from its first instruction to `s_endpgm`, and the exponentials,
the logarithm and the quotient that it computes. The kernel has no loop. The run covers the waves that
take neither of its two conditional branches, which remains as an event with the memory accesses. This is no certificate of the
kernel.
-/

namespace AMDGPU.Symbolic.Replay.AttnFwd950

set_option maxRecDepth 1000000

/-- Every register is a symbol, `EXEC` included. -/
def start : SymPoint := { regs := .launch [], pc := 64 }

evaluate_def result := run code [] 5000 [false, false] start

theorem ran : run code [] 5000 [false, false] start = .ok (result.1, result.2) := by kernel_rfl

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
    ∃ bound, machine.Correct (Decode.program entries) access P.globalEnd bound := by
  have of : code.Of (Decode.program entries) := code_eq ▸ Code.of_entries entries
  exact grid_of_run of ran finished launch valid covered

/-! ### The functions the kernel computes -/

def graph : Graph := result.1.regs.graph

evaluate_def cuts := (.ok graph.mathCuts : Except Unit (List Id))

theorem cuts_eq : graph.mathCuts = cuts := by kernel_rfl

/-- What a node computes, with one function for each compiled sequence. -/
def reads (id : Id) : Term := (graph.termTo cuts 28 id).readMath

/-- The register writes with a value that `select` accepts. -/
def writes (select : Node → Bool) : List Id :=
  (List.range graph.size).filter fun id =>
    match graph.get id with
    | some ⟨.lanes .select, [_, value, _]⟩ => (graph.get value).any select
    | _ => false

def isExp : Node → Bool
  | ⟨.lanes (.approx _ .exp), _⟩ => true
  | _ => false

def isLog : Node → Bool
  | ⟨.lanes (.fmul _), [a, b]⟩ =>
    graph.const? a == some 0x3f317218 || graph.const? b == some 0x3f317218
  | _ => false

def isQuotient : Node → Bool
  | ⟨.lanes (.divFixup _), _⟩ => true
  | _ => false

evaluate_def exps := (.ok (writes isExp) : Except Unit (List Id))
evaluate_def logs := (.ok (writes isLog) : Except Unit (List Id))
evaluate_def quotients := (.ok (writes isQuotient) : Except Unit (List Id))

theorem exps_eq : writes isExp = exps := by kernel_rfl
theorem logs_eq : writes isLog = logs := by kernel_rfl
theorem quotients_eq : writes isQuotient = quotients := by kernel_rfl

/-- Every `v_exp_f32` of the kernel is part of an `e ^ x`. -/
theorem exps_read : exps.all (fun id => (reads id).writesMath .exp) = true := by kernel_rfl

/-- The logarithm is `ln x + m`. -/
theorem logs_read : logs.all (fun id => (reads id).writesMath .logAdd) = true := by kernel_rfl

theorem quotients_read :
    quotients.all (fun id => (reads id).writesMath .quotient) = true := by kernel_rfl

/-- The registers hold these terms, bit for bit, in every environment. -/
theorem reads_value (env : Env) (wf : graph.Wf) (id : Id) :
    graph.value env id = (reads id).eval env (graph.value env) :=
  Graph.value_readMath env wf rfl

end AMDGPU.Symbolic.Replay.AttnFwd950
