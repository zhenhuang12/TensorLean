import AMDGPU.Frontend.Decode
import AMDGPU.Symbolic.Meaning.Steps
import AMDGPU.Symbolic.Meaning.Cells

/-!
Expected relation between a symbolic run and the steps of a plan.
-/

namespace AMDGPU.Symbolic.Contracts

/-- A successful symbolic step is a step of the plan once its events hold. The graph only grows. -/
def StepExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves) (env : Env) (code : Code) (readbacks : List Nat)
    (decisions rest : List Bool) (p p' : SymPoint) (x : Point) (events : List Event),
  code.Of program → env.Matches P g → p.Describes env x → p.finished = false →
    step code readbacks decisions p = .ok (p', rest, events) →
      p.regs.graph.Le p'.regs.graph ∧
      ((∀ event ∈ events, event.Holds P access g i env p'.regs.graph) →
        ∃ y, P.Next program access g i x y ∧
          Emits x y (operations env p'.regs.graph events) ∧ p'.Describes env y)

/-- A successful run is a sequence of steps of the plan that issues the operations of its events, for
any number of instructions and any decided branches. -/
def RunExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves) (env : Env) (code : Code) (stops readbacks : List Nat)
    (steps : Nat) (decisions : List Bool) (p last : SymPoint) (x : Point) (events : List Event),
  code.Of program → env.Matches P g → p.Describes env x → p.finished = false →
    run code stops steps decisions p readbacks = .ok (last, events) →
      (∀ event ∈ events, event.Holds P access g i env last.regs.graph) →
        ∃ count y, Steps P program access g i count x (operations env last.regs.graph events) y ∧
          last.Describes env y

/-- The table made from decoded entries is the program of these entries. -/
def CodeExpected : Prop := ∀ entries : List (Option (Instr × Nat)),
  (Code.ofEntries entries).Of (Decode.program entries)

/-- At a described point, every register holds the bits of its term, so each value that the term can be
read as is a value of the register, and an integer reading agrees with a reading as a pair. -/
def RegisterValueExpected : Prop := ∀ (p : SymPoint) (env : Env) (x : Point), p.Describes env x →
  (∀ index id, p.regs.vgpr.get index = some id → ∀ lane : Fin 64,
    (x.regs.vgpr index)[lane] = p.regs.graph.value env id lane) ∧
  (∀ index id, p.regs.sgpr.get index = some id → ∀ lane : Fin 64,
    x.regs.sgpr index = p.regs.graph.value env id lane) ∧
  ∀ index id, p.regs.vgpr.get index = some id → ∀ (lane : Fin 64) (u v : Cell),
    u.Reads 32 (p.regs.graph.value env id lane) → v.Reads 32 (x.regs.vgpr index)[lane] →
      (u = v ∨ u = .int (p.regs.graph.value env id lane).toNat ∧ v.Integral) →
        Cell.Agree 32 u v ∧ u.Fits 32

end AMDGPU.Symbolic.Contracts
