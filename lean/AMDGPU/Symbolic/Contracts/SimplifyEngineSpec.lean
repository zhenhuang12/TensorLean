import AMDGPU.Symbolic.Meaning.Terms
import AMDGPU.Symbolic.Run

/-!
Expected behaviour of the simplifier with the rules that the symbolic step uses.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Every registered rule keeps the value of the operation it applies to. -/
def RulesExpected : Prop := ∀ op, ∀ rule ∈ rules op, rule.Sound

/-- The first rule that matches decides. -/
def FirstMatchExpected : Prop := ∀ (list : List Rule), (∀ rule ∈ list, rule.Sound) →
  Rule.Sound fun G op args => firstMatch G op args list

/-- The simplified operation has the value of the operation, and earlier nodes keep theirs. -/
def SimplifyExpected : Prop := ∀ (fuel : Nat) (env : Env) (G : Graph) (op : Op) (args : List Id),
  G.Wf → (∀ arg ∈ args, arg < G.size) →
    let result := G.build rules fuel op args
    result.1.Wf ∧ result.2 < result.1.size ∧
      result.1.value env result.2 = op.eval env (args.map (G.value env)) ∧
      ∀ id < G.size, result.1.value env id = G.value env id

/-- Constants are folded, and a sum of constants is collected across two additions. -/
def FoldingAccepted : Prop :=
  let G : Graph := .ofNodes [⟨.sgpr 0, []⟩, ⟨.const 3, []⟩, ⟨.const 4, []⟩, ⟨.lanes (.bin .add), [0, 1]⟩]
  let folded := G.build rules 12 (.lanes (.bin .mul)) [1, 2]
  let collected := G.build rules 12 (.lanes (.bin .add)) [3, 2]
  folded.1.term 1 folded.2 = .app0 (.const 12) ∧
  collected.1.term 2 collected.2 =
    .app2 (.lanes (.bin .add)) (.app0 (.sgpr 0)) (.app0 (.const 7))

end AMDGPU.Symbolic.Contracts
