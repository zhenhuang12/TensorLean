import AMDGPU.Symbolic.Contracts.TermEvalSpec
import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Symbolic.MetaTheory.ReadDivision

namespace AMDGPU.Symbolic.Contracts

theorem tree_value_expected : TreeValueExpected := fun env _ wf => Graph.eval_term env wf

theorem build_expected : BuildExpected := by
  intro rules sound fuel env G op args wf bound
  have added := Graph.build_spec sound env fuel G op args wf bound
  exact ⟨added.wf, added.bound, added.value, fun id lt => added.le.value env id lt⟩

theorem substitution_expected : SubstitutionExpected :=
  fun _ _ _ _ symbols global final lds start => Term.eval_subst symbols global final lds start

theorem compiled_division_expected : CompiledDivisionExpected := by
  intro x k small
  have divisor : (BitVec.ofNat 32 (2 ^ k)).toInt = 2 ^ k := divisor_toInt small
  constructor
  · rw [quotient_bits x small, Term.ofInt_sdiv, divisor]
  · rw [remainder_bits x small, Term.ofInt_srem, divisor]

theorem read_division_expected : ReadDivisionExpected := fun _ _ term => Term.eval_readDivision term

end AMDGPU.Symbolic.Contracts
