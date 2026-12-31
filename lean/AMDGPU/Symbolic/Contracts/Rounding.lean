import AMDGPU.Symbolic.Contracts.RoundingSpec
import AMDGPU.Symbolic.MetaTheory.ValueEval

namespace AMDGPU.Symbolic.Contracts

theorem no_rounding_expected : NoRoundingExpected :=
  fun env _ wf _ lane h => Graph.exact_of_noRounding env wf h lane

theorem no_rounding_recursion_expected : NoRoundingRecursionExpected :=
  fun _ wf _ _ found => Graph.noRounding_eq wf found

theorem rounding_operations_expected : RoundingOperationsExpected := by
  intro target op math shape form reg rounded member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem rounding_witness_expected : RoundingWitnessExpected := by
  intro target same
  have one : F32.decode 0x3f800000 = .finite false 1 := by decide +kernel
  have small : F32.decode 0x33800000 = .finite false (1 / 2 ^ 24) := by decide +kernel
  have sum : F32.decode (F32.add target 0x3f800000 0x33800000) = .finite false 1 := by
    rw [F32.decode_add, one, small]; decide +kernel
  simp only [Exact.ofBits, one, small, sum, Exact.ofValue, Exact.add, F32.signed] at same
  injection same with same
  norm_num at same

end AMDGPU.Symbolic.Contracts
