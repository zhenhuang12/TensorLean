import AMDGPU.Frontend.Programs.BwdNoncausal950

/-! The first half of `WrongStructuresExpected`. One module for both targets takes more than 6 GB. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem wrong_structures950 :
    errorOf ((Captures.bwdNoncausal950.patch (0xd00 + 4 * 102) 2 3370).structured 64) =
      some "word 3473: branch into a loop at word 2632" ∧
    errorOf ((Captures.bwdNoncausal950.patch (0xd00 + 4 * 104) 2 1811).structured 64) =
      some "word 780: branch into a loop at word 1916" := by
  refine ⟨?_, ?_⟩
  · exact wrong_structure (program := Captures.bwdNoncausal950Program) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (accept_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  · exact wrong_structure (program := Captures.bwdNoncausal950Program) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (accept_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end AMDGPU.Frontend
