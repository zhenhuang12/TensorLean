import AMDGPU.Frontend.LoadCases
import AMDGPU.Frontend.ProgramSpec

/-! The shared literals are what the captured files load to. -/

namespace AMDGPU.Frontend

theorem loaded_expected : LoadedExpected := by
  intro file program loaded
  have accepted : file.load.isOk = true := by rw [loaded]; rfl
  have same : file.load.get accepted = program :=
    Except.ok.inj ((get_ok accepted).symm.trans loaded)
  have all := load_expected file accepted
  rwa [same] at all

theorem programs_expected : ProgramsExpected :=
  ⟨Captures.attnFwd950_loaded,
    Captures.bwdPreprocess950_loaded,
    Captures.bwdNoncausal950_loaded,
    Captures.attnFwd942_loaded,
    Captures.bwdPreprocess942_loaded,
    Captures.bwdNoncausal942_loaded⟩

set_option maxRecDepth 100000 in
theorem wrong_programs_expected : WrongProgramsExpected := by
  unfold WrongProgramsExpected; decide +kernel

end AMDGPU.Frontend
