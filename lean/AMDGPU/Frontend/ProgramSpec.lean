import AMDGPU.Frontend.LoadSpec
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

/-!
Expected contents of the shared modules in `Programs`. Each holds the literal result of loading one
capture, so that certificates about it share one check. No other proofs are imported.
-/

namespace AMDGPU.Frontend

/-- A literal equal to the loaded file is the kernel in the file, its accepted code, and the structured
program from every entry point. -/
def LoadedExpected : Prop :=
  ∀ (file : File) (program : Loaded), file.load = .ok program →
    (∃ name, file.kernelNames = .ok [name] ∧ file.kernel name = .ok program.kernel) ∧
    program.kernel.checkedCode = .ok program.table ∧
    program.structured.map (·.1) = program.kernel.entryPoints ∧
    ∀ entry ∈ program.structured, translate program.table entry.1 = .ok entry.2

/-- Every module holds what its capture loads to. -/
def ProgramsExpected : Prop :=
  Captures.attnFwd950.load = .ok Captures.attnFwd950Program ∧
  Captures.bwdPreprocess950.load = .ok Captures.bwdPreprocess950Program ∧
  Captures.bwdNoncausal950.load = .ok Captures.bwdNoncausal950Program ∧
  Captures.attnFwd942.load = .ok Captures.attnFwd942Program ∧
  Captures.bwdPreprocess942.load = .ok Captures.bwdPreprocess942Program ∧
  Captures.bwdNoncausal942.load = .ok Captures.bwdNoncausal942Program

/-- A literal is not accepted for a file with one changed instruction, nor with one changed entry of its
table, nor for the capture of the other target. -/
def WrongProgramsExpected : Prop :=
  let file := Captures.bwdPreprocess950
  let program := Captures.bwdPreprocess950Program
  file.load.isValue program = true ∧
  (file.patch (0x800 + 4 * 70) 1 0x55).load.isValue program = false ∧
  file.load.isValue { program with table := program.table.set 69 none } = false ∧
  Captures.bwdPreprocess942.load.isValue program = false

end AMDGPU.Frontend
