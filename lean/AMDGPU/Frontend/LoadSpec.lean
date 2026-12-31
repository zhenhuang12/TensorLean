import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Load

/-!
Expected result of `file.load`, what `parse` and `translate` of a PTX text give together. No proofs are
imported.
-/

namespace AMDGPU.Frontend

/-- What is loaded is the kernel in the file, its accepted code, and the structured program from every
entry point, so the statements about each of them apply. -/
def LoadExpected : Prop :=
  ∀ (file : File) (accepted : file.load.isOk = true),
    let program := file.load.get accepted
    (∃ name, file.kernelNames = .ok [name] ∧ file.kernel name = .ok program.kernel) ∧
    program.kernel.checkedCode = .ok program.table ∧
    program.structured.map (·.1) = program.kernel.entryPoints ∧
    ∀ entry ∈ program.structured, translate program.table entry.1 = .ok entry.2

/-- The same for a kernel of a file that may have several. -/
def LoadKernelExpected : Prop :=
  ∀ (file : File) (name : String) (accepted : (file.loadKernel name).isOk = true),
    let program := (file.loadKernel name).get accepted
    file.kernel name = .ok program.kernel ∧ program.kernel.checkedCode = .ok program.table ∧
    program.structured.map (·.1) = program.kernel.entryPoints ∧
    ∀ entry ∈ program.structured, translate program.table entry.1 = .ok entry.2

/-- All six captured files are accepted. -/
def CapturedLoadsExpected : Prop :=
  Captures.attnFwd950.load.isOk = true ∧ Captures.bwdPreprocess950.load.isOk = true ∧
  Captures.bwdNoncausal950.load.isOk = true ∧ Captures.attnFwd942.load.isOk = true ∧
  Captures.bwdPreprocess942.load.isOk = true ∧ Captures.bwdNoncausal942.load.isOk = true

/-- A captured file for the other target is rejected, whether the flags or also the metadata say so. -/
def WrongLoadsExpected : Prop :=
  errorOf (Captures.bwdPreprocess950.patch 48 1 0x4c).load = some
    "byte 532: amdhsa.target is amdgcn-amd-amdhsa--gfx950, e_flags say amdgcn-amd-amdhsa--gfx942" ∧
  errorOf (Captures.bwdPreprocess942.patch 48 1 0x4f).load = some
    "byte 532: amdhsa.target is amdgcn-amd-amdhsa--gfx942, e_flags say amdgcn-amd-amdhsa--gfx950"

end AMDGPU.Frontend
