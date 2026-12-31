import AMDGPU.Frontend.Structured

/-!
A captured file as a certificate uses it: its kernel, the decoded code, and the structured program from
each firmware entry point, all checked in one evaluation.

    def file : File := code_object% "kernel.hsaco"
    theorem accepted : file.load.isOk = true := by decide +kernel
    def program : Loaded := file.load.get accepted

`load_expected` then says that `program` is what the bytes of `file` hold.
-/

namespace AMDGPU.Frontend

structure Loaded where
  kernel : Kernel
  table : Table
  /-- each entry point with its structured program -/
  structured : List (Nat × Stmt)

/-- Check a kernel. An error names the word. -/
def Kernel.load (kernel : Kernel) : Result Loaded := do
  let table ← kernel.checkedCode
  let structured ← kernel.entryPoints.mapM fun entry => return (entry, ← translate table entry)
  return { kernel, table, structured }

/-- Read one of the kernels of a file and check it. An error names the byte or the word. -/
def File.loadKernel (file : File) (name : String) : Result Loaded := do
  (← file.kernel name).load

/-- The same for a file that has one kernel. -/
def File.load (file : File) : Result Loaded := do
  (← file.onlyKernel).load

end AMDGPU.Frontend
