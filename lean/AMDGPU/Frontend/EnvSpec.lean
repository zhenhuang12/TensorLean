import AMDGPU.Frontend.DescriptorSpec
import AMDGPU.Frontend.TranslateSpec

/-!
Expected resolution of names, the counterpart of `Frontend/Env.lean`. PTX names registers, labels,
parameters and symbols. In a code object a register is a number inside the allocation
(`RegistersExpected` in `DescriptorSpec`), a label a word that a branch adds up to, a parameter a range
of the kernarg segment, and a symbol an entry of the dynamic symbol table. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- A symbol is found only if it is the one global definition of its name and kind, and it lies in its
section. -/
def SymbolExpected : Prop :=
  ∀ (sections : List Section) (symbols : List Symbol) (name : String) (kind : Nat) (s : Symbol)
    (owner : Section), File.symbol sections symbols name kind = .ok (s, owner) →
    s ∈ symbols ∧ s.name = name ∧ (∀ other ∈ symbols, other.name = name → other = s) ∧
    s.kind = kind ∧ s.binding = 1 ∧ sections[s.sectionIndex]? = some owner ∧
    owner.address ≤ s.address ∧ s.address < owner.address + owner.size ∧
    s.address + s.size ≤ owner.address + owner.size

/-- Execution of accepted code from either entry point never leaves its instructions, whichever way
its branches go. No branch names a word in front of the code, which the semantics would take as word
0. -/
def TargetsExpected : Prop :=
  ∀ (k : Kernel) (table : Table), k.checkedCode = .ok table →
    ∀ entry ∈ k.entryPoints, ∀ list pc, Flow (Decode.program table) entry list (some pc) →
      ∃ instr size, Decode.program table pc = some (instr, size) ∧
        ∀ target, branchTarget? instr (pc + size) = some target → 0 ≤ target

/-- An argument is found by its position, and by its name only if one argument has it. -/
def ArgumentExpected : Prop :=
  ∀ (k : Kernel) (p : Param),
    (∀ index, k.argument index = .ok p ↔ k.params[index]? = some p) ∧
    ∀ name, k.argumentNamed name = .ok p ↔ k.params.filter (·.name == some name) = [p]

/-! ### The captured kernels -/

/-- Each branch with the words it may continue at, and each `s_endpgm`. -/
def branches (table : Table) : List (Nat × List Nat) :=
  table.zipIdx.filterMap fun (entry, pc) => match entry with
    | some (instr, size) => if isPlain instr then none else some (pc, instr.successors (pc + size))
    | none => none

def capturedBranches (file : File) : Result (List (Nat × List Nat)) := do
  return branches (← (← file.onlyKernel).code)

/-- The branches in the disassembly recorded with each capture. -/
def CapturedBranchesExpected : Prop :=
  capturedBranches Captures.attnFwd950 = .ok
    [(7, [64]), (1617, [1618, 1642]), (1647, [1648, 1672]), (1897, [])] ∧
  capturedBranches Captures.bwdPreprocess950 = .ok [(7, [64]), (281, [])] ∧
  capturedBranches Captures.bwdNoncausal950 = .ok
    [(7, [64]), (102, [103, 106]), (104, [105, 2165]), (105, []), (295, [296, 366]),
      (300, [301, 370]), (365, [1961]), (1916, [1917, 780]), (2164, [2165, 105]),
      (2355, [2356, 2358]), (2357, [2359]), (2365, [2366, 3477]), (3473, [3474, 2632]),
      (3476, [3509]), (3629, [])] ∧
  capturedBranches Captures.attnFwd942 = .ok
    [(7, [64]), (1773, [1774, 581]), (1813, [1814, 1844]), (1845, [1846, 1870]), (2702, [])] ∧
  capturedBranches Captures.bwdPreprocess942 = .ok [(7, [64]), (268, [])] ∧
  capturedBranches Captures.bwdNoncausal942 = .ok
    [(7, [64]), (102, [103, 106]), (104, [105, 3404]), (105, []), (266, [267, 336]),
      (270, [271, 339]), (335, [2675]), (2665, [2666, 893]), (3403, [3404, 105]),
      (3569, [3570, 3606]), (3572, [3573, 3608]), (3605, [4754]), (4749, [4750, 3830]),
      (5120, [])]

/-! ### Wrong edits -/

/-- What is said of a file whose first branch, at word 7, has another 16-bit offset. `start` is the
byte at which the code begins. -/
def branchMessage (file : File) (start offset : Nat) : Option String :=
  errorOf ((file.patch (start + 4 * 7) 2 offset).onlyKernel >>= (·.checkedCode))

/-- A branch behind or in front of the code, or into the middle of an instruction, is rejected with
its word. Word 65 is inside an instruction in `_bwd_preprocess`. -/
def WrongBranchesExpected : Prop :=
  (∀ entry ∈ [(Captures.attnFwd950, 0xb00), (Captures.bwdPreprocess950, 0x800),
      (Captures.bwdNoncausal950, 0xd00), (Captures.attnFwd942, 0xb00),
      (Captures.bwdPreprocess942, 0x800), (Captures.bwdNoncausal942, 0xd00)],
    branchMessage entry.1 entry.2 0x7fff =
      some "word 7: continues at word 32775, which is not an instruction" ∧
    branchMessage entry.1 entry.2 0x8000 = some "word 7: branches in front of the code") ∧
  branchMessage Captures.bwdPreprocess950 0x800 57 =
    some "word 7: continues at word 65, which is not an instruction" ∧
  branchMessage Captures.bwdPreprocess942 0x800 57 =
    some "word 7: continues at word 65, which is not an instruction"

/-- What is said of an argument that a kernel does not have, by position and by name. -/
def argumentMessages (file : File) : Option String × Option String :=
  (errorOf (file.onlyKernel >>= (·.argument 99)), errorOf (file.onlyKernel >>= (·.argumentNamed "Q")))

def WrongArgumentsExpected : Prop :=
  (∀ file ∈ [Captures.attnFwd950, Captures.attnFwd942], argumentMessages file =
    (some "attn_fwd: no argument 99, the kernel has 34",
      some "attn_fwd: no argument Q, the metadata names no arguments")) ∧
  (∀ file ∈ [Captures.bwdPreprocess950, Captures.bwdPreprocess942], argumentMessages file =
    (some "_bwd_preprocess: no argument 99, the kernel has 14",
      some "_bwd_preprocess: no argument Q, the metadata names no arguments")) ∧
  (∀ file ∈ [Captures.bwdNoncausal950, Captures.bwdNoncausal942], argumentMessages file =
    (some "bwd_kernel_fused_noncausal: no argument 99, the kernel has 46",
      some "bwd_kernel_fused_noncausal: no argument Q, the metadata names no arguments"))

end AMDGPU.Frontend
