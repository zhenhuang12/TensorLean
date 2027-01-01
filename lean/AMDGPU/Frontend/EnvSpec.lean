import AMDGPU.Frontend.DescriptorSpec
import AMDGPU.Frontend.TranslateSpec

/-!
Expected resolution of names, the counterpart of `Frontend/Env.lean`. PTX names registers, labels,
parameters and symbols. In a code object a register is a number inside the allocation
(`RegistersExpected` in `DescriptorSpec`), a label a word that a branch adds up to, a parameter a range
of the kernarg segment, and a symbol an entry of the dynamic symbol table. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- A symbol is found exactly if it is the one global definition of its name and kind, and it lies in its
section. -/
def SymbolExpected : Prop :=
  ∀ (sections : List Section) (symbols : List Symbol) (name : String) (kind : Nat) (s : Symbol)
    (owner : Section), File.symbol sections symbols name kind = .ok (s, owner) ↔
    symbols.filter (·.name = name) = [s] ∧
    s.kind = kind ∧ s.binding = 1 ∧ sections[s.sectionIndex]? = some owner ∧
    owner.address ≤ s.address ∧ s.address < owner.address + owner.size ∧
    s.address + s.size ≤ owner.address + owner.size

/-- What is said of a name without such a definition. -/
def SymbolMessagesExpected : Prop :=
  ∀ (sections : List Section) (symbols : List Symbol) (name : String) (kind : Nat),
    let named := symbols.filter (·.name = name)
    let message := errorOf (File.symbol sections symbols name kind)
    (named = [] → message = some s!"no symbol {name}") ∧
    (2 ≤ named.length → message = some s!"several symbols {name}") ∧
    ∀ s, named = [s] →
      (sections[s.sectionIndex]? = none → message = some s!"symbol {name}: undefined") ∧
      ∀ owner, sections[s.sectionIndex]? = some owner →
        (¬(s.kind = kind ∧ s.binding = 1) → message = some s!"symbol {name}: kind or binding") ∧
        (s.kind = kind → s.binding = 1 →
          ¬(owner.address ≤ s.address ∧ s.address < owner.address + owner.size ∧
            s.address + s.size ≤ owner.address + owner.size) →
          message = some s!"symbol {name}: outside its section")

/-- Execution of accepted code from either entry point never leaves its instructions, whichever way
its branches go. No branch names a word in front of the code, which the semantics would take as word
0. -/
def TargetsExpected : Prop :=
  ∀ (k : Kernel) (table : Table), k.checkedCode = .ok table →
    ∀ entry ∈ k.entryPoints, ∀ list pc, Flow (Decode.program table) entry list (some pc) →
      ∃ instr size, Decode.program table pc = some (instr, size) ∧
        (∀ offset, instr = .branch offset → 0 ≤ (pc + size : ℤ) + offset) ∧
        ∀ condition offset, instr = .cbranch condition offset → 0 ≤ (pc + size : ℤ) + offset

/-- What the check of the branches says of each instruction of `code`, given with the words `rest` behind its
first one. The words of an instruction behind the first one have no entry. An instruction without fault leaves
the result to those behind it. -/
def TargetMessagesExpected : Prop :=
  ∀ (code rest : Table), checkTargets code [] = .ok () ∧
    checkTargets code (none :: rest) = checkTargets code rest ∧
    ∀ (instr : Instr) (size : Nat), 0 < size →
      let result := checkTargets code (some (instr, size) :: rest)
      let pc := code.length - (rest.length + 1)
      let next := pc + size
      let start (pc : Nat) : Prop := (Decode.program code pc).isSome
      let nowhere (target : Nat) : Result Unit :=
        .error s!"word {pc}: continues at word {target}, which is not an instruction"
      let ahead : Result Unit := .error s!"word {pc}: branches in front of the code"
      match instr with
      | .endpgm => result = checkTargets code rest
      | .branch offset =>
        ((next : ℤ) + offset < 0 → result = ahead) ∧
        ∀ target : Nat, (next : ℤ) + offset = target →
          (¬start target → result = nowhere target) ∧ (start target → result = checkTargets code rest)
      | .cbranch _ offset =>
        ((next : ℤ) + offset < 0 → result = ahead) ∧
        ∀ target : Nat, (next : ℤ) + offset = target →
          (¬start next → result = nowhere next) ∧
          (start next → ¬start target → result = nowhere target) ∧
          (start next → start target → result = checkTargets code rest)
      | _ =>
        ((∃ entry, rest[size - 1]? = some (some entry)) → result = checkTargets code rest) ∧
        ((¬∃ entry, rest[size - 1]? = some (some entry)) →
          result = .error s!"word {pc}: does not continue at an instruction")

/-- An entry point beside the instructions is reported, the first one of them. -/
def EntryMessagesExpected : Prop :=
  ∀ (k : Kernel) (table : Table) (before after : List Nat) (pc : Nat), k.code = .ok table →
    checkRegisters k.descriptor.registers k.descriptor.privateBytes table.length table = .ok () →
    k.entryPoints = before ++ pc :: after →
    (∀ other ∈ before, (Decode.program (withoutPadding table) other).isSome) →
    Decode.program (withoutPadding table) pc = none →
    errorOf k.checkedCode = some s!"word {pc}: entry point inside an instruction"

/-- What the check of the registers says of each instruction, given with the entries `rest` behind it in a
table of `size` words. The first register that is not there is named, and scalar ones come first. -/
def RegisterMessagesExpected : Prop :=
  ∀ (a : Launch.Allocation) (privateBytes size : Nat) (rest : Table),
    checkRegisters a privateBytes size [] = .ok () ∧
    checkRegisters a privateBytes size (none :: rest) = checkRegisters a privateBytes size rest ∧
    ∀ (instr : Instr) (own : Nat),
      let result := checkRegisters a privateBytes size (some (instr, own) :: rest)
      let pc := size - (rest.length + 1)
      let scalar (r : Nat) : Prop := r ∈ [106, 107, 124, 126, 127] ∨ r < 102 ∧ r + 6 < a.sgprs
      let vector (r : Nat) : Prop :=
        r < 256 ∧ r < a.accumOffset ∧ r < a.vgprs ∨
        256 ≤ r ∧ r < 512 ∧ a.accumOffset + (r - 256) < a.vgprs ∨
        512 ≤ r ∧ 4 * (r - 512) + 4 ≤ privateBytes
      let name (r : Nat) : String :=
        if r < 256 then s!"v{r}" else if r < 512 then s!"a{r - 256}" else s!"private word {r - 512}"
      (∀ before r after, instr.sregs = before ++ r :: after → (∀ other ∈ before, scalar other) → ¬scalar r →
        result = .error s!"word {pc}: s{r} is not among the {a.sgprs} allocated SGPRs, {6} of them special") ∧
      ((∀ r ∈ instr.sregs, scalar r) →
        (∀ before r after, instr.vregs = before ++ r :: after → (∀ other ∈ before, vector other) →
          ¬vector r → result = .error s!"word {pc}: {name r} is not allocated ({a.vgprs} VGPRs, \
            ACCUM_OFFSET {a.accumOffset}, {privateBytes} private bytes)") ∧
        ((∀ r ∈ instr.vregs, vector r) → result = checkRegisters a privateBytes size rest))

/-! The checks above look at `Instr.sregs` and `Instr.vregs`. These lists are complete: whatever an instruction
reads or writes is in them. -/

/-- An instruction does the same in two states that agree on the registers it names and on `SCC`. -/
def NamedReadsExpected : Prop :=
  ∀ (instr : Instr) (a b : Regs) (next : Nat),
    (∀ r ∈ instr.sregs, a.sgpr r = b.sgpr r) → (∀ r ∈ instr.vregs, a.vgpr r = b.vgpr r) → a.scc = b.scc →
    instr.effect a next = instr.effect b next

/-- An instruction writes only registers that it names. -/
def NamedWritesExpected : Prop :=
  ∀ (instr : Instr) (r : Regs) (next pc : Nat) (writes : List RegWrite),
    instr.effect r next = .regs writes pc →
    (∀ dst value, .s dst value ∈ writes → dst ∈ instr.sregs) ∧
    ∀ dst mask value, .v dst mask value ∈ writes → dst ∈ instr.vregs

/-- The registers that a memory operation still reads or writes after its issue are named too. -/
def NamedMemoryExpected : Prop :=
  ∀ (instr : Instr) (r : Regs) (next : Nat) (queue : Queue) (op : Pending),
    instr.effect r next = .memory queue op →
    (∀ i ∈ op.vregs, i ∈ instr.vregs) ∧ ∀ i ∈ op.sregs, i ∈ instr.sregs

/-- An argument is found by its position, and by its name only if one argument has it. -/
def ArgumentExpected : Prop :=
  ∀ (k : Kernel) (p : Param),
    (∀ index, k.argument index = .ok p ↔ k.params[index]? = some p) ∧
    ∀ name, k.argumentNamed name = .ok p ↔ k.params.filter (·.name == some name) = [p]

/-- What is said of an argument that is not there, or whose name several have. -/
def ArgumentMessagesExpected : Prop :=
  ∀ (k : Kernel),
    (∀ index, k.params.length ≤ index →
      errorOf (k.argument index) =
        some s!"{k.name}: no argument {index}, the kernel has {k.params.length}") ∧
    ∀ name, let named := k.params.filter (·.name = some name)
      let message := errorOf (k.argumentNamed name)
      (named = [] → (∀ p ∈ k.params, p.name = none) →
        message = some s!"{k.name}: no argument {name}, the metadata names no arguments") ∧
      (named = [] → (∃ p ∈ k.params, p.name ≠ none) → message = some s!"{k.name}: no argument {name}") ∧
      (2 ≤ named.length → message = some s!"{k.name}: several arguments {name}")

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
