import AMDGPU.Frontend.DescriptorSpec

/-!
Expected decoding of a kernel's words, the counterpart of `Frontend/Instr.lean`, which builds an
instruction from its mnemonic and operands. `Decode.instruction` gives the meaning of one encoding.
Here is what holds of a whole kernel: every word belongs to one instruction, decoded from that word
for the target of the file. Counts and positions are those of the disassembly recorded with each
capture. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- The table has an entry for each word. An instruction is decoded from the words at its place, has one,
two or four of them, and is followed by the next instruction or the end. -/
def TableExpected : Prop :=
  ∀ (target : Target) (words : List Nat) (table : Table), Decode.code target words = .ok ⟨table⟩ →
    table.length = words.length ∧ (words = [] ∨ (Decode.program table 0).isSome) ∧
    ∀ pc instr size, Decode.program table pc = some (instr, size) →
      (size = 1 ∨ size = 2 ∨ size = 4) ∧ pc + size ≤ words.length ∧
      (∃ word rest, words.drop pc = word :: rest ∧
        Decode.instruction target word rest = .ok (instr, size)) ∧
      (∀ inside, pc < inside → inside < pc + size → Decode.program table inside = none) ∧
      (pc + size = words.length ∨ (Decode.program table (pc + size)).isSome)

/-- The accepted code of a kernel is the decoding of its words for the target in the file and the mode of its
descriptor. `ModedExpected` relates it to `Decode.code`. -/
def CodeExpected : Prop :=
  ∀ (k : Kernel) (table : Table), k.checkedCode = .ok table →
    Decode.codeInMode k.target k.descriptor.mode k.words = .ok table ∧
    ∀ pc ∈ k.entryPoints, (Decode.program table pc).isSome = true

/-! ### The captured kernels -/

/-- Words, instructions, words beyond the first of an instruction, and the sum of all instruction positions. -/
def tally (table : Table) : Nat × Nat × Nat × Nat :=
  table.zipIdx.foldl (fun (words, count, long, sum) (entry, pc) => match entry with
    | some (_, size) => (words + 1, count + 1, long + (size - 1), sum + pc)
    | none => (words + 1, count, long, sum)) (0, 0, 0, 0)

def capturedTally (file : File) : Result (Nat × Nat × Nat × Nat) := do
  return tally (← (← file.onlyKernel).code)

def CapturedInstructionsExpected : Prop :=
  capturedTally Captures.attnFwd950 = .ok (2160, 1429, 731, 1609390) ∧
  capturedTally Captures.bwdPreprocess950 = .ok (544, 473, 71, 135048) ∧
  capturedTally Captures.bwdNoncausal950 = .ok (3888, 2579, 1309, 5035788) ∧
  capturedTally Captures.attnFwd942 = .ok (2960, 1905, 1055, 2851091) ∧
  capturedTally Captures.bwdPreprocess942 = .ok (528, 462, 66, 127969) ∧
  capturedTally Captures.bwdNoncausal942 = .ok (5392, 3429, 1963, 9362031)

/-! ### Wrong edits -/

/-- Each capture, the byte at which its code starts, and an instruction of two words after word 64. -/
def capturedCode : List (File × Nat × Nat) :=
  [(Captures.attnFwd950, 0xb00, 80), (Captures.bwdPreprocess950, 0x800, 64),
    (Captures.bwdNoncausal950, 0xd00, 71), (Captures.attnFwd942, 0xb00, 78),
    (Captures.bwdPreprocess942, 0x800, 64), (Captures.bwdNoncausal942, 0xd00, 67)]

/-- An encoding no target has is reported at its word, and so is code that ends inside an instruction. -/
def WrongInstructionsExpected : Prop :=
  ∀ entry ∈ capturedCode, let (file, start, long) := entry
    errorOf ((file.patch (start + 4 * long) 4 0xffffffff).onlyKernel >>= (·.code)) =
      some s!"word {long}: encoding of 4294967295" ∧
    errorOf (file.onlyKernel >>= fun k => Decode.code k.target (k.words.take (long + 1))) =
      some s!"word {long}: truncated instruction"

/-- An instruction of gfx950 is no instruction of gfx942. -/
def WrongTargetExpected : Prop :=
  errorOf (Captures.attnFwd950.onlyKernel >>= fun k => Decode.code .gfx942 k.words) =
    some "word 237: v_bitop3 does not exist on gfx942" ∧
  errorOf (Captures.bwdNoncausal950.onlyKernel >>= fun k => Decode.code .gfx942 k.words) =
    some "word 177: v_bitop3 does not exist on gfx942"

end AMDGPU.Frontend
