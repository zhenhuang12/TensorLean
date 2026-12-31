import AMDGPU.Frontend.Anchors
import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.LineInfoSpec
import AMDGPU.Frontend.SourceAssertsSpec

/-!
Expected anchors of the captured kernels. The files in `Captures/Variables` were made from each capture's
TTIR by the compiler of the image that made the capture, with `LLVM_EXTRACT_DI_LOCAL_VARIABLES=1` as the
only difference. The expected values were computed from the output of `llvm-dwarfdump`. No proofs are
imported.
-/

namespace AMDGPU.Frontend

/-- Locations are accepted only from a code object with the same code, descriptor, target and address
as the kernel. They name words of the kernel and allocated registers. -/
def AnchorsExpected : Prop :=
  ∀ (k : Kernel) (debug : File) (anchors : Anchors), k.anchors debug = .ok anchors →
    (∃ other, debug.onlyKernel = .ok other ∧ other.name = k.name ∧ other.id = k.id ∧
      other.words = k.words ∧ other.descriptorWords = k.descriptorWords ∧ other.address = k.address) ∧
    anchors.arguments.length ≤ k.params.length ∧
    ∀ anchor ∈ anchors.held, ∀ range ∈ anchor.ranges,
      range.start < range.stop ∧ range.stop ≤ k.words.length ∧
      ∀ part ∈ range.parts, ∀ place ∈ part.places, k.hasPlace place = true

/-- What a variable holds at a word comes from one of its ranges around the word, and all are given. -/
def HeldAtExpected : Prop :=
  ∀ (anchors : Anchors) (name : String) (pc : Nat) (parts : List Held),
    parts ∈ anchors.heldAt name pc ↔ ∃ anchor ∈ anchors.held, anchor.name = name ∧
      ∃ range ∈ anchor.ranges, range.start ≤ pc ∧ pc < range.stop ∧ range.parts = parts

namespace Captures

def attnFwd950Variables : File := code_object% "Captures/Variables/89051081.hsaco"
def bwdPreprocess950Variables : File := code_object% "Captures/Variables/9367e91f.hsaco"
def bwdNoncausal950Variables : File := code_object% "Captures/Variables/811b8721.hsaco"
def attnFwd942Variables : File := code_object% "Captures/Variables/6a31b9f9.hsaco"
def bwdPreprocess942Variables : File := code_object% "Captures/Variables/bcc995a5.hsaco"
def bwdNoncausal942Variables : File := code_object% "Captures/Variables/365b305c.hsaco"

end Captures

/-- A name as numbers, its length first. -/
def nameCode (name : String) : List Nat := name.length :: name.toList.map Char.toNat

def Held.code : Held → List Nat
  | .place (.sgpr index) => [1, index]
  | .place (.vgpr index) => [2, index]
  | .place (.agpr index) => [3, index]
  | .num (.ofNat value) => [4, value]
  | .num (.negSucc value) => [5, value]
  | .op name lhs rhs => 6 :: nameCode name ++ lhs.code ++ rhs.code
  | .absent => [7]

/-- All that the anchors say, as numbers. -/
def Anchors.code (anchors : Anchors) : List Nat :=
  anchors.arguments.flatMap nameCode ++ anchors.held.flatMap fun anchor =>
    nameCode anchor.name ++ anchor.ranges.flatMap fun range =>
      range.start :: range.stop :: range.parts.length :: range.parts.flatMap Held.code

/-- How many variables have a place, and the digest of all argument names and places. -/
def anchorDigest (captured debug : File) : Result (Nat × Nat) := do
  let anchors ← (← captured.onlyKernel).anchors debug
  return (anchors.held.length, digest anchors.code)

def CapturedAnchorsExpected : Prop :=
  anchorDigest Captures.attnFwd950 Captures.attnFwd950Variables = .ok (11, 1982854401829345880) ∧
  anchorDigest Captures.bwdPreprocess950 Captures.bwdPreprocess950Variables =
    .ok (6, 1632136843106233271) ∧
  anchorDigest Captures.bwdNoncausal950 Captures.bwdNoncausal950Variables =
    .ok (19, 2115279956611670589) ∧
  anchorDigest Captures.attnFwd942 Captures.attnFwd942Variables = .ok (9, 1183421035232372490) ∧
  anchorDigest Captures.bwdPreprocess942 Captures.bwdPreprocess942Variables =
    .ok (6, 1897496236607841760)

/-- The variables of an assertion before a statement of a captured kernel. -/
def placedVariables (captured debug : File) (a : SourceAssert) : Result (List PlacedVariable) := do
  let k ← captured.onlyKernel
  a.places k (← captured.lineInfo) (← k.anchors debug)

/-- Before the statement on line `line` of `bwd.py`. `max_seqlen_q` is an argument, so it needs no
register there. -/
def exampleAt (line : Nat) (claim : SrcExpr) : SourceAssert :=
  { assertBefore "bwd.py" line line with claim }

def exampleClaim : SrcExpr :=
  .binary "==" (.binary "*" (.var "o") (.var "do")) (.var "max_seqlen_q")

/-- In `delta = tl.sum(o.to(tl.float32) * do.to(tl.float32), axis=1)`, a lane holds four elements of
each tile, in registers that differ between the targets. -/
def PlacedVariablesExpected : Prop :=
  let tile (first : Nat) : List (List Held) := [(List.range 4).map fun k => .place (.vgpr (first + k))]
  placedVariables Captures.bwdPreprocess950 Captures.bwdPreprocess950Variables
      (exampleAt 2842 exampleClaim) = .ok [⟨"o", 139, tile 10⟩, ⟨"do", 139, tile 14⟩] ∧
  placedVariables Captures.bwdPreprocess942 Captures.bwdPreprocess942Variables
      (exampleAt 2837 exampleClaim) = .ok [⟨"o", 137, tile 8⟩, ⟨"do", 137, tile 12⟩]

/-! ### Wrong edits -/

/-- What is said of the locations in `debug`. -/
def anchorMessage (captured debug : File) : Option String :=
  errorOf (captured.onlyKernel >>= (·.anchors debug))

/-- With locations the compiler makes other code for the gfx942 `bwd_kernel_fused_noncausal`, so they are
rejected, as are those of another kernel or target and a file without locations. -/
def OtherCodeRejected : Prop :=
  anchorMessage Captures.bwdNoncausal942 Captures.bwdNoncausal942Variables =
    some "word 3569: the code with locations differs from the captured code" ∧
  anchorMessage Captures.bwdPreprocess950 Captures.attnFwd950Variables =
    some "the locations are for attn_fwd, the capture is _bwd_preprocess" ∧
  anchorMessage Captures.bwdPreprocess950 Captures.bwdPreprocess942Variables = some
    "the locations are for amdgcn-amd-amdhsa--gfx942, the capture is for amdgcn-amd-amdhsa--gfx950" ∧
  anchorMessage Captures.bwdPreprocess950 Captures.bwdPreprocess950 =
    some "byte 40: no section .debug_loc"

/-- A changed instruction, an unknown operation, a register past the allocation, an unknown register, a
range that ends before it starts, one that starts inside an instruction, and a truncated file. -/
def WrongVariablesExpected : Prop :=
  let debug := Captures.bwdPreprocess950Variables
  [debug.patch (0x800 + 4 * 70) 1 0x55, debug.patch 0x1102 1 0x03, debug.patch 0x1118 2 0x15ff,
      debug.patch 0x1118 2 0x01ff, debug.patch 0x10f0 2 0x5801, debug.patch 0x10f0 1 0x09,
      debug.truncate 0x1100].map (anchorMessage Captures.bwdPreprocess950) =
    [some "word 70: the code with locations differs from the captured code",
      some "byte 4354: location operation 3",
      some "off_o: a register at address 6468 is not allocated",
      some "byte 4375: DWARF register 255",
      some "byte 4336: location range out of order",
      some "off_o: addresses 6409 to 6440 are not instructions of _bwd_preprocess",
      some "byte 8832: 8 bytes read past the end of the file (4352 bytes)"]

/-- A claim about a name that the kernel does not have, or that has no register there, is an error. -/
def UnplacedVariableRejected : Prop :=
  errorOf (placedVariables Captures.bwdPreprocess950 Captures.bwdPreprocess950Variables
    (exampleAt 2842 (.var "oo"))) = some "bwd.py:2842: oo has no register at lines 2842 to 2842" ∧
  errorOf (placedVariables Captures.bwdPreprocess950 Captures.bwdPreprocess950Variables
    (exampleAt 2842 (.var "off_o"))) = some "bwd.py:2842: off_o has no register at lines 2842 to 2842"

end AMDGPU.Frontend
