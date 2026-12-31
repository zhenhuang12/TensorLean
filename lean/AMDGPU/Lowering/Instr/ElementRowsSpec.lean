import AMDGPU.Lowering.Instr.FloatRowsSpec
import AMDGPU.Lowering.Instr.IntegerRowsSpec

/-!
The register side of `ld.v2`, `ld.v4`, `st.v2` and `st.v4` with 8-bit and 16-bit elements, and the
conversion from `.f32` to `.bf16` without a conversion opcode. PTX aligns such an access to the whole
vector, so one access of `LoadWordsExpected` or `LoadNarrowExpected` reads all its bytes. The codes here
take the elements out of the loaded words, or put them into the words to be stored.
-/

namespace AMDGPU.Lowering.Rows

/-- The elements of a narrow vector: `count` of them with `size` bits each. -/
structure Elements where
  /-- 16 bits, otherwise 8. -/
  short : Bool
  /-- Four elements, otherwise two. -/
  four : Bool
  deriving DecidableEq, Repr

namespace Elements

variable (elements : Elements)

def size : Nat := if elements.short then 16 else 8
def count : Nat := if elements.four then 4 else 2

/-- The registers that hold the memory of the vector. Two bytes are the low half of a register. -/
def memory : List RegWidth :=
  match elements.short, elements.four with
  | false, false => [.w16]
  | true, true => [.w32, .w32]
  | _, _ => [.w32]

/-- The word that holds an element, and its position there. -/
def wordOf (index : Nat) : Nat := index * elements.size / 32
def positionOf (index : Nat) : Nat := index * elements.size % 32

end Elements

/-- An element read by type. -/
def elementValue (signed : Bool) (size bits : Nat) : Int :=
  if signed ∧ 2 ^ (size - 1) ≤ bits then (bits : Int) - 2 ^ size else bits

/-- `v_bfe` for each element, and the sign or zero word of each for 64-bit registers. -/
def splitElements (elements : Elements) (signed : Bool) (result : RegWidth) : Code :=
  let indices := List.range elements.count
  let low := indices.map fun index =>
    Step.op3 (if signed then .bfeI32 else .bfeU32) (.src (elements.wordOf index))
      (.lit (BitVec.ofNat 32 (elements.positionOf index))) (.lit (BitVec.ofNat 32 elements.size))
  match result with
  | .w64 =>
    { steps := low ++ indices.map fun index =>
        if signed then .op2 .ashrrev (.lit 31) (.tmp index) else .op1 .mov (.lit 0)
      words := indices.flatMap fun index => [.tmp index, .tmp (elements.count + index)] }
  | _ => { steps := low, words := indices.map .tmp }

/-- `ld.v2` and `ld.v4` of 8-bit and 16-bit elements into registers of any width, extended by the sign
or by zeros. The elements are in memory order, the lowest address first. -/
def SplitElementsExpected : Prop :=
  ∀ (elements : Elements) (signed : Bool) (result : RegWidth),
    Implements (splitElements elements signed result) elements.memory 0
      (List.replicate elements.count result) fun memory _ =>
        some ((List.range elements.count).map fun index =>
          result.wrap (elementValue signed elements.size
            (memory.getD (elements.wordOf index) 0 / 2 ^ elements.positionOf index % 2 ^ elements.size)), [])

/-- The elements are cut to their size and put together, the highest first. -/
def joinElements (elements : Elements) (source : RegWidth) : Code :=
  let low := (List.range elements.count).map fun index =>
    Step.op2 .and (.lit (BitVec.ofNat 32 (2 ^ elements.size - 1))) (.src (index * source.regs))
  let above (high low : Nat) : Step :=
    .op3 .lshlOr (.tmp high) (.lit (BitVec.ofNat 32 elements.size)) (.tmp low)
  match elements.short, elements.four with
  | _, false => { steps := low ++ [above 1 0], words := [.tmp 2] }
  | false, true => { steps := low ++ [above 3 2, above 4 1, above 5 0], words := [.tmp 6] }
  | true, true => { steps := low ++ [above 1 0, above 3 2], words := [.tmp 4, .tmp 5] }

/-- `st.v2` and `st.v4` of 8-bit and 16-bit elements: the low bits of registers of any width. -/
def JoinElementsExpected : Prop :=
  ∀ (elements : Elements) (source : RegWidth),
    Implements (joinElements elements source) (List.replicate elements.count source) 0 elements.memory
      fun operands _ =>
        let element (index : Nat) := operands.getD index 0 % 2 ^ elements.size
        some (match elements.short, elements.four with
          | _, false => [element 0 + 2 ^ elements.size * element 1]
          | false, true => [element 0 + 2 ^ 8 * element 1 + 2 ^ 16 * element 2 + 2 ^ 24 * element 3]
          | true, true => [element 0 + 2 ^ 16 * element 1, element 2 + 2 ^ 16 * element 3], [])

/-! ### `.f32` to `.bf16` without `v_cvt_pk_bf16_f32` -/

/-- Half of the last place is added to the code, and one less for an even result. The upper half is then
the rounded code. A NaN is replaced. The six steps start at temporary `first` and mask `mask`. -/
def roundBf16 (first mask : Nat) (a : Arg) : List Step :=
  [.op2 .lshrrev (.lit 16) a, .op2 .and (.lit 1) (.tmp first), .op3 .add3 a (.lit 0x7fff) (.tmp (first + 1)),
    .op2 .lshrrev (.lit 16) (.tmp (first + 2)), .cmp .unordF32 a a,
    .select (.tmp (first + 3)) (.lit 0x7fc0) (.tmp mask)]

/-- `cvt.f32x2.f32 dst, a, b`, which `PtxSem` accepts beside the 16-bit types: two registers, `a` in the high one. -/
def PackWordsExpected : Prop :=
  Implements { steps := [.op1 .mov (.src 0), .op1 .mov (.src 1)], words := [.tmp 1, .tmp 0] } [.w32, .w32] 0 [.w32, .w32]
    fun operands _ => match operands with
      | [a, b] => some ([b, a], [])
      | _ => none

/-- `cvt.rn.bf16.f32` and `cvt.rn.bf16x2.f32 dst, a, b` with `a` in the upper half, on both targets.
`RoundsToBf16` fixes the result up to the bits of a NaN. -/
def RoundBf16Expected : Prop :=
  ∃ round : Word → Half, (∀ word, RoundsToBf16 word (round word)) ∧
    Implements { steps := roundBf16 0 0 (.src 0), words := [.tmp 4] } [.w32] 0 [.w16]
      (fun operands _ => match operands with
        | [a] => some ([(round (BitVec.ofNat 32 a)).toNat], [])
        | _ => none) ∧
    Implements
      { steps := roundBf16 0 0 (.src 0) ++ roundBf16 5 1 (.src 1) ++ [.op3 .lshlOr (.tmp 4) (.lit 16) (.tmp 9)]
        words := [.tmp 10] } [.w32, .w32] 0 [.w32]
      fun operands _ => match operands with
        | [a, b] =>
          some ([2 ^ 16 * (round (BitVec.ofNat 32 a)).toNat + (round (BitVec.ofNat 32 b)).toNat], [])
        | _ => none

end AMDGPU.Lowering.Rows
