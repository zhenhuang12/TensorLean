import AMDGPU.Lowering.Instr.QuadSpec

/-!
Shifts, bit fields and bit counts on registers of 128 bits. AMDGPU shifts 64 bits at most, so a shift moves
both halves and adds the bits that cross between them.
-/

namespace AMDGPU.Lowering.Rows

/-- `a` shifted left by any amount. 21 words from `first` on and two masks from `firstMask` on. -/
def quadLeft (first firstMask : Nat) (a : Nat → Arg) (amount : Arg) : List Step :=
  let t (k : Nat) : Arg := .tmp (first + k)
  [ .op1 .mov (a 0), .op1 .mov (a 1), .op1 .mov (a 2), .op1 .mov (a 3),
    .shift .lshl amount first, .shift .lshl amount (first + 2),
    -- The low half shifted right by 64 less the amount, in two steps because the amount may be 0.
    .shift .lshr (.lit 1) first, .op1 .not amount, .shift .lshr (t 10) (first + 8),
    .op2 .or (t 6) (t 11), .op2 .or (t 7) (t 12),
    .cmp (.u32 .lt) amount (.lit 64), .cmp (.u32 .lt) amount (.lit 128),
    .select (.lit 0) (t 4) (.tmp firstMask), .select (.lit 0) (t 5) (.tmp firstMask),
    .select (t 4) (t 13) (.tmp firstMask), .select (t 5) (t 14) (.tmp firstMask),
    .select (.lit 0) (t 17) (.tmp (firstMask + 1)), .select (.lit 0) (t 18) (.tmp (firstMask + 1))]

/-- Word `k` of the result of `quadLeft`. -/
def quadLeftWord (first k : Nat) : Arg := .tmp (first + [15, 16, 19, 20].getD k 0)

/-- `a` shifted right by any amount, with copies of the sign or zeros moved in. 22 words and two masks. -/
def quadRight (signed : Bool) (first firstMask : Nat) (a : Nat → Arg) (amount : Arg) : List Step :=
  let t (k : Nat) : Arg := .tmp (first + k)
  [ .op1 .mov (a 0), .op1 .mov (a 1), .op1 .mov (a 2), .op1 .mov (a 3),
    .op2 .ashrrev (.lit 31) (if signed then a 3 else .lit 0),
    .shift .lshr amount first, .shift (if signed then .ashr else .lshr) amount (first + 2),
    .shift .lshl (.lit 1) (first + 2), .op1 .not amount, .shift .lshl (t 11) (first + 9),
    .op2 .or (t 5) (t 12), .op2 .or (t 6) (t 13),
    .cmp (.u32 .lt) amount (.lit 64), .cmp (.u32 .lt) amount (.lit 128),
    .select (t 7) (t 14) (.tmp firstMask), .select (t 8) (t 15) (.tmp firstMask),
    .select (t 4) (t 7) (.tmp firstMask), .select (t 4) (t 8) (.tmp firstMask),
    .select (t 4) (t 16) (.tmp (firstMask + 1)), .select (t 4) (t 17) (.tmp (firstMask + 1))]

/-- Word `k` of the result of `quadRight`. -/
def quadRightWord (first k : Nat) : Arg := .tmp (first + [20, 21, 18, 19].getD k 0)

def quadShl : Code := { steps := quadLeft 0 0 quadA (.src 4), words := (List.range 4).map (quadLeftWord 0) }

def quadShr (signed : Bool) : Code :=
  { steps := quadRight signed 0 0 quadA (.src 4), words := (List.range 4).map (quadRightWord 0) }

/-- For every amount, an unsigned word. -/
def QuadShiftExpected : Prop :=
  Implements quadShl (quad ++ [.w32]) 0 quad (fun operands _ =>
    some (quadWords (wrapQuad ((joined (operands.take 4) : Int) * 2 ^ min (operands.getD 4 0) 128)), [])) ∧
  ∀ signed : Bool, Implements (quadShr signed) (quad ++ [.w32]) 0 quad fun operands _ =>
    some (quadWords (wrapQuad (readQuad signed (joined (operands.take 4)) / 2 ^ min (operands.getD 4 0) 128)), [])

/-- The position and the length modulo 256, and 128 less the length, at least 0. -/
def quadField (position length : Arg) : List Step :=
  [.op2 .and (.lit 255) position, .op2 .and (.lit 255) length, .op2 .minU32 (.tmp 1) (.lit 128),
    .op2 .subU32 (.lit 128) (.tmp 2)]

/-- The field is moved to the bottom, then up against the top and back, as in `bfeCode`. -/
def quadBfe (signed : Bool) : Code :=
  { steps := quadField (.src 4) (.src 5) ++ quadRight signed 4 0 quadA (.tmp 0) ++
      quadLeft 26 2 (quadRightWord 4) (.tmp 3) ++ quadRight signed 47 4 (quadLeftWord 26) (.tmp 3)
    words := (List.range 4).map (quadRightWord 47) }

/-- `fieldValue` for 128 bits. -/
def quadFieldValue (signed : Bool) (a position length : Nat) : Int :=
  let count := min length (128 - position)
  let sign := signed ∧ length ≠ 0 ∧ a.testBit (min (position + length - 1) 127)
  ((a / 2 ^ position % 2 ^ count : Nat) : Int) - (if sign then 2 ^ count else 0)

/-- A mask of the field and `a` moved to it, then `v_bfi_b32` for each word, as in `bfiCode`. -/
def quadBfi : Code :=
  { steps := quadField (.src 8) (.src 9) ++ quadRight false 4 0 (fun _ => .lit (-1)) (.tmp 3) ++
      quadLeft 26 2 (quadRightWord 4) (.tmp 0) ++ quadLeft 47 4 quadA (.tmp 0) ++
      (List.range 4).map fun k => .op3 .bfi (quadLeftWord 26 k) (quadLeftWord 47 k) (quadB k)
    words := [.tmp 68, .tmp 69, .tmp 70, .tmp 71] }

/-- `bfe` and `bfi` for every position and length. -/
def QuadFieldExpected : Prop :=
  (∀ signed : Bool, Implements (quadBfe signed) (quad ++ [.w32, .w32]) 0 quad fun operands _ =>
    some (quadWords (wrapQuad (quadFieldValue signed (joined (operands.take 4)) (operands.getD 4 0 % 256)
      (operands.getD 5 0 % 256))), [])) ∧
  Implements quadBfi (quad ++ quad ++ [.w32, .w32]) 0 quad fun operands _ =>
    let (a, b) := (joined (operands.take 4), joined ((operands.drop 4).take 4))
    let (position, length) := (operands.getD 8 0 % 256, operands.getD 9 0 % 256)
    some (quadWords (ofBits 128 fun i =>
      if position ≤ i ∧ i < position + length then a.testBit (i - position) else b.testBit i), [])

/-- `brev`. -/
def QuadReverseExpected : Prop :=
  Implements
    { steps := (List.range 4).map fun k => .op1 .bfrev (.src (3 - k)), words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] }
    quad 0 quad fun operands _ => some (quadWords (ofBits 128 fun i => (joined operands).testBit (127 - i)), [])

/-- Leading zeros of the words `a`. Eleven words, the last of which is the result. -/
def quadZeros (first : Nat) (a : Nat → Arg) : List Step :=
  let t (k : Nat) : Arg := .tmp (first + k)
  [ .op1 .ffbhU32 (a 0), .op2 .minU32 (t 0) (.lit 32), .op2 .addU32 (t 1) (.lit 32),
    .op1 .ffbhU32 (a 1), .op2 .minU32 (t 3) (t 2), .op2 .addU32 (t 4) (.lit 32),
    .op1 .ffbhU32 (a 2), .op2 .minU32 (t 6) (t 5), .op2 .addU32 (t 7) (.lit 32),
    .op1 .ffbhU32 (a 3), .op2 .minU32 (t 9) (t 8)]

/-- As `bfindCode`: the bits that differ from the sign, then the leading zeros. -/
def quadBfind (signed shiftAmount : Bool) : Code :=
  { steps := [.op2 .ashrrev (.lit 31) (.src 3), .op2 .and (.tmp 0) (.lit (if signed then -1 else 0)),
        .op2 .xor (.src 0) (.tmp 1), .op2 .xor (.src 1) (.tmp 1), .op2 .xor (.src 2) (.tmp 1),
        .op2 .xor (.src 3) (.tmp 1)] ++ quadZeros 6 (fun k => .tmp (2 + k)) ++
      [.op2 .subU32 (.lit 127) (.tmp 16), .cmp (.u32 .eq) (.tmp 16) (.lit 128),
        .select (if shiftAmount then .tmp 16 else .tmp 17) (.lit (-1)) (.tmp 0)]
    words := [.tmp 18] }

/-- `popc`, `clz` and `bfind`, whose results are words. -/
def QuadCountExpected : Prop :=
  Implements
    { steps := [.op2 .bcnt (.src 0) (.lit 0), .op2 .bcnt (.src 1) (.tmp 0), .op2 .bcnt (.src 2) (.tmp 1),
        .op2 .bcnt (.src 3) (.tmp 2)]
      words := [.tmp 3] }
    quad 0 [.w32] (fun operands _ => word (onesBelow 128 (joined operands))) ∧
  Implements { steps := quadZeros 0 quadA, words := [.tmp 10] } quad 0 [.w32] (fun operands _ =>
    word (if joined operands = 0 then 128 else 127 - (joined operands).log2)) ∧
  ∀ signed shiftAmount : Bool, Implements (quadBfind signed shiftAmount) quad 0 [.w32] fun operands _ =>
    let bits := if signed ∧ (joined operands).testBit 127 then 2 ^ 128 - 1 - joined operands else joined operands
    word (if bits = 0 then 0xffffffff else if shiftAmount then 127 - bits.log2 else bits.log2)

end AMDGPU.Lowering.Rows
