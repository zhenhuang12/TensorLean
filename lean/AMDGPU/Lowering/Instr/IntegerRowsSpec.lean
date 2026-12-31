import AMDGPU.Lowering.Instr.StraightSpec

/-!
The PTX integer and predicate instructions on AMDGPU, for the widths the PTX ISA gives each of them.
Every statement gives the PTX result as a function of the unsigned operand values, as
`PtxSem.Semantics.exec` does, and says that a sequence of AMDGPU instructions implements it.
-/

namespace AMDGPU.Lowering.Rows

/-- A result of one register and no predicate. -/
def word (value : Nat) : Option (List Nat × List Bool) := some ([value], [])

/-- A result of one predicate. -/
def bit (value : Bool) : Option (List Nat × List Bool) := some ([], [value])

/-! ### Building blocks -/

/-- A 16-bit operand extended to a word. -/
def narrow (signed : Bool) (a : Arg) : Step :=
  if signed then .op3 .bfeI32 a (.lit 0) (.lit 16) else .op2 .and (.lit 0xffff) a

def compareFor (signed : Bool) (compare : Ops.Compare) : VCmp :=
  if signed then .i32 compare else .u32 compare

/-- Five masks, the last of which says that one 64-bit value is below another. `first` is the number of
masks before them. -/
def lessWide (signed : Bool) (first : Nat) (aLow aHigh bLow bHigh : Arg) : List Step :=
  [.cmp (compareFor signed .lt) aHigh bHigh, .cmp (.u32 .eq) aHigh bHigh, .cmp (.u32 .lt) aLow bLow,
   .maskAnd (.tmp (first + 1)) (.tmp (first + 2)), .mask .or (.tmp first) (.tmp (first + 3))]

/-- 32-bit words of 64-bit sums and differences. -/
def sumWide (subtract : Bool) (first : Nat) (aLow aHigh bLow bHigh : Arg) : List Step :=
  [.carry subtract aLow bLow none, .carry subtract aHigh bHigh (some (.tmp first))]

/-! ### `add`, `sub`, `mul.lo`, `mul.hi`, `min`, `max`, `max.relu`, `and`, `or`, `xor` -/

/-- The binary operations without `div` and `rem`. -/
inductive Binary | add | sub | mulLo | mulHi | min | max | maxRelu | and | or | xor
  deriving DecidableEq, Repr

/-- The result before it is reduced to the width, on operands read by type. -/
def Binary.eval (op : Binary) (type : IntType) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mulLo => x * y
  | .mulHi => x * y / 2 ^ type.width.bits
  | .min => Min.min x y
  | .max => Max.max x y
  | .maxRelu => Max.max (Max.max x y) 0
  | .and => (type.width.wrap x &&& type.width.wrap y : Nat)
  | .or => (type.width.wrap x ||| type.width.wrap y : Nat)
  | .xor => (type.width.wrap x ^^^ type.width.wrap y : Nat)

/-- One opcode on whole words. -/
def oneOp (op : VOp2) : Code := { steps := [.op2 op (.src 0) (.src 1)], words := [.tmp 0] }

/-- One opcode on each word of a 64-bit value. -/
def eachWord (op : VOp2) : Code :=
  { steps := [.op2 op (.src 0) (.src 2), .op2 op (.src 1) (.src 3)], words := [.tmp 0, .tmp 1] }

def onNarrow (signed : Bool) (rest : List Step) (result : Nat) : Code :=
  { steps := [narrow signed (.src 0), narrow signed (.src 1)] ++ rest, words := [.tmp result] }

/-- The high half of a 64-bit product: the four word products with their carries. For signed operands the
other operand is subtracted once for each negative one. -/
def mulHiWide (signed : Bool) : Code :=
  let unsigned : List Step :=
    [.op2 .mulHiU32 (.src 0) (.src 2),
     .op2 .mulLoU32 (.src 0) (.src 3), .op2 .mulHiU32 (.src 0) (.src 3),
     .op2 .mulLoU32 (.src 1) (.src 2), .op2 .mulHiU32 (.src 1) (.src 2),
     .op2 .mulLoU32 (.src 1) (.src 3), .op2 .mulHiU32 (.src 1) (.src 3),
     .carry false (.tmp 0) (.tmp 1) none, .carry false (.tmp 7) (.tmp 3) none,
     .carry false (.tmp 5) (.tmp 2) (some (.tmp 0)), .carry false (.tmp 9) (.tmp 4) (some (.tmp 1)),
     .carry false (.tmp 6) (.lit 0) (some (.tmp 2)), .carry false (.tmp 11) (.lit 0) (some (.tmp 3))]
  if signed then
    { steps := unsigned ++
        [.op2 .ashrrev (.lit 31) (.src 1), .op2 .and (.tmp 13) (.src 2), .op2 .and (.tmp 13) (.src 3)] ++
        sumWide true 6 (.tmp 10) (.tmp 12) (.tmp 14) (.tmp 15) ++
        [.op2 .ashrrev (.lit 31) (.src 3), .op2 .and (.tmp 18) (.src 0), .op2 .and (.tmp 18) (.src 1)] ++
        sumWide true 8 (.tmp 16) (.tmp 17) (.tmp 19) (.tmp 20)
      words := [.tmp 21, .tmp 22] }
  else { steps := unsigned, words := [.tmp 10, .tmp 12] }

def Binary.code (op : Binary) (type : IntType) : Code :=
  match op, type.width with
  | .add, .w64 => { steps := sumWide false 0 (.src 0) (.src 1) (.src 2) (.src 3), words := [.tmp 0, .tmp 1] }
  | .sub, .w64 => { steps := sumWide true 0 (.src 0) (.src 1) (.src 2) (.src 3), words := [.tmp 0, .tmp 1] }
  | .mulLo, .w64 =>
    { steps := [.op2 .mulLoU32 (.src 0) (.src 2), .op2 .mulHiU32 (.src 0) (.src 2),
        .op2 .mulLoU32 (.src 0) (.src 3), .op2 .mulLoU32 (.src 1) (.src 2),
        .op3 .add3 (.tmp 1) (.tmp 2) (.tmp 3)]
      words := [.tmp 0, .tmp 4] }
  | .add, _ => oneOp .addU32
  | .sub, _ => oneOp .subU32
  | .mulLo, _ => oneOp .mulLoU32
  | .mulHi, .w16 =>
    onNarrow type.signed [.op2 .mulLoU32 (.tmp 0) (.tmp 1), .op2 .lshrrev (.lit 16) (.tmp 2)] 3
  | .mulHi, .w32 => oneOp (if type.signed then .mulHiI32 else .mulHiU32)
  | .mulHi, .w64 => mulHiWide type.signed
  | .min, .w16 => onNarrow type.signed [.op2 (if type.signed then .minI32 else .minU32) (.tmp 0) (.tmp 1)] 2
  | .max, .w16 => onNarrow type.signed [.op2 (if type.signed then .maxI32 else .maxU32) (.tmp 0) (.tmp 1)] 2
  | .maxRelu, .w16 =>
    onNarrow type.signed [.op2 (if type.signed then .maxI32 else .maxU32) (.tmp 0) (.tmp 1),
      .op2 (if type.signed then .maxI32 else .maxU32) (.tmp 2) (.lit 0)] 3
  | .min, .w32 => oneOp (if type.signed then .minI32 else .minU32)
  | .max, .w32 => oneOp (if type.signed then .maxI32 else .maxU32)
  | .maxRelu, .w32 =>
    { steps := [.op2 (if type.signed then .maxI32 else .maxU32) (.src 0) (.src 1),
        .op2 (if type.signed then .maxI32 else .maxU32) (.tmp 0) (.lit 0)]
      words := [.tmp 1] }
  | .min, .w64 =>
    { steps := lessWide type.signed 0 (.src 0) (.src 1) (.src 2) (.src 3) ++
        [.select (.src 2) (.src 0) (.tmp 4), .select (.src 3) (.src 1) (.tmp 4)]
      words := [.tmp 0, .tmp 1] }
  | .max, .w64 =>
    { steps := lessWide type.signed 0 (.src 0) (.src 1) (.src 2) (.src 3) ++
        [.select (.src 0) (.src 2) (.tmp 4), .select (.src 1) (.src 3) (.tmp 4)]
      words := [.tmp 0, .tmp 1] }
  | .maxRelu, .w64 =>
    { steps := lessWide type.signed 0 (.src 0) (.src 1) (.src 2) (.src 3) ++
        [.select (.src 0) (.src 2) (.tmp 4), .select (.src 1) (.src 3) (.tmp 4)] ++
        lessWide type.signed 5 (.tmp 0) (.tmp 1) (.lit 0) (.lit 0) ++
        [.select (.tmp 0) (.lit 0) (.tmp 9), .select (.tmp 1) (.lit 0) (.tmp 9)]
      words := [.tmp 2, .tmp 3] }
  | .and, .w64 => eachWord .and
  | .or, .w64 => eachWord .or
  | .xor, .w64 => eachWord .xor
  | .and, _ => oneOp .and
  | .or, _ => oneOp .or
  | .xor, _ => oneOp .xor

def BinaryExpected : Prop :=
  ∀ (op : Binary) (type : IntType),
    Implements (op.code type) [type.width, type.width] 0 [type.width] fun operands _ =>
      match operands with
      | [a, b] => word (type.width.wrap (op.eval type (type.read a) (type.read b)))
      | _ => none

/-! ### `neg`, `abs`, `not` -/

inductive Unary | neg | abs | not
  deriving DecidableEq, Repr

def Unary.eval (op : Unary) (type : IntType) (x : Nat) : Int :=
  match op with
  | .neg => -x
  | .abs => |type.read x|
  | .not => -x - 1

def Unary.code (op : Unary) (type : IntType) : Code :=
  match op, type.width with
  | .neg, .w64 => { steps := sumWide true 0 (.lit 0) (.lit 0) (.src 0) (.src 1), words := [.tmp 0, .tmp 1] }
  | .neg, _ => { steps := [.op2 .subU32 (.lit 0) (.src 0)], words := [.tmp 0] }
  | .not, .w64 => { steps := [.op1 .not (.src 0), .op1 .not (.src 1)], words := [.tmp 0, .tmp 1] }
  | .not, _ => { steps := [.op1 .not (.src 0)], words := [.tmp 0] }
  | .abs, .w16 =>
    { steps := [narrow type.signed (.src 0), .op2 .subU32 (.lit 0) (.tmp 0),
        .op2 (if type.signed then .maxI32 else .minU32) (.tmp 0) (if type.signed then .tmp 1 else .tmp 0)]
      words := [.tmp 2] }
  | .abs, .w32 =>
    if type.signed then
      { steps := [.op2 .subU32 (.lit 0) (.src 0), .op2 .maxI32 (.src 0) (.tmp 0)], words := [.tmp 1] }
    else { steps := [.op1 .mov (.src 0)], words := [.tmp 0] }
  | .abs, .w64 =>
    if type.signed then
      { steps := sumWide true 0 (.lit 0) (.lit 0) (.src 0) (.src 1) ++
          [.cmp (.i32 .lt) (.src 1) (.lit 0), .select (.src 0) (.tmp 0) (.tmp 2),
           .select (.src 1) (.tmp 1) (.tmp 2)]
        words := [.tmp 2, .tmp 3] }
    else { steps := [.op1 .mov (.src 0), .op1 .mov (.src 1)], words := [.tmp 0, .tmp 1] }

def UnaryExpected : Prop :=
  ∀ (op : Unary) (type : IntType),
    Implements (op.code type) [type.width] 0 [type.width] fun operands _ =>
      match operands with
      | [a] => word (type.width.wrap (op.eval type a))
      | _ => none

/-! ### `shl`, `shr` -/

/-- The opcodes use only the low bits of the amount, so amounts from the width on are selected apart. -/
def shlCode : RegWidth → Code
  | .w64 =>
    { steps := [.op1 .mov (.src 0), .op1 .mov (.src 1), .shift .lshl (.src 2) 0,
        .cmp (.u32 .lt) (.src 2) (.lit 64), .select (.lit 0) (.tmp 2) (.tmp 0),
        .select (.lit 0) (.tmp 3) (.tmp 0)]
      words := [.tmp 4, .tmp 5] }
  | _ =>
    { steps := [.op2 .lshlrev (.src 1) (.src 0), .cmp (.u32 .lt) (.src 1) (.lit 32),
        .select (.lit 0) (.tmp 0) (.tmp 0)]
      words := [.tmp 1] }

/-- For every amount. `amount` is an unsigned word. -/
def ShiftLeftExpected : Prop :=
  ∀ width : RegWidth, Implements (shlCode width) [width, .w32] 0 [width] fun operands _ =>
    match operands with
    | [a, amount] => word (width.wrap ((a : Int) * 2 ^ Min.min amount width.bits))
    | _ => none

/-- An arithmetic shift limits the amount to the last bit, which gives the sign. -/
def shrCode (type : IntType) : Code :=
  match type.width, type.signed with
  | .w16, true =>
    { steps := [narrow true (.src 0), .op2 .minU32 (.src 1) (.lit 31), .op2 .ashrrev (.tmp 1) (.tmp 0)]
      words := [.tmp 2] }
  | .w32, true =>
    { steps := [.op2 .minU32 (.src 1) (.lit 31), .op2 .ashrrev (.tmp 0) (.src 0)], words := [.tmp 1] }
  | .w64, true =>
    { steps := [.op1 .mov (.src 0), .op1 .mov (.src 1), .op2 .minU32 (.src 2) (.lit 63),
        .shift .ashr (.tmp 2) 0]
      words := [.tmp 3, .tmp 4] }
  | .w16, false =>
    { steps := [narrow false (.src 0), .op2 .lshrrev (.src 1) (.tmp 0),
        .cmp (.u32 .lt) (.src 1) (.lit 32), .select (.lit 0) (.tmp 1) (.tmp 0)]
      words := [.tmp 2] }
  | .w32, false =>
    { steps := [.op2 .lshrrev (.src 1) (.src 0), .cmp (.u32 .lt) (.src 1) (.lit 32),
        .select (.lit 0) (.tmp 0) (.tmp 0)]
      words := [.tmp 1] }
  | .w64, false =>
    { steps := [.op1 .mov (.src 0), .op1 .mov (.src 1), .shift .lshr (.src 2) 0,
        .cmp (.u32 .lt) (.src 2) (.lit 64), .select (.lit 0) (.tmp 2) (.tmp 0),
        .select (.lit 0) (.tmp 3) (.tmp 0)]
      words := [.tmp 4, .tmp 5] }

def ShiftRightExpected : Prop :=
  ∀ type : IntType, Implements (shrCode type) [type.width, .w32] 0 [type.width] fun operands _ =>
    match operands with
    | [a, amount] => word (type.width.wrap (type.read a / 2 ^ Min.min amount type.width.bits))
    | _ => none

/-! ### `mul.wide`, `mad.lo`, `mad.wide`, `addc` -/

/-- The register width of a full product. The PTX ISA has no 128-bit product. -/
def RegWidth.double? : RegWidth → Option RegWidth | .w16 => some .w32 | .w32 => some .w64 | .w64 => none

def mulWideCode (type : IntType) : Code :=
  match type.width with
  | .w16 => onNarrow type.signed [.op2 .mulLoU32 (.tmp 0) (.tmp 1)] 2
  | _ =>
    { steps := [.op2 .mulLoU32 (.src 0) (.src 1),
        .op2 (if type.signed then .mulHiI32 else .mulHiU32) (.src 0) (.src 1)]
      words := [.tmp 0, .tmp 1] }

def MulWideExpected : Prop :=
  ∀ (type : IntType) (double : RegWidth), type.width.double? = some double →
    Implements (mulWideCode type) [type.width, type.width] 0 [double] fun operands _ =>
      match operands with
      | [a, b] => word (double.wrap (type.read a * type.read b))
      | _ => none

def madWideCode (type : IntType) : Code :=
  match type.width with
  | .w16 => onNarrow type.signed [.op2 .mulLoU32 (.tmp 0) (.tmp 1), .op2 .addU32 (.tmp 2) (.src 2)] 3
  | _ =>
    { steps := [.op2 .mulLoU32 (.src 0) (.src 1),
        .op2 (if type.signed then .mulHiI32 else .mulHiU32) (.src 0) (.src 1)] ++
        sumWide false 0 (.tmp 0) (.tmp 1) (.src 2) (.src 3)
      words := [.tmp 2, .tmp 3] }

def MadWideExpected : Prop :=
  ∀ (type : IntType) (double : RegWidth), type.width.double? = some double →
    Implements (madWideCode type) [type.width, type.width, double] 0 [double] fun operands _ =>
      match operands with
      | [a, b, c] => word (double.wrap (type.read a * type.read b + c))
      | _ => none

def madLoCode : RegWidth → Code
  | .w64 =>
    { steps := [.op2 .mulLoU32 (.src 0) (.src 2), .op2 .mulHiU32 (.src 0) (.src 2),
        .op2 .mulLoU32 (.src 0) (.src 3), .op2 .mulLoU32 (.src 1) (.src 2),
        .op3 .add3 (.tmp 1) (.tmp 2) (.tmp 3)] ++ sumWide false 0 (.tmp 0) (.tmp 4) (.src 4) (.src 5)
      words := [.tmp 5, .tmp 6] }
  | _ => { steps := [.op2 .mulLoU32 (.src 0) (.src 1), .op2 .addU32 (.tmp 0) (.src 2)], words := [.tmp 1] }

def MadLowExpected : Prop :=
  ∀ width : RegWidth, Implements (madLoCode width) [width, width, width] 0 [width] fun operands _ =>
    match operands with
    | [a, b, c] => word (width.wrap ((a : Int) * b + c))
    | _ => none

/-- `add.cc`, `addc`, `addc.cc`, `sub.cc`, `subc` and `subc.cc`. The PTX carry flag is a predicate here. -/
def addcCode (subtract carryIn carryOut : Bool) (width : RegWidth) : Code :=
  let flag := if carryIn then some (MaskArg.src 0) else none
  match width with
  | .w64 =>
    { steps := [.carry subtract (.src 0) (.src 2) flag, .carry subtract (.src 1) (.src 3) (some (.tmp 0))]
      words := [.tmp 0, .tmp 1], masks := if carryOut then [1] else [] }
  | _ =>
    { steps := [.carry subtract (.src 0) (.src 1) flag], words := [.tmp 0]
      masks := if carryOut then [0] else [] }

/-- Without `.cc` the flag is not among the results, so it keeps its value. The PTX ISA gives these
instructions 32 and 64 bits. -/
def AddCarryExpected : Prop :=
  ∀ (subtract carryIn carryOut : Bool) (width : RegWidth), width ≠ .w16 →
    Implements (addcCode subtract carryIn carryOut width) [width, width] 1 [width] fun operands flags =>
      match operands, flags with
      | [a, b], [flag] =>
        let carry : Int := if carryIn && flag then 1 else 0
        let result : Int := if subtract then (a : Int) - b - carry else a + b + carry
        let overflow := if subtract then decide (result < 0) else decide (2 ^ width.bits ≤ result)
        some ([width.wrap result], if carryOut then [overflow] else [])
      | _, _ => none

/-! ### Bit operations -/

/-- One bits of the first `count` positions. -/
def onesBelow (count value : Nat) : Nat := (List.range count).countP value.testBit

def popcCode : RegWidth → Code
  | .w64 =>
    { steps := [.op2 .bcnt (.src 0) (.lit 0), .op2 .bcnt (.src 1) (.tmp 0)], words := [.tmp 1] }
  | _ => { steps := [.op2 .bcnt (.src 0) (.lit 0)], words := [.tmp 0] }

def PopulationExpected : Prop :=
  ∀ width : RegWidth, width ≠ .w16 → Implements (popcCode width) [width] 0 [.w32] fun operands _ =>
    match operands with
    | [a] => word (onesBelow width.bits a)
    | _ => none

/-- Leading zeros of a 32-bit or 64-bit value in temporaries or sources. `v_ffbh_u32` gives -1 for 0. -/
def clzCode : RegWidth → Code
  | .w64 =>
    { steps := [.op1 .ffbhU32 (.src 0), .op2 .minU32 (.tmp 0) (.lit 32), .op2 .addU32 (.tmp 1) (.lit 32),
        .op1 .ffbhU32 (.src 1), .op2 .minU32 (.tmp 3) (.tmp 2)]
      words := [.tmp 4] }
  | _ => { steps := [.op1 .ffbhU32 (.src 0), .op2 .minU32 (.tmp 0) (.lit 32)], words := [.tmp 1] }

def CountZerosExpected : Prop :=
  ∀ width : RegWidth, width ≠ .w16 → Implements (clzCode width) [width] 0 [.w32] fun operands _ =>
    match operands with
    | [a] => word (if a = 0 then width.bits else width.bits - 1 - a.log2)
    | _ => none

/-- Signed values are first replaced by the bits that differ from the sign. -/
def bfindCode (type : IntType) (shiftAmount : Bool) : Code :=
  match type.width with
  | .w64 =>
    { steps := [.op2 .ashrrev (.lit 31) (.src 1), .op2 .and (.tmp 0) (.lit (if type.signed then -1 else 0)),
        .op2 .xor (.src 0) (.tmp 1), .op2 .xor (.src 1) (.tmp 1),
        .op1 .ffbhU32 (.tmp 2), .op2 .minU32 (.tmp 4) (.lit 32), .op2 .addU32 (.tmp 5) (.lit 32),
        .op1 .ffbhU32 (.tmp 3), .op2 .minU32 (.tmp 7) (.tmp 6),
        .op2 .subU32 (.lit 63) (.tmp 8), .cmp (.u32 .eq) (.tmp 8) (.lit 64),
        .select (if shiftAmount then .tmp 8 else .tmp 9) (.lit (-1)) (.tmp 0)]
      words := [.tmp 10] }
  | _ =>
    { steps := [.op2 .ashrrev (.lit 31) (.src 0), .op2 .and (.tmp 0) (.lit (if type.signed then -1 else 0)),
        .op2 .xor (.src 0) (.tmp 1), .op1 .ffbhU32 (.tmp 2), .op2 .subU32 (.lit 31) (.tmp 3),
        .cmp (.u32 .eq) (.tmp 2) (.lit 0),
        .select (if shiftAmount then .tmp 3 else .tmp 4) (.lit (-1)) (.tmp 0)]
      words := [.tmp 5] }

def FindBitExpected : Prop :=
  ∀ (type : IntType) (shiftAmount : Bool), type.width ≠ .w16 →
    Implements (bfindCode type shiftAmount) [type.width] 0 [.w32] fun operands _ =>
      match operands with
      | [a] =>
        let width := type.width.bits
        let bits := if type.signed ∧ a.testBit (width - 1) then 2 ^ width - 1 - a else a
        word (if bits = 0 then 0xffffffff else if shiftAmount then width - 1 - bits.log2 else bits.log2)
      | _ => none

/-- `v_bfi_b32` as a choice by the bits of its first operand, once for each input. It works on both
targets, while `v_bitop3_b32` is only in gfx950. -/
def lop3Code (table : Nat) : Code :=
  let entry (index : Nat) : Arg := .lit (if table.testBit index then -1 else 0)
  { steps := [.op3 .bfi (.src 2) (entry 1) (entry 0), .op3 .bfi (.src 2) (entry 3) (entry 2),
      .op3 .bfi (.src 2) (entry 5) (entry 4), .op3 .bfi (.src 2) (entry 7) (entry 6),
      .op3 .bfi (.src 1) (.tmp 1) (.tmp 0), .op3 .bfi (.src 1) (.tmp 3) (.tmp 2),
      .op3 .bfi (.src 0) (.tmp 5) (.tmp 4)]
    words := [.tmp 6] }

/-- The number whose bit `i` is `bits i`, for `i` below `count`. -/
def ofBits (count : Nat) (bits : Nat → Bool) : Nat :=
  (List.range count).foldl (fun value i => if bits i then value ||| 2 ^ i else value) 0

def TableExpected : Prop :=
  ∀ table : Nat, Implements (lop3Code table) [.w32, .w32, .w32] 0 [.w32] fun operands _ =>
    match operands with
    | [a, b, c] => word (ofBits 32 fun i =>
        table.testBit (4 * (a.testBit i).toNat + 2 * (b.testBit i).toNat + (c.testBit i).toNat))
    | _ => none

def halvesCode (subtract : Bool) : Code := oneOp (if subtract then .pkSubU16 else .pkAddU16)

def HalfSumsExpected : Prop :=
  ∀ subtract : Bool, Implements (halvesCode subtract) [.w32, .w32] 0 [.w32] fun operands _ =>
    match operands with
    | [a, b] =>
      let half (x y : Nat) : Nat := ((if subtract then (x : Int) - y else x + y) % 2 ^ 16).toNat
      word (half (a % 2 ^ 16) (b % 2 ^ 16) +
        half (a / 2 ^ 16 % 2 ^ 16) (b / 2 ^ 16 % 2 ^ 16) * 2 ^ 16)
    | _ => none

/-- `v_alignbit_b32` shifts `b:a` right by an amount modulo 32. A left shift is a right shift by the
opposite amount. Amounts of 0 and 32 that the opcode cannot tell apart are selected. -/
def funnelCode (left clamp : Bool) : Code :=
  { steps := [if clamp then .op2 .minU32 (.src 2) (.lit 32) else .op2 .and (.src 2) (.lit 31),
      .op2 .subU32 (.lit 0) (.tmp 0),
      .op3 .alignbit (.src 1) (.src 0) (if left then .tmp 1 else .tmp 0),
      .cmp (.u32 .eq) (.tmp 0) (.lit (if left then 0 else 32)),
      .select (.tmp 2) (.src 1) (.tmp 0)]
    words := [.tmp 3] }

def FunnelShiftExpected : Prop :=
  ∀ left clamp : Bool, Implements (funnelCode left clamp) [.w32, .w32, .w32] 0 [.w32] fun operands _ =>
    match operands with
    | [a, b, c] =>
      let amount := if clamp then Min.min c 32 else c % 32
      let value := b * 2 ^ 32 + a
      word (if left then value * 2 ^ amount / 2 ^ 32 % 2 ^ 32 else value / 2 ^ amount % 2 ^ 32)
    | _ => none

/-! ### Predicates -/

/-- The value of an integer comparison. -/
def compareValue : Ops.Compare → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .eq, x, y => decide (x = y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (y < x)
  | .ne, x, y => decide (x ≠ y)
  | .ge, x, y => decide (y ≤ x)

def setpCode (compare : Ops.Compare) (type : IntType) : Code :=
  match type.width with
  | .w16 =>
    { steps := [narrow type.signed (.src 0), narrow type.signed (.src 1),
        .cmp (compareFor type.signed compare) (.tmp 0) (.tmp 1)]
      masks := [0] }
  | .w32 => { steps := [.cmp (compareFor type.signed compare) (.src 0) (.src 1)], masks := [0] }
  | .w64 =>
    let less := lessWide type.signed 0 (.src 0) (.src 1) (.src 2) (.src 3)
    let greater := lessWide type.signed 0 (.src 2) (.src 3) (.src 0) (.src 1)
    let equal : List Step := [.cmp (.u32 .eq) (.src 0) (.src 2), .cmp (.u32 .eq) (.src 1) (.src 3),
      .maskAnd (.tmp 0) (.tmp 1)]
    -- `v_cmp_eq_u32 0, 0` sets the bits of all active lanes.
    let negated (steps : List Step) (mask : Nat) : Code :=
      { steps := steps ++ [.cmp (.u32 .eq) (.lit 0) (.lit 0), .mask .xor (.tmp (mask + 1)) (.tmp mask)]
        masks := [mask + 2] }
    match compare with
    | .lt => { steps := less, masks := [4] }
    | .gt => { steps := greater, masks := [4] }
    | .eq => { steps := equal, masks := [2] }
    | .le => negated greater 4
    | .ge => negated less 4
    | .ne => negated equal 2

/-- `setp` of the six integer comparisons. `num` and `nan` belong to floating-point `setp`. An inactive
lane keeps its predicate. -/
def SetPredicateExpected : Prop :=
  ∀ (compare : Ops.Compare) (type : IntType),
    Implements (setpCode compare type) [type.width, type.width] 0 [] fun operands _ =>
      match operands with
      | [a, b] => bit (compareValue compare (type.read a) (type.read b))
      | _ => none

inductive PredicateOp | and | or | xor | not | mov
  deriving DecidableEq, Repr

def PredicateOp.code : PredicateOp → Code
  | .and => { steps := [.maskAnd (.src 0) (.src 1)], masks := [0] }
  | .or => { steps := [.mask .or (.src 0) (.src 1)], masks := [0] }
  | .xor => { steps := [.mask .xor (.src 0) (.src 1)], masks := [0] }
  | .not => { steps := [.cmp (.u32 .eq) (.lit 0) (.lit 0), .mask .xor (.tmp 0) (.src 0)], masks := [1] }
  | .mov => { steps := [.maskAnd (.src 0) (.src 0)], masks := [0] }

def PredicateOp.count : PredicateOp → Nat | .not | .mov => 1 | _ => 2

/-- `and.pred`, `or.pred`, `xor.pred`, `not.pred` and `mov.pred` in divergent control flow. -/
def PredicateExpected : Prop :=
  ∀ op : PredicateOp, Implements op.code [] op.count [] fun _ flags =>
    match op, flags with
    | .and, [a, b] => bit (a && b)
    | .or, [a, b] => bit (a || b)
    | .xor, [a, b] => bit (a != b)
    | .not, [a] => bit (!a)
    | .mov, [a] => bit a
    | _, _ => none

/-- A predicate constant: `v_cmp_eq_u32` or `v_cmp_ne_u32` of 0 and 0. -/
def predicateConstant (value : Bool) : Code :=
  { steps := [.cmp (.u32 (if value then .eq else .ne)) (.lit 0) (.lit 0)], masks := [0] }

def PredicateConstantExpected : Prop :=
  ∀ value : Bool, Implements (predicateConstant value) [] 0 [] fun _ _ => bit value

def selpCode : RegWidth → Code
  | .w64 =>
    { steps := [.select (.src 2) (.src 0) (.src 0), .select (.src 3) (.src 1) (.src 0)]
      words := [.tmp 0, .tmp 1] }
  | _ => { steps := [.select (.src 1) (.src 0) (.src 0)], words := [.tmp 0] }

def SelectExpected : Prop :=
  ∀ width : RegWidth, Implements (selpCode width) [width, width] 1 [width] fun operands flags =>
    match operands, flags with
    | [a, b], [flag] => word (if flag then a else b)
    | _, _ => none

end AMDGPU.Lowering.Rows
