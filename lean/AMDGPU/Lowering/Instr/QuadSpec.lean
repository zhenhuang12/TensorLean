import AMDGPU.Lowering.Instr.FieldRowsSpec

/-!
The PTX integer instructions on registers of 128 bits. `PtxSem` gives every integer row a width up to `w128`,
though the PTX ISA stops at 64 bits. A register is four words here, the low one first, and `Implements` sees
the words. `joined` is the value of a register. Division is in `DivideSpec`.
-/

namespace AMDGPU.Lowering.Rows

/-- The number with the given words. -/
def joined : List Nat → Nat
  | [] => 0
  | low :: rest => low + 2 ^ 32 * joined rest

/-- The words of a number modulo `2 ^ 128`. -/
def quadWords (value : Nat) : List Nat :=
  [value % 2 ^ 32, value / 2 ^ 32 % 2 ^ 32, value / 2 ^ 64 % 2 ^ 32, value / 2 ^ 96 % 2 ^ 32]

abbrev quad : List RegWidth := [.w32, .w32, .w32, .w32]

/-- An integer reduced to 128 bits. -/
def wrapQuad (value : Int) : Nat := (value % 2 ^ 128).toNat

/-- A 128-bit number read by type. -/
def readQuad (signed : Bool) (value : Nat) : Int :=
  if signed ∧ 2 ^ 127 ≤ value then (value : Int) - 2 ^ 128 else value

/-- A row with one 128-bit operand and a 128-bit result. -/
def QuadUnary (code : Code) (result : Nat → Int) : Prop :=
  Implements code quad 0 quad fun operands _ => some (quadWords (wrapQuad (result (joined operands))), [])

/-- A row with two 128-bit operands and a 128-bit result. -/
def QuadBinary (code : Code) (result : Nat → Nat → Int) : Prop :=
  Implements code (quad ++ quad) 0 quad fun operands _ =>
    some (quadWords (wrapQuad (result (joined (operands.take 4)) (joined (operands.drop 4)))), [])

def quadCarry (subtract : Bool) (first : Nat) (a b : Nat → Arg) (carryIn : Option MaskArg := none) : List Step :=
  [.carry subtract (a 0) (b 0) carryIn, .carry subtract (a 1) (b 1) (some (.tmp first)),
    .carry subtract (a 2) (b 2) (some (.tmp (first + 1))), .carry subtract (a 3) (b 3) (some (.tmp (first + 2)))]

def quadA (k : Nat) : Arg := .src k
def quadB (k : Nat) : Arg := .src (4 + k)

/-- One opcode on each word. -/
def quadEach (op : VOp2) : Code :=
  { steps := (List.range 4).map fun k => .op2 op (quadA k) (quadB k), words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] }

/-- The last of the four masks says that `a` is below `b`. It is the borrow of the difference. A signed value
first gets its sign bit flipped, which keeps the order. Six words and four masks. -/
def quadLess (signed : Bool) (first : Nat) (a b : Nat → Arg) (words : Nat) : List Step :=
  let flip : Arg := .lit (if signed then 0x80000000 else 0)
  let top (value : Nat → Arg) (flipped k : Nat) : Arg := if k = 3 then .tmp flipped else value k
  [.op2 .xor flip (a 3), .op2 .xor flip (b 3)] ++ quadCarry true first (top a words) (top b (words + 1))

def quadSelect (no yes : Nat → Arg) (mask : MaskArg) : List Step :=
  (List.range 4).map fun k => .select (no k) (yes k) mask

/-- The product of `a` and `b` modulo `2 ^ 128`, by rows of the schoolbook method. 28 words, ten masks. Words 0, 17,
24 and 27 are the result. -/
def quadProduct : List Step :=
  [ -- `a * b0`
    .op2 .mulLoU32 (.src 0) (.src 4), .op2 .mulLoU32 (.src 1) (.src 4), .op2 .mulLoU32 (.src 2) (.src 4),
    .op2 .mulLoU32 (.src 3) (.src 4), .op2 .mulHiU32 (.src 0) (.src 4), .op2 .mulHiU32 (.src 1) (.src 4),
    .op2 .mulHiU32 (.src 2) (.src 4),
    .carry false (.tmp 1) (.tmp 4) none, .carry false (.tmp 2) (.tmp 5) (some (.tmp 0)),
    .carry false (.tmp 3) (.tmp 6) (some (.tmp 1)),
    -- `a * b1`
    .op2 .mulLoU32 (.src 0) (.src 5), .op2 .mulLoU32 (.src 1) (.src 5), .op2 .mulLoU32 (.src 2) (.src 5),
    .op2 .mulHiU32 (.src 0) (.src 5), .op2 .mulHiU32 (.src 1) (.src 5),
    .carry false (.tmp 11) (.tmp 13) none, .carry false (.tmp 12) (.tmp 14) (some (.tmp 3)),
    .carry false (.tmp 7) (.tmp 10) none, .carry false (.tmp 8) (.tmp 15) (some (.tmp 5)),
    .carry false (.tmp 9) (.tmp 16) (some (.tmp 6)),
    -- `a * b2`
    .op2 .mulLoU32 (.src 0) (.src 6), .op2 .mulLoU32 (.src 1) (.src 6), .op2 .mulHiU32 (.src 0) (.src 6),
    .op3 .add3 (.tmp 21) (.tmp 22) (.tmp 19),
    .carry false (.tmp 18) (.tmp 20) none, .carry false (.tmp 23) (.lit 0) (some (.tmp 8)),
    -- `a * b3`
    .op2 .mulLoU32 (.src 0) (.src 7), .op2 .addU32 (.tmp 25) (.tmp 26)]

/-! ### The rows -/

/-- `add`, `sub`, `mul.lo`, `and`, `or`, `xor`, which do not depend on the sign. -/
def QuadPlainExpected : Prop :=
  QuadBinary { steps := quadCarry false 0 quadA quadB, words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] } (fun a b => a + b) ∧
  QuadBinary { steps := quadCarry true 0 quadA quadB, words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] } (fun a b => a - b) ∧
  QuadBinary { steps := quadProduct, words := [.tmp 0, .tmp 17, .tmp 24, .tmp 27] } (fun a b => a * b) ∧
  QuadBinary (quadEach .and) (fun a b => (a &&& b : Nat)) ∧
  QuadBinary (quadEach .or) (fun a b => (a ||| b : Nat)) ∧
  QuadBinary (quadEach .xor) (fun a b => (a ^^^ b : Nat))

/-- The low 128 bits are the same for operands read as signed numbers. -/
def QuadSignFreeExpected : Prop :=
  ∀ (signed : Bool) (a b : Nat),
    wrapQuad (readQuad signed a + readQuad signed b) = wrapQuad (a + b) ∧
    wrapQuad (readQuad signed a - readQuad signed b) = wrapQuad (a - b) ∧
    wrapQuad (readQuad signed a * readQuad signed b) = wrapQuad (a * b)

/-- `min`, `max` and `max.relu`. -/
def quadChoice (most relu signed : Bool) : Code :=
  { steps := quadLess signed 0 quadA quadB 0 ++
      (if most then quadSelect quadA quadB (.tmp 3) else quadSelect quadB quadA (.tmp 3)) ++
      (if relu then [.cmp (.i32 .lt) (.tmp 9) (.lit 0), .cmp (.u32 .eq) (.lit 0) (.lit (if signed then 0 else 1)),
        .maskAnd (.tmp 4) (.tmp 5)] ++ quadSelect (fun k => .tmp (6 + k)) (fun _ => .lit 0) (.tmp 6) else [])
    words := if relu then [.tmp 10, .tmp 11, .tmp 12, .tmp 13] else [.tmp 6, .tmp 7, .tmp 8, .tmp 9] }

def QuadChoiceExpected : Prop :=
  ∀ signed : Bool,
    QuadBinary (quadChoice false false signed) (fun a b => min (readQuad signed a) (readQuad signed b)) ∧
    QuadBinary (quadChoice true false signed) (fun a b => max (readQuad signed a) (readQuad signed b)) ∧
    QuadBinary (quadChoice true true signed) (fun a b => max (max (readQuad signed a) (readQuad signed b)) 0)

/-- `neg`, `not` and `abs`. -/
def quadAbs (signed : Bool) : Code :=
  { steps := quadCarry true 0 (fun _ => .lit 0) quadA ++ [.op2 .and (.lit (if signed then 0x80000000 else 0)) (.src 3),
      .cmp (.u32 .ne) (.tmp 4) (.lit 0)] ++ quadSelect quadA (fun k => .tmp k) (.tmp 4)
    words := [.tmp 5, .tmp 6, .tmp 7, .tmp 8] }

def QuadUnaryExpected : Prop :=
  QuadUnary { steps := quadCarry true 0 (fun _ => .lit 0) quadA, words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] }
    (fun a => -a) ∧
  QuadUnary { steps := (List.range 4).map fun k => .op1 .not (quadA k), words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] }
    (fun a => -a - 1) ∧
  ∀ signed : Bool, QuadUnary (quadAbs signed) fun a => |readQuad signed a|

/-- `add.cc`, `addc`, `sub.cc`, `subc` and their combinations. -/
def QuadCarryExpected : Prop :=
  ∀ subtract carryIn carryOut : Bool,
    Implements
      { steps := quadCarry subtract 0 quadA quadB (if carryIn then some (.src 0) else none)
        words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3], masks := if carryOut then [3] else [] }
      (quad ++ quad) 1 quad fun operands flags =>
        let (a, b) := (joined (operands.take 4), joined (operands.drop 4))
        let carry : Int := if carryIn && flags.headD false then 1 else 0
        let result : Int := if subtract then (a : Int) - b - carry else a + b + carry
        some (quadWords (wrapQuad result),
          if carryOut then [if subtract then decide (result < 0) else decide (2 ^ 128 ≤ result)] else [])

/-- The word of `quadProduct` that holds word `k` of the result. -/
def quadProductWord (k : Nat) : Arg := .tmp ([0, 17, 24, 27].getD k 0)

/-- `mad.lo`, and `mul.wide` and `mad.wide`, whose results also have 128 bits in `PtxSem`. -/
def quadMad : Code :=
  { steps := quadProduct ++ quadCarry false 10 quadProductWord fun k => .src (8 + k)
    words := [.tmp 28, .tmp 29, .tmp 30, .tmp 31] }

def QuadMadExpected : Prop :=
  Implements quadMad (quad ++ quad ++ quad) 0 quad fun operands _ =>
      some (quadWords (wrapQuad (joined (operands.take 4) * joined ((operands.drop 4).take 4) +
        joined (operands.drop 8))), [])

/-- `setp`. -/
def quadSetp (compare : Ops.Compare) (signed : Bool) : Code :=
  let less := quadLess signed 0 quadA quadB 0
  let greater := quadLess signed 0 quadB quadA 0
  let differ : List Step := [.op2 .xor (.src 0) (.src 4), .op2 .xor (.src 1) (.src 5), .op2 .xor (.src 2) (.src 6),
    .op2 .xor (.src 3) (.src 7), .op3 .or3 (.tmp 0) (.tmp 1) (.tmp 2), .op2 .or (.tmp 4) (.tmp 3)]
  let negated (steps : List Step) : Code :=
    { steps := steps ++ [.cmp (.u32 .eq) (.lit 0) (.lit 0), .mask .xor (.tmp 4) (.tmp 3)], masks := [5] }
  match compare with
  | .lt => { steps := less, masks := [3] }
  | .gt => { steps := greater, masks := [3] }
  | .le => negated greater
  | .ge => negated less
  | .eq => { steps := differ ++ [.cmp (.u32 .eq) (.tmp 5) (.lit 0)], masks := [0] }
  | .ne => { steps := differ ++ [.cmp (.u32 .ne) (.tmp 5) (.lit 0)], masks := [0] }

def QuadPredicateExpected : Prop :=
  ∀ (compare : Ops.Compare) (signed : Bool),
    Implements (quadSetp compare signed) (quad ++ quad) 0 [] fun operands _ =>
      bit (compareValue compare (readQuad signed (joined (operands.take 4))) (readQuad signed (joined (operands.drop 4))))

/-- `selp`. -/
def QuadSelectExpected : Prop :=
  Implements { steps := quadSelect quadB quadA (.src 0), words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3] } (quad ++ quad) 1 quad
    fun operands flags => match flags with
      | [flag] => some (quadWords (if flag then joined (operands.take 4) else joined (operands.drop 4)), [])
      | _ => none

end AMDGPU.Lowering.Rows
