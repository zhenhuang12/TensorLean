import AMDGPU.Semantics.FloatFormat
import AMDGPU.Semantics.Accuracy
import AMDGPU.Symbolic.SymTerm

/-!
The exact reading of a term. `Graph.value` gives the bits that the hardware computes. `Graph.exact`
reads the same term with real arithmetic: sums, products, conversions, matrix products and the
approximate functions are not rounded, in any format. A register is read as one binary32 value, as two
bf16 values and as one binary16 value, so a pair that a conversion packed keeps both exact values until it is taken apart.
A choice and a move between lanes pass the exact values on. Integer operations, conversions to an integer
included, have no exact reading other than that of their bits.
-/

namespace AMDGPU.Symbolic

open Spec.Numerics (FloatFormat)

/-- A real number, an infinity or NaN. Both zeros are the number 0, so a quotient by zero has no sign and
is `undefined`, and so is everything computed from it. -/
inductive Exact where
  | undefined
  | nan
  | inf (negative : Bool)
  | finite (value : ℝ)

namespace Exact

noncomputable section

/-- The number that a value of a format stands for. -/
def ofValue : Value → Exact
  | .nan => .nan
  | .inf negative => .inf negative
  | .finite negative magnitude => .finite (F32.signed negative magnitude : ℚ)

def ofBits (bits : Word) : Exact := ofValue (F32.decode bits)

/-- A code of a small format. -/
def ofCode (format : FloatFormat) (code : Nat) : Exact := ofValue (codeValue format code)

def add : Exact → Exact → Exact
  | .undefined, _ | _, .undefined => .undefined
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, _ | _, .inf a => .inf a
  | .finite x, .finite y => .finite (x + y)

/-- An infinity times a number has the sign of the product. -/
def infTimes (negative : Bool) (x : ℝ) : Exact :=
  if x = 0 then .nan else .inf (negative ^^ decide (x < 0))

def mul : Exact → Exact → Exact
  | .undefined, _ | _, .undefined => .undefined
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => .inf (a ^^ b)
  | .inf a, .finite y | .finite y, .inf a => infTimes a y
  | .finite x, .finite y => .finite (x * y)

def neg : Exact → Exact
  | .undefined => .undefined
  | .nan => .nan
  | .inf negative => .inf !negative
  | .finite x => .finite (-x)

def less : Exact → Exact → Prop
  | .undefined, _ | _, .undefined | .nan, _ | _, .nan => False
  | .inf a, .inf b => a = true ∧ b = false
  | .inf a, .finite _ => a = true
  | .finite _, .inf b => b = false
  | .finite x, .finite y => x < y

open Classical in
/-- The larger operand. A NaN operand is ignored. -/
def max : Exact → Exact → Exact
  | .undefined, _ | _, .undefined => .undefined
  | .nan, b => b
  | a, .nan => a
  | a, b => if less a b then b else a

open Classical in
/-- The smaller operand. A NaN operand is ignored. -/
def min : Exact → Exact → Exact
  | .undefined, _ | _, .undefined => .undefined
  | .nan, b => b
  | a, .nan => a
  | a, b => if less a b then a else b

/-- `x * 2 ^ power`. -/
def scale (power : ℤ) : Exact → Exact
  | .finite x => .finite (x * 2 ^ power)
  | other => other

/-- `V_CLAMP`: into [0, 1], and 0 for NaN. -/
def clamp : Exact → Exact
  | .undefined => .undefined
  | .nan | .inf true => .finite 0
  | .inf false => .finite 1
  | .finite x => .finite (Max.max 0 (Min.min x 1))

/-- `base ^ x` for a base above 1. -/
def power (base : ℝ) : Exact → Exact
  | .undefined => .undefined
  | .nan => .nan
  | .inf true => .finite 0
  | .inf false => .inf false
  | .finite x => .finite (base ^ x)

/-- The logarithm to a base above 1. -/
def log (base : ℝ) : Exact → Exact
  | .undefined => .undefined
  | .nan | .inf true => .nan
  | .inf false => .inf false
  | .finite x => if x = 0 then .inf true else if x < 0 then .nan else .finite (Real.logb base x)

def div : Exact → Exact → Exact
  | .undefined, _ | _, .undefined => .undefined
  | .nan, _ | _, .nan | .inf _, .inf _ => .nan
  | .inf a, .finite y => if y = 0 then .undefined else .inf (a ^^ decide (y < 0))
  | .finite _, .inf _ => .finite 0
  | .finite x, .finite y => if y = 0 then .undefined else .finite (x / y)

def sqrt : Exact → Exact
  | .undefined => .undefined
  | .nan | .inf true => .nan
  | .inf false => .inf false
  | .finite x => if x < 0 then .nan else .finite (Real.sqrt x)

/-- An operation that rounds to an integer. NaN and the infinities pass. -/
def integral (round : ℝ → ℤ) : Exact → Exact
  | .finite x => .finite (round x)
  | other => other

/-- The next integer towards zero. -/
def truncate (x : ℝ) : ℤ := if x < 0 then ⌈x⌉ else ⌊x⌋

/-- The integer that a conversion between `low` and `high` gives: towards zero, saturating, and 0 for a
NaN. -/
def toInteger (low high : ℤ) : Exact → ℤ
  | .undefined | .nan => 0
  | .inf negative => if negative then low else high
  | .finite x => Max.max low (Min.min high (truncate x))

/-- `V_DIV_SCALE_F32` returns its operand or `2 ^ 64` times the operand. The bits show which. Any other
result is a choice of the device and has the value of its bits. -/
def divScale (operand result : Word) (exact : Exact) : Exact :=
  if result = operand then exact
  else if result = F32.scale operand 64 then exact.scale 64
  else ofBits result

/-- `V_DIV_FIXUP_F32`: the special quotients, and otherwise the magnitude of `value` with the sign of
the quotient. -/
def fixup (value denominator numerator : Exact) : Exact :=
  match numerator, denominator with
  | .finite x, .finite y =>
    if x = 0 ∨ y = 0 then div numerator denominator
    else
      let negative := decide (x < 0) ^^ decide (y < 0)
      match value with
      | .finite v => .finite (if negative then -|v| else |v|)
      | .inf _ => .inf negative
      | other => other
  | _, _ => div numerator denominator

/-- `Exact` functions for the operations that the compiler builds from several instructions. -/
def math : MathOp → List Exact → Exact
  | .exp, [x] => power (Real.exp 1) x
  | .log2, [x] => log 2 x
  | .log, [x] => log (Real.exp 1) x
  | .logAdd, [x, m] => add (log (Real.exp 1) x) m
  | .quotient, [x, y] => div x y
  | _, _ => .undefined

def approx : ApproxOp → Exact → Exact
  | .exp, x => power 2 x
  | .log, x => log 2 x
  | .rcp, x => div (.finite 1) x
  | .sqrt, x => sqrt x
  | .rsq, x => div (.finite 1) (sqrt x)
  | .rcpIflag, x => div (.finite 1) x

/-- The sum of products and an addend. -/
def dot (pairs : List (Exact × Exact)) (addend : Exact) : Exact :=
  pairs.foldl (fun sum pair => add (mul pair.1 pair.2) sum) addend

end

end Exact

/-- `bits` hold `exact` after one rounding to binary32. A NaN may have any bits. -/
def RoundsTo (exact : Exact) (bits : Word) : Prop :=
  ∃ value : Value, Exact.ofValue value = exact ∧ F32.decode bits = F32.decode (F32.ofValue value)

/-- The exact readings of a register: as one binary32 value, as two bf16 values, and as one binary16
value in the lower half. -/
structure ExactWord where
  word : Exact
  low : Exact
  high : Exact
  half : Exact

noncomputable section

def ExactWord.ofBits (bits : Word) : ExactWord :=
  { word := .ofBits bits
    low := .ofBits (F32.ofBf16 (bits.extractLsb' 0 16))
    high := .ofBits (F32.ofBf16 (bits.extractLsb' 16 16))
    half := .ofCode .fp16 (bits.extractLsb' 0 16).toNat }

/-- An operand with its bits and its exact readings. -/
structure Reading where
  bits : LaneWord
  exact : Fin 64 → ExactWord

/-- An operand that is missing reads as 0. -/
def reading (args : List Reading) (index : Nat) : Reading :=
  (args[index]?).getD ⟨fun _ => 0, fun _ => .ofBits 0⟩

/-- Two bytes of `V_PERM_B32` that move one half of an operand. The first operand is `a`. -/
def permHalf (a b : ExactWord) (select : Half) (other : Exact) : Exact :=
  if select = 0x0100 then b.low
  else if select = 0x0302 then b.high
  else if select = 0x0504 then a.low
  else if select = 0x0706 then a.high
  else other

/-- `V_MAX_F32`. A signaling NaN makes the result NaN. -/
def exactMax (a b : Word × Exact) : Exact :=
  match a.2, b.2 with
  | .undefined, _ | _, .undefined => .undefined
  | _, _ => if F32.isSignaling a.1 || F32.isSignaling b.1 then .nan else a.2.max b.2

/-- `V_MIN_F32`. A signaling NaN makes the result NaN. -/
def exactMin (a b : Word × Exact) : Exact :=
  match a.2, b.2 with
  | .undefined, _ | _, .undefined => .undefined
  | _, _ => if F32.isSignaling a.1 || F32.isSignaling b.1 then .nan else a.2.min b.2

/-- The operand `A[line, k]` or `B[k, line]` of a bf16 product, laid out as in `MfmaShape.factor`. -/
def MfmaShape.exactFactor (shape : MfmaShape) (args : List Reading) (first line k : Nat) : Exact :=
  let item := k % shape.perLane
  let lane := Fin.ofNat 64 (line + shape.side * (k / shape.perLane))
  let value := (reading args (first + item / 2)).exact lane
  if item % 2 = 0 then value.low else value.high

/-- The formats of both factors. -/
def factorFormats (target : AMDGPU.Target) : MatrixFormat → FloatFormat × FloatFormat
  | .f32 | .f32Flush => (.fp32, .fp32)
  | .f16 => (.fp16, .fp16)
  | .bf16 => (.bf16, .bf16)
  | .fp8 a b => (small a, small b)
  -- Integers have no reading as numbers of a format.
  | .i8 => (.fp32, .fp32)
where
  small : Fp8Kind → FloatFormat
    | .fp8 => target.fp8
    | .bf8 => target.bf8

/-- One factor of a product of `Instr.matrix`, laid out as in `MatrixForm.factor`. Binary16 and 8-bit
codes are read from the bits. Nothing is said of binary32 factors in a mode that flushes them. -/
def MatrixForm.exactFactor (form : MatrixForm) (format : FloatFormat) (args : List Reading)
    (first line k : Nat) : Exact :=
  let bit := k % form.perLane * form.itemBits
  let lane := Fin.ofNat 64 (line + form.side * (k / form.perLane))
  let register := reading args (first + bit / 32)
  match form.format with
  | .f32 => (register.exact lane).word
  | .f32Flush | .i8 => .undefined
  | .bf16 => if bit % 32 = 0 then (register.exact lane).low else (register.exact lane).high
  | .f16 | .fp8 .. => .ofCode format
      (register.bits lane >>> (bit % 32) &&& BitVec.ofNat 32 (2 ^ form.itemBits - 1)).toNat

/-- The exact value of an operation on lanes with a floating-point result. -/
def LaneOp.exact (op : LaneOp) (args : List (Word × ExactWord)) : Option Exact :=
  match op, args with
  | .fadd _, [a, b] => some (a.2.word.add b.2.word)
  | .fmul _, [a, b] => some (a.2.word.mul b.2.word)
  | .ffma _, [a, b, c] => some ((a.2.word.mul b.2.word).add c.2.word)
  | .neg _, [a] => some a.2.word.neg
  | .fop2 _ .max, [a, b] => some (exactMax (a.1, a.2.word) (b.1, b.2.word))
  | .fop2 _ .min, [a, b] => some (exactMin (a.1, a.2.word) (b.1, b.2.word))
  | .fop3 _ .max3, [a, b, c] => some (exactMax
      (F32.maxValue a.1 b.1, exactMax (a.1, a.2.word) (b.1, b.2.word)) (c.1, c.2.word))
  | .fop2 _ .ldexp, [a, b] => some (a.2.word.scale b.1.toInt)
  | .fop1 _ .cvtF32I32, [a] => some (.finite a.1.toInt)
  | .fop1 _ .cvtF32U32, [a] => some (.finite a.1.toNat)
  | .fop1 _ .cvtF32F16, [a] => some a.2.half
  | .fop1 _ .floor, [a] => some (a.2.word.integral Int.floor)
  | .fop1 _ .ceil, [a] => some (a.2.word.integral Int.ceil)
  | .fop1 _ .trunc, [a] => some (a.2.word.integral Exact.truncate)
  | .fop1 _ .rndne, [a] => some (a.2.word.integral Spec.Numerics.roundEven)
  | .divScale target, [a, d, n] =>
    some (.divScale a.1 (F32.divScale target a.1 d.1 n.1).1 a.2.word)
  -- With a flag set the instruction scales by a power of two that the device chooses.
  | .divFmas _, [flag, a, b, c] =>
    if flag.1 = 0 then some ((a.2.word.mul b.2.word).add c.2.word) else none
  | .divFixup _, [a, d, n] => some (.fixup a.2.word d.2.word n.2.word)
  | .clamp, [a] => some a.2.word.clamp
  | .approx _ op, [a] => some (.approx op a.2.word)
  | .math _ op, args => some (.math op (args.map (·.2.word)))
  | _, _ => none

/-- The exact readings of the result of an operation. -/
def Op.exact (env : Env) (op : Op) (args : List Reading) : Fin 64 → ExactWord := fun lane =>
  let bits := ExactWord.ofBits (op.eval env (args.map Reading.bits) lane)
  match op, args with
  | .lanes .select, [c, a, b] => if c.bits lane = 0 then b.exact lane else a.exact lane
  | .lanes (.vop2 (.cvtPkBf16 _)), [a, b] =>
    { bits with low := (a.exact lane).word, high := (b.exact lane).word }
  | .lanes (.fop1 _ .cvtF16F32), [a] => { bits with half := (a.exact lane).word }
  | .lanes (.bin .shl), [a, b] =>
    if b.bits lane = 16 then { bits with word := (a.exact lane).low, high := (a.exact lane).low }
    else bits
  | .lanes (.bin .and), [a, b] =>
    if b.bits lane = 0xffff0000 then
      { bits with word := (a.exact lane).high, high := (a.exact lane).high }
    else bits
  | .lanes (.vop3 .perm), [a, b, c] =>
    { bits with
      low := permHalf (a.exact lane) (b.exact lane) ((c.bits lane).extractLsb' 0 16) bits.low
      high := permHalf (a.exact lane) (b.exact lane) ((c.bits lane).extractLsb' 16 16) bits.high }
  | .lanes op, args =>
    match op.exact (args.map fun arg => (arg.bits lane, arg.exact lane)) with
    | some word => { bits with word }
    | none => bits
  | .dpp select, [low, high, a] =>
    if select.inRange lane && (maskOf (low.bits lane) (high.bits lane))[select.source lane] then
      a.exact (select.source lane)
    else bits
  | .permute select, [a] => if select.inRange lane then a.exact (select.source lane) else bits
  | .firstLane, [low, high, a] => a.exact (firstActive (maskOf (low.bits lane) (high.bits lane)))
  | .atLane k, [a] => a.exact k
  | .swapHalves, [a] => a.exact (Fin.ofNat 64 (lane.val + 32))
  | .mfma _ shape reg, args =>
    let factors := (List.range shape.depth).map fun k =>
      (MfmaShape.exactFactor shape args 0 (shape.row reg lane) k,
        MfmaShape.exactFactor shape args shape.inputRegs (lane.val % shape.side) k)
    let addend := ((reading args (2 * shape.inputRegs)).exact lane).word
    { bits with word := .dot factors addend }
  | .matrix target form reg, args =>
    let formats := factorFormats target form.format
    let factors := (List.range form.depth).map fun k =>
      (MatrixForm.exactFactor form formats.1 args 0 (form.row reg lane) k,
        MatrixForm.exactFactor form formats.2 args form.inputRegs (lane.val % form.side) k)
    let addend := ((reading args (2 * form.inputRegs)).exact lane).word
    { bits with word := .dot factors addend }
  | _, _ => bits

/-- The exact readings of a node. -/
def Graph.exact (env : Env) (G : Graph) (id : Id) : Fin 64 → ExactWord :=
  match G.get id with
  | none => fun _ => .ofBits 0
  | some node => node.op.exact env (node.args.map fun arg =>
      if _ : arg < id then ⟨G.value env arg, G.exact env arg⟩ else ⟨fun _ => 0, fun _ => .ofBits 0⟩)
termination_by id

/-- The exact readings of a tree, given both readings of the nodes it refers to. -/
def Term.exact (env : Env) (bits : Id → LaneWord) (refs : Id → Fin 64 → ExactWord) :
    Term → Fin 64 → ExactWord
  | .ref id => refs id
  | .app0 op => op.exact env []
  | .app1 op a => op.exact env [⟨a.eval env bits, a.exact env bits refs⟩]
  | .app2 op a b =>
    op.exact env [⟨a.eval env bits, a.exact env bits refs⟩, ⟨b.eval env bits, b.exact env bits refs⟩]
  | .app3 op a b c =>
    op.exact env [⟨a.eval env bits, a.exact env bits refs⟩, ⟨b.eval env bits, b.exact env bits refs⟩,
      ⟨c.eval env bits, c.exact env bits refs⟩]
  | .app4 op a b c d =>
    op.exact env [⟨a.eval env bits, a.exact env bits refs⟩, ⟨b.eval env bits, b.exact env bits refs⟩,
      ⟨c.eval env bits, c.exact env bits refs⟩, ⟨d.eval env bits, d.exact env bits refs⟩]

end

end AMDGPU.Symbolic
