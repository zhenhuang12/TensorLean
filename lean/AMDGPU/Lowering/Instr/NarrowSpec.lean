import AMDGPU.Lowering.Instr.DivideSpec
import AMDGPU.Lowering.Instr.FieldRowsSpec

/-!
The integer instructions on 8 and 16 bits, the narrow types of the constructors in `PtxSem`. Each operand is
first extended to a word by `v_bfe_i32` or `v_bfe_u32`, and then the code for 32 bits runs. The low bits of
its result are the narrow result. `NarrowCodeExpected` gives the registers for any 32-bit code, and
`NarrowValueExpected` compares the values of the two widths.

`div` and `rem` are in `DivideExpected`.
-/

namespace AMDGPU.Lowering.Rows

/-- How an operand is read: as a word, or as the low `bits` bits of one. -/
inductive Extend | whole | low (signed : Bool)
  deriving DecidableEq, Repr

/-- The word that represents an operand of `bits` bits. -/
def Extend.value (bits : Nat) : Extend → Nat → Nat
  | .whole, word => word
  | .low signed, word => (readBits signed bits word % 2 ^ 32).toNat

def Extend.instr (bits : Nat) : Extend → Nat → VSrc → Instr
  | .whole, dst, source => .vop1 .mov dst source
  | .low signed, dst, source =>
    .vop3 (if signed then .bfeI32 else .bfeU32) dst source (.scalar (.lit 0)) (.scalar (.lit (BitVec.ofNat 32 bits)))

/-- One extended operand per register from `first`. -/
def extendAll (bits : Nat) : Nat → List (Extend × VSrc) → List Instr
  | _, [] => []
  | first, (extend, source) :: rest => extend.instr bits first source :: extendAll bits (first + 1) rest

/-- Code for words runs on the extended operands. The results are those of `Implements` for these operands. -/
def NarrowCodeExpected : Prop :=
  ∀ (bits : Nat) (code : Code) (operands : List (Extend × VSrc)) (outputs : List RegWidth)
    (result : List Nat → List Bool → Option (List Nat × List Bool)) (first : Nat) (place : Placement) (r : Regs),
    bits = 8 ∨ bits = 16 → Implements code (List.replicate operands.length .w32) 0 outputs result →
    place.Fits code → place.sources = (List.range operands.length).map (fun k => .vgpr (first + k)) →
    place.predicates = [] → place.masks.length = code.masks.length →
    (∀ index : Nat, VSrc.vgpr index ∈ operands.map Prod.snd → index < first ∨ first + operands.length ≤ index) →
    (place.dst + code.words.length ≤ first ∨ first + operands.length ≤ place.dst) →
    ∃ (r' : Regs) (words : Fin 64 → List Word) (masks : Fin 64 → List Bool),
      Run (extendAll bits first operands ++ place.instrs code) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ expected,
        result (operands.map fun operand => operand.1.value bits (r.vsrc lane operand.2).toNat) [] = some expected →
        values outputs (words lane) = expected.1 ∧ masks lane = expected.2) ∧
      (∀ index < code.words.length, Writes r r' (place.dst + index) fun lane => (words lane).getD index 0) ∧
      (∀ (index low : Nat), place.masks[index]? = some low → ∀ lane : Fin 64,
        r'.mask low lane = if r.exec[lane] then (masks lane).getD index false else r.mask low lane) ∧
      Keeps r r' ((List.range operands.length).map (first + ·) ++ place.vregs code) (place.sregs code)

/-! ### The narrow results -/

/-- The value of a binary operation of `bits` bits before it wraps, as `PtxSem` defines it. -/
def Binary.at (op : Binary) (bits : Nat) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mulLo => x * y
  | .mulHi => x * y / 2 ^ bits
  | .min => Min.min x y
  | .max => Max.max x y
  | .maxRelu => Max.max (Max.max x y) 0
  | .and => ((x % 2 ^ bits).toNat &&& (y % 2 ^ bits).toNat : Nat)
  | .or => ((x % 2 ^ bits).toNat ||| (y % 2 ^ bits).toNat : Nat)
  | .xor => ((x % 2 ^ bits).toNat ^^^ (y % 2 ^ bits).toNat : Nat)

/-- `fieldValue` for `bits` bits. -/
def fieldAt (signed : Bool) (bits a position length : Nat) : Int :=
  let count := min length (bits - position)
  let sign := signed ∧ length ≠ 0 ∧ a.testBit (min (position + length - 1) (bits - 1))
  ((a / 2 ^ position % 2 ^ count : Nat) : Int) - (if sign then 2 ^ count else 0)

/-- The bits that differ from the sign, as `bfind` counts them. -/
def differing (signed : Bool) (bits a : Nat) : Nat := if signed ∧ a.testBit (bits - 1) then 2 ^ bits - 1 - a else a

/-- `a`, `b` and `c` are register values, of which PTX reads the low `bits` bits. `wide` is the word that the
code for 32 bits gets. Where the code gives a word `z`, PTX gives `z % 2 ^ bits`.

The high half of a product is `v_mul_lo_u32`, whose result `v_lshrrev_b32` moves down by `bits`. `brev` also
ends with a shift, `clz` with a subtraction of `32 - bits`. `bfind.shiftamt` is `bits - 1` less the result of
`bfind` where that is not -1. The carry of `add.cc` is a comparison of the sum with `2 ^ bits`. -/
def NarrowValueExpected : Prop :=
  ∀ (bits a b c amount length : Nat), bits = 8 ∨ bits = 16 → a < 2 ^ 32 → b < 2 ^ 32 → c < 2 ^ 32 →
    let wide (signed : Bool) (word : Nat) := (Extend.low signed).value bits word
    let read (signed : Bool) (word : Nat) := IntType.read ⟨signed, .w32⟩ (wide signed word)
    let low (z : Int) : Int := (RegWidth.wrap .w32 z : Int) % 2 ^ bits
    let narrow (word : Nat) := word % 2 ^ bits
    (∀ signed : Bool, read signed a = readBits signed bits a) ∧
    (∀ (op : Binary) (signed : Bool), op ≠ .mulHi →
      low (op.eval ⟨signed, .w32⟩ (read signed a) (read signed b)) =
        op.at bits (readBits signed bits a) (readBits signed bits b) % 2 ^ bits) ∧
    (∀ signed : Bool, (RegWidth.wrap .w32 (read signed a * read signed b) / 2 ^ bits : Nat) % (2 ^ bits : Int) =
      Binary.mulHi.at bits (readBits signed bits a) (readBits signed bits b) % 2 ^ bits) ∧
    (∀ signed : Bool, low (-(wide signed a : Int)) = -(narrow a : Int) % 2 ^ bits ∧
      low |read signed a| = |readBits signed bits a| % 2 ^ bits ∧
      low (-(wide signed a : Int) - 1) = (-(narrow a : Int) - 1) % 2 ^ bits) ∧
    low ((wide false a : Int) * 2 ^ min amount 32) = (narrow a : Int) * 2 ^ min amount bits % 2 ^ bits ∧
    (∀ signed : Bool, low (read signed a / 2 ^ min amount 32) = readBits signed bits a / 2 ^ min amount bits % 2 ^ bits) ∧
    low ((wide false a : Int) * wide false b + wide false c) = ((narrow a : Int) * narrow b + narrow c) % 2 ^ bits ∧
    (∀ signed : Bool, low (fieldValue ⟨signed, .w32⟩ (wide signed a) amount length) =
      fieldAt signed bits (narrow a) amount length % 2 ^ bits) ∧
    (∀ i < bits, (ofBits 32 fun i => if amount ≤ i ∧ i < amount + length then (wide false a).testBit (i - amount)
        else (wide false b).testBit i).testBit i =
      if amount ≤ i ∧ i < amount + length then (narrow a).testBit (i - amount) else (narrow b).testBit i) ∧
    onesBelow 32 (wide false a) = onesBelow bits (narrow a) ∧
    (∀ word : Word, word.toNat = wide false a → ∀ i, ((VOp2.lshrrev.eval (BitVec.ofNat 32 (32 - bits))
        (VOp1.bfrev.eval word)).toNat).testBit i = (decide (i < bits) && (narrow a).testBit (bits - 1 - i))) ∧
    (if wide false a = 0 then 32 else 32 - 1 - (wide false a).log2) - (32 - bits) =
      (if narrow a = 0 then bits else bits - 1 - (narrow a).log2) ∧
    (∀ signed : Bool, differing signed 32 (wide signed a) = differing signed bits (narrow a)) ∧
    (∀ flag : Bool, let sum := wide false a + wide false b + flag.toNat
      sum < 2 ^ 32 ∧ sum = narrow a + narrow b + flag.toNat) ∧
    (wide false a = narrow a)

/-- `mul.wide` and `mad.wide` of 8 and 16 bits: the whole product fits in the word. -/
def NarrowProductExpected : Prop :=
  ∀ (bits a b c : Nat) (signed : Bool), bits = 8 ∨ bits = 16 →
    let read (word : Nat) := IntType.read ⟨signed, .w32⟩ ((Extend.low signed).value bits word)
    (RegWidth.wrap .w32 (read a * read b + c) : Int) % 2 ^ (2 * bits) =
      (readBits signed bits a * readBits signed bits b + c) % 2 ^ (2 * bits)

/-! ### `add`, `sub`, `mul.lo`, `mul.hi`, `min`, `max`, `max.relu`, `and`, `or` and `xor` -/

/-- The code on extended operands. `mul.hi` moves the product down by the width, any other operation is its code for 32
bits. -/
def Binary.narrowCode (op : Binary) (signed : Bool) (bits : Nat) : Code :=
  match op with
  | .mulHi => { steps := [.op2 .mulLoU32 (.src 0) (.src 1), .op2 .lshrrev (.lit (BitVec.ofNat 32 bits)) (.tmp 0)], words := [.tmp 1] }
  | _ => op.code ⟨signed, .w32⟩

def narrowBinary (op : Binary) (signed : Bool) (bits dst : Nat) (a b : VSrc) (temp p : Nat) : List Instr :=
  let place : Placement :=
    { sources := [.vgpr temp, .vgpr (temp + 1)], predicates := [], dst, masks := [], temp := temp + 2, maskTemp := p }
  extendAll bits temp [(.low signed, a), (.low signed, b)] ++ place.instrs (op.narrowCode signed bits)

/-- The whole row for the types of 8 and 16 bits. The low bits of the result register are the PTX result. Four temporaries
start at `temp`. -/
def NarrowBinaryExpected : Prop :=
  ∀ (op : Binary) (signed : Bool) (bits dst : Nat) (a b : VSrc) (temp p : Nat) (r : Regs), bits = 8 ∨ bits = 16 →
    p + 2 ≤ execReg → (dst < temp ∨ temp + 4 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a, b] → index < temp ∨ temp + 2 ≤ index) →
    ∃ (r' : Regs) (value : Fin 64 → Word), Run (narrowBinary op signed bits dst a b temp p) r r' ∧ Writes r r' dst value ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        ((value lane).toNat : Int) % 2 ^ bits =
          op.at bits (readBits signed bits (r.vsrc lane a).toNat) (readBits signed bits (r.vsrc lane b).toNat) % 2 ^ bits) ∧
      Keeps r r' (dst :: (List.range 4).map (temp + ·)) [p, p + 1]

end AMDGPU.Lowering.Rows
