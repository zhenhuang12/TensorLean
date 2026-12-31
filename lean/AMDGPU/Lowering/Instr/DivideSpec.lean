import AMDGPU.Lowering.Instr.StraightSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-!
`div` and `rem` on integers of 8 to 128 bits. The ISA has no integer division. The code divides the
magnitudes by shift and subtract, one bit of the quotient per turn, and restores the signs at the end.
A value takes `k` consecutive words, the low word first.
-/

namespace AMDGPU.Lowering.Rows

/-- The value of consecutive words of a lane. -/
def number (r : Regs) (lane : Fin 64) (first : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (r.vgpr first)[lane].toNat + 2 ^ 32 * number r lane (first + 1) k

/-- The value of operand words. -/
def sourceNumber (r : Regs) (lane : Fin 64) : List VSrc → Nat
  | [] => 0
  | source :: rest => (r.vsrc lane source).toNat + 2 ^ 32 * sourceNumber r lane rest

/-- A number in registers, or zero. -/
def numberWord : Option Nat → VSrc
  | some first => .vgpr first
  | none => .scalar (.lit 0)

/-- `dst := a + b + carry`, or `dst := a - b - carry`. The pair `carry` is also the carry out. -/
def carryChain (subtract : Bool) (carry : Nat) : Nat → Option Nat → Option Nat → Nat → List Instr
  | _, _, _, 0 => []
  | dst, a, b, k + 1 =>
    .addCarry subtract dst carry (numberWord a) (numberWord b) (some carry) ::
      carryChain subtract carry (dst + 1) (a.map (· + 1)) (b.map (· + 1)) k

/-- `dst := if mask then yes else no`. -/
def chooseWords (mask : Nat) : Nat → Nat → Nat → Nat → List Instr
  | _, _, _, 0 => []
  | dst, no, yes, k + 1 =>
    .vcndmask dst (.vgpr no) (.vgpr yes) mask :: chooseWords mask (dst + 1) (no + 1) (yes + 1) k

def copyWords : Nat → List VSrc → List Instr
  | _, [] => []
  | dst, source :: rest => .vop1 .mov dst source :: copyWords (dst + 1) rest

/-- Negate `x` in the lanes of `mask`. -/
def negateWhere (mask x temp carry k : Nat) : List Instr :=
  .smov64 carry (.lit 0) :: carryChain true carry temp none (some x) k ++ chooseWords mask x x temp k

/-- `4 k` VGPRs from `v` hold the dividend, which the quotient replaces, the remainder, the divisor and a
difference. Ten SGPRs from `s` hold a carry, a borrow, the two signs and the number of turns left. -/
structure DivideRegs where
  k : Nat
  v : Nat
  s : Nat

namespace DivideRegs

variable (t : DivideRegs)

def value : Nat := t.v
def rest : Nat := t.v + t.k
def divisor : Nat := t.v + 2 * t.k
def difference : Nat := t.v + 3 * t.k
def carry : Nat := t.s
def borrow : Nat := t.s + 2
def signA : Nat := t.s + 4
def signB : Nat := t.s + 6
def turns : Nat := t.s + 8

def vregs : List Nat := (List.range (4 * t.k)).map (t.v + ·)
def sregs : List Nat := (List.range 10).map (t.s + ·)

/-- An operand of less than 32 bits is extended first. -/
def extend (signed : Bool) (bits x : Nat) : List Instr :=
  if bits < 32 then
    [.vop3 (if signed then .bfeI32 else .bfeU32) x (.vgpr x) (.scalar (.lit 0)) (.scalar (.lit (BitVec.ofNat 32 bits)))]
  else []

/-- Magnitudes and signs. An unsigned comparison with 0 gives no sign. -/
def start (signed : Bool) (bits : Nat) (a b : List VSrc) : List Instr :=
  let negative (mask x : Nat) : Instr :=
    .vcmp (if signed then .i32 .lt else .u32 .lt) mask (.vgpr (x + (t.k - 1))) (.scalar (.lit 0))
  copyWords t.value a ++ copyWords t.divisor b ++
    copyWords t.rest (List.replicate t.k (.scalar (.lit 0))) ++
    extend signed bits t.value ++ extend signed bits t.divisor ++
    [negative t.signA t.value, negative t.signB t.divisor] ++
    negateWhere t.signA t.value t.difference t.carry t.k ++
    negateWhere t.signB t.divisor t.difference t.carry t.k ++
    [.smov t.turns (.lit (BitVec.ofNat 32 (32 * t.k)))]

/-- Shift the next bit of the dividend into the remainder. If the divisor fits, subtract it and set the
lowest bit of the quotient. -/
def turn : List Instr :=
  .smov64 t.carry (.lit 0) :: carryChain false t.carry t.value (some t.value) (some t.value) t.k ++
    carryChain false t.carry t.rest (some t.rest) (some t.rest) t.k ++
    .smov64 t.borrow (.lit 0) :: carryChain true t.borrow t.difference (some t.rest) (some t.divisor) t.k ++
    [.sop64 .andn2 t.borrow (.reg t.borrow) (.reg t.carry), .sop64 .andn2 t.carry (.reg execReg) (.reg t.borrow)] ++
    chooseWords t.borrow t.rest t.difference t.rest t.k ++
    carryChain false t.carry t.value (some t.value) none t.k ++
    [.sop2 .subI32 t.turns (.reg t.turns) (.lit 1), .scmp .lgU32 (.reg t.turns) (.lit 0)]

/-- The quotient is negative where the signs differ, the remainder where the dividend is. -/
def finish (remainder : Bool) (dst : Nat) : List Instr :=
  let result := if remainder then t.rest else t.value
  .sop64 .xor t.signB (.reg t.signA) (.reg t.signB) ::
    negateWhere (if remainder then t.signA else t.signB) result t.difference t.carry t.k ++
    copyWords dst ((List.range t.k).map fun j => .vgpr (result + j))

end DivideRegs

/-- A value of `bits` bits, read by type. -/
def readBits (signed : Bool) (bits value : Nat) : Int :=
  let low := value % 2 ^ bits
  if signed ∧ 2 ^ (bits - 1) ≤ low then (low : Int) - 2 ^ bits else low

/-- `div` and `rem` round toward zero. PTX leaves division by zero and the signed `MIN / -1` undefined. The
bits of a register above the type are unspecified. The operands may be the destination, in any overlap. -/
def DivideExpected : Prop :=
  ∀ (program : Program) (target : Target) (signed remainder : Bool) (bits : Nat) (t : DivideRegs)
    (begin_ top bottom stop dst : Nat) (a b : List VSrc),
    (bits, t.k) ∈ [(8, 1), (16, 1), (32, 1), (64, 2), (128, 4)] → a.length = t.k → b.length = t.k →
    t.s + 10 ≤ execReg → (dst + t.k ≤ t.v ∨ t.v + 4 * t.k ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ a ++ b → index ∉ t.vregs) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ a ++ b → index ∉ t.sregs) →
    PlacedAt program begin_ (padded target (t.start signed bits a b) ++ idle Instr.maxStates) top →
    LoopAt program top (idle Instr.maxStates ++ padded target t.turn ++ idle Instr.maxStates) bottom →
    PlacedAt program bottom (idle Instr.maxStates ++ padded target (t.finish remainder dst)) stop →
    ∀ w : Wave, w.status = .running → w.pc = begin_ →
      ∃ (list : List Instr) (r' : Regs), Walk program w list { w with regs := r', pc := stop } ∧
        Instr.wellSpaced target list = true ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = true →
          let x := readBits signed bits (sourceNumber w.regs lane a)
          let y := readBits signed bits (sourceNumber w.regs lane b)
          ¬(y = 0 ∨ signed = true ∧ x = -2 ^ (bits - 1) ∧ y = -1) →
          (number r' lane dst t.k % 2 ^ bits : Nat) = (if remainder then x.tmod y else x.tdiv y) % 2 ^ bits) ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = false → ∀ j < t.k,
          (r'.vgpr (dst + j))[lane] = (w.regs.vgpr (dst + j))[lane]) ∧
        Keeps w.regs r' ((List.range t.k).map (dst + ·) ++ t.vregs) t.sregs

end AMDGPU.Lowering.Rows
