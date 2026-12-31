import AMDGPU.Lowering.Instr.Sequence

/-!
Straight-line code for one PTX instruction, and what it means that such code implements a PTX result.
A PTX thread is a lane. A register of 64 or 128 bits takes consecutive VGPRs, the low word first. A
16-bit register is the low half of a VGPR whose high half is unspecified. A PTX predicate is one bit
of an SGPR pair.

Each step puts its results in fresh temporaries, and the destination is written last. The operands may
therefore be the destination registers in any order.
-/

namespace AMDGPU.Lowering.Rows

/-- A word operand of a step: a source word of the PTX instruction, an earlier result, or a constant. -/
inductive Arg | src (index : Nat) | tmp (index : Nat) | lit (value : Word)

/-- A mask operand: a source predicate or an earlier result. -/
inductive MaskArg | src (index : Nat) | tmp (index : Nat)

inductive Step where
  | op1 (op : VOp1) (a : Arg)
  | op2 (op : VOp2) (a b : Arg)
  | op3 (op : VOp3) (a b c : Arg)
  /-- `v_cndmask_b32`: `yes` where the mask is set. -/
  | select (no yes : Arg) (mask : MaskArg)
  /-- A 64-bit shift of the temporaries `value` and `value + 1`. -/
  | shift (op : VShift64) (amount : Arg) (value : Nat)
  | cmp (op : VCmp) (a b : Arg)
  /-- `v_add_co_u32` and its relatives. -/
  | carry (subtract : Bool) (a b : Arg) (carryIn : Option MaskArg)
  | mask (op : SOp64) (a b : MaskArg)
  | maskAnd (a b : MaskArg)

def Step.words : Step → Nat
  | .op1 .. | .op2 .. | .op3 .. | .select .. | .carry .. => 1
  | .shift .. => 2
  | .cmp .. | .mask .. | .maskAnd .. => 0

def Step.masks : Step → Nat
  | .cmp .. | .carry .. | .mask .. | .maskAnd .. => 1
  | _ => 0

/-- Steps, the words of the result, and the temporary masks that become result predicates. -/
structure Code where
  steps : List Step
  words : List Arg := []
  masks : List Nat := []

def Code.temps (code : Code) : Nat := (code.steps.map Step.words).sum
def Code.maskTemps (code : Code) : Nat := (code.steps.map Step.masks).sum

/-- The temporaries leave most of the 256 VGPRs and of the 102 SGPRs of a wave for operands and results, so
the placements below exist. -/
def Code.Allocatable (code : Code) : Prop := code.temps ≤ 128 ∧ 2 * code.maskTemps + 2 ≤ 64

/-- Where the operands, results and temporaries of a code are. -/
structure Placement where
  sources : List VSrc
  predicates : List Nat
  /-- The first result register. -/
  dst : Nat
  /-- The SGPR pairs of the result predicates. -/
  masks : List Nat
  /-- The first temporary VGPR, and the first temporary SGPR pair. -/
  temp : Nat
  maskTemp : Nat

namespace Placement

variable (place : Placement)

def arg : Arg → VSrc
  | .src index => place.sources.getD index (.scalar (.lit 0))
  | .tmp index => .vgpr (place.temp + index)
  | .lit value => .scalar (.lit value)

def maskArg : MaskArg → Nat
  | .src index => place.predicates.getD index 0
  | .tmp index => place.maskTemp + 2 * index

/-- The instruction of a step whose results start at temporaries `word` and `mask`. -/
def emit (word mask : Nat) : Step → Instr
  | .op1 op a => .vop1 op (place.temp + word) (place.arg a)
  | .op2 op a b => .vop2 op (place.temp + word) (place.arg a) (place.arg b)
  | .op3 op a b c => .vop3 op (place.temp + word) (place.arg a) (place.arg b) (place.arg c)
  | .select no yes m => .vcndmask (place.temp + word) (place.arg no) (place.arg yes) (place.maskArg m)
  | .shift op amount value =>
    .shift64 op (place.temp + word) (place.arg amount) (.vgpr (place.temp + value))
  | .cmp op a b => .vcmp op (place.maskTemp + 2 * mask) (place.arg a) (place.arg b)
  | .carry subtract a b carryIn =>
    .addCarry subtract (place.temp + word) (place.maskTemp + 2 * mask) (place.arg a) (place.arg b)
      (carryIn.map place.maskArg)
  | .mask op a b =>
    .sop64 op (place.maskTemp + 2 * mask) (.reg (place.maskArg a)) (.reg (place.maskArg b))
  | .maskAnd a b =>
    .sand64 (place.maskTemp + 2 * mask) (.reg (place.maskArg a)) (.reg (place.maskArg b))

def emitAll (word mask : Nat) : List Step → List Instr
  | [] => []
  | step :: rest =>
    place.emit word mask step :: emitAll (word + step.words) (mask + step.masks) rest

/-- One `v_mov_b32` per result word. -/
def writeWords (dst : Nat) : List Arg → List Instr
  | [] => []
  | word :: rest => .vop1 .mov dst (place.arg word) :: writeWords (dst + 1) rest

/-- Replace the bits of the active lanes in the pair `dst`. The other bits stay, so predicates survive
divergent control flow. `scratch` is a temporary pair. -/
def writeMask (scratch dst mask : Nat) : List Instr :=
  [.sand64 scratch (.reg mask) (.reg execReg),
   .sop64 .andn2 dst (.reg dst) (.reg execReg),
   .sop64 .or dst (.reg dst) (.reg scratch)]

def writeMasks (scratch : Nat) : List (Nat × Nat) → List Instr
  | [] => []
  | (dst, mask) :: rest =>
    writeMask scratch dst (place.maskTemp + 2 * mask) ++ writeMasks scratch rest

def instrs (code : Code) : List Instr :=
  place.emitAll 0 0 code.steps ++ place.writeWords place.dst code.words ++
    place.writeMasks (place.maskTemp + 2 * code.maskTemps) (place.masks.zip code.masks)

/-- The temporaries hold neither an operand nor a result, and no mask overlaps `EXEC`. Operands and
results may overlap each other freely. Result predicates are separate pairs. -/
structure Fits (code : Code) : Prop where
  source : ∀ index : Nat, VSrc.vgpr index ∈ place.sources →
    index < place.temp ∨ place.temp + code.temps ≤ index
  scalar : ∀ index : Nat, VSrc.scalar (.reg index) ∈ place.sources →
    index < place.maskTemp ∨ place.maskTemp + 2 * code.maskTemps + 2 ≤ index
  predicate : ∀ low ∈ place.predicates,
    low + 1 < place.maskTemp ∨ place.maskTemp + 2 * code.maskTemps + 2 ≤ low
  result : place.dst + code.words.length ≤ place.temp ∨ place.temp + code.temps ≤ place.dst
  masks : ∀ low ∈ place.masks, low + 1 < execReg ∧
    (low + 1 < place.maskTemp ∨ place.maskTemp + 2 * code.maskTemps + 2 ≤ low)
  apart : place.masks.Pairwise fun a b => a + 1 < b ∨ b + 1 < a
  exec : place.maskTemp + 2 * code.maskTemps + 2 ≤ execReg

/-- The VGPRs and SGPRs that may change. -/
def vregs (code : Code) : List Nat :=
  (List.range code.words.length).map (place.dst + ·) ++
    (List.range code.temps).map (place.temp + ·)

def sregs (code : Code) : List Nat :=
  place.masks.flatMap (fun low => [low, low + 1]) ++
    (List.range (2 * code.maskTemps + 2)).map (place.maskTemp + ·)

end Placement

/-- Widths of the integer types that the PTX ISA gives these instructions. -/
inductive RegWidth | w16 | w32 | w64
  deriving DecidableEq, Repr

def RegWidth.bits : RegWidth → Nat | .w16 => 16 | .w32 => 32 | .w64 => 64

/-- VGPRs of a register. -/
def RegWidth.regs : RegWidth → Nat | .w16 | .w32 => 1 | .w64 => 2

/-- The unsigned value of a register, given its words. -/
def RegWidth.value (width : RegWidth) (words : List Word) : Nat :=
  match width with
  | .w16 => (words.getD 0 0).toNat % 2 ^ 16
  | .w32 => (words.getD 0 0).toNat
  | .w64 => (words.getD 0 0).toNat + 2 ^ 32 * (words.getD 1 0).toNat

/-- The values of consecutive registers. -/
def values : List RegWidth → List Word → List Nat
  | [], _ => []
  | width :: rest, words => width.value words :: values rest (words.drop width.regs)

def regCount (widths : List RegWidth) : Nat := (widths.map RegWidth.regs).sum

/-- An instruction type: a width, and whether its integers are signed. -/
structure IntType where
  signed : Bool
  width : RegWidth
  deriving DecidableEq, Repr

/-- The signed reading of an unsigned value. -/
def RegWidth.toSigned (width : RegWidth) (value : Nat) : Int :=
  if 2 ^ (width.bits - 1) ≤ value then (value : Int) - 2 ^ width.bits else value

/-- An operand read by type. -/
def IntType.read (type : IntType) (value : Nat) : Int :=
  if type.signed then type.width.toSigned value else value

/-- An integer reduced to the width of a register. -/
def RegWidth.wrap (width : RegWidth) (value : Int) : Nat := (value % 2 ^ width.bits).toNat

/-- `code` implements a PTX instruction with operands of the widths `inputs`, `predicates` predicate
operands, and the given results. `result` gets the unsigned operand values of a lane, and gives the
unsigned results and the result predicates. It is `none` where PTX leaves the instruction undefined.

Active lanes get the results. Inactive lanes keep the destination registers and their predicate bits.
Nothing else changes but the temporaries and `SCC`, which PTX does not have. -/
def Implements (code : Code) (inputs : List RegWidth) (predicates : Nat) (outputs : List RegWidth)
    (result : List Nat → List Bool → Option (List Nat × List Bool)) : Prop :=
  code.words.length = regCount outputs ∧ code.Allocatable ∧
  ∀ (place : Placement) (r : Regs), place.Fits code → place.sources.length = regCount inputs →
    place.predicates.length = predicates → place.masks.length = code.masks.length →
    ∃ (r' : Regs) (words : Fin 64 → List Word) (masks : Fin 64 → List Bool),
      Run (place.instrs code) r r' ∧
      (∀ lane : Fin 64, ∀ expected,
        result (values inputs (place.sources.map (r.vsrc lane)))
          (place.predicates.map (r.mask · lane)) = some expected →
        values outputs (words lane) = expected.1 ∧ masks lane = expected.2) ∧
      (∀ index < code.words.length,
        Writes r r' (place.dst + index) fun lane => (words lane).getD index 0) ∧
      (∀ (index low : Nat), place.masks[index]? = some low → ∀ lane : Fin 64,
        r'.mask low lane = if r.exec[lane] then (masks lane).getD index false else r.mask low lane) ∧
      Keeps r r' (place.vregs code) (place.sregs code)

end AMDGPU.Lowering.Rows
