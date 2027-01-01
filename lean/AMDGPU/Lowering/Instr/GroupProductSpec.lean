import AMDGPU.Lowering.Instr.WarpProductSpec
import AMDGPU.Lowering.Instr.TensorRowSpec
import AMDGPU.Semantics.FloatOpsSpec

/-!
`wgmma.mma_async` as a whole row, for every pair of element types, factors in shared memory in every layout of a
descriptor, and a first factor in registers.

A PTX warpgroup has 128 threads, which are two waves. Each warp has 16 rows of the result. A wave therefore computes the
rows of its own two warps, and no lane needs a register of the other wave. For each warp and 16 columns the code loads
the factors, converts them to the format of a 16x16 matrix instruction and runs one for every `depth` products.

PTX lets the product read its factors at any time between the instruction and the wait. The code reads them where the
instruction is, and the accumulators are ready at its end.

No instruction multiplies unsigned bytes. The code takes an unsigned byte `x` as the sum of `x / 2`, `x / 2` and `x % 2`,
which are signed bytes, and adds the products of all parts. Both targets multiply FP8 in the formats of `Target.fp8` and
`Target.bf8`. Those of gfx942 are not the formats of PTX, so the code converts the factors to binary16, which is exact.
-/

namespace AMDGPU.Lowering.Rows

/-- The element types of the factors. -/
inductive FactorType | f16 | bf16 | tf32 | e4m3 | e5m2 | s8 | u8
  deriving DecidableEq, Repr

namespace FactorType

def bytes : FactorType → Nat
  | .f16 | .bf16 => 2
  | .tf32 => 4
  | .e4m3 | .e5m2 | .s8 | .u8 => 1

def isInteger : FactorType → Bool
  | .s8 | .u8 => true
  | _ => false

/-- The formats of PTX. Integers have none. -/
def format : FactorType → Spec.Numerics.FloatFormat
  | .f16 => .fp16
  | .bf16 => .bf16
  | .e4m3 => .e4m3fn
  | .e5m2 => .e5m2
  | _ => .fp32

/-- The integer that a byte stands for. -/
def integer (type : FactorType) (code : Word) : Int :=
  if type = .s8 ∧ 128 ≤ code.toNat then (code.toNat : Int) - 256 else code.toNat

end FactorType

/-! ### Shared memory layouts -/

/-- A descriptor (PTX ISA, 9.7.17.5.1.2.2) in two words. Mode 0 has no swizzle, modes 1, 2 and 3 swizzle 128, 64 and
32 bytes. -/
structure Descriptor where
  low : Word
  high : Word

namespace Descriptor

variable (d : Descriptor)

def start : Nat := d.low.toNat % 2 ^ 14 * 16
def leading : Nat := d.low.toNat / 2 ^ 16 % 2 ^ 14 * 16
def stride : Nat := d.high.toNat % 2 ^ 14 * 16
def mode : Nat := d.high.toNat / 2 ^ 30

/-- The bytes of a line. -/
def line : Nat := match d.mode with | 1 => 128 | 2 => 64 | 3 => 32 | _ => 16

/-- The offset of element `(mn, k)` of `size` bytes before the swizzle (PTX ISA, 9.7.17.5.1.2.1.3). -/
def offset (kMajor : Bool) (size mn k : Nat) : Nat :=
  match kMajor, decide (d.mode = 0) with
  | true, true => mn % 8 * 16 + mn / 8 * d.stride + k * size / 16 * d.leading + k * size % 16
  | true, false => mn % 8 * d.line + mn / 8 * d.stride + k * size
  | false, true => mn * size % 16 + mn * size / 16 * d.stride + k % 8 * 16 + k / 8 * d.leading
  | false, false => mn * size % d.line + mn * size / d.line * d.leading + k % 8 * d.line + k / 8 * d.stride

/-- Address bits 4 to 6 are combined with the bits from 7 on, as many as the mode says. -/
def swizzle (address : Nat) : Nat :=
  let bits := match d.mode with | 1 => 7 | 2 => 3 | 3 => 1 | _ => 0
  address ^^^ ((address >>> 7 &&& bits) <<< 4)

def address (kMajor : Bool) (size mn k : Nat) : Nat := d.swizzle (d.start + d.offset kMajor size mn k)

end Descriptor

/-- Row and column of accumulator `item` of thread `thread` of the warpgroup (PTX ISA, 9.7.17.5.1.1). -/
def groupPlace (thread item : Nat) : Nat × Nat :=
  (16 * (thread / 32) + thread % 32 / 4 + 8 * (item / 2 % 2), 8 * (item / 4) + 2 * (thread % 4) + item % 2)

/-- Thread, register and part of a register that hold element `(row, k)` of a first factor in registers, with `parts`
elements to a register and `count` columns. -/
def groupSource (parts count row k : Nat) : Nat × Nat × Nat :=
  let column := k % (count / 2)
  (32 * (row / 16) + 4 * (row % 8) + column / parts, 2 * (k / (count / 2)) + row % 16 / 8, column % parts)

/-! ### The code -/

/-- Where a factor is. `none` stands for the descriptor in the registers `low` and `high`. -/
inductive FactorPlace
  | memory (low high : VSrc) (kMajor : Bool)
  | registers (regs : Nat → Nat)

/-- `a` and `b` are the types of the factors, `depth` is the `K` of the shape. `scale` is the pair of the predicate
`scale-d`. `upper` says that the wave has the threads 64 to 127 of the warpgroup. The accumulators are the registers
`dst item` for `item < count`, half as many as the shape has columns. The code uses 44 VGPRs from `v` and 12 SGPRs from
`s`. -/
structure GroupProduct where
  target : Target
  a : FactorType
  b : FactorType
  depth : Nat
  placeA : FactorPlace
  lowB : VSrc
  highB : VSrc
  kMajorB : Bool
  scale : Nat
  negateA : Bool
  negateB : Bool
  upper : Bool
  count : Nat
  dst : Nat → Nat
  v : Nat
  s : Nat

/-- A signed byte that the matrix instruction gets for a byte of a factor. -/
inductive BytePart | whole | half | bit
  deriving DecidableEq, Repr

/-- The parts of all bytes of a word. -/
def BytePart.ofWord : BytePart → Word → Word
  | .whole, word => word
  | .half, word => word >>> 1 &&& 0x7f7f7f7f
  | .bit, word => word &&& 0x01010101

def FactorType.parts : FactorType → List BytePart
  | .u8 => [.half, .half, .bit]
  | _ => [.whole]

/-- Binary16 codes of the codes of E4M3. A normal one gets another exponent bias. The table has the upper bytes of the
codes for 0 to 7 times `2 ^ (-9)`. -/
def e4m3Half (code : Word) : Word :=
  let magnitude := 0x7f &&& code
  (0x80 &&& code) <<< 8 ||| if magnitude.toNat < 8 then AMDGPU.perm 0x23222120 0x1e1c1800 (magnitude <<< 8 ||| 0x0c0c000c)
    else (magnitude + 64) <<< 7

namespace GroupProduct

variable (p : GroupProduct)

/-- The format of the matrix instructions. Factors of different formats meet in binary32. -/
def form : MatrixForm :=
  { format := if p.a.isInteger then .i8
      else if p.a = .bf16 ∧ p.b = .bf16 then .bf16
      else if p.a ∈ [.f16, .e4m3, .e5m2] ∧ p.b ∈ [.f16, .e4m3, .e5m2] then .f16
      else .f32
    large := false }

/-- The code of an element in the format of the instruction. Zero stays zero. -/
def convert (type : FactorType) (negate : Bool) (code : Word) : Word :=
  let half := match type with
    | .e4m3 => e4m3Half code
    | .e5m2 => code <<< 8
    | _ => code
  let wide := if p.form.format = .f32 then
      match type with
      | .tf32 => half
      | .bf16 => half <<< 16
      | _ => F16.toF32 p.target half
    else half
  if negate = true ∧ type.isInteger = false then
    (if p.form.format = .f32 then 0x80000000 else 0x8000) ^^^ wide else wide

/-- Matrix instructions for a warp and 16 columns. -/
def steps : Nat := (p.depth + p.form.depth - 1) / p.form.depth

def literal (value : Nat) : VSrc := .scalar (.lit (BitVec.ofNat 32 value))

/-- The registers of the code. The first has the number of each lane. -/
def place : Nat := p.v + 1
def raw : Nat := p.v + 2
def factorA : Nat := p.v + 10
def factorB : Nat := p.v + 12
def tile (warp : Nat) : Nat := p.v + 16 + 4 * warp
def copies : Nat := p.v + 24
def partsA : Nat := p.v + 36
def partsB : Nat := p.v + 38
def results : Nat := p.v + 28
/-- The descriptors of both factors, two words each. -/
def descriptors : Nat := p.v + 40
def flag : Nat := p.s + 10

/-- The address of element `(base + lane % 16, from' + perLane * (lane / 16))` in register `place`, for a descriptor in
the registers `low` and `low + 1`. `u` counts lines and `w` counts the bytes along them. -/
def addressCode (kMajor : Bool) (size base from' low : Nat) : List Instr :=
  let t (index : Nat) : Nat := p.v + index
  let r (index : Nat) : VSrc := .vgpr (p.v + index)
  let u := if kMajor then 2 else 3
  let w := if kMajor then 3 else 2
  [.vop2 .and (t 2) (literal 15) (r 0),
    .vop2 .addU32 (t 2) (literal base) (r 2),
    .vop2 .lshrrev (t 3) (literal 4) (r 0),
    .vop2 .mulLoU32 (t 3) (r 3) (literal p.form.perLane),
    .vop2 .addU32 (t 3) (literal from') (r 3),
    .vop2 .mulLoU32 (t w) (r w) (literal size),
    -- The binary logarithm of the line, and both distances.
    .vop2 .lshrrev (t 4) (literal 30) (.vgpr (low + 1)),
    .vop2 .lshlrev (t 5) (literal 2) (r 4),
    .vop2 .lshrrev (t 5) (r 5) (literal 0x5674),
    .vop2 .and (t 5) (literal 15) (r 5),
    .vop3 .bfeU32 (t 6) (.vgpr (low + 1)) (literal 0) (literal 14),
    .vop2 .lshlrev (t 6) (literal 4) (r 6),
    .vop3 .bfeU32 (t 7) (.vgpr low) (literal 16) (literal 14),
    .vop2 .lshlrev (t 7) (literal 4) (r 7),
    .vcmp (.u32 .eq) p.flag (literal 0) (r 4)] ++
  (if kMajor then
    [.vop2 .lshlrev (t 8) (r 5) (literal 1),
      .vcndmask (t 7) (r 8) (r 7) p.flag]
  else
    [.vcndmask (t 8) (r 6) (r 7) p.flag,
      .vcndmask (t 7) (r 7) (r 6) p.flag,
      .vop1 .mov (t 6) (r 8)]) ++
  [.vop2 .and (t 1) (literal 7) (r u),
    .vop2 .lshlrev (t 1) (r 5) (r 1),
    .vop2 .lshrrev (t 8) (literal 3) (r u),
    .vop2 .mulLoU32 (t 8) (r 8) (r 6),
    .vop2 .addU32 (t 1) (r 8) (r 1),
    .vop2 .lshrrev (t 8) (r 5) (r w),
    .vop2 .mulLoU32 (t 8) (r 8) (r 7),
    .vop2 .addU32 (t 1) (r 8) (r 1),
    .vop3 .bfeU32 (t 8) (r w) (literal 0) (r 5),
    .vop2 .addU32 (t 1) (r 8) (r 1),
    .vop3 .bfeU32 (t 8) (.vgpr low) (literal 0) (literal 14),
    .vop2 .lshlrev (t 8) (literal 4) (r 8),
    .vop2 .addU32 (t 1) (r 8) (r 1),
    -- The swizzle.
    .vop2 .subU32 (t 5) (r 5) (literal 4),
    .vop3 .bfeU32 (t 8) (r 1) (literal 7) (r 5),
    .vop2 .lshlrev (t 8) (literal 4) (r 8),
    .vop2 .xor (t 1) (r 8) (r 1)]

/-- A load of `size` bytes, extended by zeros. -/
def loadCode (size : Nat) : List Instr :=
  [match size with
    | 1 => .narrowLoad ⟨false, false, .word⟩ p.raw (.lds p.place 0)
    | 2 => .narrowLoad ⟨true, false, .word⟩ p.raw (.lds p.place 0)
    | _ => .load 1 p.raw (.lds p.place 0), waitAll]

/-- Column `k` of a factor for a lane. -/
def column (step item : Nat) (lane : Fin 64) : Nat :=
  p.form.depth * step + item + p.form.perLane * (lane.val / 16)

/-- The register and lane that hold an element of a first factor in registers, and the distance of its bits. -/
def sourceOf (warp step item : Nat) (lane : Fin 64) : Origin × Nat :=
  let source := groupSource (4 / p.a.bytes) p.depth (lane.val % 16) (p.column step item lane)
  if p.column step item lane < p.depth then
    (.of (p.copies + source.2.1) (Fin.ofNat 64 (32 * warp + source.1)), 8 * p.a.bytes * source.2.2)
  else (.word 0, 0)

/-- The elements of a first factor in registers. -/
def fetchCode (warp step item : Nat) : List Instr :=
  gather p.s p.raw 1 (fun _ lane => (p.sourceOf warp step item lane).1) ++
  (gather p.s p.place 1 (fun _ lane => .word (BitVec.ofNat 32 (p.sourceOf warp step item lane).2)) ++
    [.vop2 .lshrrev p.raw (.vgpr p.place) (.vgpr p.raw),
      .vop2 .and p.raw (literal (2 ^ (8 * p.a.bytes) - 1)) (.vgpr p.raw)])

/-- An element becomes zero from column `depth` on. -/
def clearCode (from' : Nat) : List Instr :=
  let t (index : Nat) : Nat := p.v + index
  let r (index : Nat) : VSrc := .vgpr (p.v + index)
  [.vop2 .lshrrev (t 3) (literal 4) (r 0),
    .vop2 .mulLoU32 (t 3) (r 3) (literal p.form.perLane),
    .vop2 .addU32 (t 3) (literal from') (r 3),
    .vcmp (.u32 .lt) p.flag (r 3) (literal p.depth),
    .vcndmask (t 2) (literal 0) (r 2) p.flag]

/-- FP8 to binary16. -/
def halfCode (type : FactorType) : List Instr :=
  let t (index : Nat) : Nat := p.v + index
  let r (index : Nat) : VSrc := .vgpr (p.v + index)
  match type with
  | .e4m3 =>
    [.vop2 .and (t 3) (literal 0x7f) (r 2),
      .vop2 .lshlrev (t 4) (literal 8) (r 3),
      .vop2 .or (t 4) (r 4) (literal 0x0c0c000c),
      .vop3 .perm (t 4) (literal 0x23222120) (literal 0x1e1c1800) (r 4),
      .vop3 .addLshl (t 5) (r 3) (literal 64) (literal 7),
      .vcmp (.u32 .lt) p.flag (r 3) (literal 8),
      .vcndmask (t 4) (r 5) (r 4) p.flag,
      .vop2 .and (t 3) (literal 0x80) (r 2),
      .vop3 .lshlOr (t 2) (r 3) (literal 8) (r 4)]
  | .e5m2 => [.vop2 .lshlrev (t 2) (literal 8) (r 2)]
  | _ => []

/-- 16-bit formats to binary32, if the instruction takes that. -/
def wideCode (type : FactorType) : List Instr :=
  if p.form.format = .f32 then
    match type with
    | .tf32 => []
    | .bf16 => [.vop2 .lshlrev p.raw (literal 16) (.vgpr p.raw)]
    | _ => [.fop1 p.target .cvtF32F16 p.raw ⟨.vgpr p.raw, false⟩]
  else []

/-- PTX negates floating-point factors only. -/
def signCode (type : FactorType) (negate : Bool) : List Instr :=
  if negate = true ∧ type.isInteger = false then
    [.vop2 .xor p.raw (literal (if p.form.format = .f32 then 0x80000000 else 0x8000)) (.vgpr p.raw)] else []

/-- The conversion of the element in `raw`. -/
def convertCode (type : FactorType) (negate : Bool) (from' : Nat) : List Instr :=
  p.clearCode from' ++ (p.halfCode type ++ (p.wideCode type ++ p.signCode type negate))

/-- The converted element goes to its place in the registers of a factor. -/
def packCode (factor item : Nat) : List Instr :=
  let bit := item * p.form.itemBits
  [if bit % 32 = 0 then .vop1 .mov (factor + bit / 32) (.vgpr p.raw)
    else .vop3 .lshlOr (factor + bit / 32) (.vgpr p.raw) (literal (bit % 32)) (.vgpr (factor + bit / 32))]

/-- Item `item` of the first factor in every lane. -/
def itemA (warp step item : Nat) : List Instr :=
  (match p.placeA with
    | .memory _ _ kMajor => p.addressCode kMajor p.a.bytes (32 * p.upper.toNat + 16 * warp) (p.form.depth * step + item) p.descriptors ++
        p.loadCode p.a.bytes
    | .registers _ => p.fetchCode warp step item) ++
  (p.convertCode p.a p.negateA (p.form.depth * step + item) ++ p.packCode p.factorA item)

def itemB (columns step item : Nat) : List Instr :=
  p.addressCode p.kMajorB p.b.bytes (16 * columns) (p.form.depth * step + item) (p.descriptors + 2) ++ p.loadCode p.b.bytes ++
    (p.convertCode p.b p.negateB (p.form.depth * step + item) ++ p.packCode p.factorB item)

def partCode (part : BytePart) (dst factor : Nat) : List Instr :=
  (List.range p.form.inputRegs).flatMap fun index =>
    match part with
    | .whole => [.vop1 .mov (dst + index) (.vgpr (factor + index))]
    | .half => [.vop2 .lshrrev (dst + index) (literal 1) (.vgpr (factor + index)),
        .vop2 .and (dst + index) (literal 0x7f7f7f7f) (.vgpr (dst + index))]
    | .bit => [.vop2 .and (dst + index) (literal 0x01010101) (.vgpr (factor + index))]

/-- The pairs of parts whose products make up a product. -/
def pairs : List (BytePart × BytePart) := p.a.parts.flatMap fun a => p.b.parts.map (a, ·)

def productCode (warp : Nat) (pair : BytePart × BytePart) : List Instr :=
  p.partCode pair.1 p.partsA p.factorA ++ (p.partCode pair.2 p.partsB p.factorB ++
    [.matrix p.target p.form (p.tile warp) p.partsA p.partsB (.inl (p.tile warp))])

def stepCode (columns warp step : Nat) : List Instr :=
  (List.range p.form.perLane).flatMap (p.itemA warp step) ++ ((List.range p.form.perLane).flatMap (p.itemB columns step) ++
    p.pairs.flatMap (p.productCode warp))

/-- The thread of a warp and the accumulator with element `(row, column)` of 16 rows and 16 columns. -/
def holderOf (row column : Nat) : Nat × Nat := (4 * (row % 8) + column % 8 / 2, 4 * (column / 8) + 2 * (row / 8) + column % 2)

/-- The accumulators of a warp for 16 columns, in the layout of the matrix instruction. -/
def tileOrigin (columns warp reg : Nat) (lane : Fin 64) : Origin :=
  let holder := holderOf (4 * (lane.val / 16) + reg) (lane.val % 16)
  if 8 * columns + holder.2 < p.count then .of (p.dst (8 * columns + holder.2)) (Fin.ofNat 64 (32 * warp + holder.1)) else .word 0

def tileCode (columns warp : Nat) : List Instr :=
  gather p.s (p.tile warp) 4 (p.tileOrigin columns warp) ++ (((List.range 4).map fun reg =>
    .vop2 .and (p.tile warp + reg) (.scalar (.reg (p.s + 8))) (.vgpr (p.tile warp + reg))) ++
    (List.range p.steps).flatMap (p.stepCode columns warp))

/-- Where accumulator `item` of 16 columns is for a lane. -/
def resultOrigin (item : Nat) (lane : Fin 64) : Origin :=
  let place := groupPlace (lane.val % 32) item
  .of (p.tile (lane.val / 32) + outputReg (Fin.ofNat 16 place.1)) (outputLane (Fin.ofNat 16 place.1) (Fin.ofNat 16 place.2))

def columnsCode (columns : Nat) : List Instr :=
  p.tileCode columns 0 ++ (p.tileCode columns 1 ++ (gather p.s p.results 8 p.resultOrigin ++
    ([.smov64 execReg (.reg (p.s + 2))] ++ (((List.range (min 8 (p.count - 8 * columns))).map fun item =>
      .vop1 .mov (p.dst (8 * columns + item)) (.vgpr (p.results + item))) ++ [.smov64 execReg (.lit (BitVec.allOnes 64))]))))

/-- The uniform operands go to SGPRs, as the value of the first active lane. Then `EXEC` is full. -/
def entryCode : List Instr :=
  let uniform (source : VSrc) (dst : Nat) : List Instr := [.vop1 .mov p.place source, .readfirstlane dst p.place]
  [.smov64 (p.s + 2) (.reg execReg)] ++
  ((match p.placeA with
    | .memory low high _ => uniform low (p.s + 4) ++ uniform high (p.s + 5)
    | .registers _ => []) ++
  (uniform p.lowB (p.s + 6) ++ (uniform p.highB (p.s + 7) ++
    ([.vcndmask p.place (literal 0) (literal 0xffffffff) p.scale, .readfirstlane (p.s + 8) p.place,
      .smov64 execReg (.lit (BitVec.allOnes 64))] ++
    (gather p.s p.v 1 (fun _ lane => .word (BitVec.ofNat 32 lane.val)) ++
      (((List.range 4).map fun index => .vop1 .mov (p.descriptors + index) (.scalar (.reg (p.s + 4 + index)))) ++
        match p.placeA with
        | .memory .. => []
        | .registers regs => (List.range 4).map fun index => .vop1 .mov (p.copies + index) (.vgpr (regs index))))))))

def code : List Instr :=
  p.entryCode ++ ((List.range ((p.count + 7) / 8)).flatMap p.columnsCode ++ [.smov64 execReg (.reg (p.s + 2))])

/-! ### The statement -/

def vregs : List Nat := (List.range 44).map (p.v + ·)
def sregs : List Nat := (List.range 12).map (p.s + ·) ++ [execReg, execReg + 1]

/-- An operand is not among the temporaries. -/
def Avoids (source : VSrc) : Prop :=
  (∀ index : Nat, source = .vgpr index → index < p.v ∨ p.v + 44 ≤ index) ∧
    ∀ index : Nat, source = .scalar (.reg index) → index < p.s

structure Apart : Prop where
  free : p.s + 12 ≤ execReg
  scale : p.scale + 1 < p.s
  a : match p.placeA with
    | .memory low high _ => p.Avoids low ∧ p.Avoids high
    | .registers regs => ∀ index < 4, regs index < p.v ∨ p.v + 44 ≤ regs index
  b : p.Avoids p.lowB ∧ p.Avoids p.highB
  /-- The accumulators are different registers. They may be registers of the first factor. -/
  dst : ∀ i < p.count, p.dst i < p.v ∨ p.v + 44 ≤ p.dst i
  apart : ∀ i < p.count, ∀ j < p.count, p.dst i = p.dst j → i = j
  /-- The shapes of PTX have at most 32 columns of the first factor and 256 of the second. -/
  sizes : p.depth ≤ 2 ^ 8 ∧ p.count ≤ 2 ^ 8
  /-- PTX multiplies integers by integers. -/
  types : p.a.isInteger = p.b.isInteger
  /-- Four registers hold 32 bytes of each row, which is the depth of every shape of PTX. -/
  registers : match p.placeA with
    | .memory .. => True
    | .registers _ => p.depth * p.a.bytes = 32

/-- PTX leaves the instruction undefined when the active lanes differ in the descriptors or in `scale-d`. -/
def Uniform (r : Regs) : Prop :=
  ∀ lane other : Fin 64, r.exec[lane] = true → r.exec[other] = true →
    (match p.placeA with
      | .memory low high _ => r.vsrc lane low = r.vsrc other low ∧ r.vsrc lane high = r.vsrc other high
      | .registers _ => True) ∧
    r.vsrc lane p.lowB = r.vsrc other p.lowB ∧ r.vsrc lane p.highB = r.vsrc other p.highB ∧
    r.mask p.scale lane = r.mask p.scale other

/-- The value of an accumulator: `start` plus the products of `a k` and `b k`, the codes of the elements. -/
def sum (start : Word) (a b : Nat → Word) : Word :=
  if p.a.isInteger then
    start + BitVec.ofInt 32 ((List.range p.depth).map fun k => p.a.integer (a k) * p.b.integer (b k)).sum
  else
    let factor (type : FactorType) (negate : Bool) (codes : Nat → Word) (k : Nat) : Word :=
      p.convert type negate (if k < p.depth then codes k else 0)
    deepDot ((device p.target).matrix p.form.format) p.form.depth p.steps (factor p.a p.negateA a) (factor p.b p.negateB b) start

end GroupProduct

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- `code` is the element of `size` bytes at an address, as loads from `start` to `m` may see it. -/
def SeenElement (program : Program) (g : Group) (start m : Machine Group waves) (size address : Nat) (code : Word) : Prop :=
  code.toNat < 2 ^ (8 * size) ∧ ∀ byte < size, Seen program g start m .lds (address + byte) (wordByte code byte)

/-- Each active lane gets its accumulators of `D + A B`, or `A B` without `scale-d`. Every element of the factors is
one that the memory shows while the code runs. In a program without races that is the element in memory. The precision
and the order of a floating-point sum are those of the matrix core (`AlignedMatrix`). -/
def GroupProductExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (p : GroupProduct), p.Apart →
    let r := (start.wave g i).regs
    p.Uniform r →
    Performs program g i own p.code start fun m =>
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ item < p.count,
        let place := groupPlace (64 * p.upper.toNat + lane.val) item
        ∃ a b : Nat → Word,
          (∀ k < p.depth, match p.placeA with
            | .memory low high kMajor => SeenElement program g start m p.a.bytes
                (Descriptor.address ⟨r.vsrc lane low, r.vsrc lane high⟩ kMajor p.a.bytes place.1 k) (a k)
            | .registers regs =>
              let source := groupSource (4 / p.a.bytes) p.depth place.1 k
              a k = (r.vgpr (regs source.2.1))[Fin.ofNat 64 source.1] >>> (8 * p.a.bytes * source.2.2) &&&
                BitVec.ofNat 32 (2 ^ (8 * p.a.bytes) - 1)) ∧
          (∀ k < p.depth, SeenElement program g start m p.b.bytes
            (Descriptor.address ⟨r.vsrc lane p.lowB, r.vsrc lane p.highB⟩ p.kMajorB p.b.bytes place.2 k) (b k)) ∧
          ((m.wave g i).regs.vgpr (p.dst item))[lane] =
            p.sum (if r.mask p.scale lane then (r.vgpr (p.dst item))[lane] else 0) a b) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ item < p.count,
        ((m.wave g i).regs.vgpr (p.dst item))[lane] = (r.vgpr (p.dst item))[lane]) ∧
      OwnSame own g start m ∧ (m.wave g i).regs.exec = r.exec ∧
      Keeps r (m.wave g i).regs (p.vregs ++ (List.range p.count).map p.dst) p.sregs

/-- The codes that the matrix instruction gets stand for the numbers of the elements, or for their negatives. PTX leaves
the product undefined for a NaN. -/
def FactorCodeExpected : Prop :=
  ∀ (p : GroupProduct) (type : FactorType) (negate : Bool) (code : Word), p.a.isInteger = p.b.isInteger →
    type = p.a ∨ type = p.b → type.isInteger = false →
    code.toNat < 2 ^ (8 * type.bytes) →
    let value := FloatCode.decode type.format (code.setWidth _)
    let format := (if p.form.format = .f32 then .fp32 else if p.form.format = .bf16 then .bf16 else .fp16 : Spec.Numerics.FloatFormat)
    value ≠ .nan →
    FloatCode.decode format ((p.convert type negate code).setWidth _) = if negate then F32.opposite value else value

end AMDGPU.Lowering.Rows
