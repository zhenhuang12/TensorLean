import AMDGPU.Frontend.DecodeMode
import AMDGPU.Semantics.FloatFormat
import AMDGPU.Semantics.Accuracy
import AMDGPU.Semantics.Atomic
import AMDGPU.Semantics.Machine
import AMDGPU.Semantics.WaitStates
import Std.Data.HashMap

/-! Execute straight-line code of one wave with the modeled effects, for `isa_hardware.py`.

The input file names the target, then alternates `case <words>` and `wave <words>` lines. A wave line
holds `v40` to `v47` of lane 0, of lane 1 and so on. Each wave prints `v48` to `v63` in the same order.
Global memory from `region` holds the values the device probe stores there, and LDS holds zeros. Every
memory operation completes when it is issued. A matrix product follows `alignedDot` or `matrixDot`, and products with scales `scaledDot`, and
transposing loads `transposedItem` and `transposedByte`. An approximate operation prints its operand, marked
with the operation. Other results that the model leaves to `device` are those of the default `Device`.

A second argument names a wrong rule from `mutants`. The comparison must then fail. -/

open AMDGPU

def region : Nat := 0x100000

def fields (text : String) : List String :=
  ((text.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")

def hexadecimal (word : String) : Nat :=
  let digit (value : Nat) (character : Char) : Nat :=
    16 * value + (if character.isDigit then character.toNat - 48 else character.toLower.toNat - 87)
  word.foldl digit 0

def startRegs (input : Array Word) : Regs where
  sgpr index := match index with
    | 44 => BitVec.ofNat 32 region
    | 46 => 1024
    | 47 => 0x27000
    | 126 | 127 => 0xffffffff
    | _ => 0
  vgpr index :=
    if 40 ≤ index ∧ index < 48 then Vector.ofFn fun lane => input.getD (8 * lane.val + index - 40) 0
    else Vector.replicate 64 0
  scc := false

def startMemory : Space → Memory
  | .global => fun byte =>
    if region ≤ byte ∧ byte < region + 1024 then
      wordByte (BitVec.ofNat 32 (0x1000 + (byte - region) / 4)) ((byte - region) % 4)
    else 0
  | .lds => fun _ => 0

/-- Memory with its written bytes in a table. A definition whose result is itself a function runs again
at every read, so the results below are structures. -/
structure Stored where
  memory : Memory

/-- The table is built once, before the first read. -/
@[noinline] def lookup (table : Std.HashMap Nat (BitVec 8)) (old : Memory) : Memory := fun byte =>
  table[byte]?.getD (old byte)

/-- `old` with the bytes of `writes`. -/
def tabulate (old : Memory) (writes : List (Nat × BitVec 8)) : Stored :=
  ⟨lookup (.ofList writes) old⟩

/-- Memory after `op.land` with its written words in order. They land one at a time, so that a byte is
computed once. -/
def landed (op : Pending) (space : Space) (old : Memory) : Stored :=
  let table := (op.written space).foldl (fun table entry =>
    let new := op.land (lookup table old) [entry]
    let bytes := (List.range op.size).map fun k => (entry.1 + k, new (entry.1 + k))
    table.insertMany bytes) (∅ : Std.HashMap Nat (BitVec 8))
  ⟨lookup table old⟩

/-- As above, both spaces are computed once. -/
@[noinline] def select (global lds : Stored) : Space → Memory
  | .global => global.memory
  | .lds => lds.memory

/-- Registers in tables, so that a read does not run through all earlier writes. -/
structure Registers where
  scalars : Std.HashMap SReg Word
  vectors : Std.HashMap VReg (Lanes Word)
  scc : Bool

namespace Registers

def read (r : Registers) : Regs where
  sgpr index := r.scalars.getD index 0
  vgpr index := r.vectors.getD index (Vector.replicate 64 0)
  scc := r.scc

/-- `Regs.setAll`. -/
def setAll (r : Registers) (writes : List RegWrite) : Registers :=
  writes.foldl (fun r write => match write with
    | .s dst value => { r with scalars := r.scalars.insert dst value }
    | .v dst mask value =>
      { r with vectors := r.vectors.insert dst (mergeLanes mask value (r.read.vgpr dst)) }
    | .scc value => { r with scc := value }) r

def start (input : Array Word) : Registers :=
  let regs := startRegs input
  { scalars := .ofList ((List.range 128).map fun index => (index, regs.sgpr index))
    vectors := .ofList ((List.range 128).map fun index => (index, regs.vgpr index))
    scc := regs.scc }

end Registers

/-- Complete an operation with its lanes in ascending order. -/
def finish (op : Pending) (regs : Registers) (memory : Space → Memory) : Registers × (Space → Memory) :=
  match op with
  | .lanewise atomic =>
    -- The result of `op.writes` and `op.land`, with one pass over the lanes.
    let (updated, returned) := (List.finRange 64).foldl (fun (memory, returned) lane =>
      let upper := atomic.upper memory lane
      let (memory, value) := atomic.step memory lane
      (memory, returned.push (value, upper))) (memory atomic.space, #[])
    let register (value : Word × Word → Word) : Lanes Word :=
      Vector.ofFn fun lane : Fin 64 => value (returned.getD lane.val (0, 0))
    let writes := atomic.result.toList.flatMap fun dst =>
      .v dst atomic.mask (register Prod.fst) ::
        (if atomic.action matches .wide .. then [.v (dst + 1) atomic.mask (register Prod.snd)] else [])
    let written := (op.written atomic.space).flatMap fun entry =>
      (List.range op.size).map fun k => (entry.1 + k, updated (entry.1 + k))
    let updated := tabulate (memory atomic.space) written
    (regs.setAll writes, fun space => if space = atomic.space then updated.memory else memory space)
  | _ =>
    let global := landed op .global (memory .global)
    let lds := landed op .lds (memory .lds)
    (regs.setAll (op.writes memory), select global lds)

/-- LDS after a transfer from global memory. -/
def transferred (transfer : Transfer) (memory : Space → Memory) : Stored :=
  let bytes := transfer.words.flatMap fun (reads, writes) => (List.finRange 64).flatMap fun lane =>
    if transfer.mask[lane] then
      let value := (reads[lane].map (memory .global).read).getD 0
      (List.range 4).map fun k => (writes[lane] + k, value.extractLsb' (8 * k) 8)
    else []
  tabulate (memory .lds) bytes

/-- Tells the approximate operations apart, as `handed_to_device` in `isa_hardware.py` does. -/
def mark (op : ApproxOp) : Word :=
  let number := match op with
    | .exp => 1 | .log => 2 | .rcp => 3 | .sqrt => 4 | .rsq => 5 | .rcpIflag => 6
  number * 256 + 0xa5

/-- Wrong rules for `test_isa_hardware.py`: each changes the meaning of some instructions. -/
def mutants : List (String × (Instr → Instr)) :=
  [("bf16 operands", fun
      | .vop2 (.cvtPkBf16 target) dst a b => .vop2 (.cvtPkBf16 target) dst b a
      | instr => instr),
    ("d16 half", fun
      | .narrowLoad ⟨short, signed, .half target upper⟩ dst address =>
        .narrowLoad ⟨short, signed, .half target !upper⟩ dst address
      | instr => instr),
    ("sign of a narrow load", fun
      | .narrowLoad ⟨short, signed, place⟩ dst address => .narrowLoad ⟨short, !signed, place⟩ dst address
      | instr => instr),
    ("approximate operand", fun
      | .approx target op dst (.vgpr src) => .approx target op dst (.vgpr (src + 1))
      | instr => instr),
    ("approximate operation", fun
      | .approx target .exp dst src => .approx target .log dst src
      | .approx target .log dst src => .approx target .exp dst src
      | .approx target .rcp dst src => .approx target .rsq dst src
      | .approx target .sqrt dst src => .approx target .rcp dst src
      | instr => instr),
    ("fmas operands", fun
      | .divFmas target dst a b c => .divFmas target dst c b a
      | instr => instr),
    ("bitop3 table", fun
      | .vop3 (.bitop3Half target table) dst a b c => .vop3 (.bitop3Half target (table ^^^ 1)) dst a b c
      | instr => instr),
    ("sign of a maximum", fun
      | .sop2 (.maxI32 target) dst a b => .sop2 (.maxU32 target) dst a b
      | .sop2 (.maxU32 target) dst a b => .sop2 (.maxI32 target) dst a b
      | instr => instr),
    ("atomic data", fun
      | .atomic op result address data compare => .atomic op result address (data + 1) compare
      | instr => instr),
    ("fp8 operands", fun
      | .packFp8 target clamp upper dst a b scale => .packFp8 target clamp upper dst b a scale
      | instr => instr),
    ("fp8 half", fun
      | .packFp8 target clamp upper dst a b scale => .packFp8 target clamp (!upper) dst a b scale
      | instr => instr),
    ("binary64 outcomes", fun
      | .vcmpF64 accept dst a b => .vcmpF64 (accept ^^^ 2) dst a b
      | instr => instr),
    ("binary64 extrema", fun
      | .f64 target .min dst a b c => .f64 target .max dst a b c
      | .f64 target .max dst a b c => .f64 target .min dst a b c
      | instr => instr),
    ("binary64 rounding", fun
      | .f64 target .rndne dst a b c => .f64 target .trunc dst a b c
      | instr => instr),
    ("sign of a binary64 conversion", fun
      | .cvtIntF64 signed dst a => .cvtIntF64 (!signed) dst a
      | .cvtF64Int signed dst a => .cvtF64Int (!signed) dst a
      | instr => instr),
    ("binary16 half", fun
      | .f16 target .fma upper dst a b c => .f16 target .fma (!upper) dst a b c
      | .pkF16 target op dst a b c => .pkF16 target op dst a.swap b c
      | instr => instr),
    ("bf8 operands", fun
      | .packBf8 target clamp upper dst a b => .packBf8 target clamp upper dst b a
      | instr => instr),
    ("wide atomic data", fun
      | .wideAtomic op result address data compare => .wideAtomic op result address (data + 1) compare
      | instr => instr),
    ("matrix factors", fun
      | .mfma target shape dst a b c => .mfma target shape dst b a c
      | .matrix target form dst a b c => .matrix target form dst b a c
      | instr => instr),
    ("matrix addend", fun
      | .mfma target shape dst a b _ => .mfma target shape dst a b (.inr 0)
      | .matrix target form dst a b _ => .matrix target form dst a b (.inr 0)
      | instr => instr),
    ("zero for a missing lane", fun
      | .movDppKeep dst src select => .movDpp dst src select
      | instr => instr),
    ("halves of a mixed operand", fun
      | .fmaMix target flush dst a b c => .fmaMix target flush dst { a with half := a.half.map (!·) } b c
      | instr => instr),
    ("VGPR index", fun
      | .movIndexed _ dst src => .vop1 .mov dst (.vgpr src)
      | instr => instr),
    ("direction of a permutation", fun
      | .dsPermute dst addr src offset => .dsBpermute dst addr src offset
      | instr => instr),
    ("record of a buffer", fun
      | .load count dst (.bufferIndex addr resource _) => .load count dst (.buffer addr resource 0)
      | instr => instr)]

/-- `Instr.effect`, with `alignedDot`, `matrixDot` and `transposedItem` in place of what the manual leaves open. -/
def effect (instr : Instr) (r : Regs) (next : Nat) : Effect :=
  match instr with
  | .approx _ op .. =>
    match instr.effect r next with
    | .regs [.v dst mask operands] next => .regs [.v dst mask (operands.map (· ^^^ mark op))] next
    | _ => .fault
  | .mfma _ shape dst a b c =>
    let addend : Nat → Lanes Word := match c with
      | .inl first => r.block first shape.outputRegs
      | .inr value => fun _ => Vector.replicate 64 value
    if r.full then
      .regs ((List.range shape.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (shape.result alignedDot (r.block a shape.inputRegs) (r.block b shape.inputRegs) addend reg)) next
    else .fault
  | .matrix target form dst a b c =>
    let addend : Nat → Lanes Word := match c with
      | .inl first => r.block first form.outputRegs
      | .inr value => fun _ => Vector.replicate 64 value
    if r.full then
      .regs ((List.range form.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (form.result (matrixDot target target.small form.format) (r.block a form.inputRegs) (r.block b form.inputRegs)
          addend reg)) next
    else .fault
  | .matrixScaled target form dst a b c scaleA scaleB =>
    let addend : Nat → Lanes Word := match c with
      | .inl first => r.block first form.outputRegs
      | .inr value => fun _ => Vector.replicate 64 value
    if r.full then
      .regs ((List.range form.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (form.scaledResult (scaledDot target target.small form.format) (r.block a form.inputRegs)
          (r.block b form.inputRegs) addend (r.vgpr scaleA.1, scaleA.2) (r.vgpr scaleB.1, scaleB.2) reg)) next
    else .fault
  | .dsReadTr16 .. =>
    match instr.effect r next with
    | .memory counter (.tload dst addresses _) => .memory counter (.tload dst addresses transposedItem)
    | other => other
  | _ => instr.effect r next

def execute (code : Array (Option (Instr × Nat))) :
    (fuel pc : Nat) → Registers → (Space → Memory) → Except String Regs
  | 0, pc, _, _ => .error s!"word {pc}: too many instructions"
  | fuel + 1, pc, regs, memory =>
    if pc = code.size then .ok regs.read
    else match code[pc]?.join with
    | none => .error s!"word {pc}: no instruction"
    | some (instr, size) =>
      let next := pc + size
      if let some transfer := instr.transfer? regs.read then
        execute code fuel next regs fun space => match space with
          | .global => memory .global
          | .lds => (transferred transfer memory).memory
      else if let some load := instr.byteLoad? regs.read then
        let load := { load with source := transposedByte }
        execute code fuel next (regs.setAll [.v load.dst Pending.allLanes (load.register (memory .lds) false),
          .v (load.dst + 1) Pending.allLanes (load.register (memory .lds) true)]) memory
      else match effect instr regs.read next with
      | .regs writes target => execute code fuel target (regs.setAll writes) memory
      | .memory _ op =>
        let (regs, memory) := finish op regs memory
        execute code fuel next regs memory
      | .wait .. => execute code fuel next regs memory
      | .barrier | .exit => .error s!"word {pc}: not the code of one wave"
      | .fault => .error s!"word {pc}: fault"

def hex (word : Word) : String := String.ofList (Nat.toDigits 16 word.toNat)

def main (arguments : List String) : IO UInt32 := do
  let (path, mutate) ← match arguments with
    | [path] => pure (path, id)
    | [path, name] => match mutants.lookup name with
      | some mutate => pure (path, mutate)
      | none => throw (.userError s!"no mutant {name}")
    | _ => throw (.userError "expected a file of cases")
  do
    let lines := (← IO.FS.lines path).toList
    let target : Target ← match lines.head? with
      | some "gfx950" => pure .gfx950
      | some "gfx942" => pure .gfx942
      | _ => throw (.userError "the first line must name the target")
    let mut code : Array (Option (Instr × Nat)) := #[]
    for line in lines.drop 1 do
      match fields line with
      | "case" :: words =>
        -- A wave may start at word 64 in the mode of the descriptor, so the case starts there.
        let entry := List.replicate 64 0xbf800000
        match Decode.codeInMode target Decode.Mode.standard (entry ++ words.map hexadecimal) with
        | .ok entries =>
          let entries := entries.drop entry.length
          code := entries.toArray.map (·.map fun (instr, size) => (mutate instr, size))
          let unspaced := Instr.unspaced target (Decode.program entries) entries.length
          unless unspaced = [] do
            throw (.userError s!"missing wait states at {repr unspaced} in {line}")
        | .error message => throw (.userError s!"{message} in {line}")
      | "wave" :: words =>
        let input := (words.map fun word => BitVec.ofNat 32 (hexadecimal word)).toArray
        match execute code 100000 0 (.start input) startMemory with
        | .error message => IO.println s!"error: {message}"
        | .ok regs =>
          let registers := Array.ofFn fun index : Fin 16 => regs.vgpr (48 + index.val)
          let values := (List.finRange 64).flatMap fun lane =>
            registers.toList.map fun register => hex register[lane]
          IO.println (" ".intercalate values)
      | _ => throw (.userError s!"unexpected line {line}")
    return 0
