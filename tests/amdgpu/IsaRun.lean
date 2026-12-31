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
transposing loads `transposedItem` and `transposedByte`. -/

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
    -- The result of `op.regWrites` and `op.land`, with one pass over the lanes.
    let (updated, returned) := (List.finRange 64).foldl (fun (memory, returned) lane =>
      let (memory, value) := atomic.step memory lane
      (memory, returned.push value)) (memory atomic.space, #[])
    let writes := atomic.result.toList.map fun dst =>
      .v dst atomic.mask (Vector.ofFn fun lane : Fin 64 => returned.getD lane.val 0)
    let written := (op.written atomic.space).flatMap fun entry =>
      (List.range op.size).map fun k => (entry.1 + k, updated (entry.1 + k))
    let updated := tabulate (memory atomic.space) written
    (regs.setAll writes, fun space => if space = atomic.space then updated.memory else memory space)
  | _ =>
    let global := landed op .global (memory .global)
    let lds := landed op .lds (memory .lds)
    (regs.setAll (op.regWrites memory), select global lds)

/-- LDS after a transfer from global memory. -/
def transferred (transfer : Transfer) (memory : Space → Memory) : Stored :=
  let bytes := transfer.words.flatMap fun (reads, writes) => (List.finRange 64).flatMap fun lane =>
    if transfer.mask[lane] then
      let value := (reads[lane].map (memory .global).read).getD 0
      (List.range 4).map fun k => (writes[lane] + k, value.extractLsb' (8 * k) 8)
    else []
  tabulate (memory .lds) bytes

/-- `Instr.effect`, with `alignedDot`, `matrixDot` and `transposedItem` in place of what the manual leaves open. -/
def effect (instr : Instr) (r : Regs) (next : Nat) : Effect :=
  match instr with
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
      | .memory _ op | .flat op =>
        let (regs, memory) := finish op regs memory
        execute code fuel next regs memory
      | .wait .. => execute code fuel next regs memory
      | .barrier | .exit => .error s!"word {pc}: not the code of one wave"
      | .fault => .error s!"word {pc}: fault"

def hex (word : Word) : String := String.ofList (Nat.toDigits 16 word.toNat)

def main : List String → IO UInt32
  | [path] => do
    let lines := (← IO.FS.lines path).toList
    let target : Target ← match lines.head? with
      | some "gfx950" => pure .gfx950
      | some "gfx942" => pure .gfx942
      | _ => throw (.userError "the first line must name the target")
    let mut code : Array (Option (Instr × Nat)) := #[]
    for line in lines.drop 1 do
      match fields line with
      | "case" :: words =>
        match Decode.codeInMode target Decode.Mode.standard (words.map hexadecimal) with
        | .ok entries =>
          code := entries.toArray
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
  | _ => throw (.userError "expected a file of cases")
