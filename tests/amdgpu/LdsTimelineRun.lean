import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.LdsTimelineSpec

/-! Run the addresses and the control flow of a kernel for each wave and check its LDS accesses.

`<target> <words> <arguments> <waves> <group x> <group y> <group z> <change>` starts all waves of one workgroup.
`words` is a file of code words, `arguments` one of kernel argument words, both in hexadecimal. The arguments
lie at address 2^32, `s[0:1]` points to them, `s2` to `s4` hold the workgroup and `v0` the packed work item.

A value that comes from memory other than the arguments is unknown, and so is all that is computed from it.
The run stops when an address, `EXEC`, `M0` or a branch depends on such a value. The accesses of a completed
run therefore hold for all contents of the buffers. `change` alters the code for a negative test. -/

open AMDGPU

structure Slot (α : Type) where
  value : α
  known : Bool := true

structure State where
  sgprs : Array (Slot Word)
  vgprs : Array (Slot (Lanes Word))
  scc : Slot Bool

def State.regs (s : State) : Regs where
  sgpr index := (s.sgprs.getD index ⟨0, false⟩).value
  vgpr index := (s.vgprs.getD index ⟨Vector.replicate 64 0, false⟩).value
  scc := s.scc.value

def State.sknown (s : State) (list : List SReg) : Bool := list.all fun index => (s.sgprs.getD index ⟨0, false⟩).known
def State.vknown (s : State) (list : List VReg) : Bool :=
  list.all fun index => (s.vgprs.getD index ⟨Vector.replicate 64 0, false⟩).known

def State.write (s : State) (known : Bool) : RegWrite → State
  | .s dst value => { s with sgprs := s.sgprs.set! dst ⟨value, known⟩ }
  | .scc value => { s with scc := ⟨value, known⟩ }
  | .v dst mask value =>
    let old := s.vgprs.getD dst ⟨Vector.replicate 64 0, false⟩
    let all := mask.all id
    { s with vgprs := s.vgprs.set! dst ⟨if all then value else mergeLanes mask value old.value, known && (all || old.known)⟩ }

/-- `SCC` is an operand that `Instr.soperands` does not list. -/
def usesScc : Instr → Bool
  | .cbranch .scc0 _ | .cbranch .scc1 _ | .scselect32 .. | .scselect64 .. | .saddCarry .. => true
  | _ => false

def setsScc : Instr → Bool
  | .sop2 .. | .saddCarry .. | .scmp .. | .scmpEqU32 .. => true
  | _ => false

/-- Instructions of which the result only counts as unknown. Their registers never reach an address. -/
def isFloat : Instr → Bool
  | .mfma .. | .fop3 .. | .pk2 .. | .fclamp2 .. | .fclamp3 .. => true
  | .approx _ .exp _ _ => true
  | _ => false

structure Tracked where
  use : Nat
  bytes : Nat

structure WaveRun where
  uses : Array (Timeline.Use 64)
  steps : Nat
  intervals : Nat
  /-- Offsets of the instructions that made the uses. -/
  origins : Array Nat

/-- Set the bits of these byte ranges. -/
def bitmap (size : Nat) (starts : List Nat) : Nat :=
  let sorted := (starts.toArray.qsort (· < ·)).toList
  let rec go (first last : Nat) : List Nat → Nat → Nat
    | [], bits => bits ||| ((1 <<< (last - first)) - 1) <<< first
    | start :: rest, bits =>
      if start ≤ last then go first (max last (start + size)) rest bits
      else go start (start + size) rest (bits ||| ((1 <<< (last - first)) - 1) <<< first)
  match sorted with
  | [] => 0
  | start :: rest => go start (start + size) rest 0

def argumentBase : Nat := 2 ^ 32

/-- The reciprocal that this run assumes, a correctly rounded one. -/
def reciprocal (value : Word) : Word := ⟨Fin.ofNat _ (1 / (Float32.ofBits value.toNat.toUInt32)).toBits.toNat⟩

def runWave (program : Nat → Option (Instr × Nat)) (arguments : Array Word) (wave : Fin 64) (group : List Nat) :
    IO WaveRun := do
  let mut s : State :=
    { sgprs := Array.replicate 256 ⟨0, false⟩, vgprs := Array.replicate 1024 ⟨Vector.replicate 64 0, false⟩, scc := ⟨false, false⟩ }
  s := s.write true (.s 0 0) |>.write true (.s 1 1) |>.write true (.s 126 0xffffffff) |>.write true (.s 127 0xffffffff)
  for (value, index) in group.zipIdx do
    s := s.write true (.s (2 + index) (.ofNat 32 value))
  s := s.write true (.v 0 (Vector.replicate 64 true) (Vector.ofFn fun lane => .ofNat 32 (64 * wave + lane)))
  let mut pc := 0
  let mut interval := 0
  let mut uses : Array (Timeline.Use 64) := #[]
  let mut origins := #[]
  -- Outstanding operations in order, with the use that each one made.
  let mut vm : List (Option Nat) := []
  let mut lgkm : List (Option Nat) := []
  for step in [0:10000000] do
    let some (instr, size) := program pc | throw (.userError s!"no instruction at {pc}")
    let next := pc + size
    let memoryRegs : List VReg × List SReg := match instr with
      | .bufferStore _ addr _ _ | .bufferStores _ _ addr _ _ | .dsWrite _ addr _ => ([addr], instr.soperands)
      | _ => (instr.vreads, instr.soperands)
    let known := s.vknown instr.vreads && s.sknown (instr.soperands ++ instr.smasks) && (!usesScc instr || s.scc.known)
    if isFloat instr then
      unless s.sknown [execReg, execReg + 1] do throw (.userError s!"unknown EXEC at {pc}")
      for dst in instr.vwrites do
        s := { s with vgprs := s.vgprs.set! dst ⟨Vector.replicate 64 0, false⟩ }
      pc := next
      continue
    let effect : Effect := match instr with
      | .approx _ .rcp dst a | .approx _ .rcpIflag dst a =>
        .regs [.v dst s.regs.exec (Vector.ofFn fun lane => reciprocal (s.regs.vsrc lane a))] next
      | _ => if known then instr.effect s.regs next else match instr with
        | .load .. | .store .. | .bufferLoad .. | .bufferStore .. | .bufferStores .. | .dsRead .. | .dsRead32 ..
        | .dsWrite .. | .dsReadTr16 .. | .dsReadTr8 .. | .ldsLoad .. | .sload .. | .cbranch .. | .atomic .. =>
          instr.effect s.regs next
        | _ => .regs [] next
    match effect with
    | .regs writes target =>
      if let .cbranch .. := instr then
        unless known do throw (.userError s!"unknown branch at {pc}")
      if known then
        let flag := s.scc
        s := writes.foldl (·.write true) s
        -- Some operations keep `SCC`.
        if let .sop2 op _ a b := instr then
          let r := s.regs
          let kept := (op.carry (r.ssrc a) (r.ssrc b) true) != (op.carry (r.ssrc a) (r.ssrc b) false)
          if kept then s := { s with scc := flag }
      else
        unless s.sknown [execReg, execReg + 1] do throw (.userError s!"unknown EXEC at {pc}")
        for dst in instr.vwrites do
          s := { s with vgprs := s.vgprs.set! dst ⟨Vector.replicate 64 0, false⟩ }
        for dst in instr.swrites do
          s := s.write false (.s dst 0)
        if setsScc instr then s := { s with scc := ⟨false, false⟩ }
      pc := target
    | .memory queue op =>
      unless s.vknown memoryRegs.1 && s.sknown (memoryRegs.2 ++ [execReg, execReg + 1]) do
        throw (.userError s!"unknown address at {pc}")
      let mut made := none
      let reads := op.reads.filterMap fun entry => if entry.1 = .lds then some entry.2 else none
      let writes := (op.written .lds).map (·.1)
      if !reads.isEmpty || !writes.isEmpty then
        unless reads.isEmpty || writes.isEmpty do throw (.userError s!"a mixed access at {pc}")
        made := some uses.size
        uses := uses.push { wave, first := interval, last := interval, writes := !writes.isEmpty
                            bytes := bitmap op.size (reads ++ writes) }
        origins := origins.push pc
      match queue with
      | .vm => vm := vm ++ [made]
      | .lgkm => lgkm := lgkm ++ [made]
      | .flat => throw (.userError s!"a flat access at {pc}")
      if let .sload dst addresses := op then
        for (address, index) in addresses.zipIdx do
          let inside := argumentBase ≤ address && address < argumentBase + 4 * arguments.size
          s := s.write inside (.s (dst + index) (arguments.getD ((address - argumentBase) / 4) 0))
      for dst in op.vregs do
        s := { s with vgprs := s.vgprs.set! dst ⟨Vector.replicate 64 0, false⟩ }
      pc := next
    | .wait vmLeft lgkmLeft =>
      if let some left := vmLeft then
        for entry in vm.take (vm.length - left) do
          if let some index := entry then uses := uses.modify index ({ · with last := interval })
        vm := vm.drop (vm.length - left)
      match lgkmLeft with
      | some 0 =>
        for entry in lgkm do
          if let some index := entry then uses := uses.modify index ({ · with last := interval })
        lgkm := []
      | some _ => throw (.userError s!"a partial wait for LDS at {pc}")
      | none => pure ()
      pc := next
    | .barrier =>
      interval := interval + 1
      pc := next
    | .exit =>
      for entry in vm ++ lgkm do
        if let some index := entry then uses := uses.modify index ({ · with last := interval })
      return { uses, steps := step + 1, intervals := interval + 1, origins }
    | .fault => throw (.userError s!"a fault at {pc}: {repr instr}")
  throw (.userError "too many steps")

def fields (text : String) : List String :=
  ((text.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")

def hexadecimal (word : String) : Nat :=
  let digit (value : Nat) (character : Char) : Nat :=
    16 * value + (if character.isDigit then character.toNat - 48 else character.toLower.toNat - 87)
  word.foldl digit 0

/-- Weaker code. `vm+n` lets `n` more vector operations stay outstanding at each partial wait, `lgkm` drops the
wait for scalar and LDS operations at `offset`, `barrier` drops the barrier there and `m0+n` moves the fills there. -/
def changed (change : String) (offset : Nat) (pc : Nat) : Instr × Nat → Instr × Nat
  | (instr, size) =>
    if offset ≠ 0 && pc ≠ offset then (instr, size) else
    match change.splitOn "+", instr with
    | ["vm", n], .waitcnt (some left) lgkm =>
      if left = 0 && offset = 0 then (instr, size) else (.waitcnt (some (left + n.toNat!)) lgkm, size)
    | ["lgkm"], .waitcnt vm true => if offset = 0 then (instr, size) else (.waitcnt vm false, size)
    | ["barrier"], .barrier => if offset = 0 then (instr, size) else (.nop 1, size)
    | ["m0", n], .smov 124 (.reg source) =>
      if offset = 0 then (instr, size) else (.sop2 .addU32 124 (.reg source) (.lit (.ofNat 32 n.toNat!)), size)
    | _, _ => (instr, size)

def main (args : List String) : IO UInt32 := do
  let [name, words, arguments, waves, x, y, z, change, offset] := args
    | throw (.userError "expected 9 arguments")
  let target ← match name with
    | "gfx950" => pure Target.gfx950
    | "gfx942" => pure Target.gfx942
    | _ => throw (.userError s!"unknown target {name}")
  let .ok entries := Decode.codeInMode target .standard ((fields (← IO.FS.readFile words)).map hexadecimal)
    | throw (.userError "the code does not decode")
  let table := entries.toArray
  let program (pc : Nat) := (table.getD pc none).map (changed change offset.toNat! pc)
  let memory := ((fields (← IO.FS.readFile arguments)).map fun word => BitVec.ofNat 32 (hexadecimal word)).toArray
  let mut all : Array (Timeline.Use 64) := #[]
  let mut origins := #[]
  let mut intervals := 0
  let mut same := true
  for wave in List.range waves.toNat! do
    if inside : wave < 64 then
      let run ← runWave program memory ⟨wave, inside⟩ [x.toNat!, y.toNat!, z.toNat!]
      IO.println s!"wave {wave}: {run.steps} instructions, {run.intervals} intervals, {run.uses.size} LDS accesses"
      if wave ≠ 0 && run.intervals ≠ intervals then same := false
      intervals := run.intervals
      all := all ++ run.uses
      origins := origins ++ run.origins
  unless same do
    IO.println "the waves pass different numbers of barriers"
    return 1
  let crossing := (all.zip origins).filter fun entry => entry.1.first < entry.1.last
  let part (writes : Bool) := crossing.filter fun entry => entry.1.writes == writes
  let sites (list : Array (Timeline.Use 64 × Nat)) := (list.map (·.2)).toList.eraseDups.length
  let furthest (list : Array (Timeline.Use 64 × Nat)) := list.foldl (fun most entry => max most (entry.1.last - entry.1.first)) 0
  IO.println s!"writes across a barrier: {(part true).size} from {sites (part true)} instructions, across at most {furthest (part true)} barriers"
  IO.println s!"reads across a barrier: {(part false).size} from {sites (part false)} instructions, across at most {furthest (part false)} barriers"
  let top := all.foldl (fun most use => max most (if use.bytes = 0 then 0 else use.bytes.log2 + 1)) 0
  IO.println s!"LDS bytes used: {top}"
  let mut buckets : Array (List (Timeline.Use 64 × Nat)) := Array.replicate intervals []
  for entry in all.zip origins do
    for interval in [entry.1.first:entry.1.last + 1] do
      buckets := buckets.modify interval (entry :: ·)
  let mut failed := 0
  for interval in List.range intervals do
    -- `Timeline.check` filters by interval. The buckets give it the same lists without scanning all accesses each time.
    let here := (buckets.getD interval []).reverse
    unless Timeline.scan (here.map (·.1)) 0 0 do
      failed := failed + 1
      if failed ≤ 3 then
        let pairs := here.flatMap fun a => (here.filter fun b => (a.1.writes && (a.1.wave != b.1.wave || a.2 != b.2)) && a.1.bytes &&& b.1.bytes != 0).map fun b =>
          (a.2, b.2)
        IO.println s!"interval {interval} fails, write and other access at {pairs.eraseDups.take 4}"
  IO.println s!"{intervals} intervals checked, {failed} rejected"
  return if failed = 0 then 0 else 1
