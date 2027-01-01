import AMDGPU.Symbolic.SymRegs

/-!
Symbolic execution of a wave in program order. A run ends at the program end, at a chosen program
counter such as a loop head, or with an error that names the instruction. What evaluation cannot
decide is returned as a list of events, and `MetaTheory.StepSoundVal` states what each one requires.
-/

namespace AMDGPU.Symbolic

/-- Decoded instructions with their size. Entry `pc` belongs to that program counter. -/
structure Code where
  size : Nat
  entries : Log (Option (Instr × Nat))
  deriving DecidableEq, Repr

namespace Code

def push (code : Code) (entry : Option (Instr × Nat)) : Code :=
  force code.size fun size => ⟨size + 1, code.entries.push size entry⟩

def ofEntries (entries : List (Option (Instr × Nat))) : Code := entries.foldl push ⟨0, .empty⟩

def get (code : Code) (pc : Nat) : Option (Option (Instr × Nat)) :=
  bif pc.blt code.size then code.entries.get pc else none

end Code

/-- Whether the operation accesses no LDS. -/
def SymOp.isGlobal : SymOp → Bool
  | .sload .. | .deliver .. => true
  | .vload _ _ _ address _ | .store _ _ address _ _ | .nload _ _ _ _ address _ _
  | .nstore _ _ _ address _ _ | .rmw _ _ _ address _ _ => match address with
    | .lds _ => false
    | _ => true
  | .tload .. | .bload .. => false

/-- How an outstanding operation uses LDS. A barrier needs its addresses, which are terms of the run that
issued it and are forgotten when another run starts from there. -/
inductive LdsUse where
  | none
  | known (op : SymOp)
  | forgotten
  deriving DecidableEq, Repr

/-- What is known about an outstanding operation: the registers it will write, and with `vector` that it
completes in issue order, which only scalar loads do not. A store has `count = 0`, also one to scratch
memory. -/
structure Dest where
  vector : Bool
  first : Nat
  count : Nat
  lds : LdsUse := .none
  /-- Whether it is a scratch load or store. -/
  scratch : Bool := false
  deriving DecidableEq, Repr

def SymOp.dest (op : SymOp) : Dest :=
  let lds := bif op.isGlobal then .none else .known op
  match op with
  | .sload dst _ _ _ count => ⟨false, dst, count, lds, false⟩
  | .vload dst _ _ _ deltas => ⟨true, dst, deltas.length, lds, false⟩
  | .tload _ dst _ _ | .bload _ dst _ _ => ⟨true, dst, 2, lds, false⟩
  -- A scratch store has written its slots when it was issued (`Pending.spills`).
  | .deliver dst _ _ values => ⟨true, dst, bif scratchReg.ble dst then 0 else values.length, lds, true⟩
  | .nload _ dst .. => ⟨true, dst, 1, lds, false⟩
  | .store .. | .nstore .. | .rmw .. => ⟨true, 0, 0, lds, false⟩

def SymOp.isLoad : SymOp → Bool
  | .store .. | .nstore .. | .rmw .. => false
  | _ => true

/-- Whether the operation is an atomic update, which has its own rule in the plan. -/
def SymOp.isUpdate : SymOp → Bool
  | .rmw .. => true
  | _ => false

def Dest.known (dest : Dest) : Option SymOp :=
  match dest.lds with
  | .known op => some op
  | _ => none

def Dest.isForgotten (dest : Dest) : Bool :=
  match dest.lds with
  | .forgotten => true
  | _ => false

/-- What another run knows of the operation. -/
def Dest.forget (dest : Dest) : Dest :=
  match dest.lds with
  | .none => dest
  | _ => { dest with lds := .forgotten }

def Dest.registers (dest : Dest) : List Nat := (List.range dest.count).map (dest.first + ·)

/-- Whether the instruction accesses a register that the operation will write. -/
def Dest.hazard (dest : Dest) (instr : Instr) : Bool :=
  !dest.count.beq 0 && force (dest.first + dest.count) fun stop =>
    (bif dest.vector then instr.vregs else instr.sregs).any fun reg =>
      dest.first.ble reg && reg.blt stop

/-- Whether the instruction may not be issued while this vector memory operation is outstanding, as
`Pending.blocks` has it: a scratch load may write registers that an earlier scratch load will write. -/
def Dest.blocks (dest : Dest) (instr : Instr) : Bool :=
  match instr with
  | .scratchLoad count dst _ => bif dest.scratch && (dst + count).ble scratchReg then
      dest.registers.any (instr.vreads.contains ·) else dest.hazard instr
  | _ => dest.hazard instr

/-- A wave between two instructions. -/
structure SymPoint where
  regs : SymRegs := {}
  pc : Nat
  /-- Barriers passed since the start of the symbolic run. -/
  interval : Nat := 0
  vm : List Dest := []
  lgkm : List Dest := []
  /-- Whether stores from before the symbolic run may still be outstanding. -/
  olderVm : Bool := false
  olderLgkm : Bool := false
  /-- Stores issued in the run with their barrier interval, if the run has loads that read them. -/
  stores : List (Nat × SymOp) := []
  finished : Bool := false
  deriving DecidableEq, Repr

inductive Event where
  /-- The operation has to be a valid access of the plan. -/
  | access (interval : Nat) (op : SymOp)
  /-- The atomic update has to change only accumulated words of the plan. -/
  | update (interval : Nat) (op : SymOp)
  /-- The load may also read bytes that its wave wrote with one of these stores. -/
  | readback (interval : Nat) (op : SymOp) (stores : List (Nat × SymOp))
  /-- The instruction needs this to have an effect. -/
  | check (check : Check)
  /-- The run assumed that the condition is not 0 (`taken`) or 0. -/
  | decided (condition : Id) (taken : Bool)
  /-- The barrier at `pc` ended `interval` with the LDS operations `ops` outstanding, and with `older` maybe
  others whose addresses are not known. Each has to be valid in the next interval too (`Plan.Carries`). Nothing
  satisfies the event with `older`. -/
  | unwaited (pc interval : Nat) (older : Bool) (ops : List SymOp)
  deriving DecidableEq, Repr

/-- Whether evaluation shows that these words describe a raw buffer. -/
def rawBuffer (G : Graph) (word1 word3 : Id) : Bool :=
  match G.const? word3 with
  | some value => rawFormat (BitVec.ofNat 32 value) && (Simplify.width G Simplify.analysisDepth word1).ble 30
  | none => false

/-- Whether evaluation shows that a check holds. -/
def Check.decided (G : Graph) : Check → Bool
  | .raw word1 word3 => rawBuffer G word1 word3
  | .full low high => Simplify.allLanes G low high
  | .aligned _ _ offset delta align => (delta % align).beq 0 &&
      (2 ^ Simplify.lowZeros G Simplify.analysisDepth offset % align).beq 0

/-- The checks that evaluation leaves open. -/
def openChecks (G : Graph) : List Check → List Event
  | [] => []
  | check :: rest => bif check.decided G then openChecks G rest else .check check :: openChecks G rest

inductive Failure where
  | undefined (pc : Nat)
  | hazard (pc : Nat)
  | unsupported (pc : Nat)
  /-- A load is to read stores of its wave before a wait has covered them. -/
  | unsettled (pc : Nat)
  /-- A branch needs a decision that was not given. -/
  | undecided (pc : Nat)
  | outOfSteps (pc : Nat)
  deriving DecidableEq, Repr

/-- The program counter after a jump, the remaining decisions and what was assumed. -/
def Jump.resolve (G : Graph) (decisions : List Bool) :
    Jump → Option (Nat × List Bool × List Event)
  | .pc next => some (next, decisions, [])
  | .branch condition yes no =>
    match G.const? condition with
    | some value => some (bif (value % 2 ^ 32).beq 0 then no else yes, decisions, [])
    | none =>
      match decisions with
      | [] => none
      | taken :: rest => some (bif taken then yes else no, rest, [.decided condition taken])

/-- The vector memory operations a wait leaves outstanding, and whether older ones may remain. -/
def keptDests (limit : Option Nat) (older : Bool) (dests : List Dest) : List Dest × Bool :=
  match limit with
  | none => (dests, older)
  | some count =>
    bif count.ble dests.length then (dests.drop (dests.length - count), false) else (dests, older)

/-- Of LDS and scalar operations, those that may be outstanding when at most `count` are. -/
def atMost (count : Nat) : List Dest → List Dest
  | [] => []
  | dest :: rest =>
    let behind := bif dest.vector then (rest.filter (·.vector)).length else 0
    bif behind.blt count then dest :: atMost count rest else atMost count rest

/-- `keptDests` for LDS and scalar operations. -/
def keptLgkmDests (limit : Option Nat) (older : Bool) (dests : List Dest) : List Dest × Bool :=
  match limit with
  | none => (dests, older)
  | some count => (atMost count dests, bif count.beq 0 then false else older)

/-- Whether a wait has covered every store. -/
def SymPoint.settled (p : SymPoint) : Bool :=
  !p.olderVm && !p.olderLgkm && p.vm.all (fun dest => !dest.count.beq 0) &&
    p.lgkm.all (fun dest => !dest.count.beq 0)

/-- Issue a memory operation. A load with `readback` reads the memory at the end of the interval. -/
def SymPoint.issue (p : SymPoint) (track readback : Bool) (regs : SymRegs) (queue : Queue)
    (op : SymOp) (next : Nat) : Except Failure (SymPoint × Event) :=
  bif readback && !(p.settled && op.isLoad) then .error (.unsettled p.pc)
  else bif op.isUpdate && !op.isGlobal then .error (.unsupported p.pc)
  else
    let p' := { p with
      regs := (op.complete ⟨p.interval, readback⟩ regs).1, pc := next
      stores := bif track && !op.isLoad then (p.interval, op) :: p.stores else p.stores }
    let event := bif readback then .readback p.interval op p.stores
      else bif op.isUpdate then .update p.interval op else .access p.interval op
    match queue with
    | .vm => bif op.isGlobal then .ok ({ p' with vm := p.vm ++ [op.dest] }, event)
      else .error (.unsupported p.pc)
    | .lgkm => .ok ({ p' with lgkm := p.lgkm ++ [op.dest] }, event)
    | .flat => .error (.unsupported p.pc)

/-- Execute the instruction at the program counter. The loads at `readbacks` may read bytes that
their own wave has stored. -/
def step (code : Code) (readbacks : List Nat) (decisions : List Bool) (p : SymPoint) :
    Except Failure (SymPoint × List Bool × List Event) :=
  force p.pc fun pc =>
  match code.get pc with
  | none | some none => .error (.undefined pc)
  | some (some (instr, size)) =>
    bif p.vm.any (·.blocks instr) || p.lgkm.any (·.hazard instr) then .error (.hazard p.pc)
    else match effect instr (pc + size) p.regs with
    | (regs, .regs writes target checks) =>
      match target.resolve regs.graph decisions with
      | none => .error (.undecided p.pc)
      | some (pc, decisions, events) =>
        .ok ({ p with regs := (applyAll writes regs).1, pc := pc }, decisions,
          openChecks regs.graph checks ++ events)
    | (regs, .memory queue op checks) =>
      match p.issue (!readbacks.isEmpty) (readbacks.any (·.beq p.pc)) regs queue op (pc + size) with
      | .error failure => .error failure
      | .ok (p', event) => .ok (p', decisions, openChecks regs.graph checks ++ [event])
    | (regs, .wait vm lgkm) =>
      match keptDests vm p.olderVm p.vm, keptLgkmDests lgkm p.olderLgkm p.lgkm with
      | (vm, olderVm), (lgkm, olderLgkm) =>
        .ok ({ p with regs, pc := pc + size, vm, olderVm, lgkm, olderLgkm }, decisions, [])
    | (regs, .barrier) =>
      .ok ({ p with regs, pc := pc + size, interval := p.interval + 1 }, decisions,
        let ops := p.lgkm.filterMap (·.known)
        let older := p.olderLgkm || p.lgkm.any (·.isForgotten)
        bif ops.isEmpty && !older then [] else [.unwaited pc p.interval older ops])
    | (regs, .exit) => .ok ({ p with
        regs, vm := [], lgkm := [], olderVm := false, olderLgkm := false, finished := true },
        decisions, [])
    | (_, .unsupported) => .error (.unsupported p.pc)

/-- Execute at least one instruction, until the program ends or reaches one of `stops`. The events
are in program order. -/
def run (code : Code) (stops : List Nat) (steps : Nat) (decisions : List Bool) (p : SymPoint)
    (readbacks : List Nat := []) : Except Failure (SymPoint × List Event) :=
  match steps with
  | 0 => .error (.outOfSteps p.pc)
  | steps + 1 =>
    match step code readbacks decisions p with
    | .error failure => .error failure
    -- The record is taken apart for the same reason as in `SymM.bind`.
    | .ok (⟨⟨graph, sgpr, vgpr, scc, shared⟩, pc, interval, vm, lgkm, olderVm, olderLgkm, stores,
        finished⟩, decisions, events) =>
      let p : SymPoint := ⟨⟨graph, sgpr, vgpr, scc, shared⟩, pc, interval, vm, lgkm, olderVm,
        olderLgkm, stores, finished⟩
      bif p.finished || stops.any (·.beq p.pc) then .ok (p, events)
      else match run code stops steps decisions p readbacks with
        | .error failure => .error failure
        | .ok (last, rest) => .ok (last, events ++ rest)

/-- A graph with the given nodes, the first one having index 0. -/
def Graph.ofNodes (nodes : List Node) : Graph :=
  nodes.foldl (fun G node => (G.push node.op node.args).1) .empty

/-- Launch registers of which some are known words. The others are symbols. -/
def SymRegs.launch (known : List (SReg × Word)) : SymRegs :=
  known.foldl (fun S entry =>
    match lit entry.2 S with
    | (S, id) => { S with sgpr := S.sgpr.insert entry.1 id }) {}

end AMDGPU.Symbolic
