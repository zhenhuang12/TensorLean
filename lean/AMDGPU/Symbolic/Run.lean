import AMDGPU.Symbolic.SymRegs

/-!
Symbolic execution of a wave in program order. A run ends at the program end, at a chosen program
counter such as a loop head, or with an error that names the instruction. What evaluation cannot
decide is returned as a list of events, and `MetaTheory.StepSoundVal` states what each one requires.
-/

namespace AMDGPU.Symbolic

/-- Decoded instructions with their size. Entry `pc` belongs to that program counter. -/
abbrev Code := Stack (Option (Instr × Nat))

def Code.ofEntries (entries : List (Option (Instr × Nat))) : Code :=
  entries.foldr Stack.push .empty

/-- The registers an outstanding load will write. A store has `count = 0`. -/
structure Dest where
  vector : Bool
  first : Nat
  count : Nat
  deriving DecidableEq, Repr

def SymOp.dest : SymOp → Dest
  | .sload dst _ _ _ count => ⟨false, dst, count⟩
  | .vload dst _ _ _ count => ⟨true, dst, count⟩
  | .store .. => ⟨false, 0, 0⟩

def Dest.registers (dest : Dest) : List Nat := (List.range dest.count).map (dest.first + ·)

def Dest.hazard (dest : Dest) (instr : Instr) : Bool :=
  dest.registers.any ((bif dest.vector then instr.vregs else instr.sregs).contains ·)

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
  finished : Bool := false
  deriving DecidableEq, Repr

inductive Event where
  /-- The operation has to be a valid access of the plan. -/
  | access (interval : Nat) (op : SymOp)
  /-- These have to be the second and fourth words of a raw buffer resource. -/
  | resource (word1 word3 : Id)
  /-- The run assumed that the condition is not 0 (`taken`) or 0. -/
  | decided (condition : Id) (taken : Bool)
  deriving DecidableEq, Repr

/-- Whether evaluation shows that these words describe a raw buffer. -/
def rawBuffer (G : Graph) (word1 word3 : Id) : Bool :=
  match G.const? word3 with
  | some value => value.beq 0x27000 && (Simplify.width G Simplify.analysisDepth word1).ble 16
  | none => false

inductive Failure where
  | undefined (pc : Nat)
  | hazard (pc : Nat)
  | unsupported (pc : Nat)
  /-- An operation is outstanding at a barrier. -/
  | barrier (pc : Nat)
  /-- A branch needs a decision that was not given. -/
  | undecided (pc : Nat)
  | outOfSteps (pc : Nat)
  deriving DecidableEq, Repr

/-- The program counter after a target, the remaining decisions and what was assumed. -/
def Target.resolve (G : Graph) (decisions : List Bool) :
    Target → Option (Nat × List Bool × List Event)
  | .pc next => some (next, decisions, [])
  | .branch condition yes no =>
    match G.const? condition with
    | some value => some (bif (value % 2 ^ 32).beq 0 then no else yes, decisions, [])
    | none =>
      match decisions with
      | [] => none
      | taken :: rest => some (bif taken then yes else no, rest, [.decided condition taken])

/-- The entries that a wait leaves outstanding, and whether older ones may remain. -/
def keptDests (limit : Option Nat) (older : Bool) (dests : List Dest) : List Dest × Bool :=
  match limit with
  | none => (dests, older)
  | some count =>
    bif count.ble dests.length then (dests.drop (dests.length - count), false) else (dests, older)

/-- Execute the instruction at the program counter. -/
def step (code : Code) (decisions : List Bool) (p : SymPoint) :
    Except Failure (SymPoint × List Bool × List Event) :=
  match code.get p.pc with
  | none | some none => .error (.undefined p.pc)
  | some (some (instr, size)) =>
    bif p.vm.any (·.hazard instr) || p.lgkm.any (·.hazard instr) then .error (.hazard p.pc)
    else match effect instr (p.pc + size) p.regs with
    | (regs, .regs writes target) =>
      match target.resolve regs.graph decisions with
      | none => .error (.undecided p.pc)
      | some (pc, decisions, events) =>
        .ok ({ p with regs := (applyAll writes regs).1, pc := pc }, decisions, events)
    | (regs, .memory queue op resource) =>
      let events := match resource with
        | none => [.access p.interval op]
        | some (word1, word3) =>
          bif rawBuffer regs.graph word1 word3 then [.access p.interval op]
          else [.resource word1 word3, .access p.interval op]
      let regs := (op.complete p.interval regs).1
      match queue with
      | .vm => .ok ({ p with regs, pc := p.pc + size, vm := p.vm ++ [op.dest] }, decisions, events)
      | .lgkm =>
        .ok ({ p with regs, pc := p.pc + size, lgkm := p.lgkm ++ [op.dest] }, decisions, events)
    | (regs, .wait vm lgkm) =>
      match keptDests vm p.olderVm p.vm with
      | (kept, older) => .ok ({ p with
          regs, pc := p.pc + size, vm := kept, olderVm := older
          lgkm := bif lgkm then [] else p.lgkm
          olderLgkm := bif lgkm then false else p.olderLgkm }, decisions, [])
    | (regs, .barrier) =>
      bif p.vm.isEmpty && p.lgkm.isEmpty && !p.olderVm && !p.olderLgkm then
        .ok ({ p with regs, pc := p.pc + size, interval := p.interval + 1 }, decisions, [])
      else .error (.barrier p.pc)
    | (regs, .exit) => .ok ({ p with
        regs, vm := [], lgkm := [], olderVm := false, olderLgkm := false, finished := true },
        decisions, [])
    | (_, .unsupported) => .error (.unsupported p.pc)

/-- Execute at least one instruction, until the program ends or reaches one of `stops`. The events
are in program order. -/
def run (code : Code) (stops : List Nat) : (steps : Nat) → (decisions : List Bool) → SymPoint →
    Except Failure (SymPoint × List Event)
  | 0, _, p => .error (.outOfSteps p.pc)
  | steps + 1, decisions, p =>
    match step code decisions p with
    | .error failure => .error failure
    | .ok (p, decisions, events) =>
      bif p.finished || stops.any (·.beq p.pc) then .ok (p, events)
      else match run code stops steps decisions p with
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
