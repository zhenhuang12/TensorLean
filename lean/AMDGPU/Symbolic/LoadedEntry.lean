import AMDGPU.Symbolic.Checked

/-!
The entry of a kernel on firmware that does not preload arguments. The code before the main entry loads
them into the registers in which other firmware passes them. `loadsArguments` decides this from the
captured words. `MetaTheory.LoadedEntry` proves that the main code then starts in the same state.
-/

namespace AMDGPU.Symbolic.Checked

/-- A scalar load of arguments from the segment that registers 0 and 1 point to. -/
def argumentLoad (G : Graph) (bytes : Nat) : Event → Bool
  | .access 0 (.sload _ low high delta count) =>
    G.isSgpr 0 low && (G.isSgpr 1 high && ((delta % 4).beq 0 && (delta + 4 * count).ble bytes))
  | _ => false

/-- The byte of the segment from which a node was loaded. -/
def loadedFrom (G : Graph) (id : Id) : Option Nat :=
  match G.get id with
  | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
    bif G.isSgpr 0 low && (G.isSgpr 1 high && G.const? offset == some 0) then some delta else none
  | _ => none

/-- The register has its first value. -/
def keepsSgpr (S : SymRegs) (index : Nat) : Bool :=
  match S.sgpr.get index with
  | some id => S.graph.isSgpr index id
  | none => true

/-- The symbolic run from the kernel's symbol to its main entry. -/
def prologue (target : AMDGPU.Target) (mode : Decode.Mode) (words : List Nat) (entry : Nat) :
    Option (SymPoint × List Event) :=
  match Decode.codeInMode target mode words with
  | .error _ => none
  | .ok entries =>
    match run (Code.ofEntries entries) [entry] (words.length + 1) [] { regs := .launch [], pc := 0 } with
    | .error _ => none
    | .ok result => some result

/-- The run ends at the main entry with argument `k` in register `2 + k`. The segment pointer, the three
workgroup ids, `EXEC` and the work-item ids are as they were. -/
def loadsArguments (entry preloaded bytes : Nat) (last : SymPoint) (events : List Event) : Bool :=
  let G := last.regs.graph
  last.continuesAt (start entry) && last.interval.beq 0 && ordered G && G.settledBy 0 G.size &&
    events.all (argumentLoad G bytes) &&
    ((List.range preloaded).all fun k => match last.regs.sgpr.get (2 + k) with
      | some id => loadedFrom G id == some (4 * k)
      | none => false) &&
    ([0, 1, 2 + preloaded, 3 + preloaded, 4 + preloaded, execReg, execReg + 1].all (keepsSgpr last.regs) &&
      (last.regs.vgpr.get 0).isNone)

def prologueOk (target : AMDGPU.Target) (mode : Decode.Mode) (words : List Nat) (entry preloaded bytes : Nat) :
    Bool :=
  match prologue target mode words entry with
  | none => false
  | some (last, events) => loadsArguments entry preloaded bytes last events

end AMDGPU.Symbolic.Checked
