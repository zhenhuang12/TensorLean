import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.FlowGridSpec
import AMDGPU.Reconstruct.LoopedGlobalCasesSpec

/-! The decoded program of `Rows` as a whole grid: a loop with two barriers and an exchange through LDS in each pass, whose
number of passes is an argument. The program is an input for testing the verifier and corresponds to no kernel. -/

namespace AMDGPU.Timeline.Rows

open Symbolic Separation

/-- `EXEC` is full, and `v0` is the number of the work item. -/
def facts (wave : Fin 2) : Facts where
  registers := [(.sgpr 126, (0xffffffff : Word).toNat * Lanes.ones), (.sgpr 127, (0xffffffff : Word).toNat * Lanes.ones),
    (.vgpr 0, Lanes.ofWords fun lane => BitVec.ofNat 32 (64 * wave.val + lane.val))]

def stretch (back leave : SymPoint × List Event) (n : Fin 2) : Stretch 2 :=
  let run := if n = 0 then back else leave
  ⟨run.1, run.2, false, facts, ⟨0, 0⟩⟩

/-- A pass is followed by another one or by the last. -/
def next (n : Fin 2) : List (Fin 2) := if n = 0 then [0, 1] else []

def head : Head where
  point := { regs := .launch [(126, 0xffffffff), (127, 0xffffffff)], pc := 0, olderVm := true }
  known := [(126, 0xffffffff), (127, 0xffffffff)]

/-- The checks that hold of the whole program: LDS, the order of the values, and the ends of the runs. `limit` is the size of
LDS in bytes. -/
def whole (words : List Nat) (limit : Nat) : Bool := match pass words true, pass words false with
  | some back, some leave =>
    flows limit 128 1 2 id (stretch back leave) next && back.1.continuesAt head.point && leave.1.finished &&
      (stretch back leave 0).prompt && (stretch back leave 1).prompt
  | _, _ => false

/-- The program passes. It is refused without the barrier between the store to LDS and the load, without the one between
the load and the store of the next pass, and with too little LDS. -/
def WholeCheckedExpected : Prop :=
  whole good 512 = true ∧ whole (words 0x04010e08 0x00150501 (filled := 0xbf800000)) 512 = false ∧
  whole (words 0x04010e08 0x00150501 (read := 0xbf800000)) 512 = false ∧ whole good 508 = false

/-- The launch of a grid of `groups` full workgroups. -/
structure Launch {groups : Nat} (start : Machine (Fin groups) 2) (regs : Fin groups → Fin 2 → Regs) (base stride rows : Nat) :
    Prop where
  wave : ∀ g i, start.wave g i = { regs := regs g i, pc := 0 }
  stale : ∀ cache g byte value, ¬start.stale cache g byte value
  registers : Start (fun g i => waveEnv start.global (regs g i) fun _ => start.lds g) base stride rows
  full : ∀ g i, (regs g i).sgpr 126 = 0xffffffff ∧ (regs g i).sgpr 127 = 0xffffffff
  /-- `s[0:3]` is a raw buffer that holds all rows. -/
  raw : ∀ g i, RawWords ((regs g i).sgpr 1) ((regs g i).sgpr 3)
  records : ∀ g i, rows * stride ≤ ((regs g i).sgpr 2).toNat
  aligned : base % 4 = 0 ∧ stride % 4 = 0

/-- For any number of workgroups and rows, any stride, pointer and contents of memory, in every interleaving: the program
neither faults nor races nor hangs, and keeps the wait states. Then word `128 g + k` of every row has the value that `v2` had at
launch in work item `127 - k` of workgroup `g`, and no other byte has changed. -/
def RowsGridExpected : Prop := ∀ (target : Target) (groups : Nat) (start : Machine (Fin groups) 2)
    (regs : Fin groups → Fin 2 → Regs) (base stride rows : Nat) (access : Access) (entries : List (Option (Instr × Nat))),
  Decode.codeInMode target .standard good = .ok entries → Launch start regs base stride rows → 0 < rows → 512 * groups ≤ stride →
  rows * stride < 2 ^ 32 → access.ldsBytes = 512 → (∀ byte, base ≤ byte → byte < base + rows * stride → access.writable byte) →
  let place (row : Nat) (g : Fin groups) (i : Fin 2) (lane : Fin 64) := base + (row * stride + (128 * g.val + (64 * i.val + lane.val)) * 4)
  start.Meets target (Decode.program entries) access (fun _ => False) fun memory =>
    (∀ row < rows, ∀ g i lane, memory.read (place row g i lane) = ((regs g i.rev).vgpr 2)[lane.rev]) ∧
    ∀ byte, (∀ row < rows, ∀ g i lane, byte < place row g i lane ∨ place row g i lane + 4 ≤ byte) →
      memory byte = start.global byte

end AMDGPU.Timeline.Rows
