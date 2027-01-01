import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Symbolic.Replay.BwdFused942Paths

/-! Data of the certificate for the LDS accesses of the captured `bwd_kernel_fused_noncausal` kernel of gfx942. A workgroup has 256 work items, that is four waves. The kernel fills and reads LDS buffers in 8 barrier
intervals of each pass of the first loop and in 6 of the second.

Waves 0 and 2 hold the same tiles, and so do waves 1 and 3. In some intervals both store the same half words. All other
accesses of two waves in one interval are free of conflicts. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Footprint Symbolic.Replay.Loops942

/-- LDS of the kernel in bytes. -/
def ldsSize : Nat := 16384

/-! ### Data of the certificate

Compiled code proposes the values. The kernel checks them below. -/

/-- The first wave that holds the same tiles. -/
def twin (wave : Fin 4) : Fin 4 := if wave.val < 2 then wave else ⟨wave.val - 2, by omega⟩

/-- The indices of the work items of a wave. -/
def indices (wave : Nat) : Except Unit Nat := .ok (Lanes.ofWords fun lane => BitVec.ofNat 32 (64 * wave + lane.val))

evaluate_def indices_0 := indices 0
evaluate_def indices_1 := indices 1
evaluate_def indices_2 := indices 2
evaluate_def indices_3 := indices 3

def pick {α : Type} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- `EXEC` is full, and `v0` is the index of the work item. -/
def launched (wave : Fin 4) : List (Op × Nat) :=
  [(.sgpr 126, Lanes.full), (.sgpr 127, Lanes.full),
    (.vgpr 0, pick indices_0 indices_1 indices_2 indices_3 wave)]

/-- The registers at the end of a run that decide the addresses of the runs after it. -/
def found (result : SymPoint × List Event) (facts : Facts) (registers : List Op) (lanes : List (Nat × Nat)) :
    Except Unit (List (Op × Nat) × List (Nat × Nat × Nat)) :=
  let G := result.1.regs.graph
  let log := facts.values G
  .ok (registers.filterMap fun register => (after result.1 log facts.registers [register]).bind (·.head?),
    lanes.filterMap fun (register, lane) => (match result.1.regs.vgpr.get register with
      | some id => laneOf facts G log lane G.size id
      | none => facts.lane register lane).map fun word => (register, lane, word))

/-- The accesses of a wave without its number: the interval, whether it writes, and the bytes. -/
def listed (view : Option (List (Use 4))) : Except String (List (Nat × Bool × Nat)) :=
  match view with
  | some uses => .ok (uses.map fun use => (use.first, use.writes, use.bytes))
  | none => .error "an address is not known"

def uses (wave : Fin 4) (list : List (Nat × Bool × Nat)) : List (Use 4) :=
  list.map fun entry => ⟨wave, entry.1, entry.1, entry.2.1, entry.2.2, fun _ => 0⟩

/-- All registers with a known value, and the lanes of `v255`. -/
def every : List Op := (List.range 128).map .sgpr ++ (List.range 512).map .vgpr
def saved : List (Nat × Nat) := (List.range 64).map (255, ·)

/-- The facts that a pass reproduces. -/
def lasting (again : SymPoint × List Event) : Nat → Facts → Facts
  | 0, facts => facts
  | fuel + 1, facts =>
    let log := facts.values again.1.regs.graph
    lasting again fuel {
      registers := facts.registers.filter fun entry => leads again.1 facts ⟨[entry], []⟩ log
      lanes := facts.lanes.filter fun entry => leads again.1 facts ⟨[], [entry]⟩ log }

/-- The facts at the head of a loop. -/
def foundHead (result again : SymPoint × List Event) (facts : Facts) :
    Except Unit (List (Op × Nat) × List (Nat × Nat × Nat)) :=
  (found result facts every saved).map fun both =>
    let facts := lasting again 4 ⟨both.1, both.2⟩
    (facts.registers, facts.lanes)

/-- The facts at the head of the second loop, which hold on both ways to it. -/
def foundSecond (wave : Fin 4) (middle : Facts) : Except Unit (List (Op × Nat) × List (Nat × Nat × Nat)) := do
  let first ← found between middle every saved
  let second ← found queriesOnly ⟨launched wave, []⟩ every saved
  let facts := lasting again₂ 4 ⟨first.1.filter second.1.contains, first.2.filter second.2.contains⟩
  return (facts.registers, facts.lanes)

evaluate_def found₁_0 := foundHead enter again₁ ⟨launched 0, []⟩
evaluate_def found₂_0 := found exit₁ ⟨found₁_0.1, found₁_0.2⟩ every saved
evaluate_def found₃_0 := foundSecond 0 ⟨found₂_0.1, found₂_0.2⟩
evaluate_def found₁_1 := foundHead enter again₁ ⟨launched 1, []⟩
evaluate_def found₂_1 := found exit₁ ⟨found₁_1.1, found₁_1.2⟩ every saved
evaluate_def found₃_1 := foundSecond 1 ⟨found₂_1.1, found₂_1.2⟩
evaluate_def found₁_2 := foundHead enter again₁ ⟨launched 2, []⟩
evaluate_def found₂_2 := found exit₁ ⟨found₁_2.1, found₁_2.2⟩ every saved
evaluate_def found₃_2 := foundSecond 2 ⟨found₂_2.1, found₂_2.2⟩
evaluate_def found₁_3 := foundHead enter again₁ ⟨launched 3, []⟩
evaluate_def found₂_3 := found exit₁ ⟨found₁_3.1, found₁_3.2⟩ every saved
evaluate_def found₃_3 := foundSecond 3 ⟨found₂_3.1, found₂_3.2⟩

def facts₀ (wave : Fin 4) : Facts := ⟨launched wave, []⟩
def facts₁ (wave : Fin 4) : Facts :=
  let found := pick found₁_0 found₁_1 found₁_2 found₁_3 wave
  ⟨found.1, found.2⟩
def facts₂ (wave : Fin 4) : Facts :=
  let found := pick found₂_0 found₂_1 found₂_2 found₂_3 wave
  ⟨found.1, found.2⟩
def facts₃ (wave : Fin 4) : Facts :=
  let found := pick found₃_0 found₃_1 found₃_2 found₃_3 wave
  ⟨found.1, found.2⟩

/-- The registers that a wave has in common with its twin: at launch the 19 scalar registers that hold the kernel
arguments and the position of the workgroup, and `EXEC`. -/
def common₀ : Common := ⟨0xc000000000000000000000000007ffff,
  0x0⟩

/-- The registers of `next` that are common after the run. -/
def kept (run : SymPoint × List Event) (facts : Fin 4 → Facts) (partners : List (Fin 4 × Fin 4)) (common next : Common) :
    Common :=
  partners.foldl (fun next pair =>
    let G := run.1.regs.graph
    let alike := same common G ((facts pair.1).values G) ((facts pair.2).values G)
    let bits (registers : Nat) (holds : Nat → Bool) : Nat := (List.range registers).foldl (fun all register =>
      bif holds register then all ||| 1 <<< register else all) 0
    { scalars := next.scalars &&& bits 128 fun register => keeps run.1 common ⟨1 <<< register, 0⟩ alike 512
      vectors := next.vectors &&& bits 512 fun register => keeps run.1 common ⟨0, 1 <<< register⟩ alike 512 }) next

/-- The common registers at the head of a loop, from those before it. -/
def keptHead (run again : SymPoint × List Event) (before facts : Fin 4 → Facts) (partners : List (Fin 4 × Fin 4))
    (common : Common) : Common :=
  let start := kept run before partners common ⟨2 ^ 128 - 1, 2 ^ 512 - 1⟩
  (List.range 4).foldl (fun common _ => kept again facts partners common common) start

def twins : List (Fin 4 × Fin 4) := [(2, 0), (3, 1)]
def others : List (Fin 4 × Fin 4) := [(1, 0), (2, 0), (3, 0)]

deriving instance Lean.ToExpr for Common

evaluate_def common₁ := (.ok (keptHead enter again₁ facts₀ facts₁ twins common₀) : Except Unit Common)
evaluate_def common₂ := (.ok (kept exit₁ facts₁ twins common₁ ⟨2 ^ 128 - 1, 2 ^ 512 - 1⟩) : Except Unit Common)
evaluate_def common₃ := (.ok (keptHead between again₂ facts₂ facts₃ twins common₂) : Except Unit Common)

-- The registers that all waves have in common.
evaluate_def all₁ := (.ok (keptHead enter again₁ facts₀ facts₁ others common₀) : Except Unit Common)
evaluate_def all₂ := (.ok (kept exit₁ facts₁ others all₁ ⟨2 ^ 128 - 1, 2 ^ 512 - 1⟩) : Except Unit Common)
evaluate_def all₃ := (.ok (kept between facts₂ others all₂ ⟨2 ^ 128 - 1, 2 ^ 512 - 1⟩) : Except Unit Common)

def enter' : Stretch 4 := ⟨enter.1, enter.2, false, facts₀, common₀⟩
def again₁' : Stretch 4 := ⟨again₁.1, again₁.2, true, facts₁, common₁⟩
def exit₁' : Stretch 4 := ⟨exit₁.1, exit₁.2, false, facts₁, common₁⟩
def between' : Stretch 4 := ⟨between.1, between.2, false, facts₂, common₂⟩
def again₂' : Stretch 4 := ⟨again₂.1, again₂.2, true, facts₃, common₃⟩
def exit₂' : Stretch 4 := ⟨exit₂.1, exit₂.2, false, facts₃, common₃⟩
def leave' : Stretch 4 := ⟨leave.1, leave.2, false, fun _ => ⟨[], []⟩, ⟨0, 0⟩⟩

def view (stretch : Stretch 4) (wave : Fin 4) : Option (List (Use 4)) :=
  stretch.view ldsSize twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave

def leads' (stretch next : Stretch 4) (wave : Fin 4) : Bool :=
  stretch.reaches next 512 twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave

evaluate_def enterUses_0 := listed (view enter' 0)
evaluate_def enterUses_1 := listed (view enter' 1)
evaluate_def enterUses_2 := listed (view enter' 2)
evaluate_def enterUses_3 := listed (view enter' 3)
evaluate_def again₁Uses_0 := listed (view again₁' 0)
evaluate_def again₁Uses_1 := listed (view again₁' 1)
evaluate_def again₁Uses_2 := listed (view again₁' 2)
evaluate_def again₁Uses_3 := listed (view again₁' 3)
evaluate_def betweenUses_0 := listed (view between' 0)
evaluate_def betweenUses_1 := listed (view between' 1)
evaluate_def betweenUses_2 := listed (view between' 2)
evaluate_def betweenUses_3 := listed (view between' 3)
evaluate_def again₂Uses_0 := listed (view again₂' 0)
evaluate_def again₂Uses_1 := listed (view again₂' 1)
evaluate_def again₂Uses_2 := listed (view again₂' 2)
evaluate_def again₂Uses_3 := listed (view again₂' 3)

def enterUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick enterUses_0 enterUses_1 enterUses_2 enterUses_3 wave)
def again₁Uses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick again₁Uses_0 again₁Uses_1 again₁Uses_2 again₁Uses_3 wave)
def betweenUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick betweenUses_0 betweenUses_1 betweenUses_2 betweenUses_3 wave)
def again₂Uses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick again₂Uses_0 again₂Uses_1 again₂Uses_2 again₂Uses_3 wave)

/-- The runs of the kernel in order, with their accesses. -/
def program : List (Stretch 4 × (Fin 4 → List (Use 4))) :=
  [(enter', enterUses), (again₁', again₁Uses), (exit₁', again₁Uses), (between', betweenUses), (again₂', again₂Uses),
    (exit₂', again₂Uses), (leave', fun _ => [])]

/-- No access crosses a barrier, and the loops have barriers. -/
def brief : Bool := (pieces program).all fun piece => (!piece.repeats || Nat.ble 1 piece.period) &&
  piece.uses.all fun use => use.last.blt (piece.period + 1)

/-- The check for `m` passes of the first loop and `n` of the second. -/
def passes (m n : Nat) : Bool :=
  check (barriers (pieces program) [1, m, 1, 1, n, 1, 1] + 1) (laid 0 (pieces program) [1, m, 1, 1, n, 1, 1])

def keeps' (stretch : Stretch 4) (common next : Common) (wave : Fin 4) : Bool :=
  keeps stretch.last common next (same common stretch.last.regs.graph
    ((stretch.facts wave).values stretch.last.regs.graph) ((stretch.facts 0).values stretch.last.regs.graph)) 512

end AMDGPU.Timeline.BwdFused942
