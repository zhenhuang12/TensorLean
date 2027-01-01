import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Symbolic.Replay.BwdFused950

/-! Data of the certificate for the LDS accesses of the captured `bwd_kernel_fused_noncausal` kernel of gfx950. A workgroup has 256 work items, that is four waves. The kernel fills and reads LDS buffers in 14 barrier
intervals of each pass of the first loop and in 8 of the second.

Waves 0 and 2 hold the same tiles, and so do waves 1 and 3. In some intervals both store the same half words. All other
accesses of two waves in one interval are free of conflicts. -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Footprint Symbolic.Replay.Loops950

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

def exec : List Op := [.sgpr 126, .sgpr 127]

/-- The scalar registers that the compiler keeps in lanes of `v255`. -/
def saved : List (Nat × Nat) := [(255, 4), (255, 9)]

/-- The accesses of a wave without its number: the interval, whether it writes, and the bytes. -/
def listed (view : Option (List (Use 4))) : Except String (List (Nat × Bool × Nat)) :=
  match view with
  | some uses => .ok (uses.map fun use => (use.first, use.writes, use.bytes))
  | none => .error "an address is not known"

def uses (wave : Fin 4) (list : List (Nat × Bool × Nat)) : List (Use 4) :=
  list.map fun entry => ⟨wave, entry.1, entry.1, entry.2.1, entry.2.2, fun _ => 0⟩

def registers₁ : List Op := exec ++ [0, 1, 178, 184, 254].map .vgpr ++ (List.range 40).map fun k => .vgpr (196 + k)
def registers₂ : List Op := exec ++ [0, 1, 178, 254].map .vgpr
def registers₃ : List Op := exec ++ ([107, 109, 111, 113, 115, 117, 119, 121, 126] ++ (List.range 18).map (128 + ·)).map .vgpr

evaluate_def found₁_0 := found enter ⟨launched 0, []⟩ registers₁ saved
evaluate_def found₂_0 := found exit₁ ⟨found₁_0.1, found₁_0.2⟩ registers₂ saved
evaluate_def found₃_0 := found between ⟨found₂_0.1, found₂_0.2⟩ registers₃ []
evaluate_def found₁_1 := found enter ⟨launched 1, []⟩ registers₁ saved
evaluate_def found₂_1 := found exit₁ ⟨found₁_1.1, found₁_1.2⟩ registers₂ saved
evaluate_def found₃_1 := found between ⟨found₂_1.1, found₂_1.2⟩ registers₃ []
evaluate_def found₁_2 := found enter ⟨launched 2, []⟩ registers₁ saved
evaluate_def found₂_2 := found exit₁ ⟨found₁_2.1, found₁_2.2⟩ registers₂ saved
evaluate_def found₃_2 := found between ⟨found₂_2.1, found₂_2.2⟩ registers₃ []
evaluate_def found₁_3 := found enter ⟨launched 3, []⟩ registers₁ saved
evaluate_def found₂_3 := found exit₁ ⟨found₁_3.1, found₁_3.2⟩ registers₂ saved
evaluate_def found₃_3 := found between ⟨found₂_3.1, found₂_3.2⟩ registers₃ []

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
def common₁ : Common := ⟨0xc0000c03ffffffc003ffff32f6ff7fff,
  0xffffffffffffff4ff03c3ffcfff00c020400000000000000000000000000000000000000000002⟩
def common₂ : Common := ⟨0xc0000c0ffffffffffffffffeffffffff,
  0xffffffffffff0000ffffffffffffff7ffffc3ffcfff00c0207ffffffffffffffffffffffffc3fc0000000000000002⟩
def common₃ : Common := ⟨0xc0000c0ffffffffffcffff0effff71ff,
  0xffffffffffff0000ffffffffffffff7ffffffffffffffffff7fffffffcffff800003ffffffc0000040003e00000000⟩

/-- The registers that all waves have in common. -/
def all₁ : Common := ⟨0xc0000c03ffffffc003ffff32f6ff37ff,
  0x40003003fcff000c020400000000000000000000000000000000000000000002⟩
def all₂ : Common := ⟨0xc0000c0ffffffffffffffffeffffffff,
  0xffffffffffff000000000000000000700ff003fcff000c020400000003000000000000000000000000000000000002⟩
def all₃ : Common := ⟨0xc000000ffffffffffcffff0effcc21f3,
  0xffffffffffff00000000000002000040000000000000000000000000040ff080000000000000000000000000000000⟩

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

end AMDGPU.Timeline.BwdFused950
