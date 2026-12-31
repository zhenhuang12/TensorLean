import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.CopySpec

/-!
`cp.async` with its fill, as one row. PTX copies `size` bytes for each lane, the first `srcSize` of them from
global memory and zeros after them. Each copy is one step. Copies to one address leave the bytes of one lane.

A copy of 8 or 16 bytes takes several AMD stores, and each lands on its own. So lanes that store to one address
get turns, and the whole copy of a lane is done before the next lane starts. Lanes with different addresses can
share a turn.
-/

namespace AMDGPU.Lowering.Rows

/-- The registers and addresses of a copy. `src` and `dst` address byte `k`. `entry`, `saved` and `below` are
SGPR pairs. -/
structure AsyncCopy where
  size : Nat
  srcSize : VSrc
  src : Nat → Address
  dst : Nat → Address
  temp : Nat
  entry : Nat
  saved : Nat
  below : Nat

namespace AsyncCopy

def byteCode (c : AsyncCopy) (k : Nat) : List Instr :=
  fillBefore c.temp c.saved c.below k c.srcSize ++ ([.narrowLoad ⟨false, false, .word⟩ c.temp (c.src k), waitAll] ++
    (fillAfter c.saved ++ [.narrowStore false false c.temp (c.dst k), waitAll]))

/-- The copies of the active lanes in `mask`. -/
def turnStart (c : AsyncCopy) (mask : BitVec 64) : List Instr :=
  [.smov execReg (.lit (mask.extractLsb' 0 32)), .smov (execReg + 1) (.lit (mask.extractLsb' 32 32)),
    .sand64 execReg (.reg execReg) (.reg c.entry)]

def turnCode (c : AsyncCopy) (mask : BitVec 64) : List Instr :=
  c.turnStart mask ++ (List.range c.size).flatMap c.byteCode

def code (c : AsyncCopy) (turns : List (BitVec 64)) : List Instr :=
  [.smov64 c.entry (.reg execReg)] ++ (turns.flatMap c.turnCode ++ [.smov64 execReg (.reg c.entry)])

def sregs (c : AsyncCopy) : List Nat :=
  [c.entry, c.entry + 1, c.saved, c.saved + 1, c.below, c.below + 1, execReg, execReg + 1]

/-- The registers of the copy do not overlap. -/
structure Apart (c : AsyncCopy) : Prop where
  entry : c.entry + 1 < c.saved
  saved : c.saved + 1 < c.below
  below : c.below + 1 < execReg
  size : c.srcSize ≠ .vgpr c.temp
  sizeScalar : ∀ index : Nat, c.srcSize = .scalar (.reg index) → index < c.entry
  vector : ∀ k < c.size, c.temp ∉ Instr.addressRegs (c.src k) ++ Instr.addressRegs (c.dst k)
  scalar : ∀ k < c.size, ∀ index : Nat,
    index ∈ Instr.addressScalars (c.src k) ++ Instr.addressScalars (c.dst k) → index < c.entry

end AsyncCopy

/-- Every lane has a turn of its own. -/
def laneTurns : List (BitVec 64) := (List.range 64).map (BitVec.twoPow 64)

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- `value` is byte `k` of a copy whose first `count` bytes come from `source`: a value that a load may
return at some time from `start` to `m`, or 0. -/
def Copied (program : Program) (g : Group) (start m : Machine Group waves) (space : Space) (source count k : Nat)
    (value : BitVec 8) : Prop :=
  if k < count then ∃ seen : Machine Group waves, start.Reachable program seen ∧ seen.Reachable program m ∧
    seen.Visible g .vector space (source + k) value
  else value = 0

/-- `cp.async` of `size` bytes, a different `srcSize` in each lane, and any overlap of the destinations. The
bytes from `srcSize` on are not read. Nothing is outstanding at the end, so a wait for the copy may pass. -/
def AsyncCopyExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : AsyncCopy) (turns : List (BitVec 64)) (from' to' : Nat → Location) (loadQueue storeQueue : Queue)
    (fromSpace toSpace : Space) (source target : Fin 64 → Nat),
    let r := (start.wave g i).regs
    let active (lane : Fin 64) := r.exec[lane] = true
    let count (lane : Fin 64) := (r.vsrc lane c.srcSize).toNat
    -- The code has the lanes of one turn only, which could change the window of a flat address.
    c.Apart → c.size ≤ 2 ^ 32 → loadQueue ≠ .flat → storeQueue ≠ .flat →
    (∀ k < c.size, r.locate (c.src k) = some (from' k) ∧ (from' k).queue = some loadQueue ∧
      (from' k).space = fromSpace ∧
      ∀ lane, active lane → k < count lane → ((from' k).address 0)[lane] = some (source lane + k)) →
    (∀ k < c.size, r.locate (c.dst k) = some (to' k) ∧ (to' k).queue = some storeQueue ∧ (to' k).space = toSpace ∧
      ∀ lane, active lane → ((to' k).address 0)[lane] = some (target lane + k)) →
    -- PTX requires aligned destinations.
    (∀ lane, active lane → target lane % c.size = 0) →
    (∀ lane, active lane → ∀ k < c.size, own toSpace (target lane + k)) →
    (∀ lane, active lane → ∃ mask ∈ turns, mask.getLsbD lane = true) →
    (∀ mask ∈ turns, ∀ a b : Fin 64, active a → active b → mask.getLsbD a = true → mask.getLsbD b = true →
      a ≠ b → target a ≠ target b) →
    Performs program g i own (c.code turns) start fun m =>
      (∀ lane, active lane → ∃ winner, active winner ∧ target winner = target lane ∧ ∀ k < c.size,
        Copied program g start m fromSpace (source winner) (count winner) k
          (m.memory g toSpace (target lane + k))) ∧
      (∀ space byte, own space byte →
        (∀ lane, active lane → space = toSpace → byte < target lane ∨ target lane + c.size ≤ byte) →
        m.memory g space byte = start.memory g space byte) ∧
      (m.wave g i).regs.exec = r.exec ∧ Keeps r (m.wave g i).regs [c.temp] c.sregs

/-- One turn is enough when no two lanes have one destination, and a turn for each lane always is. -/
def AsyncCopyTurnsExpected : Prop :=
  (∀ lane : Fin 64, (BitVec.allOnes 64).getLsbD lane = true) ∧
  (∀ lane : Fin 64, ∃ mask ∈ laneTurns, mask.getLsbD lane = true) ∧
  ∀ mask ∈ laneTurns, ∀ a b : Fin 64, mask.getLsbD a = true → mask.getLsbD b = true → a = b

end AMDGPU.Lowering.Rows
