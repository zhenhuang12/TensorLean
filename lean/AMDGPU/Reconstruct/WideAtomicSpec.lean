import AMDGPU.Semantics.MachineRun
import AMDGPU.Semantics.MachineSpec

/-!
Expected behaviour of the 64-bit atomic operations (CDNA3 and CDNA4, table of FLAT and GLOBAL opcodes, 79 and
96 to 108). Each active lane reads and replaces 64 bits in one step. The manual gives no order between lanes.
-/

namespace AMDGPU

def Memory.read64 (memory : Memory) (address : Nat) : BitVec 64 :=
  memory.read (address + 4) ++ memory.read address

/-- The 64 bits a lane holds in two registers. -/
def Regs.pairAt (r : Regs) (first : VReg) (lane : Fin 64) : BitVec 64 :=
  (r.vgpr (first + 1))[lane] ++ (r.vgpr first)[lane]

/-- What a lane leaves where it found `old`. -/
def WideAtomicOp.leaves (op : WideAtomicOp) (r : Regs) (data compare : VReg) (lane : Fin 64)
    (old : BitVec 64) : BitVec 64 :=
  match op with
  | .add => old + r.pairAt data lane
  | .cmpswap => if old = r.pairAt compare lane then r.pairAt data lane else old
  | .swap => r.pairAt data lane
  | .sub => old - (r.pairAt data lane)
  | .smin => if old.sle (r.pairAt data lane) then old else (r.pairAt data lane)
  | .umin => if old.ule (r.pairAt data lane) then old else (r.pairAt data lane)
  | .smax => if (r.pairAt data lane).sle old then old else (r.pairAt data lane)
  | .umax => if (r.pairAt data lane).ule old then old else (r.pairAt data lane)
  | .and => old &&& (r.pairAt data lane)
  | .or => old ||| (r.pairAt data lane)
  | .xor => old ^^^ (r.pairAt data lane)
  | .inc => if (r.pairAt data lane).ule old then 0 else old + 1
  | .dec => if old = 0 ∨ (r.pairAt data lane).ult old then (r.pairAt data lane) else old - 1
  | .addF64 target => F64.withNaN target .add [old, (r.pairAt data lane)] (F64.addValue (F64.decode old) (F64.decode (r.pairAt data lane)))

namespace Machine

/-- `after` is `before` with the eight bytes at `address` replaced by `value`. -/
def Replaces (before after : Memory) (address : Nat) (value : BitVec 64) : Prop :=
  after.read64 address = value ∧ ∀ byte, byte < address ∨ address + 8 ≤ byte → after byte = before byte

/-- The turn of one lane. Lanes without an address leave memory as it was. -/
def WideTurn (r : Regs) (op : WideAtomicOp) (addresses : Lanes (Option Nat)) (data compare : VReg)
    (lane : Fin 64) (before after : Memory) : Prop :=
  match addresses[lane] with
  | some address =>
    Replaces before after address (op.leaves r data compare lane (before.read64 address))
  | none => after = before

/-- When the operation completes, its active lanes take turns in some order, with nothing between
them. `states` holds memory before each turn. A lane returns the 64 bits it found. -/
def WideAtomicExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (r : Regs) (address : Address)
    (location : Location) (queue : Queue) (op : WideAtomicOp) (dst : Option VReg)
    (data compare : VReg) (next : Nat),
    r.locate address = some location → location.queue = some queue →
    ∃ pending, (Instr.wideAtomic op dst address data compare).effect r next = .memory queue pending ∧
      pending.size = 8 ∧ pending.isAtomic = true ∧
      (∀ entry, entry ∈ pending.reads ↔ entry.1 = location.space ∧
        ∃ lane : Fin 64, r.exec[lane] = true ∧ (location.address 0)[lane] = some entry.2) ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g pending result →
        let m' := m.complete g i pending rest result
        ∃ (lanes : List (Fin 64)) (states : Nat → Memory),
          lanes.Perm ((List.finRange 64).filter fun lane =>
            r.exec[lane] && (location.address 0)[lane].isSome) ∧
          states 0 = m.memory g location.space ∧
          states lanes.length = m'.memory g location.space ∧
          ∀ n (inside : n < lanes.length),
            WideTurn r op (location.address 0) data compare lanes[n] (states n) (states (n + 1)) ∧
            ∀ first place, dst = some first → (location.address 0)[lanes[n]] = some place →
              (m'.wave g i).regs.pairAt first lanes[n] = (states n).read64 place

/-- Two waves may run them on the same 64 bits at once. The alignment of an address is that of the
whole 64 bits. -/
def WideAtomicSharedExpected : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (op : WideAtomicOp)
    (dst : Option VReg) (data compare : VReg) (next : Nat),
    r.locate address = some location → location.queue = some queue →
    ∃ pending, (Instr.wideAtomic op dst address data compare).effect r next = .memory queue pending ∧
      (∀ other : Pending, other.isAtomic = true → ∀ space byte, ¬pending.Conflicts other space byte) ∧
      ∀ access : Access, pending.Allowed access → ∀ (lane : Fin 64) place, r.exec[lane] = true →
        (location.address 0)[lane] = some place → place % 8 = 0

end Machine

end AMDGPU
