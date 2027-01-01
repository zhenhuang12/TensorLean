import AMDGPU.Lowering.Instr.DoubleSpec
import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Reconstruct.WideAtomicSpec

/-!
`atom` and `red` on `.u64`, `.s64`, `.b64` and `.f64`. The address of shared memory is the generic one of
`cvta.shared`, since `flat_atomic_*_x2` also reaches LDS.
-/

namespace AMDGPU.Lowering.Rows

/-- The value left in memory, on unsigned values. -/
def Atom.wideResult (op : Atom) (signed : Bool) (old b c : Nat) : Nat :=
  let read (a : Nat) : Int := IntType.read ⟨signed, .w64⟩ a
  match op with
  | .add => (old + b) % 2 ^ 64
  | .inc => if b ≤ old then 0 else old + 1
  | .dec => if old = 0 ∨ b < old then b else old - 1
  | .min => if read old ≤ read b then old else b
  | .max => if read b ≤ read old then old else b
  | .and => old &&& b
  | .or => old ||| b
  | .xor => old ^^^ b
  | .exch => b
  | .cas => if old = b then c else old

def Atom.wideOpcode (op : Atom) (signed : Bool) : WideAtomicOp :=
  match op with
  | .add => .add
  | .inc => .inc
  | .dec => .dec
  | .min => if signed then .smin else .umin
  | .max => if signed then .smax else .umax
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .exch => .swap
  | .cas => .cmpswap

/-- The integer operations, and `add` of `.f64`, which rounds once. -/
def WideAtomValueExpected : Prop :=
  (∀ (op : Atom) (signed : Bool) (old b c : BitVec 64),
    ((op.wideOpcode signed).eval old (if op = .cas then c else b) b).toNat = op.wideResult signed old.toNat b.toNat c.toNat) ∧
  ∀ (target : Target) (old b : BitVec 64), F64.decode ((WideAtomicOp.addF64 target).eval old b 0) =
    (Exact.add (F64.decode old) (F64.decode b)).round F64.rounded

/-- `add` of `.f32` in shared memory, `DS_ADD_F32`: one rounding, denormals kept. In global memory the manual leaves the
result of `ADD_F32` open (`Device.atomicAdd`). -/
def SharedFloatAtomExpected : Prop :=
  ∀ (target : Target) (old b : Word), F32.decode ((AtomicOp.addF32 target).eval old b 0) =
    (Exact.add (F32.decode old) (F32.decode b)).round F32.rounded

/-- Memory with the eight bytes at an address replaced. -/
def _root_.AMDGPU.Memory.write64 (memory : Memory) (place : Nat) (value : BitVec 64) : Memory :=
  (memory.write place (value.extractLsb' 0 32)).write (place + 4) (value.extractLsb' 32 32)

/-- One lane's turn. -/
def wideAtomTurn (r : Regs) (op : WideAtomicOp) (addresses : Lanes (Option Nat)) (data compare : Nat)
    (memory : Memory) (lane : Fin 64) : Memory :=
  match addresses[lane] with
  | some place => memory.write64 place
      (op.eval (memory.read64 place) (r.pairAt data lane) (if op = .cmpswap then r.pairAt compare lane else 0))
  | none => memory

/-- The active lanes take turns in some order, each in one step, on the memory that the operation finds. Where
no other workgroup has a store that is not written back, that is the current memory. A lane gets the 64 bits from before its turn. -/
def WideAtomRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (op : WideAtomicOp)
    (dst : Option Nat) (data compare next : Nat),
    r.locate address = some location → location.queue = some queue →
    let turn := wideAtomTurn r op (location.address 0) data compare
    ∃ pending, (Instr.wideAtomic op dst address data compare).effect r next = .memory queue pending ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g pending result →
        let m' := m.complete g i pending rest result
        ∃ (memory : Memory) (order : List (Fin 64)),
          m.Finds g pending memory ∧
          ((∀ byte, pending.WritesAt .global byte → m.Current g byte) → memory = m.memory g location.space) ∧
          order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && (location.address 0)[lane].isSome) ∧
          m'.memory g location.space = order.foldl turn memory ∧
          (∀ other, other ≠ location.space → m'.memory g other = m.memory g other) ∧
          (∀ h, h ≠ g → m'.lds h = m.lds h) ∧
          (∀ register, dst = some register → ∀ lane : Fin 64,
            (m'.wave g i).regs.pairAt register lane =
              if r.exec[lane] then
                match (location.address 0)[lane] with
                | some place =>
                  ((order.takeWhile (· ≠ lane)).foldl turn memory).read64 place
                | none => 0
              else rest.regs.pairAt register lane) ∧
          Keeps rest.regs (m'.wave g i).regs (dst.toList.flatMap fun register => [register, register + 1]) []

end AMDGPU.Lowering.Rows
