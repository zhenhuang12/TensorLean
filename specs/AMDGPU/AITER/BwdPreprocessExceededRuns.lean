import AMDGPU.AITER.BwdPreprocessServed
import AMDGPU.AITER.BwdPreprocessWaves
import AMDGPU.AITER.BwdPreprocessWrapPacked
import Mathlib.Tactic.FinCases

/-!
The launches of `BwdPreprocessExceeded` and what is evaluated for them. The modules with the evaluations
import only this one, which keeps the memory of a build low.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared.Exceeded

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- `2^32` bytes before `Out`. -/
def wrapped : Nat := 0x3ff00000000

/-- `packed` gives a varlen batch of one sequence. -/
def call (heads : Nat) (packed : Bool) : Call where
  batch := 1
  heads := heads
  headDim := 128
  longest := 3
  packed := if packed then some (3, ⟨0x2000, 8⟩) else none
  out := ⟨0x40000000000, 4294967808⟩
  dOut := ⟨0x50000000000, 4294967808⟩
  delta := ⟨wrapped, 12 * heads⟩
  outStrides := ⟨0, 128, 2 ^ 30⟩
  dOutStrides := ⟨0, 128, 2 ^ 30⟩

/-- Whether a byte belongs to the rows of `Out` or `DO` at element index `2^31` for head 0. -/
def lastRow (byte : Nat) : Bool :=
  decide (0x40100000000 ≤ byte ∧ byte < 0x40100000100 ∨ 0x50100000000 ≤ byte ∧ byte < 0x50100000100)

/-- Ones or twos in those rows, the arguments at `0x1000` and the offsets 0 and 3 at `0x2000`. -/
def memory (heads : Nat) (packed twos : Bool) (kernargs : List (Nat × Nat)) : Memory := fun byte =>
  if lastRow byte then
    (if byte % 2 = 0 then (if twos then 0x00 else 0x80) else if twos then 0x40 else 0x3f)
  else if byte = 0x2004 then 3
  else if 0x1000 ≤ byte ∧ byte < 0x2000 then
    Sample.argumentByte ((Launch.fields ⟨call heads packed, 0x1000, fun _ => 0⟩).zip kernargs) (byte - 0x1000)
  else 0

def kernargs (packed : Bool) : List (Nat × Nat) :=
  if packed then Packed.Wrap.capturedKernargs else Source.capturedKernargs

def abi (packed : Bool) : Lowering.Abi :=
  if packed then Packed.Wrap.capturedAbi else Lowering.Contract.capturedAbi

def launch (heads : Nat) (packed twos : Bool) : Launch :=
  ⟨call heads packed, 0x1000, memory heads packed twos (kernargs packed)⟩

abbrev grid (heads : Nat) (packed : Bool) : Grid := (launch heads packed false).grid 64

/-- The number of heads of the two launches. -/
inductive Heads | one | two

abbrev Heads.count : Heads → Nat
  | one => 1
  | two => 2

abbrev packet (heads : Nat) (packed twos : Bool) : Lowering.Dispatch :=
  dispatch 8 (grid heads packed) 0x1000 (launch heads packed twos).memory

def state (heads : Nat) (packed twos : Bool) (firmware : Firmware) :
    Machine (packet heads packed twos).Group (packet heads packed twos).waves :=
  Lowering.Contract.launchState (abi packed) firmware (packet heads packed twos) 0
    (launch heads packed twos).memory fun _ => 0

/-- The launch state, by cases because the wave count of the dispatch only evaluates for a closed one. -/
def start (heads : Heads) (packed twos : Bool) (firmware : Firmware) :
    Machine (grid heads.count packed).Group 8 :=
  match heads, packed, twos with
  | .one, false, false => state 1 false false firmware
  | .one, false, true => state 1 false true firmware
  | .one, true, false => state 1 true false firmware
  | .one, true, true => state 1 true true firmware
  | .two, false, false => state 2 false false firmware
  | .two, false, true => state 2 false true firmware
  | .two, true, false => state 2 true false firmware
  | .two, true, true => state 2 true true firmware

/-! ### Schedules -/

/-- What one wave does, as counts of instructions issued before each memory operation completes. `true`
stands for the vector memory queue. The last count issues instructions only. -/
abbrev Course := List (Nat × Bool) × Nat

def Course.acts (course : Course) : List Machine.Act :=
  (course.1.flatMap fun step => List.replicate step.1 .issue ++ [if step.2 then .vm else .lgkm 0]) ++
    List.replicate course.2 .issue

/-! ### What is evaluated for a code object -/

/-- The workgroup of a head. -/
def groupOf (heads : Nat) (packed : Bool) (head : Fin heads) : (grid heads packed).Group :=
  (⟨0, by change 0 < (3 + 64 - 1) / 64; decide⟩, ⟨0, Nat.one_pos⟩, head)

/-- The 8 bytes from an address on are apart from the rows at index `2^31`. -/
def apart (address : Nat) : Bool :=
  (address + 8).ble 0x40100000000 || ((0x40100000100).ble address &&
    ((address + 8).ble 0x50100000000 || (0x50100000100).ble address))

/-- Whether a wave has an operation outstanding that covers a global byte. -/
def covers (entries : Pending → List Nat) (w : Wave) (byte : Nat) : Bool :=
  w.outstanding.any fun op => (entries op).any fun low => low.ble byte && byte.blt (low + op.size)

def stored (op : Pending) : List Nat := (op.written .global).map Prod.fst
def loaded (op : Pending) : List Nat := (op.reads.filter fun entry => entry.1 = .global).map Prod.snd

/-- The loads of `Out`, and of anything below, stay apart from the rows at index `2^31`. -/
def apartOut (op : Pending) : Bool :=
  op.space == .lds || match op.reads with
    | [] => true
    | first :: rest => (0x50000000000).ble first.2 || (first :: rest).all fun entry => apart entry.2

/-- The loads of `DO` do. -/
def apartDO (op : Pending) : Bool :=
  op.space == .lds || match op.reads with
    | [] => true
    | first :: rest => first.2.blt 0x50000000000 || (first :: rest).all fun entry => apart entry.2

/-- All waves end, and the completed operations pass a check. The two checks are evaluated separately. -/
def ends (check : Pending → Bool) (program : Program) (firmware : Firmware) (packed : Bool) (first second : Fin 8 → List Machine.Act)
    (i : Fin 8) : Bool :=
  Machine.crosses program first second (start .one packed false firmware).global
    ((start .one packed false firmware).lds (groupOf 1 packed 0))
    ((start .one packed false firmware).wave (groupOf 1 packed 0)) check false (·.status == .done) i

/-- Wave 0 of head 1 is about to store its first entry. -/
def stores (program : Program) (firmware : Firmware) (packed : Bool) (first second : Fin 8 → List Machine.Act)
    (i : Fin 8) : Bool :=
  Machine.crosses program first second (start .two packed false firmware).global
    ((start .two packed false firmware).lds (groupOf 2 packed 1))
    ((start .two packed false firmware).wave (groupOf 2 packed 1)) Machine.unchecked true
    (fun w => i.val != 0 || covers stored w (wrapped + 12) && w.outstanding.all fun op => !op.isAtomic) i

/-- Wave 0 of head 0 is about to load from there. -/
def loads (program : Program) (firmware : Firmware) (packed : Bool) (acts : List Machine.Act) : Bool :=
  match Machine.waveRun? program Machine.unchecked (start .two packed false firmware).global
      ((start .two packed false firmware).lds (groupOf 2 packed 0))
      ((start .two packed false firmware).wave (groupOf 2 packed 0) 0) acts with
  | none => false
  | some (w, _) => covers loaded w (wrapped + 12)

/-- The turns of the waves of a code object for one firmware, and their evaluations. -/
structure Evidence (packed : Bool) (program : Program) (firmware : Firmware) : Prop where
  misses : ∃ first second, ∀ i,
    ends apartOut program firmware packed first second i = true ∧ ends apartDO program firmware packed first second i = true
  race : ∃ first second acts,
    (∀ i, stores program firmware packed first second i = true) ∧
      loads program firmware packed acts = true

theorem each_wave {holds : Fin 8 → Prop} (zero : holds 0) (one : holds 1) (two : holds 2) (three : holds 3)
    (four : holds 4) (five : holds 5) (six : holds 6) (seven : holds 7) : ∀ i, holds i := by
  intro i; fin_cases i <;> assumption

end AMDGPU.AITER.BwdPreprocess.Shared.Exceeded
