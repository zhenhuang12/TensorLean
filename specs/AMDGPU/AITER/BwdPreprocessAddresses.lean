import AMDGPU.Symbolic.Checked
import AMDGPU.Symbolic.Linear

/-!
Whether the global accesses of a compiled `_bwd_preprocess` are those of the source. For every wave and
lane the check compares the guard and the offset of each load and store with `off_o`, `off_do`,
`off_delta` and `mask_m` of `bwd.py:2794-2848`, as linear forms over the arguments and workgroup ids.

`MetaTheory.Linear` proves that these forms have the values of the program's nodes. That the atoms stand
for the arguments of a launch is not proved here, so no statement about launches rests on this check yet.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked

/-- What the check is told about a code object. A wrong entry makes the check fail. -/
structure Shape where
  waves : Nat
  preBlock : Nat
  headDim : Nat
  varlen : Bool
  /-- Which of `stride_delta_b`, `stride_delta_h` and `max_seqlen_q` are compiled in as 1. -/
  oneB : Bool
  oneH : Bool
  oneLongest : Bool
  /-- 16 divides `max_seqlen_q` of a dense batch, so 16 consecutive rows have the same mask. -/
  blocks : Bool
  /-- Number of argument dwords that the firmware may preload, as the descriptor has it. -/
  preloaded : Nat
  deriving Repr

namespace Shape

variable (s : Shape)

/-- An argument in dwords of the kernarg segment, or the constant 1. -/
def deltaB : Affine := if s.oneB then ⟨1, []⟩ else ⟨0, [(12, 1)]⟩
def afterB : Nat := if s.oneB then 12 else 13
def deltaH : Affine := if s.oneH then ⟨1, []⟩ else ⟨0, [(s.afterB, 1)]⟩
def afterH : Nat := if s.oneH then s.afterB else s.afterB + 1
/-- `cu_seqlens_q` is aligned to 8 bytes. -/
def offsets : Nat := (s.afterH + 1) / 2 * 2
def longest : Nat := if s.varlen then s.offsets + 2 else s.afterH

/-- Atoms for the workgroup ids and for `q_start` and `q_end`. -/
def group (axis : Nat) : Nat := 100 + axis
def qStart : Nat := 110
def qEnd : Nat := 111

/-- An atom for the product of two atoms that are no products themselves. -/
def product (a b : Nat) : Option Nat :=
  if a < 200 ∧ b < 200 then some (1000 + 200 * min a b + max a b) else none

/-- The dword of the kernarg segment that a node reads. -/
def argument (G : Graph) (id : Id) : Option Nat :=
  match G.get id with
  | some ⟨.sgpr index, []⟩ => if 2 ≤ index ∧ index < 2 + s.preloaded then some (index - 2) else none
  | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
    if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 && delta % 4 == 0 && delta < 400 then
      some (delta / 4) else none
  | _ => none

/-- Whether a pointer is `cu_seqlens_q + 4 * batch`, as 64-bit addition with a carry. -/
def rowPointer (G : Graph) (low high : Id) : Bool :=
  match G.get low, G.get high with
  | some ⟨.lanes (.sop2 .addU32), [pointer, shifted]⟩,
      some ⟨.lanes (.addCarry false false), [upper, shiftedUpper, carry]⟩ =>
    s.argument G pointer == some s.offsets && s.argument G upper == some (s.offsets + 1) &&
    match G.get shifted, G.get shiftedUpper, G.get carry with
    | some ⟨.lanes (.bin .shl), [batch, two]⟩,
        some ⟨.lanes (.wide .shl true), [batch', sign, two', zero]⟩,
        some ⟨.lanes (.carry .addU32), [pointer', shifted', _]⟩ =>
      G.isSgpr (3 + s.preloaded) batch && batch' == batch && pointer' == pointer &&
      shifted' == shifted && G.const? two == some 2 && G.const? two' == some 2 &&
      G.const? zero == some 0 &&
      match G.get sign with
      | some ⟨.lanes (.bin .sar), [batch'', bits]⟩ => batch'' == batch && G.const? bits == some 31
      | _ => false
    | _, _, _ => false
  | _, _ => false

def node (G : Graph) (id : Id) : Option Affine :=
  match s.argument G id with
  | some index => some ⟨0, [(index, 1)]⟩
  | none =>
    match G.get id with
    | some ⟨.sgpr index, []⟩ =>
      if 2 + s.preloaded ≤ index ∧ index < 5 + s.preloaded then
        some ⟨0, [(group (index - 2 - s.preloaded), 1)]⟩ else none
    | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
      if s.varlen && s.rowPointer G low high && G.const? offset == some 0 then
        if delta = 0 then some ⟨0, [(qStart, 1)]⟩ else if delta = 4 then some ⟨0, [(qEnd, 1)]⟩ else none
      else none
    | _ => none

def uniform (G : Graph) (wave : Nat) : Uniform where
  item := 64 * wave
  node := s.node G
  product := product

def times (x y : Affine) : Affine := ((x.expand product y).map Affine.tidy).getD ⟨0, []⟩

/-- `offs_m[row]`, and `q_start` in front of it. -/
def row (m : Nat) : Affine := Affine.tidy (Affine.add ⟨m, []⟩ ⟨0, [(group 0, s.preBlock)]⟩)
def packedRow (m : Nat) : Affine := if s.varlen then (s.row m).add ⟨0, [(qStart, 1)]⟩ else s.row m

/-- `mask_m[row]` -/
def mask (m : Nat) : Guard :=
  .less (s.row m) (if s.varlen then Affine.add ⟨0, [(qEnd, 1)]⟩ ⟨0, [(qStart, 2 ^ 32 - 1)]⟩
    else if s.oneLongest then ⟨1, []⟩ else ⟨0, [(s.longest, 1)]⟩)

/-- Whether a guard says that row `m` is active. -/
def guards (guard : Guard) (m : Nat) : Bool :=
  guard = s.mask m || (s.blocks && (List.range 16).any fun k => guard = s.mask (m / 16 * 16 + k))

/-- Byte offset of element `d` of the row. The strides are three arguments from `first` on. -/
def input (first m d : Nat) : Affine :=
  let index := ((times ⟨0, [(group 1, 1)]⟩ ⟨0, [(first, 1)]⟩).add
    (times ⟨0, [(group 2, 1)]⟩ ⟨0, [(first + 1, 1)]⟩)).add
      ((times (s.packedRow m) ⟨0, [(first + 2, 1)]⟩).add ⟨d, []⟩)
  (index.scale 2).tidy

def delta (m : Nat) : Affine :=
  ((((times ⟨0, [(group 1, 1)]⟩ s.deltaB).add (times ⟨0, [(group 2, 1)]⟩ s.deltaH)).add
    (s.packedRow m)).scale 4).tidy

/-- Bytes of the raw buffers that the kernel makes. An access from there on does nothing. -/
def records : Nat := 0x7ffffffe

/-- An access of `size` bytes `extra` bytes after a masked offset, as row and first element. The row is
the coefficient of the row stride, and the element what is left of the offset. A lane that never
accesses memory has none. -/
inductive Access where
  | never
  | row (m d : Nat)
  deriving DecidableEq, Repr

def Access.isRow : Access → Bool
  | .never => false
  | .row .. => true

def readInput (first : Nat) (masked : Masked) (extra size : Nat) : Option Access :=
  match masked.guard with
  | .const false => if records ≤ masked.outside.toNat then some .never else none
  | .less .. =>
    let m := ((masked.offset.terms.find? (·.1 == first + 2)).map (·.2)).getD 0 / 2
    let start := s.input first m 0
    let d := (masked.offset.constant + 2 ^ 32 - start.constant) % 2 ^ 32 / 2 + extra / 2
    if m < s.preBlock ∧ 2 * d + size ≤ 2 * s.headDim ∧ s.guards masked.guard m ∧
        records ≤ masked.outside.toNat ∧
        (masked.offset.add ⟨extra, []⟩).tidy = s.input first m d then some (.row m d) else none
  | _ => none

def readDelta (masked : Masked) : Option Access :=
  match masked.guard with
  | .const false => if records ≤ masked.outside.toNat then some .never else none
  | .less .. =>
    let m := (masked.offset.constant + 2 ^ 32 - (s.delta 0).constant) % 2 ^ 32 / 4
    if m < s.preBlock ∧ s.guards masked.guard m ∧ records ≤ masked.outside.toNat ∧
        masked.offset.tidy = s.delta m then some (.row m 0) else none
  | _ => none

/-- The pointer argument in front of a raw buffer, whose second word holds 16 bits of address. -/
def pointer (G : Graph) (low high : Id) : Option Nat := do
  let first ← s.argument G low
  match G.get high with
  | some ⟨.lanes (.bin .and), [word, bits]⟩ =>
    let second ← s.argument G word
    if second = first + 1 ∧ G.const? bits = some 0xffff then some first else none
  | _ => none

/-- Every access of an event, or `none` if it is not one of the source. -/
def accesses (G : Graph) (event : Event) : Option (List (Nat × Access)) :=
  let lanes := (List.range s.waves).flatMap fun wave => (List.finRange 64).map (wave, ·)
  let inputs (address : Symbolic.Address) (deltas : List Nat) (size : Nat) : Option (List (Nat × Access)) :=
    match address with
    | .buffer low high offset size' => do
      let first ← if G.const? size' = some records then s.pointer G low high else none
      let strides ← if first = 0 then some 6 else if first = 2 then some 9 else none
      let found ← lanes.mapM fun lane => do
        let masked ← G.masked (s.uniform G lane.1) depth lane.2 offset
        deltas.mapM fun extra => (s.readInput strides masked extra size).map fun access =>
          match access with
          | .never => []
          | .row m d => (List.range (size / 2)).map fun k => (first, .row m (d + k))
      some found.flatten.flatten
    | _ => none
  match event with
  | .access _ (.vload _ _ _ (.lds _) _) | .access _ (.store _ _ (.lds _) _) | .check _ => some []
  | .access _ (.sload ..) => some []
  | .access _ (.vload _ _ _ address deltas) => inputs address deltas 4
  | .access _ (.nload _ _ _ _ address delta _) => inputs address [delta] 2
  | .access _ (.store _ _ (.buffer low high offset size) [(0, _)]) => do
    let first ← if G.const? size = some records then s.pointer G low high else none
    if first = 4 then lanes.mapM fun lane => do
      let masked ← G.masked (s.uniform G lane.1) depth lane.2 offset
      (s.readDelta masked).map (4, ·)
    else none
  | _ => none

/-- Every global access is one of the source, every active `Delta` entry is stored once, and every
element of both inputs is loaded. -/
def check (target : Target) (words : List Nat) : Bool :=
  match trace target words 64 with
  | none => false
  | some (last, events) =>
    let G := last.regs.graph
    s.preloaded ≤ 16 &&
    match events.mapM (s.accesses G) with
    | none => false
    | some all =>
      let all := all.flatten
      let entries := all.filter fun access => access.1.beq 4 && access.2.isRow
      let elements (first : Nat) := (all.filter fun access => access.1.beq first).filterMap fun access =>
        match access.2 with | .never => none | .row m d => some (s.headDim * m + d)
      let covered (first : Nat) :=
        let found := (elements first).foldl (fun found k => found.set! k true)
          (Array.replicate (s.preBlock * s.headDim) false)
        found.all id
      entries.length == s.preBlock &&
        (List.range s.preBlock).all (fun m => entries.any (·.2 == .row m 0)) && covered 0 && covered 2

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
