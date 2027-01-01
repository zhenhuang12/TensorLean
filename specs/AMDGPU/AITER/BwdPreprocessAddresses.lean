import AMDGPU.Symbolic.Checked
import AMDGPU.Symbolic.Wide

/-!
The atoms of the addresses that a compiled `_bwd_preprocess` computes: its arguments, the workgroup ids,
`q_start` and `q_end`, and products of two of them. `Shape` says where a code object has its arguments.

`BwdPreprocessAddressesSound` proves that the atoms stand for the arguments of a launch, and
`BwdPreprocessCover` compares the accesses with the source in these terms.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked

/-- How many instructions may lie between a comparison and the use of its result. A kernel computes the first
element of up to 128 rows in between. -/
def guardDepth : Nat := 140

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
  /-- Which strides of the inputs are passed in 64 bits, as in `Call.wide`. -/
  wide : Nat := 0
  deriving Repr

namespace Shape

variable (s : Shape)

/-! Arguments are numbered by their dwords in a kernarg segment whose strides all take 32 bits. `position` is
the dword where an argument is. -/

def afterB : Nat := if s.oneB then 12 else 13
def afterH : Nat := if s.oneH then s.afterB else s.afterB + 1
/-- `cu_seqlens_q` is aligned to 8 bytes. -/
def offsets : Nat := (s.afterH + 1) / 2 * 2
def longest : Nat := if s.varlen then s.offsets + 2 else s.afterH

/-- The first place from `start` on for stride `k`. One of 64 bits is aligned to 8 bytes. -/
def strideFrom (k start : Nat) : Nat := if s.wide.testBit k then (start + 1) / 2 * 2 else start
def strideSize (k : Nat) : Nat := if s.wide.testBit k then 2 else 1

/-- The dword where stride `k` is. -/
def strideAt : Nat → Nat
  | 0 => s.strideFrom 0 6
  | k + 1 => s.strideFrom (k + 1) (strideAt k + s.strideSize k)

def position (index : Nat) : Nat :=
  if s.wide = 0 ∨ index < 6 then index
  else if index < 12 then s.strideAt (index - 6)
  else
    let after := s.strideAt 5 + s.strideSize 5
    if s.varlen = true ∧ s.offsets ≤ index then (after + (s.afterH - 12) + 1) / 2 * 2 + (index - s.offsets)
    else after + (index - 12)

/-- The number of the argument at a dword. Of a stride only the low dword has one, and the padding in front of
`cu_seqlens_q` has none. -/
def numbered (dword : Nat) : Option Nat :=
  bif s.wide.beq 0 then some dword else (List.range 18).find? fun index =>
    (s.position index).beq dword && !(s.varlen && (s.afterH.ble index && index.blt s.offsets))

/-- Atoms for the workgroup ids and for `q_start` and `q_end`. -/
def group (axis : Nat) : Nat := 100 + axis
def qStart : Nat := 110
def qEnd : Nat := 111

/-- An atom for the product of two atoms that are no products themselves. -/
def product (a b : Nat) : Option Nat :=
  if a < 200 ∧ b < 200 then some (1000 + 200 * min a b + max a b) else none

/-- The number of the argument that a node reads. -/
def argument (G : Graph) (id : Id) : Option Nat :=
  match G.get id with
  | some ⟨.sgpr index, []⟩ => if 2 ≤ index ∧ index < 2 + s.preloaded then s.numbered (index - 2) else none
  | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
    if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 && delta % 4 == 0 && delta < 400 then
      s.numbered (delta / 4) else none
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

/-- Bytes of the raw buffers that the kernel makes. An access from there on does nothing. -/
def records : Nat := 0x7ffffffe

/-- The pointer argument in front of a raw buffer, whose second word holds 16 bits of address. -/
def pointer (G : Graph) (low high : Id) : Option Nat := do
  let first ← s.argument G low
  match G.get high with
  | some ⟨.lanes (.bin .and), [word, bits]⟩ =>
    let second ← s.argument G word
    if second = first + 1 ∧ G.const? bits = some 0xffff then some first else none
  | _ => none

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
