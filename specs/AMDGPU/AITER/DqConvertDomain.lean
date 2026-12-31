import AMDGPU.Target
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-!
Which launches of FA2's `flash_bwd_convert_dq_kernel` AITER's assembly `dq_convert` serves, for BF16
and head sizes above 64 up to 128. The PTX domain is the one of `flash_bwd_convert_dq_kernel_spec`.

AITER's gradient kernel multiplies its sums by the scale before it adds them to the accumulator, so
`dq_convert` receives the scaled accumulator and only converts it. The accumulator has AITER's
layout: rows of `d` binary32 numbers, by batch, head and row, or by head and row when a batch holds
sequences of several lengths.

`storeOffset` and `loadOffset` transcribe the 32-bit and 64-bit arithmetic of the four captured code
objects. The certificate of the gfx950 object for one length proves that its instructions compute them.
For the other three this is not proved.
-/

namespace AMDGPU.AITER.DqConvert

/-- The quantities of one launch of the PTX kernel. Strides count elements. -/
structure Input where
  varlen : Bool
  batch : Nat
  heads : Nat
  headDim : Nat
  /-- The rows of sequence `b`. -/
  length : Nat → Nat
  /-- The first row of sequence `b` in a tensor that joins all sequences. -/
  first : Nat → Nat
  /-- All rows of such a tensor. -/
  totalRows : Nat
  rowStride : Nat
  headStride : Nat
  batchStride : Nat
  deterministic : Bool
  splits : Nat
  /-- The key length, on which AITER's choice of a kernel depends. -/
  keys : Nat

/-- The part of the PTX domain that AITER's choice of a kernel and its addresses depend on. -/
structure InDomain (x : Input) : Prop where
  headDim : x.headDim % 8 = 0 ∧ 96 < x.headDim ∧ x.headDim ≤ 128
  splits : 1 ≤ x.splits ∧ x.splits ≤ 132 ∧ (x.deterministic = false → x.splits = 1)
  strides : x.rowStride % 8 = 0 ∧ x.headStride % 8 = 0 ∧ x.batchStride % 8 = 0
  fixed : x.varlen = false → ∀ b, x.length b = x.length 0
  within : x.varlen = true → ∀ b < x.batch, x.first b + x.length b ≤ x.totalRows

/-- What AITER's `flash_attn_func` and `flash_attn_varlen_func` do with the conversion, for a call
without dropout, bias, ALiBi, sliding window and sink. -/
inductive Decision where
  /-- `TORCH_CHECK(batch_size > 0)`, `asm_mha_bwd.cu:66` and `asm_mha_varlen_bwd.cu:86`. -/
  | rejected
  /-- Composable Kernel sums the splits and converts. Fixed lengths of at most 16 go there,
  `mha.py:2840` in `581579ab` and `:2533` in `e7d2453f`. So do deterministic calls, `:2690`, `:2811`,
  `:3659` and `:3676` in `581579ab`, `:2404` and `:3295` in `e7d2453f`. -/
  | composableKernel
  /-- `dq_shuffle` permutes a BF16 accumulator. On gfx950 a fixed length with at most 256 keys goes
  there, deterministic or not, `mha.py:2795`, `:2811` and `:2867` in `581579ab`. -/
  | dqShuffle
  | dqConvert
  deriving DecidableEq, Repr

def decision (target : Target) (x : Input) : Decision :=
  if x.batch = 0 then .rejected
  else if x.varlen = false ∧ x.length 0 ≤ 16 then .composableKernel
  else if x.varlen = false ∧ target = .gfx950 ∧ x.keys ≤ 256 then .dqShuffle
  else if x.deterministic then .composableKernel
  else .dqConvert

/-- The low 32 bits, as a `s_load_dword` or a 32-bit operation leaves them. -/
def low (value : Nat) : Nat := value % 2 ^ 32

/-- What `v_mul_i32_i24` makes of the low 24 bits of a factor. -/
def signed24 (value : Nat) : Int :=
  if value % 2 ^ 24 < 2 ^ 23 then value % 2 ^ 24 else (value % 2 ^ 24 : Nat) - 2 ^ 24

namespace Input

variable (x : Input)

/-- Strides in bytes. -/
def storeRow : Nat := 2 * x.rowStride
def storeHead : Nat := 2 * x.headStride
def storeBatch : Nat := 2 * x.batchStride
def loadRow : Nat := 4 * x.headDim
def loadHead : Nat := (if x.varlen then x.totalRows else x.length 0) * x.loadRow
def loadBatch : Nat := x.heads * x.loadHead

/-- Byte offsets of row `i` of sequence `b` and head `h` in dQ and in the accumulator. -/
def storeExact (b h i : Nat) : Nat :=
  (if x.varlen then x.first b * x.storeRow else b * x.storeBatch) + h * x.storeHead + i * x.storeRow

def loadExact (b h i : Nat) : Nat :=
  (if x.varlen then x.first b * x.loadRow else b * x.loadBatch) + h * x.loadHead + i * x.loadRow

/-- The 32-bit offset of row `r` of a tile inside the buffer, for a row stride of `row` bytes. A
wave handles 16 rows, four at a time, and a lane computes the offset of its pair of rows with
`v_mul_i32_i24`. -/
def pairOffset (row r : Nat) : Nat :=
  ((r / 4 * 4 * low row + r % 2 * low row + (r % 4 / 2 * 2 : Nat) * signed24 (low row)) % 2 ^ 32).toNat

/-- The start of the buffer of a tile. gfx942 adds the tile and the head of a fixed length in 32
bits. -/
def base (target : Target) (sequence tile head : Nat) : Nat :=
  if target = .gfx942 ∧ x.varlen = false then sequence + low (tile + low head)
  else sequence + tile + head

/-- The byte offset at which the code stores row `i`. gfx950 multiplies the tile in 64 bits. -/
def storeOffset (target : Target) (b h i : Nat) : Nat :=
  x.base target (if x.varlen then x.first b * low x.storeRow else b * low x.storeBatch)
    (if target = .gfx950 then i / 64 * low (64 * x.storeRow) else low (i / 64 * 64 * x.storeRow))
    (h * low x.storeHead) + pairOffset x.storeRow (i % 64)

/-- The byte offset from which it loads row `i` of the accumulator. gfx950 reads 64-bit strides. -/
def loadOffset (target : Target) (b h i : Nat) : Nat :=
  let stride (value : Nat) := if target = .gfx950 then value else low value
  x.base target (if x.varlen then x.first b * x.loadRow else b * stride x.loadBatch)
    (low (i / 64 * 64 * x.loadRow)) (h * stride x.loadHead) + i % 64 * x.loadRow

/-- `num_records` of the buffer of the tile that holds row `i`. Accesses beyond it are dropped. -/
def storeRecords (target : Target) (b i : Nat) : Nat :=
  let rest := x.length b - i / 64 * 64
  low ((if target = .gfx950 then min rest 64 else rest) * x.storeRow)

def loadRecords (b i : Nat) : Nat := low ((x.length b - i / 64 * 64) * x.loadRow)

/-- The code loads and stores row `i` of sequence `b` and head `h` at its place, within the buffer. -/
def RowExact (target : Target) (b h i : Nat) : Prop :=
  x.storeOffset target b h i = x.storeExact b h i ∧
  pairOffset x.storeRow (i % 64) + 2 * x.headDim ≤ x.storeRecords target b i ∧
  x.loadOffset target b h i = x.loadExact b h i ∧
  i % 64 * x.loadRow + 4 * x.headDim ≤ x.loadRecords b i

end Input

/-- The launches that `dq_convert` serves: AITER starts it, and it finds every row. -/
def Served (target : Target) (x : Input) : Prop :=
  decision target x = .dqConvert ∧
  ∀ b < x.batch, ∀ h < x.heads, ∀ i < x.length b, x.RowExact target b h i

/-- The launches for which AITER starts it although it misses some row. -/
def Misaddressed (target : Target) (x : Input) : Prop :=
  decision target x = .dqConvert ∧
  ∃ b < x.batch, ∃ h < x.heads, ∃ i < x.length b, ¬x.RowExact target b h i

/-- Every launch of the PTX domain is in exactly one of the four sets. -/
def NoRemainderExpected : Prop :=
  ∀ (target : Target) (x : Input), InDomain x →
    (decision target x = .rejected ∨ decision target x = .composableKernel ∨
      decision target x = .dqShuffle ∨ Served target x ∨ Misaddressed target x) ∧
    ¬(Served target x ∧ Misaddressed target x)

/-- Bounds that suffice for every row, in bytes. -/
structure Bounds (target : Target) (x : Input) : Prop where
  /-- The row stride is a positive signed 24-bit number, and rows do not overlap. -/
  row : 2 * x.headDim ≤ x.storeRow ∧ x.storeRow < 2 ^ 23
  head : x.storeHead < 2 ^ 32
  batch : x.varlen = false → x.storeBatch < 2 ^ 32
  /-- One head of one sequence, in the accumulator and, on gfx942, in dQ. -/
  sequence : ∀ b < x.batch, x.length b * x.loadRow < 2 ^ 32 ∧
    (target = .gfx942 → x.length b * x.storeRow < 2 ^ 32)
  loadHead : target = .gfx942 → x.loadHead < 2 ^ 32
  /-- gfx942 with one length: the accumulator of one sequence, and the last head's place in dQ. -/
  fixed : target = .gfx942 → x.varlen = false → x.loadBatch < 2 ^ 32 ∧
    x.heads * x.storeHead + x.length 0 * x.storeRow < 2 ^ 32

def BoundsSufficeExpected : Prop :=
  ∀ (target : Target) (x : Input), InDomain x → decision target x = .dqConvert →
    Bounds target x → Served target x

/-- Each limit is real: a launch that AITER passes on and that exceeds it is misaddressed. -/
structure LimitsExpected : Prop where
  /-- From 4194304 elements between rows on. -/
  row : ∀ (target : Target) (x : Input), decision target x = .dqConvert → 2 ^ 23 ≤ x.storeRow →
    0 < x.heads → (∃ b < x.batch, 4 < x.length b) → Misaddressed target x
  /-- From 2147483648 elements between heads on. -/
  head : ∀ (target : Target) (x : Input), decision target x = .dqConvert → 2 ^ 32 ≤ x.storeHead →
    1 < x.heads → (∃ b < x.batch, 0 < x.length b) → Misaddressed target x
  /-- From 2147483648 elements between sequences of one length on. -/
  batch : ∀ (target : Target) (x : Input), decision target x = .dqConvert → 2 ^ 32 ≤ x.storeBatch →
    x.varlen = false → 0 < x.heads → 1 < x.batch → 0 < x.length 1 → Misaddressed target x
  /-- gfx942 with one length: from an accumulator offset of 2^32 bytes within a sequence on. -/
  accumulator : ∀ x : Input, decision .gfx942 x = .dqConvert → x.varlen = false →
    0 < x.batch → (∃ h < x.heads, ∃ i < x.length 0,
      2 ^ 32 ≤ h * x.loadHead + i / 64 * 64 * x.loadRow) → Misaddressed .gfx942 x

end AMDGPU.AITER.DqConvert
