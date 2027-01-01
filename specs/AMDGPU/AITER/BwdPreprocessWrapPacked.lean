import AMDGPU.AITER.BwdPreprocessWrap

/-!
The defect of `BwdPreprocessWrap` for a varlen batch. With `IS_VARLEN` the kernel loads `q_start` and
`q_end` of batch `bid` from `cu_seqlens_q` and adds `q_start * stride` to the element index, in 32 bits
too (`bwd.py:2797-2822`). AITER passes batch strides 0 and a `Delta` of shape `(heads, rows)`. The
launch below has two sequences of 65600 rows with 128 heads of size 128, 4.3 GB for each input.
-/

namespace AMDGPU.AITER.BwdPreprocess.Packed

open AMDGPU.Lowering (Firmware)

/-- The arguments of a varlen kernel. `shared` holds the ones it shares with the dense kernel. -/
structure Args where
  shared : BwdPreprocess.Args
  /-- `cu_seqlens_q` -/
  offsets : BitVec 64

/-- Size in bytes and value of each argument, in declaration order. -/
def Args.fields (a : Args) : List (Nat × Nat) :=
  a.shared.fields.take 11 ++ [(8, a.offsets.toNat), (4, a.shared.maxSeqlen.toNat)]

/-- Sizes of the compiled kernel's arguments, with the two hidden pointers. -/
def argumentSizes : List Nat := [8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 8, 8]

/-- Memory holds every argument, little endian, at the offset that `kernargs` gives it. -/
def Args.Passed (a : Args) (kernargs : List (Nat × Nat)) (kernarg : BitVec 64) (memory : Memory) :
    Prop :=
  ∀ entry ∈ a.fields.zip kernargs, ∀ k < entry.1.1,
    (memory (kernarg.toNat + entry.2.1 + k)).toNat = entry.1.2 / 2 ^ (8 * k) % 2 ^ 8

namespace Args

variable (a : Args) (memory : Memory) {grid : Grid} (t : Row grid)

/-- `cu_seqlens_q[batch]` -/
def offset (batch : Nat) : Int := (memory.read (a.offsets.toNat + 4 * batch)).toInt

/-- Rows from the sequence's length on are masked. -/
def Active : Prop := (t.query : Int) < a.offset memory (t.batch + 1) - a.offset memory t.batch

/-- Element index of row `t.query` of the sequence, as an exact integer. -/
def outIndex : Int := a.shared.outIndex t + a.offset memory t.batch * a.shared.strideOutM.toInt
def dOutIndex : Int := a.shared.dOutIndex t + a.offset memory t.batch * a.shared.strideDOutM.toInt
def deltaIndex : Int := a.shared.deltaIndex t + a.offset memory t.batch

def outAddress : Nat := a.shared.out.toNat + 2 * (a.outIndex memory t).toNat
def dOutAddress : Nat := a.shared.dOut.toNat + 2 * (a.dOutIndex memory t).toNat

end Args

/-- Bytes the kernel may read: the first 17 dwords of the kernarg segment, `cu_seqlens_q` and the 256
bytes of every active input row. -/
def Readable (a : Args) (grid : Grid) (kernarg : BitVec 64) (memory : Memory) (byte : Nat) : Prop :=
  (kernarg.toNat ≤ byte ∧ byte < kernarg.toNat + 68) ∨
  (a.offsets.toNat ≤ byte ∧ byte < a.offsets.toNat + 4 * (grid.y + 1)) ∨
  ∃ t : Row grid, a.Active memory t ∧
    ((a.outAddress memory t ≤ byte ∧ byte < a.outAddress memory t + 256) ∨
      (a.dOutAddress memory t ≤ byte ∧ byte < a.dOutAddress memory t + 256))

/-- Bytes of the active `Delta` entries. -/
def Written (a : Args) (grid : Grid) (memory : Memory) (byte : Nat) : Prop :=
  ∃ t : Row grid, a.Active memory t ∧
    a.shared.delta.toNat + 4 * (a.deltaIndex memory t).toNat ≤ byte ∧
    byte < a.shared.delta.toNat + 4 * (a.deltaIndex memory t).toNat + 4

def access (shared : Nat) (a : Args) (grid : Grid) (kernarg : BitVec 64) (memory : Memory) :
    Access where
  readable := Readable a grid kernarg memory
  writable := Written a grid memory
  ldsBytes := shared

/-- Whole buffers of any size, apart from each other and below address `2^48`, and offsets that start
at 0, do not decrease and end within `rows`. -/
structure StoragePre (kernargs : List (Nat × Nat)) (a : Args) (grid : Grid) (kernarg : BitVec 64)
    (memory : Memory) (rows outBytes dOutBytes deltaBytes : Nat) : Prop where
  arguments : a.Passed kernargs kernarg memory
  kernarg_aligned : kernarg.toNat % 8 = 0
  queries : 64 * grid.x ≤ 2 ^ 31
  pointers : a.shared.out.toNat + outBytes ≤ 2 ^ 48 ∧ a.shared.dOut.toNat + dOutBytes ≤ 2 ^ 48 ∧
    a.shared.delta.toNat + deltaBytes ≤ 2 ^ 48 ∧ a.offsets.toNat + 4 * (grid.y + 1) ≤ 2 ^ 48
  pointers_aligned : a.shared.out.toNat % 16 = 0 ∧ a.shared.dOut.toNat % 16 = 0 ∧
    a.shared.delta.toNat % 16 = 0 ∧ a.offsets.toNat % 4 = 0
  offsets_start : a.offset memory 0 = 0
  offsets_grow : ∀ b < grid.y, a.offset memory b ≤ a.offset memory (b + 1) ∧
    a.offset memory (b + 1) ≤ rows ∧
    a.offset memory (b + 1) - a.offset memory b ≤ a.shared.maxSeqlen.toInt
  out_index : ∀ t : Row grid, a.Active memory t →
    0 ≤ a.outIndex memory t ∧ 2 * (a.outIndex memory t + 128) ≤ outBytes
  dOut_index : ∀ t : Row grid, a.Active memory t →
    0 ≤ a.dOutIndex memory t ∧ 2 * (a.dOutIndex memory t + 128) ≤ dOutBytes
  delta_index : ∀ t : Row grid, a.Active memory t →
    0 ≤ a.deltaIndex memory t ∧ 4 * (a.deltaIndex memory t + 1) ≤ deltaBytes
  injective : ∀ t u : Row grid, a.Active memory t → a.Active memory u →
    a.deltaIndex memory t = a.deltaIndex memory u → t = u
  separate : ∀ byte, a.shared.delta.toNat ≤ byte → byte < a.shared.delta.toNat + deltaBytes →
    ¬(a.shared.out.toNat ≤ byte ∧ byte < a.shared.out.toNat + outBytes) ∧
    ¬(a.shared.dOut.toNat ≤ byte ∧ byte < a.shared.dOut.toNat + dOutBytes) ∧
    ¬(a.offsets.toNat ≤ byte ∧ byte < a.offsets.toNat + 4 * (grid.y + 1)) ∧
    ¬(kernarg.toNat ≤ byte ∧ byte < kernarg.toNat + 68)

/-- The arguments AITER passes for contiguous tensors: `Out` and `DO` of shape `(rows, heads, 128)` and
its own `Delta` of shape `(heads, rows)`. -/
structure Contiguous (a : Args) (grid : Grid) (rows : Nat) : Prop where
  grid_x : (grid.x : Int) = (a.shared.maxSeqlen.toInt + 63) / 64
  strideOut : a.shared.strideOutH.toInt = 128 ∧ a.shared.strideOutM.toInt = grid.z * 128 ∧
    a.shared.strideOutB.toInt = 0
  strideDOut : a.shared.strideDOutH.toInt = 128 ∧ a.shared.strideDOutM.toInt = grid.z * 128 ∧
    a.shared.strideDOutB.toInt = 0
  strideDelta : a.shared.strideDeltaH.toInt = rows ∧ a.shared.strideDeltaB.toInt = 0

/-- `BwdPreprocess.LoadIndexWraps` for a varlen batch. On either firmware some launch with contiguous
tensors loads the row at element index `2^31` of `Out` from `2^32` elements before it, which is outside
every buffer. The launch is not correct, whatever final memory is asked for. -/
def LoadIndexWraps (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    kernargs.map Prod.snd = argumentSizes ∧ ∀ firmware : Firmware,
      ∃ (grid : Grid) (a : Args) (kernarg : BitVec 64) (start : Machine grid.Group num_warps)
        (rows outBytes dOutBytes deltaBytes : Nat),
        (dispatch num_warps grid kernarg start.global).Legal abi ∧
        Starts abi firmware kernarg start ∧
        StoragePre kernargs a grid kernarg start.global rows outBytes dOutBytes deltaBytes ∧
        Contiguous a grid rows ∧
        (∃ m, Machine.Reachable (Decode.program entries) start m ∧
          ∃ t : Row grid, a.Active start.global t ∧ a.outIndex start.global t = 2 ^ 31 ∧
          ∃ g i, ∃ op ∈ (m.wave g i).outstanding, ∃ byte, op.ReadsAt .global byte ∧
            (byte : Int) = a.outAddress start.global t - 2 * 2 ^ 32 ∧
            byte < a.shared.out.toNat ∧ ¬Readable a grid kernarg start.global byte) ∧
        ¬∃ cells outcome bound joined, start.CorrectWith (Decode.program entries)
          (access shared a grid kernarg start.global) cells outcome bound joined

namespace Wrap

open Lowering Lowering.Contract BwdPreprocess.Wrap

def capturedKernargs : List (Nat × Nat) :=
  [(0, 8), (8, 8), (16, 8), (24, 4), (28, 4), (32, 4), (36, 4), (40, 4), (44, 4), (48, 4), (52, 4),
   (56, 8), (64, 4), (72, 8), (80, 8)]

def capturedAbi : Abi := { Contract.capturedAbi with kernargBytes := 88 }

def args : Args where
  shared := { BwdPreprocess.Wrap.args with
    strideOutB := 0, strideDOutB := 0, strideDeltaB := 0, strideDeltaH := 131200 }
  offsets := 0x2000

def argumentWords : List Word :=
  (Common.argumentWords args.shared).take 14 ++ [0x2000, 0, args.shared.maxSeqlen]

/-- The arguments, `cu_seqlens_q = [0, 65600, 131200]`, and zero everywhere else. -/
def memory : Memory := fun byte =>
  if 0x2000 ≤ byte then wordByte ([0, 65600, 131200].getD ((byte - 0x2000) / 4) 0) (byte % 4)
  else if 0x1000 ≤ byte then wordByte (argumentWords.getD ((byte - 0x1000) / 4) 0) (byte % 4) else 0

theorem legal : (dispatch 8 grid kernarg memory).Legal capturedAbi := by
  refine ⟨?_, ?_, ⟨rfl, by decide⟩, by decide, by decide, by decide, fun _ member => nomatch member⟩
  · intro axis; cases axis <;> decide
  · intro axis; cases axis <;> decide

def start (firmware : Firmware) : Machine grid.Group 8 :=
  Contract.launchState capturedAbi firmware (dispatch 8 grid kernarg memory) 0 memory fun _ => 0

theorem starts (firmware : Firmware) : Starts capturedAbi firmware kernarg (start firmware) :=
  Contract.starts_launchState 0 memory _ legal

theorem offset (b : Nat) (small : b ≤ 2) : args.offset memory b = 65600 * b := by
  interval_cases b <;> decide +kernel

theorem index (t : Row grid) :
    args.outIndex memory t = t.batch * 1074790400 + t.head * 128 + t.query * 16384 ∧
    args.dOutIndex memory t = t.batch * 1074790400 + t.head * 128 + t.query * 16384 ∧
    args.deltaIndex memory t = t.batch * 65600 + t.head * 131200 + t.query := by
  have batch : t.batch.val < 2 := t.batch.isLt
  have start := offset t.batch (by omega)
  have out : args.shared.outIndex t = t.batch * 0 + t.head * 128 + t.query * 16384 := rfl
  have dOut : args.shared.dOutIndex t = t.batch * 0 + t.head * 128 + t.query * 16384 := rfl
  have delta : args.shared.deltaIndex t = t.batch * 0 + t.head * 131200 + t.query := rfl
  have stride : args.shared.strideOutM.toInt = 16384 ∧ args.shared.strideDOutM.toInt = 16384 := by
    decide
  simp only [Args.outIndex, Args.dOutIndex, Args.deltaIndex, start, out, dOut, delta, stride]
  omega

theorem active_iff (t : Row grid) : args.Active memory t ↔ t.query.val < 65600 := by
  have batch : t.batch.val < 2 := t.batch.isLt
  have first := offset t.batch (by omega)
  have second := offset (t.batch + 1) (by omega)
  unfold Args.Active
  rw [first, second]
  omega

theorem bounds {t : Row grid} (active : args.Active memory t) :
    t.batch.val < 2 ∧ t.head.val < 128 ∧ t.query.val < 65600 :=
  ⟨t.batch.isLt, t.head.isLt, (active_iff t).mp active⟩

theorem storage :
    StoragePre capturedKernargs args grid kernarg memory 131200 4299161600 4299161600 67174400 := by
  refine {
    arguments := by unfold Args.Passed; decide +kernel
    kernarg_aligned := by decide
    queries := by decide
    pointers := by decide
    pointers_aligned := by decide
    offsets_start := offset 0 (by omega)
    offsets_grow := fun b small => ?_
    out_index := fun t active => ?_
    dOut_index := fun t active => ?_
    delta_index := fun t active => ?_
    injective := fun t u active active' same => ?_
    separate := fun byte low high => ?_ }
  · change b < 2 at small
    rw [offset b (by omega), offset (b + 1) (by omega)]
    have : args.shared.maxSeqlen.toInt = 65600 := by decide
    omega
  · have := bounds active; rw [(index t).1]; omega
  · have := bounds active; rw [(index t).2.1]; omega
  · have := bounds active; rw [(index t).2.2]; omega
  · have := bounds active
    have := bounds active'
    rw [(index t).2.2, (index u).2.2] at same
    exact Row.ext (Fin.ext (by omega)) (Fin.ext (by omega)) (Fin.ext (by omega))
  · change 0x60000000000 ≤ byte at low
    change byte < 0x60000000000 + 67174400 at high
    show ¬(0x40000000000 ≤ byte ∧ byte < 0x40000000000 + 4299161600) ∧
      ¬(0x50000000000 ≤ byte ∧ byte < 0x50000000000 + 4299161600) ∧
      ¬(0x2000 ≤ byte ∧ byte < 0x2000 + 4 * 3) ∧ ¬(0x1000 ≤ byte ∧ byte < 0x1000 + 68)
    omega

theorem contiguous : Contiguous args grid 131200 where
  grid_x := by decide
  strideOut := by decide
  strideDOut := by decide
  strideDelta := by decide

theorem row_active : args.Active memory row := (active_iff row).mpr (by decide)

theorem row_index : args.outIndex memory row = 2 ^ 31 := (index row).1.trans (by decide)

theorem not_readable : ¬Readable args grid kernarg memory wrapped := by
  rintro (inside | inside | ⟨t, active, inside | inside⟩)
  · exact absurd inside (by decide)
  · exact absurd inside (by decide)
  · have := bounds active
    have low : args.shared.out.toNat + 2 * (args.outIndex memory t).toNat ≤ wrapped := inside.1
    change 0x40000000000 + _ ≤ 0x40000000000 - 2 ^ 32 at low
    omega
  · have := bounds active
    have low : args.shared.dOut.toNat + 2 * (args.dOutIndex memory t).toNat ≤ wrapped := inside.1
    change 0x50000000000 + _ ≤ 0x40000000000 - 2 ^ 32 at low
    omega

/-- What a schedule has to end in: the next instruction loads from the wrapped address. -/
def AboutToLoad (program : Program) (firmware : Firmware)
    (schedule : List (Machine.Agent grid.Group 8)) : Bool :=
  LoadsNext program (start firmware) schedule group 0 wrapped

/-- A schedule up to that load proves the defect. -/
theorem load_index_wraps {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (abi : launchAbi descriptor 256 = .ok capturedAbi)
    (reaches : ∀ firmware, ∃ schedule, AboutToLoad (Decode.program entries) firmware schedule = true) :
    LoadIndexWraps target words descriptor capturedKernargs 8 256 := by
  refine ⟨entries, capturedAbi, decoded, abi, rfl, fun firmware => ?_⟩
  refine ⟨grid, args, kernarg, start firmware, 131200, 4299161600, 4299161600, 67174400, legal,
    starts firmware, storage, contiguous, ?_⟩
  obtain ⟨schedule, about⟩ := reaches firmware
  obtain ⟨m, reachable, op, member, reads⟩ := loadsNext_sound about
  refine ⟨⟨m, reachable, row, row_active, row_index, group, 0, op, member, wrapped, reads, ?_,
    by decide, not_readable⟩, fun ⟨_, _, _, _, correct⟩ => not_readable (loadsNext_readable about correct)⟩
  show (wrapped : Int) = ((args.shared.out.toNat + 2 * (args.outIndex memory row).toNat : Nat) : Int) - _
  rw [row_index]
  decide

end Wrap

end AMDGPU.AITER.BwdPreprocess.Packed
