import AMDGPU.Frontend.DecodeMode
import AMDGPU.Lowering.Descriptor
import AMDGPU.Reconstruct.OutcomeSpec
import AMDGPU.Semantics.Float32NaN
import AMDGPU.Semantics.WaitStates

/-!
Expected statement for the AITER FA2 kernel `_bwd_preprocess` with BF16 inputs and head size 128:
`Delta[b, h, m] = ∑ d, Out[b, h, m, d] * DO[b, h, m, d]` for `m < max_seqlen_q`. Other rows are not
written. Strides count elements. The program is a parameter, given as the words of the code object.
-/

namespace AMDGPU.AITER.BwdPreprocess

open AMDGPU.Lowering (Abi Extent Firmware)

/-- Number of workgroups in each dimension. -/
abbrev Grid := Extent

abbrev Grid.Group (grid : Grid) := Fin grid.x × Fin grid.y × Fin grid.z

/-- Workgroups of `num_warps` full waves over a grid. Memory holds the kernarg segment. -/
def dispatch (num_warps : Nat) (grid : Grid) (kernarg : BitVec 64) (memory : Memory) :
    Lowering.Dispatch where
  groups := grid
  groupSize := ⟨64 * num_warps, 1, 1⟩
  kernargBase := kernarg.toNat
  kernarg offset := memory (kernarg.toNat + offset)

/-- The machine is in the launch state of that dispatch. LDS is arbitrary. -/
def Starts (abi : Abi) (firmware : Firmware) (kernarg : BitVec 64) {grid : Grid}
    {num_warps : Nat} (start : Machine grid.Group num_warps) : Prop :=
  (dispatch num_warps grid kernarg start.global).Starts abi firmware 0 start.global start

/-- The kernel arguments in declaration order. The two hidden scratch pointers are unused. -/
structure Args where
  out : BitVec 64
  dOut : BitVec 64
  delta : BitVec 64
  strideOutB : Word
  strideOutH : Word
  strideOutM : Word
  strideDOutB : Word
  strideDOutH : Word
  strideDOutM : Word
  strideDeltaB : Word
  strideDeltaH : Word
  maxSeqlen : Word

/-- Size in bytes and value of each argument, in declaration order. -/
def Args.fields (a : Args) : List (Nat × Nat) :=
  [(8, a.out.toNat), (8, a.dOut.toNat), (8, a.delta.toNat), (4, a.strideOutB.toNat),
    (4, a.strideOutH.toNat), (4, a.strideOutM.toNat), (4, a.strideDOutB.toNat),
    (4, a.strideDOutH.toNat), (4, a.strideDOutM.toNat), (4, a.strideDeltaB.toNat),
    (4, a.strideDeltaH.toNat), (4, a.maxSeqlen.toNat)]

/-- Sizes of the compiled kernel's arguments, with the two hidden pointers. -/
def argumentSizes : List Nat := [8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8]

/-- Memory holds every argument, little endian, at the offset that `kernargs` gives it. -/
def Args.Passed (a : Args) (kernargs : List (Nat × Nat)) (kernarg : BitVec 64) (memory : Memory) :
    Prop :=
  ∀ entry ∈ a.fields.zip kernargs, ∀ k < entry.1.1,
    (memory (kernarg.toNat + entry.2.1 + k)).toNat = entry.1.2 / 2 ^ (8 * k) % 2 ^ 8

/-- A row of `Delta`. Workgroup `(x, y, z)` handles batch `y`, head `z` and queries
`64 * x` to `64 * x + 63`. -/
@[ext] structure Row (grid : Grid) where
  batch : Fin grid.y
  head : Fin grid.z
  query : Fin (64 * grid.x)

namespace Args

variable (a : Args) {grid : Grid} (t : Row grid)

/-- Rows from `max_seqlen_q` on are masked. -/
def Active : Prop := (t.query : Int) < a.maxSeqlen.toInt

/-- Element index of `Out[b, h, m, 0]`, as an exact integer. -/
def outIndex : Int :=
  t.batch * a.strideOutB.toInt + t.head * a.strideOutH.toInt + t.query * a.strideOutM.toInt

def dOutIndex : Int :=
  t.batch * a.strideDOutB.toInt + t.head * a.strideDOutH.toInt + t.query * a.strideDOutM.toInt

def deltaIndex : Int :=
  t.batch * a.strideDeltaB.toInt + t.head * a.strideDeltaH.toInt + t.query

/-- Byte address of `Out[b, h, m, 0]`. -/
def outAddress : Nat := a.out.toNat + 2 * (a.outIndex t).toNat
def dOutAddress : Nat := a.dOut.toNat + 2 * (a.dOutIndex t).toNat
def deltaAddress : Nat := a.delta.toNat + 4 * (a.deltaIndex t).toNat

end Args

/-- Bytes the kernel may read: the first 15 dwords of the kernarg segment and the 256 bytes of
every active input row. -/
def Readable (a : Args) (grid : Grid) (kernarg : BitVec 64) (byte : Nat) : Prop :=
  (kernarg.toNat ≤ byte ∧ byte < kernarg.toNat + 60) ∨
  ∃ t : Row grid, a.Active t ∧
    ((a.outAddress t ≤ byte ∧ byte < a.outAddress t + 256) ∨
      (a.dOutAddress t ≤ byte ∧ byte < a.dOutAddress t + 256))

/-- Bytes of the active `Delta` entries. -/
def Written (a : Args) (grid : Grid) (byte : Nat) : Prop :=
  ∃ t : Row grid, a.Active t ∧ a.deltaAddress t ≤ byte ∧ byte < a.deltaAddress t + 4

/-- Launch preconditions. Conditions on indices concern active rows only. -/
structure Pre (kernargs : List (Nat × Nat)) (a : Args) (grid : Grid) (kernarg : BitVec 64)
    (memory : Memory) : Prop where
  arguments : a.Passed kernargs kernarg memory
  kernarg_aligned : kernarg.toNat % 4 = 0
  /-- Query indices fit a signed 32-bit integer. An AQL packet implies this, because it holds the
  grid size `512 * x` in 32 bits. -/
  queries : 64 * grid.x ≤ 2 ^ 31
  /-- The kernel keeps the low 48 bits of a pointer. -/
  pointers : a.out.toNat < 2 ^ 48 ∧ a.dOut.toNat < 2 ^ 48 ∧ a.delta.toNat < 2 ^ 48
  pointers_aligned : a.out.toNat % 4 = 0 ∧ a.dOut.toNat % 4 = 0 ∧ a.delta.toNat % 4 = 0
  /-- Input rows start at a dword and lie within 2^31 bytes of the pointer. -/
  out_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.outIndex t ∧ a.outIndex t % 2 = 0 ∧ 2 * (a.outIndex t + 128) ≤ 2 ^ 31
  dOut_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.dOutIndex t ∧ a.dOutIndex t % 2 = 0 ∧ 2 * (a.dOutIndex t + 128) ≤ 2 ^ 31
  delta_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.deltaIndex t ∧ 4 * (a.deltaIndex t + 1) ≤ 2 ^ 31
  /-- Different active rows have different `Delta` entries. Nothing is required of the input
  strides, whose rows may alias. -/
  injective : ∀ t u : Row grid, a.Active t → a.Active u → a.deltaIndex t = a.deltaIndex u → t = u
  separate : ∀ byte, Written a grid byte → ¬Readable a grid kernarg byte

/-- The same conditions for whole buffers of at most 2^31 - 1 bytes, the storage limit under which
Triton selects buffer addressing. -/
structure BufferPre (kernargs : List (Nat × Nat)) (a : Args) (grid : Grid) (kernarg : BitVec 64)
    (memory : Memory) (outBytes dOutBytes deltaBytes : Nat) : Prop where
  arguments : a.Passed kernargs kernarg memory
  kernarg_aligned : kernarg.toNat % 4 = 0
  queries : 64 * grid.x ≤ 2 ^ 31
  pointers : a.out.toNat < 2 ^ 48 ∧ a.dOut.toNat < 2 ^ 48 ∧ a.delta.toNat < 2 ^ 48
  pointers_aligned : a.out.toNat % 4 = 0 ∧ a.dOut.toNat % 4 = 0 ∧ a.delta.toNat % 4 = 0
  sizes : outBytes ≤ 2 ^ 31 - 1 ∧ dOutBytes ≤ 2 ^ 31 - 1 ∧ deltaBytes ≤ 2 ^ 31 - 1
  out_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.outIndex t ∧ a.outIndex t % 2 = 0 ∧ 2 * (a.outIndex t + 128) ≤ outBytes
  dOut_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.dOutIndex t ∧ a.dOutIndex t % 2 = 0 ∧ 2 * (a.dOutIndex t + 128) ≤ dOutBytes
  delta_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.deltaIndex t ∧ 4 * (a.deltaIndex t + 1) ≤ deltaBytes
  injective : ∀ t u : Row grid, a.Active t → a.Active u → a.deltaIndex t = a.deltaIndex u → t = u
  separate : ∀ byte, a.delta.toNat ≤ byte → byte < a.delta.toNat + deltaBytes →
    ¬(a.out.toNat ≤ byte ∧ byte < a.out.toNat + outBytes) ∧
    ¬(a.dOut.toNat ≤ byte ∧ byte < a.dOut.toNat + dOutBytes) ∧
    ¬(kernarg.toNat ≤ byte ∧ byte < kernarg.toNat + 60)

/-- Memory a wave may touch. The dispatch packet provides the `shared` bytes of LDS that Triton's
launch file asks for. The descriptor itself reserves none. -/
def access (shared : Nat) (a : Args) (grid : Grid) (kernarg : BitVec 64) : Access where
  readable := Readable a grid kernarg
  writable := Written a grid
  ldsBytes := shared

/-- A dot product in the order it is computed, over binary32 factors `x d` and `y d`. -/
inductive DotTree where
  | product (d : Nat)
  /-- `x d * y d + rest`, rounded once. -/
  | fused (d : Nat) (rest : DotTree)
  | sum (left right : DotTree)
  deriving DecidableEq, Repr

namespace DotTree

/-- The target decides the payload of a NaN. -/
def eval (target : Target) (x y : Nat → Word) : DotTree → Word
  | product d => F32.mul target (x d) (y d)
  | fused d rest => F32.fma target (x d) (y d) (rest.eval target x y)
  | sum left right => F32.add target (left.eval target x y) (right.eval target x y)

/-- The indices used, from left to right. -/
def indices : DotTree → List Nat
  | product d => [d]
  | fused d rest => d :: rest.indices
  | sum left right => left.indices ++ right.indices

end DotTree

/-- Elements `d`, `d + 2`, `d + 4` and `d + 6`. -/
def halfTree (d : Nat) : DotTree :=
  .sum (.fused d (.product (d + 2))) (.fused (d + 4) (.product (d + 6)))

/-- The eight elements that lane `lane` of a row loads. -/
def laneTree (lane : Nat) : DotTree := .sum (halfTree (8 * lane)) (halfTree (8 * lane + 1))

/-- The reduction across the 16 lanes of a row, at distance 8, 4, 2 and 1. -/
def deltaTree : DotTree :=
  let distance8 (lane : Nat) : DotTree := .sum (laneTree lane) (laneTree (lane + 8))
  let distance4 (lane : Nat) : DotTree := .sum (distance8 lane) (distance8 (lane + 4))
  let distance2 (lane : Nat) : DotTree := .sum (distance4 lane) (distance4 (lane + 2))
  .sum (distance2 0) (distance2 1)

/-- The BF16 number at an address, extended to binary32. -/
def bf16 (memory : Memory) (address : Nat) : Word :=
  (memory (address + 1) ++ memory address) ++ 0#16

/-- The value of an active `Delta` entry. -/
def deltaValue (target : Target) (a : Args) (memory : Memory) {grid : Grid} (t : Row grid) : Word :=
  deltaTree.eval target (fun d => bf16 memory (a.outAddress t + 2 * d))
    (fun d => bf16 memory (a.dOutAddress t + 2 * d))

/-- The final memory: active entries hold their number and every other byte is unchanged. The
architecture leaves the bits of a NaN open, and lanes that reduce one row may differ in them. -/
def IsResult (target : Target) (a : Args) (grid : Grid) (memory final : Memory) : Prop :=
  (∀ t : Row grid, a.Active t →
    F32.SameNumber (final.read (a.deltaAddress t)) (deltaValue target a memory t)) ∧
  ∀ byte, ¬Written a grid byte → final byte = memory byte

/-- The instructions met from `pc` to `s_endpgm`, following unconditional branches. -/
def executed (program : Program) : (fuel pc : Nat) → List Instr
  | 0, _ => []
  | fuel + 1, pc =>
    match program pc with
    | none => []
    | some (.endpgm, _) => [.endpgm]
    | some (.branch offset, size) =>
      .branch offset :: executed program fuel (((pc + size : Nat) : Int) + offset).toNat
    | some (instr, size) => instr :: executed program fuel (pc + size)

/-- The launch ABI of a captured descriptor, with the metadata's kernarg alignment of 8 and the
`shared` bytes of LDS in the dispatch packet. -/
def launchAbi (descriptor : List Nat) (shared : Nat) : Except String Abi :=
  Abi.ofDescriptor descriptor 8 shared

/-- The code decodes, its arguments have the kernel's types, and for either firmware every launch
that meets the preconditions is free of faults and races, always progresses, ends within a bound and
leaves an expected memory. No execution breaks a software wait state, and the instructions from the
entry reach `s_endpgm`. The parameters are what `tools/amdgpu/verify.py` reads from the HSACO and its
launch file. -/
def Correct (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    kernargs.map Prod.snd = argumentSizes ∧ ∀ firmware : Firmware,
      let path := executed (Decode.program entries) words.length (abi.firstPc 0 firmware)
      path.getLast? = some .endpgm ∧ Instr.wellSpaced target path = true ∧
      ∀ (grid : Grid) (a : Args) (kernarg : BitVec 64) (start : Machine grid.Group num_warps),
        Starts abi firmware kernarg start → Pre kernargs a grid kernarg start.global →
        start.Meets target (Decode.program entries) (access shared a grid kernarg) (fun _ => False)
          (IsResult target a grid start.global)

/-- Some legal launch of whole buffers meets the preconditions and has an active row. -/
def Satisfiable (descriptor : List Nat) (kernargs : List (Nat × Nat)) (num_warps shared : Nat) :
    Prop :=
  ∃ abi, launchAbi descriptor shared = .ok abi ∧ ∀ firmware : Firmware,
    ∃ (grid : Grid) (a : Args) (kernarg : BitVec 64) (start : Machine grid.Group num_warps)
      (outBytes dOutBytes deltaBytes : Nat),
      (dispatch num_warps grid kernarg start.global).Legal abi ∧ Starts abi firmware kernarg start ∧
      BufferPre kernargs a grid kernarg start.global outBytes dOutBytes deltaBytes ∧
      Pre kernargs a grid kernarg start.global ∧ ∃ t : Row grid, a.Active t

/-- The buffer form of the preconditions is a special case. -/
def BuffersSuffice : Prop :=
  ∀ (kernargs : List (Nat × Nat)) (a : Args) (grid : Grid) (kernarg : BitVec 64) (memory : Memory)
    (outBytes dOutBytes deltaBytes : Nat),
    BufferPre kernargs a grid kernarg memory outBytes dOutBytes deltaBytes →
      Pre kernargs a grid kernarg memory

/-- Strides under which active rows cannot alias: queries of a head fit in `stride_delta_h` and
heads of a batch fit in `stride_delta_b`. -/
def NestedStridesSuffice : Prop :=
  ∀ (a : Args) (grid : Grid), a.maxSeqlen.toInt ≤ a.strideDeltaH.toInt →
    grid.z * a.strideDeltaH.toInt ≤ a.strideDeltaB.toInt →
    ∀ t u : Row grid, a.Active t → a.Active u → a.deltaIndex t = a.deltaIndex u → t = u

/-- The computed tree multiplies every element of the row exactly once. -/
def TreeCoversRow : Prop := deltaTree.indices.Perm (List.range 128)

end AMDGPU.AITER.BwdPreprocess
