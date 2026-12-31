import AMDGPU.AITER.DqConvertUnwaited

/-!
What `dq_convert` has to do for one split of sequences of one length: convert every element of the
scaled accumulator once and write nothing else, in every interleaving and on either firmware.
-/

namespace AMDGPU.AITER.DqConvert

open Lowering (Firmware)
open BwdPreprocess (Grid dispatch Starts executed)

/-- The workgroups of a launch for sequences of one length: tiles of 64 rows, heads and sequences. -/
def Input.grid (x : Input) : Grid := ⟨(x.length 0 + 63) / 64, x.heads, x.batch⟩

/-- Row `i` of head `h` of sequence `b` exists. -/
def Input.Row (x : Input) (b h i : Nat) : Prop := b < x.batch ∧ h < x.heads ∧ i < x.length b

/-- The bytes of dQ. -/
def Written (x : Input) (a : Args) (byte : Nat) : Prop :=
  ∃ b h i, x.Row b h i ∧ a.dq.toNat + x.storeExact b h i ≤ byte ∧
    byte < a.dq.toNat + x.storeExact b h i + 2 * x.headDim

/-- The arguments up to the head size, and the accumulator. -/
def Readable (x : Input) (a : Args) (kernarg : BitVec 64) (byte : Nat) : Prop :=
  (kernarg.toNat ≤ byte ∧ byte < kernarg.toNat + 148) ∨
  ∃ b h i, x.Row b h i ∧ a.accumulator.toNat + x.loadExact b h i ≤ byte ∧
    byte < a.accumulator.toNat + x.loadExact b h i + 4 * x.headDim

/-- The kernel uses no LDS. -/
def access (x : Input) (a : Args) (kernarg : BitVec 64) : Access where
  readable := Readable x a kernarg
  writable := Written x a
  ldsBytes := 0

/-- Launch preconditions. -/
structure Pre (target : Target) (x : Input) (a : Args) (kernarg : BitVec 64) (memory : Memory) :
    Prop where
  domain : InDomain x
  fixed : x.varlen = false
  served : Served target x
  describes : a.Describes x
  passed : a.Passed kernarg memory
  kernarg_aligned : kernarg.toNat % 4 = 0
  /-- The kernel keeps the low 48 bits of an address. -/
  kernarg_end : kernarg.toNat + 148 ≤ 2 ^ 48
  accumulator_end : ∀ b h i, x.Row b h i →
    a.accumulator.toNat + x.loadExact b h i + 4 * x.headDim ≤ 2 ^ 48
  dq_end : ∀ b h i, x.Row b h i → a.dq.toNat + x.storeExact b h i + 2 * x.headDim ≤ 2 ^ 48
  /-- Different rows of dQ share no byte. -/
  apart : ∀ b h i b' h' i', x.Row b h i → x.Row b' h' i' → (b, h, i) ≠ (b', h', i') →
    x.storeExact b h i + 2 * x.headDim ≤ x.storeExact b' h' i' ∨
    x.storeExact b' h' i' + 2 * x.headDim ≤ x.storeExact b h i
  separate : ∀ byte, Written x a byte → ¬Readable x a kernarg byte

/-- `v_cvt_pk_bf16_f32` in the mode of the captured descriptors, which flushes binary32 denormals. -/
def bf16Flushed (target : Target) (bits : Word) : BitVec 16 := F32.toBf16 target (F32.flush bits)

/-- Every element is converted once by `convert`, and all other bytes keep their value. -/
structure IsResult (convert : Word → BitVec 16) (x : Input) (a : Args) (memory final : Memory) :
    Prop where
  value : ∀ b h i d, x.Row b h i → d < x.headDim →
    final (a.dq.toNat + x.storeExact b h i + 2 * d + 1) ++
      final (a.dq.toNat + x.storeExact b h i + 2 * d) =
      convert (memory.read (a.accumulator.toNat + x.loadExact b h i + 4 * d))
  frame : ∀ byte, ¬Written x a byte → final byte = memory byte

/-- The code decodes in the mode of its descriptor. On either firmware the executed path keeps the
wait states, and every launch that the ABI allows and that meets the preconditions is free of faults and races, always
progresses, ends within a bound and leaves the expected memory. -/
def Correct (target : Target) (convert : Word → BitVec 16) (words descriptor : List Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor = .ok abi ∧
    ∀ firmware : Firmware,
      let path := executed (Decode.program entries) words.length (abi.firstPc 0 firmware)
      path.getLast? = some .endpgm ∧ Instr.wellSpaced target path = true ∧
      ∀ (x : Input) (a : Args) (kernarg : BitVec 64) (start : Machine x.grid.Group 4),
        Starts abi firmware kernarg start → (dispatch 4 x.grid kernarg start.global).Legal abi →
        Pre target x a kernarg start.global →
        ∃ final bound,
          start.Correct (Decode.program entries) (access x a kernarg) final bound ∧
          IsResult convert x a start.global final

/-- Some launch meets the preconditions. -/
def Satisfiable (target : Target) (descriptor : List Nat) : Prop :=
  ∃ abi, launchAbi descriptor = .ok abi ∧ ∀ firmware : Firmware,
    ∃ (x : Input) (a : Args) (kernarg : BitVec 64) (start : Machine x.grid.Group 4),
      Starts abi firmware kernarg start ∧ (dispatch 4 x.grid kernarg start.global).Legal abi ∧
      Pre target x a kernarg start.global

end AMDGPU.AITER.DqConvert
