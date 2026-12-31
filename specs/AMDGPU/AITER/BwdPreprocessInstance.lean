import AMDGPU.AITER.BwdPreprocessLaunch

/-!
Sufficient preconditions, and a concrete launch that meets them. The instance has the shape of the
captured run: batch 1, 128 queries, 2 heads of size 128, with dense tensors.
-/

namespace AMDGPU.AITER.BwdPreprocess.Common

open Lowering Lowering.Contract Source

theorem buffers_suffice : BuffersSuffice := by
  intro kernargs a grid kernarg memory outBytes dOutBytes deltaBytes h
  obtain ⟨outSize, dOutSize, deltaSize⟩ := h.sizes
  refine {
    arguments := h.arguments
    kernarg_aligned := h.kernarg_aligned
    queries := h.queries
    pointers := h.pointers
    pointers_aligned := h.pointers_aligned
    out_index := fun t active => ?_
    dOut_index := fun t active => ?_
    delta_index := fun t active => ?_
    injective := h.injective
    separate := ?_ }
  · have := h.out_index t active; omega
  · have := h.dOut_index t active; omega
  · have := h.delta_index t active; omega
  · rintro byte ⟨t, active, low, high⟩ read
    have delta := h.delta_index t active
    simp only [Args.deltaAddress] at low high
    obtain ⟨out, dOut, arguments⟩ := h.separate byte (by omega) (by omega)
    rcases read with inside | ⟨u, active, inside | inside⟩
    · exact arguments inside
    · have := h.out_index u active
      simp only [Args.outAddress] at inside
      exact out (by omega)
    · have := h.dOut_index u active
      simp only [Args.dOutAddress] at inside
      exact dOut (by omega)

theorem nested_strides_suffice : NestedStridesSuffice := by
  intro a grid queries heads t u ht hu same
  have hq := ht.trans_le queries
  have hq' := hu.trans_le queries
  have nonneg : (0 : Int) ≤ t.query := Int.natCast_nonneg _
  have nonneg' : (0 : Int) ≤ u.query := Int.natCast_nonneg _
  have head : (t.head : Int) + 1 ≤ grid.z := by have := t.head.isLt; omega
  have head' : (u.head : Int) + 1 ≤ grid.z := by have := u.head.isLt; omega
  have headNonneg : (0 : Int) ≤ t.head := Int.natCast_nonneg _
  have headNonneg' : (0 : Int) ≤ u.head := Int.natCast_nonneg _
  simp only [Args.deltaIndex] at same
  generalize a.strideDeltaH.toInt = strideH at *
  generalize a.strideDeltaB.toInt = strideB at *
  have strideH_pos : 0 < strideH := lt_of_le_of_lt nonneg hq
  have inner : t.head * strideH + t.query < strideB := by nlinarith
  have inner' : u.head * strideH + u.query < strideB := by nlinarith
  have innerNonneg : 0 ≤ t.head * strideH + t.query := by positivity
  have innerNonneg' : 0 ≤ u.head * strideH + u.query := by positivity
  have batch : (t.batch : Int) = u.batch := by
    rcases lt_trichotomy (t.batch : Int) u.batch with less | equal | less
    · nlinarith
    · exact equal
    · nlinarith
  rw [batch] at same
  have heads : (t.head : Int) = u.head := by
    rcases lt_trichotomy (t.head : Int) u.head with less | equal | less
    · nlinarith
    · exact equal
    · nlinarith
  rw [heads] at same
  refine Row.ext (Fin.ext (by exact_mod_cast batch)) (Fin.ext (by exact_mod_cast heads))
    (Fin.ext ?_)
  omega

theorem tree_covers_row : TreeCoversRow := by
  unfold TreeCoversRow
  decide +kernel

namespace Example

def grid : Grid := { x := 2, y := 1, z := 2 }

def args : Args where
  out := 0x10000
  dOut := 0x20000
  delta := 0x30000
  strideOutB := 32768
  strideOutH := 128
  strideOutM := 256
  strideDOutB := 32768
  strideDOutH := 128
  strideDOutM := 256
  strideDeltaB := 256
  strideDeltaH := 128
  maxSeqlen := 128

def kernarg : BitVec 64 := 0x1000

/-- The arguments, and zero everywhere else. -/
def memory : Memory := fun byte =>
  if 0x1000 ≤ byte then
    wordByte ((argumentWords args).getD ((byte - 0x1000) / 4) 0) (byte % 4) else 0

theorem legal : (dispatch 8 grid kernarg memory).Legal capturedAbi := by
  refine ⟨?_, ?_, ⟨rfl, by decide⟩, by decide, by decide, by decide, fun _ member => nomatch member⟩
  · intro axis; cases axis <;> decide
  · intro axis; cases axis <;> decide

def start (firmware : Firmware) : Machine grid.Group 8 :=
  Contract.launchState capturedAbi firmware (dispatch 8 grid kernarg memory) 0 memory fun _ => 0

theorem starts (firmware : Firmware) : Starts capturedAbi firmware kernarg (start firmware) :=
  Contract.starts_launchState 0 memory _ legal

theorem buffers : BufferPre capturedKernargs args grid kernarg memory 65536 65536 1024 := by
  have index (t : Row grid) : args.outIndex t = 128 * t.head + 256 * t.query ∧
      args.dOutIndex t = 128 * t.head + 256 * t.query ∧
      args.deltaIndex t = 128 * t.head + t.query := by
    have batch : (t.batch : Int) = 0 := by
      have : t.batch.val < 1 := t.batch.isLt
      omega
    refine ⟨?_, ?_, ?_⟩
    all_goals
      simp only [Args.outIndex, Args.dOutIndex, Args.deltaIndex, batch, args]
      norm_num
      try ring
  have bounds (t : Row grid) : t.head.val < 2 ∧ t.query.val < 128 := ⟨t.head.isLt, t.query.isLt⟩
  refine {
    arguments := by unfold Args.Passed; decide +kernel
    kernarg_aligned := by decide
    queries := by decide
    pointers := by decide
    pointers_aligned := by decide
    sizes := by decide
    out_index := fun t _ => ?_
    dOut_index := fun t _ => ?_
    delta_index := fun t _ => ?_
    injective := nested_strides_suffice args grid (by decide) (by decide)
    separate := fun byte low high => ?_ }
  · have := bounds t; rw [(index t).1]; omega
  · have := bounds t; rw [(index t).2.1]; omega
  · have := bounds t; rw [(index t).2.2]; omega
  · change 0x30000 ≤ byte at low
    change byte < 0x30000 + 1024 at high
    show ¬(0x10000 ≤ byte ∧ byte < 0x10000 + 65536) ∧ ¬(0x20000 ≤ byte ∧ byte < 0x20000 + 65536) ∧
      ¬(0x1000 ≤ byte ∧ byte < 0x1000 + 60)
    omega

end Example

theorem satisfiable {descriptor : List Nat} (abi : launchAbi descriptor 256 = .ok capturedAbi) :
    Satisfiable descriptor capturedKernargs 8 256 :=
  ⟨capturedAbi, abi, fun firmware => ⟨Example.grid, Example.args, Example.kernarg,
    Example.start firmware, 65536, 65536, 1024, Example.legal, Example.starts firmware, Example.buffers,
    buffers_suffice _ _ _ _ _ _ _ _ Example.buffers, ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    by decide +kernel⟩⟩

end AMDGPU.AITER.BwdPreprocess.Common
