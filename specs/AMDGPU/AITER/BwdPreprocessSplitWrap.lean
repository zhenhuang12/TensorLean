import AMDGPU.AITER.BwdPreprocessSelectProof
import AMDGPU.AITER.BwdPreprocessSplit
import AMDGPU.AITER.BwdPreprocessWrapPacked

/-!
The launches of `BwdPreprocessWrap` and `BwdPreprocessWrapPacked` as calls of AITER. They lie in the
domain of the four PTX Goals, meet the condition under which those prove the CUDA kernel correct, and
are wrong for `_bwd_preprocess`.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

namespace Wrap

def denseCall : Call where
  batch := 2
  heads := 128
  headDim := 128
  longest := 65600
  packed := none
  out := ⟨0x40000000000, 4299161600⟩
  dOut := ⟨0x50000000000, 4299161600⟩
  delta := ⟨0x60000000000, 67174400⟩
  outStrides := ⟨1074790400, 128, 16384⟩
  dOutStrides := ⟨1074790400, 128, 16384⟩

def packedCall : Call where
  batch := 2
  heads := 128
  headDim := 128
  longest := 65600
  packed := some (131200, ⟨0x2000, 12⟩)
  out := ⟨0x40000000000, 4299161600⟩
  dOut := ⟨0x50000000000, 4299161600⟩
  delta := ⟨0x60000000000, 67174400⟩
  outStrides := ⟨0, 128, 16384⟩
  dOutStrides := ⟨0, 128, 16384⟩

def dense : Launch := ⟨denseCall, BwdPreprocess.Wrap.kernarg, BwdPreprocess.Wrap.memory⟩
def packed : Launch := ⟨packedCall, BwdPreprocess.Wrap.kernarg, Packed.Wrap.memory⟩

theorem dense_domain : InPtxDomain denseCall := ptxDomain_of_holds (by decide +kernel)
theorem packed_domain : InPtxDomain packedCall := ptxDomain_of_holds (by decide +kernel)

/-- What the two calls select: storages of the inputs above the limit, everything else aligned. -/
def variant (lengths : Lengths) : Variant := ⟨.d128, false, false, true, true, true, lengths⟩

theorem dense_selects : select denseCall = some (variant .general) := by decide +kernel
theorem packed_selects : select packedCall = some (variant (.packed false false true)) := by
  decide +kernel

theorem dense_safe : dense.PtxSafe := by change 2 * 128 * ((65600 + 127) / 128 * 128) ≤ 2 ^ 31; decide
theorem packed_safe : packed.PtxSafe := by change 128 * (131200 + 128 * 2) ≤ 2 ^ 31; decide

theorem dense_pre : dense.Pre BwdPreprocess.Source.capturedKernargs 80 where
  domain := dense_domain
  fit := by change denseCall.arguments.LengthsFit; decide
  passed := by unfold Launch.Passed; decide +kernel
  kernarg_aligned := by decide
  addresses := by decide
  offsets := fun _ member => nomatch member
  separate := fun byte inside => by
    change 0x60000000000 ≤ byte ∧ byte < 0x60000000000 + 67174400 at inside
    refine ⟨fun h => ?_, fun h => ?_, (fun _ member => nomatch member), fun h => ?_⟩
    · change 0x40000000000 ≤ byte ∧ byte < 0x40000000000 + 4299161600 at h; omega
    · change 0x50000000000 ≤ byte ∧ byte < 0x50000000000 + 4299161600 at h; omega
    · change 0x1000 ≤ byte ∧ byte < 0x1000 + 80 at h; omega

theorem packed_offset (b : Nat) (small : b ≤ 2) : packed.offset b = 65600 * b := by
  interval_cases b <;> decide +kernel

theorem packed_pre : packed.Pre Packed.Wrap.capturedKernargs 88 where
  domain := packed_domain
  fit := by change packedCall.arguments.LengthsFit; decide
  passed := by unfold Launch.Passed; decide +kernel
  kernarg_aligned := by decide
  addresses := by decide
  offsets := by
    rintro _ ⟨⟩
    refine ⟨by decide, fun b small => ?_⟩
    change b < 2 at small
    rw [packed_offset b (by omega), packed_offset (b + 1) (by omega)]
    change _ ∧ _ ∧ _ ≤ (131200 : Int) ∧ _ ≤ (65600 : Int)
    omega
  separate := fun byte inside => by
    change 0x60000000000 ≤ byte ∧ byte < 0x60000000000 + 67174400 at inside
    refine ⟨fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
    · change 0x40000000000 ≤ byte ∧ byte < 0x40000000000 + 4299161600 at h; omega
    · change 0x50000000000 ≤ byte ∧ byte < 0x50000000000 + 4299161600 at h; omega
    · rintro _ ⟨⟩ h
      change 0x2000 ≤ byte ∧ byte < 0x2000 + 12 at h; omega
    · change 0x1000 ≤ byte ∧ byte < 0x1000 + 88 at h; omega

/-- Every address of an active input row is at or above the tensor. -/
theorem not_readable (l : Launch) (bytes : Nat) (kernarg : l.kernarg.toNat + bytes ≤ 0x2000)
    (out : l.call.out.address = 0x40000000000) (dOut : l.call.dOut.address = 0x50000000000)
    (offsets : ∀ p ∈ l.call.packed, p.2.address + 4 * (l.call.batch + 1) ≤ 0x3000) :
    ¬l.Readable bytes BwdPreprocess.Wrap.wrapped := by
  have low : BwdPreprocess.Wrap.wrapped = 0x40000000000 - 2 ^ 32 := rfl
  rintro (inside | ⟨p, member, inside⟩ | ⟨t, _, inside | inside⟩)
  · omega
  · have := offsets p member; omega
  · unfold Launch.outAddress at inside; omega
  · unfold Launch.dOutAddress at inside; omega

def denseRow : Launch.Row := ⟨1, 0, 65472⟩

theorem dense_active : dense.Active denseRow := ⟨by decide, by decide, by decide⟩
theorem packed_active : packed.Active denseRow := ⟨by decide, by decide, by
  change (65472 : Int) < packed.offset 2 - packed.offset 1
  rw [packed_offset 2 (by omega), packed_offset 1 (by omega)]; decide⟩

theorem dense_index : dense.index dense.call.arguments.outStrides denseRow = 2 ^ 31 := by decide
theorem packed_index : packed.index packed.call.arguments.outStrides denseRow = 2 ^ 31 := by
  change (1 : Int) * 0 + 0 * 128 + (packed.offset 1 + 65472) * 16384 = _
  rw [packed_offset 1 (by omega)]; decide

/-- From schedules up to the wrapped load to both halves of `FootprintFails`. -/
theorem fails {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
    {abi : Lowering.Abi} {entries : List (Option (Instr × Nat))}
    (decoded : Decode.codeInMode target abi.mode words = .ok entries)
    (launchable : launchAbi descriptor 256 = .ok abi)
    {selected : Variant} {config : Config} (known : selected ∈ reachable) (large : selected ∉ served)
    (tuned : config ∈ allConfigs target) (warps : config.numWarps = 8)
    (l : Launch) (starts : Firmware → Machine (l.grid config.preBlock).Group 8)
    (g : (l.grid config.preBlock).Group)
    (applies : ∀ firmware, Applies Launch.PtxSafe selected abi firmware kernargs l (starts firmware))
    (limit : ¬l.Within2GB)
    (legal : (dispatch 8 (l.grid config.preBlock) l.kernarg l.memory).Legal abi)
    (t : Launch.Row) (active : l.Active t) (index : l.index l.call.arguments.outStrides t = 2 ^ 31)
    (out : l.call.out.address = 0x40000000000)
    (outside : ¬l.Readable abi.kernargBytes BwdPreprocess.Wrap.wrapped)
    (reaches : ∀ firmware, ∃ schedule, BwdPreprocess.Wrap.LoadsNext (Decode.program entries)
      (starts firmware) schedule g 0 BwdPreprocess.Wrap.wrapped = true) :
    FootprintFails target words descriptor kernargs 8 256 := by
  refine ⟨⟨selected, known, large, config, tuned, warps, entries, abi, decoded, launchable,
    fun firmware => ?_⟩, selected, known, config, tuned, warps, entries, abi, decoded, launchable,
    fun firmware => ⟨l, starts firmware, applies firmware, ?_⟩⟩
  · obtain ⟨schedule, about⟩ := reaches firmware
    have holds := applies firmware
    refine ⟨l, starts firmware, holds.selects, holds.pre, limit, ?_, holds.global, holds.starts, ?_,
      fun ⟨_, _, _, _, correct⟩ => outside (BwdPreprocess.Wrap.loadsNext_readable about correct)⟩
    · rw [holds.global]; exact legal
    · obtain ⟨m, reachable, op, member, reads⟩ := BwdPreprocess.Wrap.loadsNext_sound about
      refine ⟨m, reachable, t, active, index.ge, g, 0, op, member, _, reads, ?_, outside⟩
      unfold Launch.outAddress
      rw [index, out]
      decide
  · obtain ⟨schedule, about⟩ := reaches firmware
    obtain ⟨m, reachable, op, member, reads⟩ := BwdPreprocess.Wrap.loadsNext_sound about
    intro frame
    obtain ⟨entry, inside, space, low, high⟩ := reads
    have allowed := ((frame m reachable).2.1 g 0 op member).1 entry inside
    rw [space] at allowed
    refine outside ?_
    have := allowed.2 (BwdPreprocess.Wrap.wrapped - entry.2) (by omega)
    rwa [Nat.add_sub_cancel' low] at this

/-- The config of the captured objects with 8 waves in a workgroup and `PRE_BLOCK` 64. -/
def config : Target → Config
  | .gfx942 => ⟨64, 1, 1, 8⟩
  | .gfx950 => ⟨64, 2, 2, 8⟩

theorem dense_fails {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (launchable : launchAbi descriptor 256 = .ok Lowering.Contract.capturedAbi)
    (reaches : ∀ firmware, ∃ schedule,
      BwdPreprocess.Wrap.AboutToLoad (Decode.program entries) firmware schedule = true) :
    FootprintFails target words descriptor BwdPreprocess.Source.capturedKernargs 8 256 := by
  match target with
  | .gfx942 =>
    exact fails (config := config .gfx942) decoded launchable (by decide +kernel) (by decide +kernel)
      (by decide) rfl dense BwdPreprocess.Wrap.start BwdPreprocess.Wrap.group
      (fun firmware => ⟨dense_selects, dense_pre, dense_safe, rfl, BwdPreprocess.Wrap.starts firmware⟩)
      (fun within => absurd within.1 (by decide)) BwdPreprocess.Wrap.legal denseRow dense_active
      dense_index rfl
      (not_readable dense 80 (by decide) rfl rfl (fun _ member => nomatch member)) reaches
  | .gfx950 =>
    exact fails (config := config .gfx950) decoded launchable (by decide +kernel) (by decide +kernel)
      (by decide) rfl dense BwdPreprocess.Wrap.start BwdPreprocess.Wrap.group
      (fun firmware => ⟨dense_selects, dense_pre, dense_safe, rfl, BwdPreprocess.Wrap.starts firmware⟩)
      (fun within => absurd within.1 (by decide)) BwdPreprocess.Wrap.legal denseRow dense_active
      dense_index rfl
      (not_readable dense 80 (by decide) rfl rfl (fun _ member => nomatch member)) reaches

theorem packed_fails {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (launchable : launchAbi descriptor 256 = .ok Packed.Wrap.capturedAbi)
    (reaches : ∀ firmware, ∃ schedule,
      Packed.Wrap.AboutToLoad (Decode.program entries) firmware schedule = true) :
    FootprintFails target words descriptor Packed.Wrap.capturedKernargs 8 256 := by
  match target with
  | .gfx942 =>
    exact fails (config := config .gfx942) decoded launchable (by decide +kernel) (by decide +kernel)
      (by decide) rfl packed Packed.Wrap.start BwdPreprocess.Wrap.group
      (fun firmware => ⟨packed_selects, packed_pre, packed_safe, rfl, Packed.Wrap.starts firmware⟩)
      (fun within => absurd within.1 (by decide)) Packed.Wrap.legal denseRow packed_active
      packed_index rfl
      (not_readable packed 88 (by decide) rfl rfl (by rintro _ ⟨⟩; decide)) reaches
  | .gfx950 =>
    exact fails (config := config .gfx950) decoded launchable (by decide +kernel) (by decide +kernel)
      (by decide) rfl packed Packed.Wrap.start BwdPreprocess.Wrap.group
      (fun firmware => ⟨packed_selects, packed_pre, packed_safe, rfl, Packed.Wrap.starts firmware⟩)
      (fun within => absurd within.1 (by decide)) Packed.Wrap.legal denseRow packed_active
      packed_index rfl
      (not_readable packed 88 (by decide) rfl rfl (by rintro _ ⟨⟩; decide)) reaches

end Wrap

end AMDGPU.AITER.BwdPreprocess.Shared
