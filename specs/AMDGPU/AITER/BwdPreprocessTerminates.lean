import AMDGPU.AITER.BwdPreprocessLands
import AMDGPU.AITER.BwdPreprocessExceeded
import AMDGPU.Lowering.Termination

/-!
`Terminates` for every launch of a code object, whatever the size of its storages. `ends` is the only thing
that a code object has to be evaluated for. Races and loads and stores at wrapped addresses do not matter,
since `Lowering.Termination.terminates` has no condition on memory.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware)
open AMDGPU.Lowering.Termination
open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- The launch that shows that the code object is used is the caller's. -/
theorem terminates_everywhere {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
    {shared : Nat} {entries : List (Option (Instr × Nat))} {abi : Lowering.Abi} {variant : Variant} {config : Config}
    (decoded : Decode.codeInMode target .standard words = .ok entries) (launchable : launchAbi descriptor shared = .ok abi)
    (listed : variant ∈ reachable) (known : config ∈ allConfigs target) {limit : Launch → Prop}
    (used : ∀ firmware : Firmware, ∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group config.numWarps),
      Applies limit variant abi firmware kernargs l start)
    {fuel : Nat} (path : ∀ firmware : Firmware, ends (Decode.program entries) fuel (abi.firstPc 0 firmware) {} = true) :
    EveryLaunch (fun _ => True) Terminates target words descriptor kernargs config.numWarps shared := by
  refine ⟨variant, listed, config, known, rfl, entries, abi, decoded, launchable, fun firmware => ⟨?_, ?_⟩⟩
  · obtain ⟨l, start, applies⟩ := used firmware
    exact ⟨l, start, { applies with limit := trivial }⟩
  · intro l start applies
    obtain ⟨bound, progress⟩ := terminates (Goal.launched applies.starts) fun g i => .inr <| by
      rw [(applies.starts.wave g i).fresh.1]; exact path firmware
    exact ⟨bound, fun m reachable => (progress m reachable).2⟩

end AMDGPU.AITER.BwdPreprocess.Shared
