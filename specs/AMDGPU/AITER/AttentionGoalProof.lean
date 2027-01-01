import AMDGPU.AITER.AttentionGoal
import AMDGPU.AITER.SampleLaunch
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.Outcome

/-! What the certificates prove about every launch implies the statements of `AttentionGoal`. -/

noncomputable section

namespace AMDGPU.AITER.AttentionGoal

open AMDGPU.Lowering

/-- Every view of the layouts finds its elements by the arguments alone and has no padding. -/
def AllDirect (S : MemSpec) : Prop :=
  ∀ (L : Dispatch) sizes layout, (S.spec sizes).Layout = some layout →
    (∀ view ∈ layout.inputs, Sample.Direct ℝ S.binding L view) ∧
      ∀ view ∈ layout.outputs, Sample.Direct ℝ S.binding L view

section

variable {S : MemSpec} (direct : AllDirect S) {L : Dispatch} {before : Memory} {byte : ℕ}

include direct

theorem writable_output : S.Writable ℝ L before byte → OutputByte S L before byte := by
  rintro ⟨sizes, state, input, layout, a, w, holds, given, ⟨view, member, cell⟩, inside⟩
  exact ⟨sizes, state, input, layout, a, w, holds, given,
    ⟨view, member, ((direct L sizes layout given).2 view member).cell cell⟩, inside⟩

theorem readable_element (readable : S.Readable ℝ L before byte) :
    (∃ offset < S.abi.kernargBytes, byte = L.kernargBase + offset) ∨ OutputByte S L before byte ∨
      InputByte S L before byte := by
  rcases readable with kernarg | writable | ⟨sizes, state, input, layout, a, w, holds, given, cell, inside⟩
  · exact .inl kernarg
  · exact .inr (.inl (writable_output direct writable))
  obtain ⟨inputs, outputs⟩ := direct L sizes layout given
  rcases cell with ⟨view, member, cell | read⟩ | ⟨view, member, read⟩
  · exact .inr (.inr ⟨sizes, state, input, layout, a, w, holds, given,
      ⟨view, member, (inputs view member).cell cell⟩, inside⟩)
  · exact ((inputs view member).reads a w read).elim
  · exact ((outputs view member).reads a w read).elim

end

/-- What holds of every execution without premises about the device. -/
structure Safe (S : MemSpec) (target : Target) (program : Program) (free : Condition) (L : Dispatch) (before : Memory)
    (waves : ℕ) (start : Machine L.Group waves) : Prop where
  spaced : start.Spaced target program
  free : ∀ m, Machine.Reachable program start m → free _ _ m
  no_fault : ∀ m, Machine.Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program (S.access ℝ L before)
  terminates : ∃ bound, (∀ (run : ℕ → Machine L.Group waves) (steps : ℕ), run 0 = start →
      (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound) ∧
    ∀ m, Machine.Reachable program start m → ¬m.Finished → ∃ m', m.Step program m'

/-- A launch without races but for stores of one number to one LDS word. -/
theorem Safe.of_meets {S : MemSpec} {target : Target} {program : Program} {L : Dispatch} {before : Memory} {waves : ℕ}
    {start : Machine L.Group waves} {post : Memory → Prop}
    (meets : start.Meets target program (S.access ℝ L before) (fun _ => False) post fun _ _ number => number = .bits) :
    Safe S target program OnlyEqualStores L before waves start := by
  obtain ⟨bound, spaced, correct⟩ := meets
  refine ⟨spaced, fun m reachable g i h j different a ha b hb space byte inside conflict => ?_, correct.no_fault,
    bound, correct.terminates, correct.progress⟩
  rcases correct.races m reachable g i h j different a ha b hb space byte inside conflict with
    shared | ⟨lds, _, rfl, same⟩
  · exact shared.2.1.elim
  · exact ⟨lds, same⟩

/-- The launch, the descriptor and the program of a code object fit `S`. -/
structure Fits (S : MemSpec) (arguments : List Launch.Arg) (target : Target) (words descriptor : List ℕ)
    (kernargs : List (ℕ × ℕ)) (num_warps shared : ℕ) (entries : List (Option (Instr × ℕ))) : Prop where
  satisfiable : ∃ L before, S.pre ℝ L before
  kernargs : kernargs = arguments.map fun argument => (argument.offset, argument.size)
  groupSize : S.groupSize = ⟨64 * num_warps, 1, 1⟩
  descriptor : Abi.ofDescriptor descriptor 8 shared = .ok S.abi
  decoded : Decode.codeInMode target S.abi.mode words = .ok entries

section

variable {S : MemSpec} {arguments : List Launch.Arg} {target : Target} {words descriptor : List ℕ}
  {kernargs : List (ℕ × ℕ)} {num_warps shared : ℕ} {entries : List (Option (Instr × ℕ))} {free : Condition}
  (fits : Fits S arguments target words descriptor kernargs num_warps shared entries)

include fits

theorem every_launch {property} (holds : ∀ firmware L before, S.pre ℝ L before →
    ∀ waves (start : Machine L.Group waves),
      L.Starts S.abi firmware 0 before start →
      start.Spaced target (Decode.program entries) ∧ property (Decode.program entries) L before waves start) :
    EveryLaunch S arguments target words descriptor kernargs num_warps shared property :=
  ⟨fits.satisfiable, fits.kernargs, fits.groupSize, fits.descriptor, entries, fits.decoded, holds⟩

variable (safe : ∀ firmware L before, S.pre ℝ L before → ∀ waves (start : Machine L.Group waves),
  L.Starts S.abi firmware 0 before start → Safe S target (Decode.program entries) free L before waves start)

include safe

theorem data_race_free :
    EveryLaunch S arguments target words descriptor kernargs num_warps shared (DataRaceFree S free) :=
  every_launch fits fun firmware L before pre waves start starts =>
    have runs := safe firmware L before pre waves start starts
    have ⟨_, _, progress⟩ := runs.terminates
    ⟨runs.spaced, fun m reachable => ⟨runs.free m reachable, runs.no_fault m reachable, progress m reachable⟩⟩

theorem terminates : EveryLaunch S arguments target words descriptor kernargs num_warps shared (Terminates S) :=
  every_launch fits fun firmware L before pre waves start starts => by
    have runs := safe firmware L before pre waves start starts
    obtain ⟨bound, ends, progress⟩ := runs.terminates
    refine ⟨runs.spaced, ⟨bound, ends⟩, ⟨?_, fun m reachable stopped => .inr (by_contra fun unfinished => ?_)⟩,
      fun m reachable => Machine.finishes_of_bound progress ends reachable⟩
    · rintro ⟨run, first, steps, -⟩
      have := ends run (bound + 1) first fun k _ => steps k
      omega
    · obtain ⟨m', step⟩ := progress m reachable unfinished
      exact stopped m' step

variable (direct : AllDirect S)

include direct

theorem writes_land : EveryLaunch S arguments target words descriptor kernargs num_warps shared (WritesLand S) :=
  every_launch fits fun firmware L before pre waves start starts => by
    have runs := safe firmware L before pre waves start starts
    have launched := (Contract.starts_fresh _ _ _ _ _ _ _ starts).1
    refine ⟨runs.spaced, fun m reachable g i op member entry written k small => writable_output direct ?_⟩
    exact ((Machine.footprint_of_no_fault launched runs.no_fault reachable g i op member).2.1 entry written).2 k small

theorem reads_land : EveryLaunch S arguments target words descriptor kernargs num_warps shared (ReadsLand S) :=
  every_launch fits fun firmware L before pre waves start starts => by
    have runs := safe firmware L before pre waves start starts
    have launched := (Contract.starts_fresh _ _ _ _ _ _ _ starts).1
    refine ⟨runs.spaced, fun m reachable g i op member entry read space k small => readable_element direct ?_⟩
    have allowed := ((Machine.footprint_of_no_fault launched runs.no_fault reachable g i op member).1 entry read).2
    rw [space] at allowed
    exact allowed k small

theorem frame_and_footprint :
    EveryLaunch S arguments target words descriptor kernargs num_warps shared (FrameAndFootprint S) :=
  every_launch fits fun firmware L before pre waves start starts => by
    have runs := safe firmware L before pre waves start starts
    have ⟨launched, same, _⟩ := Contract.starts_fresh _ _ _ _ _ _ _ starts
    refine ⟨runs.spaced, fun m reachable => ⟨Machine.footprint_of_no_fault launched runs.no_fault reachable,
      fun memory left byte outside => ?_⟩⟩
    rw [Machine.kept_of_no_fault launched runs.no_fault reachable left
      fun writable => outside (writable_output direct writable), same]

end

theorem results_fit {S : MemSpec} {arguments : List Launch.Arg} {target : Target} {words descriptor : List ℕ}
    {kernargs : List (ℕ × ℕ)} {num_warps shared : ℕ} {entries : List (Option (Instr × ℕ))}
    (fits : Fits S arguments target words descriptor kernargs num_warps shared entries)
    (verified : S.Verified ℝ target (Decode.program entries) 0) :
    EveryLaunch S arguments target words descriptor kernargs num_warps shared (ResultsFit S) :=
  every_launch fits fun firmware L before pre waves start starts => by
    obtain ⟨_, spaced, correct⟩ := verified.correct firmware L before pre waves start starts
    exact ⟨spaced, fun m reachable finished memory left => (correct.leaves m reachable finished memory left).1⟩

end AMDGPU.AITER.AttentionGoal

end
