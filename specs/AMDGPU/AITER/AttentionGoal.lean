import AMDGPU.Frontend.DecodeMode
import AMDGPU.Lowering.Descriptor
import AMDGPU.Lowering.MemSpec
import AMDGPU.Reconstruct.OutcomeSpec
import AMDGPU.Shared.ExecutionForm
import Mathlib.Basic.Real.Basic

/-!
The claims of a PTX `Goal.lean` about a kernel with a `MemSpec`, for the code words, the kernel descriptor and the
launch of one code object. `AttnFwdGoal` and `BwdNoncausalGoal` state the declarations of their PTX Goals with them.
-/

noncomputable section

namespace AMDGPU.AITER.AttentionGoal

open AMDGPU.Lowering

/-- `property` holds of every launch that meets the preconditions of `S`, on either firmware, and such a launch
exists. The words are the program in the mode of the descriptor, which asks for the launch state of `S`. The code
object takes `arguments`, and the launch has `num_warps` waves of 64 work-items and `shared` bytes of LDS. Every
execution keeps the wait states of `target`. -/
def EveryLaunch (S : MemSpec) (arguments : List Launch.Arg) (target : Target) (words descriptor : List ℕ)
    (kernargs : List (ℕ × ℕ)) (num_warps shared : ℕ)
    (property : Program → (L : Dispatch) → Memory → (waves : ℕ) → Machine L.Group waves → Prop) : Prop :=
  (∃ L before, S.pre ℝ L before) ∧
  kernargs = arguments.map (fun argument => (argument.offset, argument.size)) ∧
  S.groupSize = ⟨64 * num_warps, 1, 1⟩ ∧ Abi.ofDescriptor descriptor 8 shared = .ok S.abi ∧
  ∃ entries, Decode.codeInMode target S.abi.mode words = .ok entries ∧
    ∀ firmware L before, S.pre ℝ L before →
      ∀ waves (start : Machine L.Group waves), L.Starts S.abi firmware 0 before start →
        start.Spaced target (Decode.program entries) ∧ property (Decode.program entries) L before waves start

/-- A condition on the machine states of any launch. -/
abbrev Condition := ∀ (Group : Type) (waves : ℕ), Machine Group waves → Prop

def NoRace : Condition := fun _ _ m => ¬m.Race

/-- Two waves conflict only by storing the same bits to one LDS address with one width. -/
def OnlyEqualStores : Condition := fun _ _ m =>
  ∀ g i h j, (g, i) ≠ (h, j) → ∀ a ∈ (m.wave g i).outstanding, ∀ b ∈ (m.wave h j).outstanding, ∀ space byte,
    (space = .lds → g = h) → a.Conflicts b space byte → space = .lds ∧ a.SameWord b byte .bits

/-- In every reachable state `free` holds of the conflicts between waves, no wave is about to do something undefined,
and an unfinished launch can go on. -/
def DataRaceFree (S : MemSpec) (free : Condition) (program : Program) (L : Dispatch)
    (before : Memory) (waves : ℕ) (start : Machine L.Group waves) : Prop :=
  ∀ m, Machine.Reachable program start m → free _ _ m ∧
    (∀ g i, ¬(m.wave g i).Faulty program (S.access ℝ L before)) ∧ (¬m.Finished → ∃ m', m.Step program m')

/-- All executions, fair or not, end within one bound. None stops before every wave has ended. -/
def Terminates (S : MemSpec) (program : Program) (L : Dispatch) (before : Memory) (waves : ℕ)
    (start : Machine L.Group waves) : Prop :=
  (∃ bound, ∀ (run : ℕ → Machine L.Group waves) (steps : ℕ), run 0 = start →
    (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound) ∧
  start.Terminates program (S.access ℝ L before) ∧
  ∀ m, Machine.Reachable program start m → ∃ m', Machine.Reachable program m m' ∧ m'.Finished

/-- `byte` belongs to an element of an output. Padding does not count. -/
def OutputByte (S : MemSpec) (L : Dispatch) (before : Memory) (byte : ℕ) : Prop :=
  S.ByteOf ℝ L before (fun _ layout a w => ∃ view ∈ layout.outputs, ∃ i, CellAt ℝ S.binding L before view i a w) byte

/-- `byte` belongs to an element of an input. -/
def InputByte (S : MemSpec) (L : Dispatch) (before : Memory) (byte : ℕ) : Prop :=
  S.ByteOf ℝ L before (fun _ layout a w => ∃ view ∈ layout.inputs, ∃ i, CellAt ℝ S.binding L before view i a w) byte

/-- Every byte of a global store is in an element of an output. -/
def WritesLand (S : MemSpec) (program : Program) (L : Dispatch) (before : Memory) (waves : ℕ)
    (start : Machine L.Group waves) : Prop :=
  ∀ m, Machine.Reachable program start m → ∀ g i, ∀ op ∈ (m.wave g i).outstanding, ∀ entry ∈ op.written .global,
    ∀ k < op.size, OutputByte S L before (entry.1 + k)

/-- Every byte of a global load is in the kernarg segment or in an element of a tensor. -/
def ReadsLand (S : MemSpec) (program : Program) (L : Dispatch) (before : Memory) (waves : ℕ)
    (start : Machine L.Group waves) : Prop :=
  ∀ m, Machine.Reachable program start m → ∀ g i, ∀ op ∈ (m.wave g i).outstanding, ∀ entry ∈ op.reads,
    entry.1 = .global → ∀ k < op.size,
      (∃ offset < S.abi.kernargBytes, entry.2 + k = L.kernargBase + offset) ∨
      OutputByte S L before (entry.2 + k) ∨ InputByte S L before (entry.2 + k)

/-- In every reachable state the outstanding operations stay inside the launch's memory, and every byte outside the
outputs has its initial value, in every memory that the write-back of the caches may leave. The value of `m.global` is
one of these (`Machine.leaves_global`). -/
def FrameAndFootprint (S : MemSpec) (program : Program) (L : Dispatch) (before : Memory) (waves : ℕ)
    (start : Machine L.Group waves) : Prop :=
  ∀ m, Machine.Reachable program start m →
    (∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed (S.access ℝ L before)) ∧
    ∀ memory, m.Leaves memory → ∀ byte, ¬OutputByte S L before byte → memory byte = before byte

/-- After the end, every memory that the write-back of the caches may leave holds the results within the tolerances of
the specification. The release fence of the dispatch writes them back before the host reads (assumption 5 of
`docs/amdgpu/evidence/memory-model.md`). -/
def ResultsFit (S : MemSpec) (program : Program) (L : Dispatch) (before : Memory) (waves : ℕ)
    (start : Machine L.Group waves) : Prop :=
  ∀ m, Machine.Reachable program start m → m.Finished →
    ∀ memory, m.Leaves memory → S.post ℝ L before memory

end AMDGPU.AITER.AttentionGoal

end
