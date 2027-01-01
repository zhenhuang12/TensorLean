import AMDGPU.AITER.DqConvertCompose
import AMDGPU.AITER.DqConvertCorrect
import AMDGPU.Semantics.FloatOpsSpec
import AMDGPU.Shared.AddressServed
import AMDGPU.Shared.ExecutionForm
import AMDGPU.Shared.LayoutServed

/-!
Expected statements for the six declarations that each `Goal.lean` of FA2's
`flash_bwd_convert_dq_kernel` exports, about the launches that one `dq_convert` serves.

| PTX declaration | statement |
| --- | --- |
| `DRF.drf_holds` | `DataRaceFree` |
| `DLF.dlf_all_ctas` | `Terminates` |
| `Structural.all_structural` | `WritesLand` |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` |
| `Functional.final_values` | `FinalValuesFlushed` |
| `Numerics.write_fits` | `WriteErrorsFit` |

The launches are those of `Pre`: one split, sequences of one length, BF16 and head sizes above 96 up
to 128. The PTX specification also admits several splits, sequences of several lengths and the
launches that `NoRemainderExpected` lists as rejected, routed or misaddressed. The input is AITER's
accumulator, which already contains the scale. `ComposeExpected` states what the gradient kernel has to
prove so that dQ is the value of the PTX specification.
-/

namespace AMDGPU.AITER.DqConvert.Goal

open Spec.Numerics (FloatFormat)
open AMDGPU.Lowering (Firmware)
open BwdPreprocess (dispatch Starts)

/-- `property` holds of every launch of the code object that meets the preconditions, on either
firmware, and such a launch exists. -/
def EveryLaunch (target : Target) (words descriptor : List Nat)
    (property : Program → (x : Input) → Args → BitVec 64 → Machine x.grid.Group 4 → Prop) : Prop :=
  Satisfiable target descriptor ∧
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor = .ok abi ∧
    ∀ (firmware : Firmware) (x : Input) (a : Args) (kernarg : BitVec 64)
      (start : Machine x.grid.Group 4), Starts abi firmware kernarg start →
      (dispatch 4 x.grid kernarg start.global).Legal abi → Pre target x a kernarg start.global →
      property (Decode.program entries) x a kernarg start

section

variable (target : Target) (words descriptor : List Nat)

/-- In every reachable state no two waves have conflicting operations outstanding, no wave is about
to do something undefined, and an unfinished workgroup can go on. -/
def DataRaceFree : Prop :=
  EveryLaunch target words descriptor fun program x a kernarg start =>
    ∀ m, Machine.Reachable program start m →
      ¬m.Race ∧ (∀ g i, ¬(m.wave g i).Faulty program (access x a kernarg)) ∧
      (¬m.Finished → ∃ m', m.Step program m')

/-- All executions, fair or not, end within one bound. None stops before every wave has ended. -/
def Terminates : Prop :=
  EveryLaunch target words descriptor fun program x a kernarg start =>
    (∃ bound, ∀ (run : Nat → Machine x.grid.Group 4) (steps : Nat), run 0 = start →
      (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound) ∧
    start.Terminates program (access x a kernarg) ∧
    ∀ m, Machine.Reachable program start m → ∃ m', Machine.Reachable program m m' ∧ m'.Finished

/-- Every global store lies within one row of dQ. -/
def WritesLand : Prop :=
  EveryLaunch target words descriptor fun program x a _ start =>
    ∀ m, Machine.Reachable program start m →
      ∀ g i, ∀ op ∈ (m.wave g i).outstanding, ∀ entry ∈ op.stores .global,
        ∃ b h r, x.Row b h r ∧ a.dq.toNat + x.storeExact b h r ≤ entry.1 ∧
          entry.1 + op.size ≤ a.dq.toNat + x.storeExact b h r + 2 * x.headDim

/-- In every reachable state the outstanding operations stay inside the launch's memory. Every byte
outside dQ's rows has its initial value, in whatever order the L2 caches are written back from there. -/
def FrameAndFootprint : Prop :=
  EveryLaunch target words descriptor fun program x a kernarg start =>
    ∀ m, Machine.Reachable program start m →
      (∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed (access x a kernarg)) ∧
      ∀ memory, m.Leaves memory → ∀ byte, ¬Written x a byte → memory byte = start.global byte

/-- In what the dispatch leaves in memory, in whatever order the L2 caches are written back after it, every
element of dQ is `convert` of its element of the accumulator. -/
def FinalValues (convert : Word → BitVec 16) : Prop :=
  EveryLaunch target words descriptor fun program x a _ start =>
    ∀ m, Machine.Reachable program start m → m.Finished → ∀ memory, m.Leaves memory →
      ∀ b h i d, x.Row b h i → d < x.headDim →
        memory (a.dq.toNat + x.storeExact b h i + 2 * d + 1) ++
          memory (a.dq.toNat + x.storeExact b h i + 2 * d) =
          convert (start.global.read (a.accumulator.toNat + x.loadExact b h i + 4 * d))

/-- `FinalValues` with the conversion of `target`, which flushes subnormal operands. -/
def FinalValuesFlushed : Prop := FinalValues target words descriptor (bf16Flushed target)

/-- Every number of the accumulator that BF16 can hold after rounding. -/
def InRange (x : Input) (a : Args) (memory : Memory) : Prop :=
  ∀ b h i d, x.Row b h i → d < x.headDim → ∀ held : ℚ,
    F32.number? (memory.read (a.accumulator.toNat + x.loadExact b h i + 4 * d)) = some held →
    |held| < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ)

/-- For an accumulator in range the kernel meets its obligation in `ComposeExpected`: every number is
rounded once. -/
def WriteErrorsFit : Prop :=
  EveryLaunch target words descriptor fun program x a _ start =>
    ∀ m, Machine.Reachable program start m → m.Finished → ∀ memory, m.Leaves memory → InRange x a start.global →
      ConvertsTo x x.batch x.heads x.headDim (fun b => x.length b) a.accumulator.toNat a.dq.toNat
        start.global memory

end

end AMDGPU.AITER.DqConvert.Goal
