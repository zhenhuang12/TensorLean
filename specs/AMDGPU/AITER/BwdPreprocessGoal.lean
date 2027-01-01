import AMDGPU.AITER.BwdPreprocessLaunchRange
import AMDGPU.AITER.BwdPreprocessSelect
import AMDGPU.AITER.BwdPreprocessSource
import AMDGPU.AITER.BwdPreprocessStorage
import AMDGPU.Reconstruct.Numerics.DotProductSpec
import AMDGPU.Shared.AddressServed
import AMDGPU.Shared.ExecutionForm
import AMDGPU.Shared.LayoutServed
import AMDGPU.Shared.StorageServed

/-!
Expected statements for the six declarations that each `Goal.lean` of FA2's
`flash_bwd_dot_do_o_kernel` with `Clear_dQaccum = false` exports (`d091f5de45`, `sm100_2f93d3fb32`,
`sm100_f64cc1f00b`, `sm90_0fe11858d3`), about the launches one compiled `_bwd_preprocess` serves.

| PTX declaration | statement |
| --- | --- |
| `DRF.drf_holds` | `DataRaceFree` |
| `DLF.dlf_all_ctas` | `Terminates` |
| `Structural.not_writes_land_issue3162` | `WritesLand` |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` |
| `Functional.final_values` | `FinalValues` |
| `Numerics.write_fits` | `WriteErrorsFit` |

The PTX specification also admits launches that Triton serves with other code objects: varlen
batches (`cu_seqlens_q`), head sizes 104, 112 and 120, a sequence length or a stride that 16 does not
divide, and storages of 2^31 bytes or more. These statements say nothing about them.
-/

namespace AMDGPU.AITER.BwdPreprocess.Goal

open AMDGPU.Lowering (Firmware)

/-- `property` holds of every launch of the code object that meets the preconditions, on either
firmware, and such a launch exists. -/
def EveryLaunch (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat)
    (property : Program → (grid : Grid) → Args → BitVec 64 → Machine grid.Group num_warps → Prop) :
    Prop :=
  Satisfiable descriptor kernargs num_warps shared ∧
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    kernargs.map Prod.snd = argumentSizes ∧
    ∀ (firmware : Firmware) (grid : Grid) (a : Args) (kernarg : BitVec 64)
      (start : Machine grid.Group num_warps), Starts abi firmware kernarg start →
      Pre kernargs a grid kernarg start.global →
      property (Decode.program entries) grid a kernarg start

section

variable (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
  (num_warps shared : Nat)

/-- In every reachable state no two waves have conflicting operations outstanding, no wave is about
to do something undefined, and an unfinished workgroup can go on. -/
def DataRaceFree : Prop :=
  EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a kernarg start => ∀ m, Machine.Reachable program start m →
      ¬m.Race ∧ (∀ g i, ¬(m.wave g i).Faulty program (access shared a grid kernarg)) ∧
      (¬m.Finished → ∃ m', m.Step program m')

/-- All executions, fair or not, end within one bound. None stops before every wave has ended. -/
def Terminates : Prop :=
  EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a kernarg start =>
      (∃ bound, ∀ (run : Nat → Machine grid.Group num_warps) (steps : Nat), run 0 = start →
        (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound) ∧
      start.Terminates program (access shared a grid kernarg) ∧
      ∀ m, Machine.Reachable program start m →
        ∃ m', Machine.Reachable program m m' ∧ m'.Finished

/-- Every four bytes of a global store or atomic stay inside one active `Delta` entry. A 4-byte one is
therefore at the entry's exact address. The index does not wrap at 32 bits, which is what goes wrong in
FlashAttention issue 3162. -/
def WritesLand : Prop :=
  EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a _ start => ∀ m, Machine.Reachable program start m →
      ∀ g i, ∀ op ∈ (m.wave g i).outstanding, ∀ entry ∈ op.written .global,
        ∀ part, 4 * part < op.size →
          ∃ t : Row grid, a.Active t ∧
            (a.delta.toNat + 4 * a.deltaIndex t : Int) ≤ entry.1 + 4 * part ∧
            (entry.1 + min op.size (4 * part + 4) : Int) ≤ a.delta.toNat + 4 * a.deltaIndex t + 4

/-- In every reachable state the outstanding operations stay inside the launch's memory. Every byte
outside the active `Delta` entries has its initial value, in whatever order the L2 caches are written back from there. Any `count` words apart from those
entries, such as the dQ accumulator, are therefore kept, although the kernel does not receive them. -/
def FrameAndFootprint : Prop :=
  EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a kernarg start => ∀ m, Machine.Reachable program start m →
      (∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed (access shared a grid kernarg)) ∧
      ∀ memory, m.Leaves memory → (∀ byte, ¬Written a grid byte → memory byte = start.global byte) ∧
      ∀ accumulator count,
        (∀ byte, accumulator ≤ byte → byte < accumulator + 4 * count → ¬Written a grid byte) →
        ∀ k < count, memory.read (accumulator + 4 * k) = start.global.read (accumulator + 4 * k)

end

/-- The sum that `tree` stands for, without rounding. -/
def _root_.AMDGPU.AITER.BwdPreprocess.DotTree.exact {R : Type} [Add R] [Mul R] (x y : Nat → R) :
    DotTree → R
  | .product d => x d * y d
  | .fused d rest => x d * y d + rest.exact x y
  | .sum left right => left.exact x y + right.exact x y

/-- In what the dispatch leaves in memory, in whatever order the L2 caches are written back after it, an
entry holds the rounded evaluation of a sum that is `∑ d, Out[d] * DO[d]` exactly, except
that a NaN may have other bits, and the code object meets the specification of the source. -/
def FinalValues (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  (∀ (R : Type) [CommSemiring R] (x y : Nat → R),
    deltaTree.exact x y = ∑ d : Fin 128, x d * y d) ∧
  (EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a _ start => ∀ m, Machine.Reachable program start m → m.Finished →
      ∀ memory, m.Leaves memory → ∀ t : Row grid, a.Active t → F32.SameNumber (memory.read (a.deltaAddress t))
        (deltaTree.eval target (fun d => bf16 start.global (a.outAddress t + 2 * d))
          (fun d => bf16 start.global (a.dOutAddress t + 2 * d)))) ∧
  Source.Verified target words descriptor kernargs num_warps shared

/-- The estimate `d_21` of the stores in the four PTX certificates' `Internal/Numerics/WriteFits.lean`,
after the scaling by `p_dropout = 1`. -/
def ptxRelative : ℚ := 33554433 / 2 ^ 48
def ptxAbsolute : ℚ := 415615587582005 / 2 ^ 57

/-- For inputs in the specification's range every entry is finite and as close to the exact sum as
the PTX certificates prove, and within nine roundings of the products' magnitudes. -/
def WriteErrorsFit (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a _ start => ∀ m, Machine.Reachable program start m → m.Finished →
      ∀ memory, m.Leaves memory → ∀ t : Row grid, a.Active t → ∀ p q : Fin 128 → ℚ,
        (∀ d : Fin 128, F32.number? (bf16 start.global (a.outAddress t + 2 * d)) = some (p d)) →
        (∀ d : Fin 128, F32.number? (bf16 start.global (a.dOutAddress t + 2 * d)) = some (q d)) →
        (∀ d, |p d| ≤ Spec.Numerics.sigmaRange ∧ |q d| ≤ Spec.Numerics.sigmaRange) →
        ∃ result, F32.number? (memory.read (a.deltaAddress t)) = some result ∧
          |result - ∑ d, p d * q d| ≤ 9 / 2 ^ 24 * ∑ d, |p d * q d| + 1 / 2 ^ 142 ∧
          |result - ∑ d, p d * q d| ≤ ptxRelative * |∑ d, p d * q d| + ptxAbsolute

end AMDGPU.AITER.BwdPreprocess.Goal
