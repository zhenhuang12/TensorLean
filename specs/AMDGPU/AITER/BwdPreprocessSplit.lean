import AMDGPU.AITER.BwdPreprocessServed
import AMDGPU.Reconstruct.Numerics.DotProductSpec

/-!
The six declarations that each `Goal.lean` of FA2's `flash_bwd_dot_do_o_kernel` with
`Clear_dQaccum = false` exports, as statements about a code object of `_bwd_preprocess`. The four Goals
(`d091f5de45`, `sm100_2f93d3fb32`, `sm100_f64cc1f00b`, `sm90_0fe11858d3`) take dense and varlen batches
in one kernel and have the same launches, so the statements are the same for all four.

`limit` is the part of the domain a statement is about.

| `limit` | launches | outcome |
| --- | --- | --- |
| `Launch.Within2GB` | the three storages have at most `2^31 - 1` bytes | to be proved |
| `Launch.PtxSafe` | the PTX Goals' `NoDpsumInt32Overflow` | false, see `BwdPreprocessSplitWrap` |

| PTX declaration | property | condition in PTX |
| --- | --- | --- |
| `DRF.drf_holds` | `DataRaceFree` | none |
| `DLF.dlf_all_ctas` | `Terminates` | none |
| `Structural.not_writes_land_issue3162` | `WritesLand`, negated | none |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` | `batch * heads * seqlen_q_rounded < 2^31` |
| `Functional.final_values` | `FinalValues` | `SafeFromIssue3162` in `d091f5de45` and |
| | | `sm90_0fe11858d3`, none in the `sm100` Goals |
| `Numerics.write_fits` | `WriteErrorsFit` | none |

PTX's `final_values` and `write_fits` are about the value a store has, given that its address is that of
an element, so they need no condition for the address to be right. The statements here are about
memory after the launch.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- `NoDpsumInt32Overflow` of the four PTX Goals. `dsoftmax_sum` has a row of `seqlen_q` rounded up to a
multiple of 128 for every batch and head, and 128 more rows per sequence for a varlen batch. -/
def Launch.PtxSafe (l : Launch) : Prop :=
  match l.call.packed with
  | none => l.call.batch * l.call.heads * ((l.call.longest + 127) / 128 * 128) ≤ 2 ^ 31
  | some (rows, _) => l.call.heads * (rows + 128 * l.call.batch) ≤ 2 ^ 31

/-- What a property may refer to. -/
structure Setting (num_warps : Nat) where
  target : Target
  program : Program
  launch : Launch
  access : Access
  grid : Grid
  start : Machine grid.Group num_warps

abbrev Property := ∀ {num_warps : Nat}, Setting num_warps → Prop

/-- A launch of the code object for `variant` that meets `limit`. -/
structure Applies (limit : Launch → Prop) (variant : Variant) (abi : Lowering.Abi) (firmware : Firmware)
    (kernargs : List (Nat × Nat)) {num_warps preBlock : Nat} (l : Launch)
    (start : Machine (l.grid preBlock).Group num_warps) : Prop where
  selects : select l.call = some variant
  pre : l.Pre kernargs abi.kernargBytes
  limit : limit l
  global : start.global = l.memory
  starts : Starts abi firmware l.kernarg start

/-- What a code object and the variant and config it is compiled for have in common in `EveryLaunch` and
`SomeLaunch`. -/
def Compiled (target : Target) (words descriptor : List Nat) (num_warps shared : Nat)
    (claim : Variant → Config → List (Option (Instr × Nat)) → Lowering.Abi → Firmware → Prop) : Prop :=
  ∃ variant ∈ reachable, ∃ config ∈ allConfigs target, config.numWarps = num_warps ∧
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    ∀ firmware : Firmware, claim variant config entries abi firmware

/-- `property` holds of every launch that selects the code object and meets `limit`, on either
firmware, and there is such a launch. -/
def EveryLaunch (limit : Launch → Prop) (property : Property) (target : Target)
    (words descriptor : List Nat) (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop :=
  Compiled target words descriptor num_warps shared fun variant config entries abi firmware =>
    (∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
      Applies limit variant abi firmware kernargs l start) ∧
    ∀ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
      Applies limit variant abi firmware kernargs l start → property
        ⟨target, Decode.program entries, l, l.access abi.kernargBytes shared, _, start⟩

/-- `property` fails for a launch that selects the code object and meets `limit`, on either firmware. -/
def SomeLaunchFails (limit : Launch → Prop) (property : Property) (target : Target)
    (words descriptor : List Nat) (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop :=
  Compiled target words descriptor num_warps shared fun variant config entries abi firmware =>
    ∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
      Applies limit variant abi firmware kernargs l start ∧ ¬property
        ⟨target, Decode.program entries, l, l.access abi.kernargBytes shared, _, start⟩

/-- Two waves store the same binary32 numbers to one LDS cell, each with an access of the same address and
width that covers the byte. The order of such stores shows at most in the bits of a NaN. The PTX Goals
admit the same case (`BenignSharedOverlap`). -/
def Benign (a b : Pending) (space : Space) (byte : Nat) : Prop :=
  space = .lds ∧ ¬a.ReadsAt .lds byte ∧ ¬b.ReadsAt .lds byte ∧
    a.width = b.width ∧ ∃ i j address v w, a.access? i = some (address, v) ∧
      b.access? j = some (address, w) ∧ address ≤ byte ∧ byte < address + a.width ∧
      Number.fp32.Same a.width v w

/-- In every reachable state conflicting operations of two waves are benign, and an unfinished
workgroup can go on. -/
def DataRaceFree : Property := fun s =>
  ∀ m, Machine.Reachable s.program s.start m →
    (∀ g i h j, (g, i) ≠ (h, j) → ∀ a ∈ (m.wave g i).outstanding, ∀ b ∈ (m.wave h j).outstanding,
      ∀ space byte, (space = .lds → g = h) → a.Conflicts b space byte → Benign a b space byte) ∧
    (¬m.Finished → ∃ m', m.Step s.program m')

/-- All executions, fair or not, end within one bound, and none stops before every wave has ended. -/
def Terminates : Property := fun s =>
  (∃ bound, ∀ (run : Nat → Machine s.grid.Group _) (steps : Nat), run 0 = s.start →
    (∀ k < steps, (run k).Step s.program (run (k + 1))) → steps ≤ bound) ∧
  ∀ m, Machine.Reachable s.program s.start m →
    ∃ m', Machine.Reachable s.program m m' ∧ m'.Finished

/-- Every four bytes of a global store or atomic stay inside one active `Delta` entry. A 4-byte one is
therefore at the entry's exact address. -/
def WritesLand : Property := fun s =>
  ∀ m, Machine.Reachable s.program s.start m → ∀ g i, ∀ op ∈ (m.wave g i).outstanding,
    ∀ entry ∈ op.written .global, ∀ part, 4 * part < op.size →
      ∃ t, s.launch.Active t ∧ s.launch.deltaAddress t ≤ entry.1 + 4 * part ∧
        entry.1 + min op.size (4 * part + 4) ≤ s.launch.deltaAddress t + 4

/-- No wave does something undefined, the outstanding operations stay inside the launch's memory, and
every byte outside the active `Delta` entries has its initial value, in whatever order the L2 caches are
written back from there. Words apart from those entries,
such as the dQ accumulator that the kernel does not receive, are therefore kept. -/
def FrameAndFootprint : Property := fun s =>
  ∀ m, Machine.Reachable s.program s.start m →
    (∀ g i, ¬(m.wave g i).Faulty s.program s.access) ∧
    (∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed s.access) ∧
    ∀ memory, m.Leaves memory → (∀ byte, ¬s.launch.Written byte → memory byte = s.start.global byte) ∧
    ∀ accumulator count,
      (∀ byte, accumulator ≤ byte → byte < accumulator + 4 * count → ¬s.launch.Written byte) →
      ∀ k < count, memory.read (accumulator + 4 * k) = s.start.global.read (accumulator + 4 * k)

/-- In what the dispatch leaves in memory, in whatever order the L2 caches are written back after it, an
entry holds the rounded evaluation of a sum that has each product of the row once. The bits of
a NaN are left open. The order may depend on the query, since the compiler does not treat all rows of a block
alike, and is the same for all launches (`FinalValues`). -/
def HoldsTree (trees : Nat → DotTree) : Property := fun s =>
  ∀ m, Machine.Reachable s.program s.start m → m.Finished → ∀ memory, m.Leaves memory →
    ∀ t, s.launch.Active t → F32.SameNumber (memory.read (s.launch.deltaAddress t))
      ((trees t.query).eval s.target (s.launch.element (s.launch.outAddress t))
        (s.launch.element (s.launch.dOutAddress t)))

def FinalValues (limit : Launch → Prop) (target : Target) (words descriptor : List Nat)
    (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop :=
  ∃ trees, (∀ query, Reduces (trees query)) ∧
    EveryLaunch limit (HoldsTree trees) target words descriptor kernargs num_warps shared

/-- The estimate `d_21` of the stores in the four PTX certificates' `Internal/Numerics/WriteFits.lean`,
after the scaling by `p_dropout = 1`. -/
def ptxRelative : ℚ := 33554433 / 2 ^ 48
def ptxAbsolute : ℚ := 415615587582005 / 2 ^ 57

/-- For inputs in the specification's range every entry is finite and as close to the exact sum as the
PTX certificates prove, and within ten roundings of the products' magnitudes. -/
def WriteErrorsFit : Property := fun s =>
  ∀ m, Machine.Reachable s.program s.start m → m.Finished → ∀ memory, m.Leaves memory →
    ∀ t, s.launch.Active t → let d := s.launch.call.headDim
    ∀ p q : Fin d → ℚ,
      (∀ k : Fin d, F32.number? (bf16 s.launch.memory (s.launch.outAddress t + 2 * k)) = some (p k)) →
      (∀ k : Fin d, F32.number? (bf16 s.launch.memory (s.launch.dOutAddress t + 2 * k)) = some (q k)) →
      (∀ k, |p k| ≤ Spec.Numerics.sigmaRange ∧ |q k| ≤ Spec.Numerics.sigmaRange) →
      ∃ result, F32.number? (memory.read (s.launch.deltaAddress t)) = some result ∧
        |result - ∑ k, p k * q k| ≤ (10 + 1 / 1000) / 2 ^ 24 * ∑ k, |p k * q k| + 1 / 2 ^ 142 ∧
        |result - ∑ k, p k * q k| ≤ ptxRelative * |∑ k, p k * q k| + ptxAbsolute

/-- What one code object of a Goal's row has to satisfy on the part `limit` of the domain. -/
structure Part (limit : Launch → Prop) (target : Target) (words descriptor : List Nat)
    (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop where
  drf_holds : EveryLaunch limit DataRaceFree target words descriptor kernargs num_warps shared
  dlf_all_ctas : EveryLaunch limit Terminates target words descriptor kernargs num_warps shared
  writes_land : EveryLaunch limit WritesLand target words descriptor kernargs num_warps shared
  frame_and_footprint :
    EveryLaunch limit FrameAndFootprint target words descriptor kernargs num_warps shared
  final_values : FinalValues limit target words descriptor kernargs num_warps shared
  write_fits : EveryLaunch limit WriteErrorsFit target words descriptor kernargs num_warps shared

/-- The counterpart of `not_writes_land_issue3162` for the defect of `_bwd_preprocess`: a launch in the
domain of the PTX Goals and under their condition `NoDpsumInt32Overflow` leaves its footprint. The
storages of its inputs have more than `2^31 - 1` bytes. -/
def FootprintFails (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  IndexWraps target words descriptor kernargs num_warps shared ∧
  SomeLaunchFails Launch.PtxSafe FrameAndFootprint target words descriptor kernargs num_warps shared

end AMDGPU.AITER.BwdPreprocess.Shared
