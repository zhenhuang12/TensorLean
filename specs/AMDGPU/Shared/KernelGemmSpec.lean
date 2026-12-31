import AMDGPU.Shared.KernelLayout
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.epilogue.operators

/-!
Expected values of DeepGEMM's shared definitions: the products of each `GemmType`, the entries a
kernel writes, the operands by magnitude and the epilogue's multiplier. Written as sums over the
entries, from the reference `D = C + A @ B.T` (`tests/generators.py`), without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open CUDA.deepgemm.src.deep_gemm.include.deep_gemm
open common.types epilogue.operators

/-- The number of blocks of `size` that hold `count` elements. -/
def blocksFor (count size : ℕ) : ℕ := (count + size - 1) / size

section Values

variable {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ}

/-- The first row of the block of `size` rows that row `m` is in. -/
def blockStart (size : ℕ) (m : Fin M) : Fin M :=
  ⟨m / size * size, (Nat.div_mul_le_self m size).trans_lt m.isLt⟩

/-- The group of row `m`, read once per block of rows. It is negative in a padding block. -/
def rowGroup (p : MGroupedContiguousIn 𝕜 M N K G) (m : Fin M) : ℤ :=
  p.grouped_layout (blockStart p.mk_alignment m)

/-- Row `m` times the `b` of group `group`, `0` without such a group. -/
def groupProduct (p : MGroupedContiguousIn 𝕜 M N K G) (group : ℤ) (m : Fin M) (n : Fin N) : 𝕜 :=
  ∑ g : Fin G, if (g : ℤ) = group then ∑ k, p.a m k * p.b g n k else 0

/-- Entry `(g, m, n)` of `A @ B.T` for each kind of GEMM. -/
def product : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Fin (t.dGroups G) → Fin M → Fin N → 𝕜
  | .normal, p => fun _ m n => ∑ k, p.a m k * p.b n k
  | .mGroupedContiguous, p => fun _ m n => groupProduct p (rowGroup p m) m n
  | .mGroupedMasked, p => fun g m n => ∑ k, p.a g m k * p.b g n k
  | .kGroupedContiguous, p => fun g m n => ∑ k : Fin (Ks g), p.a g k m * p.b g k n
  | .batched, p => fun g m n => ∑ k, p.a g m k * p.b g n k

/-- The kernel writes row `m` of group `g`: all rows, but for the padding blocks of a contiguous
m-grouped GEMM and the blocks of a masked one that start past the group's rows. -/
def WritesRow : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Fin (t.dGroups G) → Fin M → Prop
  | .normal, _ => fun _ _ => True
  | .mGroupedContiguous, p => fun _ m => 0 ≤ rowGroup p m
  | .mGroupedMasked, p => fun g m => (blockStart p.block_m m : ℕ) < p.masked_m g
  | .kGroupedContiguous, _ => fun _ _ => True
  | .batched, _ => fun _ _ => True

/-- Each entry of each operand satisfies `holds`. -/
def EachEntry (holds : 𝕜 → Prop) : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Prop
  | .normal, p => (∀ m k, holds (p.a m k)) ∧ ∀ n k, holds (p.b n k)
  | .mGroupedContiguous, p => (∀ m k, holds (p.a m k)) ∧ ∀ g n k, holds (p.b g n k)
  | .mGroupedMasked, p => (∀ g m k, holds (p.a g m k)) ∧ ∀ g n k, holds (p.b g n k)
  | .kGroupedContiguous, p => (∀ g k m, holds (p.a g k m)) ∧ ∀ g k n, holds (p.b g k n)
  | .batched, p => (∀ g m k, holds (p.a g m k)) ∧ ∀ g n k, holds (p.b g n k)

/-- The entrywise magnitudes of the operands, everything else unchanged. -/
def magnitudes [LinearOrder 𝕜] : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → GemmIn 𝕜 M N K G Ks t
  | .normal, p => ⟨fun m k => |p.a m k|, fun n k => |p.b n k|⟩
  | .mGroupedContiguous, p =>
    ⟨fun m k => |p.a m k|, fun g n k => |p.b g n k|, p.grouped_layout, p.mk_alignment⟩
  | .mGroupedMasked, p => ⟨fun g m k => |p.a g m k|, fun g n k => |p.b g n k|, p.masked_m, p.block_m⟩
  | .kGroupedContiguous, p => ⟨fun g k m => |p.a g k m|, fun g k n => |p.b g k n|⟩
  | .batched, p => ⟨fun g m k => |p.a g m k|, fun g n k => |p.b g n k|⟩

end Values

/-! ### `common/types` -/

/-- The kernel's numbers of the GEMM kinds, and the groups of `D`. -/
def GemmTypeExpected : Prop :=
  [GemmType.normal, .mGroupedContiguous, .mGroupedMasked, .kGroupedContiguous, .batched].map
      GemmType.code = [0, 1, 2, 3, 4] ∧
  ∀ G, [GemmType.normal, .mGroupedContiguous, .mGroupedMasked, .kGroupedContiguous, .batched].map
      (GemmType.dGroups G) = [1, 1, G, G, G]

def GemmExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (g : Fin (t.dGroups G)) (m : Fin M) (n : Fin N),
    gemm t p g m n = product t p g m n

def WrittenExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (g : Fin (t.dGroups G)) (m : Fin M) (n : Fin N),
    written t p g m n = true ↔ WritesRow t p g m

/-- A stored result replaces exactly the rows the kernel writes. -/
def StoredExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (value old) (g : Fin (t.dGroups G)) (m : Fin M) (n : Fin N),
    (WritesRow t p g m → stored t p value old g m n = value g m n) ∧
    (¬WritesRow t p g m → stored t p value old g m n = old g m n)

/-- The groups of a k-grouped GEMM follow each other along `K`. -/
def GroupStartExpected : Prop :=
  ∀ (G : ℕ) (Ks : Fin (G + 1) → ℕ), kStart Ks 0 = 0 ∧
    ∀ g : Fin G, kStart Ks g.succ = kStart Ks g.castSucc + Ks g.castSucc

/-- The operands the kernels accept. Every row of a contiguous m-grouped GEMM has a group or is
padding, and shares its group with its block. -/
def ValidExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ),
    (∀ p : NormalIn 𝕜 M N K, GemmIn.Valid (Ks := Ks) .normal p) ∧
    (∀ p : MGroupedContiguousIn 𝕜 M N K G, GemmIn.Valid (Ks := Ks) .mGroupedContiguous p ↔
      0 < p.mk_alignment ∧ ∀ m, p.grouped_layout m = -1 ∨
        ∃ g : Fin G, p.grouped_layout m = g ∧ rowGroup p m = g) ∧
    (∀ p : MGroupedMaskedIn 𝕜 M N K G, GemmIn.Valid (Ks := Ks) .mGroupedMasked p ↔
      0 < p.block_m ∧ ∀ g, p.masked_m g ≤ M) ∧
    (∀ p : KGroupedContiguousIn 𝕜 M N G Ks, GemmIn.Valid (K := K) .kGroupedContiguous p ↔
      ∑ g, Ks g = K ∧ ∀ g, 128 ∣ Ks g) ∧
    ∀ p : BatchedIn 𝕜 M N K G, GemmIn.Valid (Ks := Ks) .batched p

def WithinExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType)
    (p : GemmIn 𝕜 M N K G Ks t) (r : 𝕜), GemmIn.Within r t p ↔ EachEntry (fun x => |x| ≤ r) t p

def MagnitudesExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType)
    (p : GemmIn 𝕜 M N K G Ks t), GemmIn.abs t p = magnitudes t p

/-- An accumulating kernel takes the first type, any other the second. -/
def IfAccumExpected : Prop :=
  ∀ (accumulate : Bool) (a b : Type), IfAccum accumulate a b = if accumulate then a else b

/-! ### `epilogue/operators` -/

/-- Only `scaleByAlpha` multiplies the product, and each epilogue has its class in the source. -/
def EpilogueExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (alpha : 𝕜),
    [Epilogue.identity, .scaleByAlpha alpha, .quantizeToFP8, .stochasticRoundToBF16].map
        Epilogue.alpha = [1, alpha, 1, 1] ∧
    [Epilogue.identity, .scaleByAlpha alpha, .quantizeToFP8, .stochasticRoundToBF16].map
        Epilogue.className =
      ["Identity", "ScaleByAlpha", "QuantizeToFP8", "StochasticRoundToBF16"].map
        ("deep_gemm::epilogue::operators::" ++ ·)

/-- The operands of an sm100 GEMM are its problem and its epilogue, both free. -/
def Sm100OperandsExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType),
    Function.Bijective fun x : Sm100GemmIn 𝕜 M N K G Ks t => (x.problem, x.epilogue)

end AMDGPU.Shared.Gemm
