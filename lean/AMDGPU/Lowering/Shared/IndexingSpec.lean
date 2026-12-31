import Spec.TensorOps.Indexing
import Spec.TensorOps.NN
import Mathlib.Algebra.Order.Ring.Rat

/-!
Expected behaviour of the shared index operations, normalizations and rotary embedding, written
from the PyTorch definitions without importing proofs.
-/

namespace AMDGPU.Shared

open Spec Spec.Tensor

/-! ### TensorOps/Indexing.lean -/

/-- Row-major flat indices: the position of `(i, j)`, its row, and coverage of every position. -/
def FlatIndexExpected : Prop :=
  ∀ (a b : ℕ), (∀ (i : Fin a) (j : Fin b), (flatIdx i j).val = i * b + j ∧ divIdx (flatIdx i j) = i) ∧
    ∀ k : Fin (a * b), (divIdx k).val = k / b ∧ ∃ i j, flatIdx i j = k

/-- `cdiv` is the least number of tiles covering `a`. -/
def CdivExpected : Prop :=
  ∀ a b k : ℕ, 0 < b → (cdiv a b ≤ k ↔ a ≤ k * b)

/-- `masked_fill` writes the value where the mask holds, into scalars, `-∞` or optional entries. -/
def MaskedFillExpected : Prop :=
  ∀ (m n : ℕ) (x : Tensor ℚ [m, n]) (mask : Tensor Bool [m, n]) (v : ℚ) (i : Fin m) (j : Fin n),
    masked_fill x mask v i j = (if mask i j then v else x i j) ∧
    masked_fill x mask (⊥ : WithBot ℚ) i j = (if mask i j then ⊥ else (x i j : WithBot ℚ)) ∧
    masked_fill x mask (none : Option ℚ) i j = (if mask i j then none else some (x i j))

/-- Repetition, expansion and transposition of leading dimensions. -/
def RepeatExpected : Prop :=
  ∀ (a b : ℕ) (x : Tensor ℚ [a]) (y : Tensor ℚ [a, b]) (i : Fin a) (j : Fin b),
    repeat_interleave x b (flatIdx i j) = x i ∧ (expand x : Tensor ℚ [b, a]) j i = x i ∧
    transpose y j i = y i j

/-- `cat` keeps both parts in order and `split` recovers them. -/
def CatSplitExpected : Prop :=
  ∀ (m n : ℕ) (x : Tensor ℚ [m]) (y : Tensor ℚ [n]) (z : Tensor ℚ [m + n]),
    (∀ i, cat x y (Fin.castAdd n i) = x i) ∧ (∀ i, cat x y (Fin.natAdd m i) = y i) ∧
    split (cat x y) = (x, y) ∧ cat (split z).1 (split z).2 = z

/-- `view` between `[a, b]` and `[a * b]` is row-major in both directions. -/
def ViewExpected : Prop :=
  ∀ (a b : ℕ) (x : Tensor ℚ [a, b]) (y : Tensor ℚ [a * b]),
    (∀ i j, flatten x (flatIdx i j) = x i j) ∧ (∀ i j, unflatten y i j = y (flatIdx i j)) ∧
    unflatten (flatten x) = x ∧ flatten (unflatten y) = y

/-- Gathering reads the indexed entries. -/
def GatherExpected : Prop :=
  ∀ (n m : ℕ) (x : Tensor ℚ [n]) (idx : Tensor (Fin n) [m]) (i : Fin m),
    index_select x idx i = x (idx i)

/-- `index_add` accumulates every contribution, also repeated ones, and `none` skips. -/
def IndexAddExpected : Prop :=
  ∀ (n m : ℕ) (x : Tensor ℚ [n]) (idx : Tensor (Fin n) [m]) (skip : Tensor (Option (Fin n)) [m])
    (v : Tensor ℚ [m]) (k : Fin n),
    index_add x idx v k = x k + ∑ i ∈ Finset.univ.filter (fun i => idx i = k), v i ∧
    index_add x skip v k = x k + ∑ i ∈ Finset.univ.filter (fun i => skip i = some k), v i

/-- One-hot rows, all zero for a skipped index. -/
def OneHotExpected : Prop :=
  ∀ (n m : ℕ) (idx : Tensor (Fin n) [m]) (skip : Tensor (Option (Fin n)) [m]) (i : Fin m)
    (k : Fin n),
    (one_hot idx : Tensor ℚ [m, n]) i k = (if idx i = k then 1 else 0) ∧
    (one_hot skip : Tensor ℚ [m, n]) i k = (if skip i = some k then 1 else 0)

/-- With distinct targets `index_put` writes each value and keeps the other positions. -/
def IndexPutExpected : Prop :=
  ∀ (n m : ℕ) (x : Tensor ℚ [n]) (idx : Tensor (Option (Fin n)) [m]) (v : Tensor ℚ [m]),
    (SlotsDistinct idx ↔ ∀ i j k, idx i = some k → idx j = some k → i = j) ∧
    (SlotsDistinct idx → ∀ i k, idx i = some k → index_put x idx v k = v i) ∧
    ∀ k, (∀ i, idx i ≠ some k) → index_put x idx v k = x k

/-- Reads at computed positions give the fill value exactly outside the tensor. -/
def ComputedReadExpected : Prop :=
  ∀ (m n : ℕ) (x : Tensor ℚ [n]) (y : Tensor ℚ [m, n]) (fill : ℚ),
    (∀ i : Fin n, getOr x i fill = x i) ∧ (∀ i, n ≤ i → getOr x i fill = fill) ∧
    (∀ (i : Fin m) (j : Fin n), getAtOr y [i, j] fill = y i j) ∧
    (∀ i j, m ≤ i ∨ n ≤ j → getAtOr y [i, j] fill = fill) ∧
    (∀ i : ℕ, getAtOr y [i] fill = fill)

/-- An integer position is an index exactly within the dimension. -/
def AsIndexExpected : Prop :=
  ∀ (n : ℕ) (i : ℤ) (k : Fin n), asIndex? n i = some k ↔ i = k

/-- Segments are consecutive: `row` stays in its segment, and `locate` inverts it. -/
def VarlenExpected : Prop :=
  ∀ (B T : ℕ) (v : Varlen B T),
    (∀ b, v.len b = v.cu b.succ - v.cu b.castSucc) ∧
    (∀ b i, (v.row b i).val = v.cu b.castSucc + i) ∧
    (∀ (x : Tensor ℚ [T]) b i, v.get x b i = x (v.row b i)) ∧
    (∀ b i, v.locate (v.row b i) = some ⟨b, i⟩) ∧
    ∀ t, v.locate t = none ↔ ∀ b i, v.row b i ≠ t

/-! ### TensorOps/NN.lean -/

/-- Variance without Bessel's correction, along the last dimension. -/
def VarExpected : Prop :=
  ∀ (b d : ℕ) (x : Tensor ℝ [b, d]) (i : Fin b),
    var x i = (∑ j, (x i j - (∑ k, x i k) / d) ^ 2) / d

/-- RMS and layer normalization. `eps` is added inside the square root. -/
def NormExpected : Prop :=
  ∀ (b d : ℕ) (x : Tensor ℝ [b, d]) (w c : Tensor ℝ [d]) (eps : ℝ) (i : Fin b) (j : Fin d),
    rms_norm x w eps i j = x i j * (Real.sqrt ((∑ k, x i k ^ 2) / d + eps))⁻¹ * w j ∧
    layer_norm x w c eps i j =
      (x i j - (∑ k, x i k) / d) * (Real.sqrt (var x i + eps))⁻¹ * w j + c j

/-- The rotation of one pair. -/
def RotateExpected : Prop :=
  ∀ (c s : ℝ) (x : Tensor ℝ [2]),
    rotate c s x 0 = x 0 * c - x 1 * s ∧ rotate c s x 1 = x 0 * s + x 1 * c

/-- Rotary embedding rotates pair `(i, i + n)`, or `(2i, 2i + 1)` when interleaved, and leaves
entries from `2n` on unchanged. -/
def RotaryExpected : Prop :=
  ∀ (d n : ℕ) (c s : Tensor ℝ [n]) (v : Tensor ℝ [d]) (i : Fin n),
    (∀ (first : i.val < d) (second : i.val + n < d),
      rotary false c s v ⟨i, first⟩ = v ⟨i, first⟩ * c i - v ⟨i + n, second⟩ * s i ∧
      rotary false c s v ⟨i + n, second⟩ = v ⟨i, first⟩ * s i + v ⟨i + n, second⟩ * c i) ∧
    (∀ (first : 2 * i.val < d) (second : 2 * i.val + 1 < d),
      rotary true c s v ⟨2 * i, first⟩ = v ⟨2 * i, first⟩ * c i - v ⟨2 * i + 1, second⟩ * s i ∧
      rotary true c s v ⟨2 * i + 1, second⟩ =
        v ⟨2 * i, first⟩ * s i + v ⟨2 * i + 1, second⟩ * c i) ∧
    ∀ (mode : Bool) (j : Fin d), 2 * n ≤ j.val → rotary mode c s v j = v j

/-- A table applies the angles of its position. -/
def RotaryTableExpected : Prop :=
  ∀ (P n d : ℕ) (t : RotaryTable ℝ P n) (p : Fin P) (v : Tensor ℝ [d]),
    t.rotate p v = rotary t.interleaved (t.cos p) (t.sin p) v

end AMDGPU.Shared
