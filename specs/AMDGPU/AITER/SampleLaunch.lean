import AMDGPU.Lowering.Contract.MemSpec

/-!
Launches whose memory holds zeros outside the kernarg segment, for the certificates' `satisfiable`:
what such memory reads as, and a placement where the inputs lie below `split` and output `k` in the
`k`th range of `size` bytes above it.
-/

namespace AMDGPU.AITER.Sample

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Lowering.Contract

/-! ### Memory -/

/-- A kernarg segment, by its 32-bit words. -/
def segment (words : List ℕ) : Memory := fun byte =>
  BitVec.ofNat 8 (words.getD (byte / 4) 0 / 256 ^ (byte % 4))

theorem load_zero {bytes : ℕ} {kernarg : Memory} {address : ℕ} (above : 65536 + bytes ≤ address)
    (count : ℕ) : loadNat (launchMemory bytes kernarg) address count = 0 := by
  have zero (k : ℕ) : (launchMemory bytes kernarg (address + k)).toNat = 0 := by
    unfold launchMemory
    rw [ite_eq_right (by omega)]
    rfl
  simp only [loadNat, zero, zero_add]
  induction List.range count with
  | nil => rfl
  | cons _ _ previous => simp only [List.foldr_cons, previous, mul_zero]

/-- A tensor's element that memory holds as zero. -/
theorem zero_stored {bytes : ℕ} {kernarg : Memory} {address : ℤ} {format : FloatFormat} {count : ℕ}
    (above : 65536 + bytes ≤ address) (zero : floatValue format 0 = some (.ofReal 0)) :
    0 ≤ address ∧ ∃ value, floatValue format (loadNat (launchMemory bytes kernarg) address.toNat count) =
      some value ∧ value.cast = ExtReal.ofReal (0 : ℝ) := by
  refine ⟨by omega, .ofReal 0, ?_, ?_⟩
  · rw [load_zero (by omega), zero]
  · exact congrArg ExtReal.ofReal Rat.cast_zero

/-! ### Placement -/

/-- An expression loads no value. -/
def loadsNothing : Layout.Expr → Bool
  | .var _ | .lit _ => true
  | .get _ _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b | .ne a b
  | .pow a b | .and a b | .or a b => loadsNothing a && loadsNothing b
  | .as _ a | .not a => loadsNothing a
  | .ite a b c => loadsNothing a && loadsNothing b && loadsNothing c

section

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {binding : Binding} {L : Lowering.Dispatch}
  {memory : Memory}

theorem cellsRead_nil {e : Layout.Expr} (nothing : loadsNothing e = true) :
    cellsRead (𝕜 := 𝕜) binding L memory e = [] := by
  induction e with
  | var _ | lit _ => rfl
  | get _ _ => exact nomatch nothing
  | as _ a one | not a one => exact one nothing
  | add a b one two | sub a b one two | mul a b one two | div a b one two | mod a b one two
  | lt a b one two | le a b one two | eq a b one two | ne a b one two | pow a b one two =>
    simp only [loadsNothing, Bool.and_eq_true] at nothing
    simp only [cellsRead, one nothing.1, two nothing.2, List.append_nil]
  | and a b one two | or a b one two =>
    simp only [loadsNothing, Bool.and_eq_true] at nothing
    simp only [cellsRead, one nothing.1, two nothing.2, List.nil_append, ite_self]
    split <;> rfl
  | ite c a b first one two =>
    simp only [loadsNothing, Bool.and_eq_true] at nothing
    simp only [cellsRead, first nothing.1.1, one nothing.1.2, two nothing.2, List.nil_append, ite_self]
    split <;> first | rfl | (split <;> rfl)

/-- A view that finds its elements by arguments alone and claims no padding. -/
structure Direct {T : Type} (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (binding : Binding)
    (L : Lowering.Dispatch) (view : TensorLayout T) : Prop where
  nothing : ∀ i, loadsNothing (elementExpr view i) = true
  raw : view.allocated = none
  unsized : ∀ name, view.buffer = some name → bufferDims 𝕜 binding L name = none

namespace Direct

variable {T : Type} {view : TensorLayout T} (direct : Direct 𝕜 binding L view)
include direct

theorem reads (a : ℤ) (w : Width) : ¬ReadCell 𝕜 binding L memory view a w := by
  rintro ⟨i, cell⟩
  rw [cellsRead_nil (direct.nothing i)] at cell
  exact nomatch cell

theorem buffer (c : List ℤ) (a : ℤ) (w : Width) : ¬BufferCellAt 𝕜 binding L view c a w := by
  rintro (⟨name, _, _, _, named, _, _, sizes, _⟩ | ⟨_, _, _, _, given, _⟩)
  · rw [direct.unsized name named] at sizes
    exact nomatch sizes
  · simp [allocation, direct.raw] at given

theorem cell {a : ℤ} {w : Width} (held : Occupies 𝕜 binding L memory view a w) :
    ∃ i, CellAt 𝕜 binding L memory view i a w :=
  held.resolve_right fun ⟨c, cell⟩ => direct.buffer c a w cell

end Direct

theorem placed {State In Out : Type} {layout : Layout State In Out} {abi : Abi} {split size : ℤ}
    (inputs : ∀ view ∈ layout.inputs, Direct 𝕜 binding L view ∧
      ∀ i a w, CellAt 𝕜 binding L memory view i a w → 0 ≤ a ∧ a + w.bytes ≤ split)
    (outputs : ∀ view ∈ layout.outputs, Direct 𝕜 binding L view ∧
      ∀ i j a w b v, CellAt 𝕜 binding L memory view i a w → CellAt 𝕜 binding L memory view j b v →
        i ≠ j → Apart a w b v)
    (ranges : ∀ (k : ℕ) view, layout.outputs[k]? = some view → ∀ i a w, CellAt 𝕜 binding L memory view i a w →
      split + k * size ≤ a ∧ a + w.bytes ≤ split + (k + 1) * size)
    (low : 0 ≤ split) (some : 0 ≤ size) (high : split + layout.outputs.length * size ≤ 2 ^ 64)
    (kernarg : L.kernargBase + abi.kernargBytes ≤ split) :
    Placed 𝕜 binding L memory layout abi {} := by
  have above (view) (member : view ∈ layout.outputs) (a : ℤ) (w : Width)
      (held : Occupies 𝕜 binding L memory view a w) : split ≤ a ∧ a + w.bytes ≤ 2 ^ 64 := by
    obtain ⟨i, cell⟩ := (outputs view member).1.cell held
    obtain ⟨k, found⟩ := List.getElem?_of_mem member
    have inside := ranges k view found i a w cell
    obtain ⟨short, -⟩ := List.getElem?_eq_some_iff.mp found
    have start : 0 ≤ (k : ℤ) * size := by positivity
    have stop : ((k : ℤ) + 1) * size ≤ layout.outputs.length * size :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast short) some
    omega
  have below (view) (member : view ∈ layout.inputs) (a : ℤ) (w : Width)
      (held : Occupies 𝕜 binding L memory view a w) : 0 ≤ a ∧ a + w.bytes ≤ split := by
    obtain ⟨i, cell⟩ := (inputs view member).1.cell held
    exact (inputs view member).2 i a w cell
  constructor
  · intro view member a w held
    have := below view member a w (held.resolve_right ((inputs view member).1.reads a w))
    have : (0 : ℤ) ≤ layout.outputs.length * size := by positivity
    simp only [Addressable]
    omega
  · intro view member a w held
    have := above view member a w (held.resolve_right ((outputs view member).1.reads a w))
    simp only [Addressable]
    omega
  · intro k j one two foundOut foundIn _ a w b v first second
    have := above one (List.mem_of_getElem? foundOut) a w first
    have := below two (List.mem_of_getElem? foundIn) b v second
    exact .inr (by omega)
  · intro k l one two foundOne foundTwo i j a w b v first second different
    have inOne := ranges k one foundOne i a w first
    have inTwo := ranges l two foundTwo j b v second
    rcases Nat.lt_trichotomy k l with less | rfl | more
    · have : ((k : ℤ) + 1) * size ≤ l * size := mul_le_mul_of_nonneg_right (by exact_mod_cast less) some
      exact .inl (by omega)
    · obtain rfl := Option.some.inj (foundOne.symm.trans foundTwo)
      exact (outputs one (List.mem_of_getElem? foundOne)).2 i j a w b v first second
        fun same => different rfl (heq_of_eq same)
    · have : ((l : ℤ) + 1) * size ≤ k * size := mul_le_mul_of_nonneg_right (by exact_mod_cast more) some
      exact .inr (by omega)
  · exact fun one member _ _ _ a w _ _ ⟨c, cell⟩ => absurd cell ((outputs one member).1.buffer c a w)
  · exact fun view member c _ a _ w cell => absurd cell ((outputs view member).1.buffer c a w)
  · rintro _ _ a w b v - (⟨view, member, cell⟩ | ⟨view, member, cell⟩)
    · exact absurd cell ((inputs view member).1.reads b v)
    · exact absurd cell ((outputs view member).1.reads b v)
  · rintro view member a w b v held ⟨rfl, k, inside, rfl⟩
    have := above view member a w held
    refine .inr ?_
    simp only [Width.bytes]
    omega

end

theorem width_eq {format : FloatFormat} {width known : Width}
    (stored : (SrcType.float format).width? = some width) (is : floatWidth? format = some known) :
    width = known := Option.some.inj (stored.symm.trans is)

/-- The binding names no shape of the tensor, so its layout claims no padding. -/
theorem unsized {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {binding : Binding} {L : Lowering.Dispatch}
    {name : String} (absent : (binding (name ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]")).isSome = false) :
    bufferDims 𝕜 binding L name = none := by
  have rank : ((List.range 8).takeWhile fun k =>
      (binding (name ++ "." ++ "shape" ++ "[" ++ toString k ++ "]")).isSome).length = 0 := by
    rw [show List.range 8 = 0 :: (List.range 7).map Nat.succ from rfl, List.takeWhile_cons, absent]
    rfl
  simp only [bufferDims, rank, ite_true]

/-- A view with no elements in memory. -/
theorem unplaced {T : Type} {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {binding : Binding}
    {L : Lowering.Dispatch} {memory : Memory} {view : TensorLayout T} {split : ℤ}
    (absent : view.f_layout = none) (unnamed : view.buffer = none) (raw : view.allocated = none)
    (nothing : ∀ i, loadsNothing (elementExpr view i) = true) : Direct 𝕜 binding L view ∧
      ∀ i a w, CellAt 𝕜 binding L memory view i a w → 0 ≤ a ∧ a + w.bytes ≤ split :=
  ⟨⟨nothing, raw, fun _ named => by simp [unnamed] at named⟩,
    fun _ _ _ ⟨placed, _⟩ => by simp [absent] at placed⟩

end AMDGPU.AITER.Sample
