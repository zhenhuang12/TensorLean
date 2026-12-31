import AMDGPU.Lowering.Contract.Lower
import AMDGPU.Lowering.Contract.LoweredSimpSpec

namespace AMDGPU.Lowering.Contract

open Spec Spec.Numerics

theorem index_quantifiers_expected : IndexQuantifiersExpected := by
  intro m n P shape at'
  constructor
  · simp only [shape, at', forall_index_dim, forall_index_scalar, Fin.forall_iff]
  · simp only [shape, at', exists_index_dim, exists_index_scalar, Fin.exists_iff, exists_prop]

theorem index_integers_expected : IndexIntegersExpected := by
  refine ⟨fun m n a b c => ⟨?_, ?_, ?_, ?_⟩, fun shape ints => ⟨fun inside => ?_, ?_⟩⟩
  · simp only [InShape]
    constructor
    · rintro ⟨inA, inB, -⟩
      exact ⟨⟨a.toNat, by omega⟩, by simp [inA.1], inB⟩
    · rintro ⟨i, rfl, inB⟩
      exact ⟨⟨by omega, by omega⟩, by simpa using inB, trivial⟩
  · simp [InShape]
  · simp [InShape]
  · simp [InShape]
  · obtain ⟨i, same⟩ := inside.exists_index
    exact ⟨i, same, fun j other => Index.toInts_injective (other.trans same.symm)⟩
  · rintro ⟨i, rfl, -⟩
    exact inShape_toInts i

theorem loadInt_signed {n : ℕ} (memory : Memory) (address : ℕ) (width : Width) (code : BitVec n)
    (bits : width.bits = n) (stored : loadNat memory address width.bytes = code.toNat) :
    loadInt memory address width true = code.toInt := by
  subst bits
  have half : 2 ^ width.bits = 2 * 2 ^ (width.bits - 1) := by cases width <;> rfl
  simp only [loadInt, stored, true_and, BitVec.toInt_eq_toNat_cond]
  split_ifs <;> first | omega | (push_cast; rfl)

theorem loadInt_unsigned {n : ℕ} (memory : Memory) (address : ℕ) (width : Width) (code : BitVec n)
    (stored : loadNat memory address width.bytes = code.toNat) :
    loadInt memory address width false = code.toNat := by
  simp [loadInt, stored]

theorem load_int_expected : LoadIntExpected := by
  intro memory address low double half
  have byte : loadNat memory address 1 = (memory address).toNat := by simp [loadNat]
  exact ⟨loadInt_signed _ _ _ _ rfl byte, loadInt_unsigned _ _ _ _ byte,
    loadInt_signed _ _ _ _ rfl (loadNat_half _ _), loadInt_unsigned _ _ _ _ (loadNat_half _ _),
    loadInt_signed _ _ _ _ rfl (loadNat_word _ _), loadInt_unsigned _ _ _ _ (loadNat_word _ _),
    loadInt_signed _ _ _ _ rfl (loadNat_double _ _), loadInt_unsigned _ _ _ _ (loadNat_double _ _)⟩

theorem element_holds_expected : ElementHoldsExpected := by
  intro a b p q real close
  have finite (x : ℝ) : (real x).bind SrcValue.toReal? = some x := rfl
  have infinite : (some (.real ⊤) : Option (SrcValue ℝ)).bind SrcValue.toReal? = none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [close, ElementHolds, finite]
  · simp [close, ElementHolds, infinite, SrcValue.Same]
  · simp [close, ElementHolds, infinite, SrcValue.Same]
  · simp [close, ElementHolds, infinite, real, SrcValue.Same, ExtReal.ofReal]
  · simp [close, ElementHolds, finite, infinite]
  · simp [close, ElementHolds, finite]
  · simp only [ElementHolds, real, same_real_iff, ExtReal.ofReal_injective.eq_iff]

theorem scaled_holds_expected : ScaledHoldsExpected := by
  intro a b s p q real choice
  have finite (x : ℝ) : (real x).bind SrcValue.toReal? = some x := rfl
  have infinite : (some (.real ⊤) : Option (SrcValue ℝ)).bind SrcValue.toReal? = none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ScaledHolds, finite]
  · simp [ScaledHolds, finite]
  · simp [ScaledHolds, finite]
  · simp [ScaledHolds, finite, infinite]
  · simp [ScaledHolds, infinite, real, SrcValue.Same, ExtReal.ofReal]
  · change ElementHolds (some (.allclose p q)) (real a) (real b) ↔ _
    simp [ElementHolds, finite]
  · change ScaledHolds p q (real a) (real b) (real s) ↔ _
    simp [ScaledHolds, finite]
  · exact id
  · change (real a).bind SrcValue.toReal? = some b ↔ _
    simp [finite]
  · change (real a).bind SrcValue.toReal? = some b ↔ _
    simp [finite]

theorem feature_views_expected : FeatureViewsExpected := by
  rintro m n p q ⟨matrix, small, length, groups, bias, result⟩ L memory pointer stride holds
  have half (k : ℤ) : k * 2 = 2 * k := mul_comm k 2
  have word (k : ℤ) : k * 4 = 4 * k := mul_comm k 4
  cases bias <;>
  · amd_lowered_simp [featureViews, featureBinding]
    simp only [stored_real, half, word, holds, pointer, stride, Nat.cast_ofNat, Nat.cast_one,
      mul_one, reduceCtorEq, false_implies, implies_true, true_and, forall_eq',
      Option.some.injEq]

theorem notation_views_expected : NotationViewsExpected := by
  rintro n views ⟨allocated, boxed, scale⟩ L memory listed holds pointer
  obtain rfl := Option.some.inj listed
  have word (k : ℤ) : k * 4 = 4 * k := mul_comm k 4
  amd_lowered_simp [notationBinding]
  simp only [stored_real, word, holds, pointer, Nat.cast_ofNat, mul_one]

end AMDGPU.Lowering.Contract
