import AMDGPU.Semantics.Float32NaN

/-!
When two stores of one width leave the same number.

PTX compares the stored integers (`BenignSharedOverlap` in `Reconstruct/DlfDrf/Summary.lean`). On AMDGPU
the bits of a NaN are open, so a comparison of codes would depend on a value that no manual gives. The
codes are therefore compared as numbers of a format: they are equal, or both are NaNs of that format. The
format has to be named, since a NaN of one format is a number of another: `0x7e00` is a NaN of binary16 and
a finite number of bfloat16.
-/

namespace AMDGPU

/-- How the bytes of an access are read. `bits` admits equal bytes alone. -/
inductive Number | bits | fp16 | bf16 | fp32 | fp64
  deriving DecidableEq, Repr

namespace Number

/-- Bytes of one number. An access may hold several. -/
def bytes : Number → Nat
  | .bits => 1
  | .fp16 | .bf16 => 2
  | .fp32 => 4
  | .fp64 => 8

/-- The low bytes are the code of a NaN. -/
def IsNaN (code : BitVec 64) : Number → Prop
  | .bits => False
  | .fp16 => F16.decode (code.extractLsb' 0 16) = .nan
  | .bf16 => F32.decode (code.extractLsb' 0 16 ++ (0 : Half)) = .nan
  | .fp32 => F32.decode (code.extractLsb' 0 32) = .nan
  | .fp64 => F64.decode code = .nan

instance (code : BitVec 64) (number : Number) : Decidable (number.IsNaN code) := by
  cases number <;> unfold IsNaN <;> infer_instance

/-- Number `index` of an access. -/
def part (number : Number) (value : BitVec 64) (index : Nat) : BitVec 64 :=
  (value.extractLsb' (8 * number.bytes * index) (8 * number.bytes)).setWidth 64

/-- Two accesses of `width` bytes hold the same numbers: every code is equal, or a NaN in both. -/
def Same (number : Number) (width : Nat) (a b : BitVec 64) : Prop :=
  number.bytes ∣ width ∧ ∀ index < width / number.bytes,
    number.part a index = number.part b index ∨
      number.IsNaN (number.part a index) ∧ number.IsNaN (number.part b index)

instance (number : Number) (width : Nat) (a b : BitVec 64) : Decidable (number.Same width a b) := by
  unfold Same; infer_instance

theorem Same.symm {number : Number} {width : Nat} {a b : BitVec 64} (same : number.Same width a b) :
    number.Same width b a :=
  ⟨same.1, fun index small => (same.2 index small).imp Eq.symm And.symm⟩

theorem Same.refl {number : Number} {width : Nat} (fits : number.bytes ∣ width) (a : BitVec 64) :
    number.Same width a a := ⟨fits, fun _ _ => .inl rfl⟩

/-- For words this is `F32.SameNumber`. -/
theorem same_word (a b : Word) :
    Number.fp32.Same 4 (a.setWidth 64) (b.setWidth 64) ↔ F32.SameNumber a b := by
  have part (x : Word) : Number.fp32.part (x.setWidth 64) 0 = x.setWidth 64 := by
    simp only [Number.part, Number.bytes]
    refine BitVec.eq_of_toNat_eq ?_
    have := x.isLt
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero]
    omega
  have low (x : Word) : (x.setWidth 64).extractLsb' 0 32 = x := by
    refine BitVec.eq_of_toNat_eq ?_
    have := x.isLt
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have equal : a.setWidth 64 = b.setWidth 64 ↔ a = b :=
    ⟨fun same => by rw [← low a, ← low b, same], congrArg _⟩
  have only : Number.fp32.Same 4 (a.setWidth 64) (b.setWidth 64) ↔
      a = b ∨ F32.decode a = .nan ∧ F32.decode b = .nan := by
    constructor
    · rintro ⟨-, same⟩
      have := same 0 (by decide)
      rwa [part, part, equal, IsNaN, IsNaN, low, low] at this
    · refine fun same => ⟨by decide, fun index small => ?_⟩
      obtain rfl : index = 0 := by simpa [Number.bytes] using small
      rwa [part, part, equal, IsNaN, IsNaN, low, low]
  rw [only]
  constructor
  · rintro (rfl | ⟨first, second⟩)
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨first.trans second.symm, fun other => absurd second other⟩
  · rintro ⟨values, codes⟩
    by_cases nan : F32.decode b = .nan
    · exact .inr ⟨values.trans nan, nan⟩
    · exact .inl (codes nan)

end Number

/-- The address and value of the access that entry `index` of the stored words belongs to. Only accesses of
1, 2, 4 and 8 bytes have a value here, as in PTX. -/
def Pending.access? (op : Pending) (index : Nat) : Option (Nat × BitVec 64) :=
  match op with
  | .store _ writes 1 | .nstore _ _ writes => writes[index]?.map fun entry => (entry.1, entry.2.setWidth 64)
  | .store _ writes 2 => do
    let low ← writes[index / 2 * 2]?
    let high ← writes[index / 2 * 2 + 1]?
    if high.1 = low.1 + 4 then some (low.1, high.2 ++ low.2) else none
  | _ => none

/-- An access has 1, 2, 4 or 8 bytes, and its entries have four or less. -/
theorem Pending.access?_size {op : Pending} {index : Nat} {access : Nat × BitVec 64}
    (found : op.access? index = some access) : op.size = min 4 op.width ∧ op.width ∈ [1, 2, 4, 8] := by
  unfold Pending.access? at found
  split at found
  · exact ⟨rfl, by simp [Pending.width, Pending.size]⟩
  · rename_i short _
    cases short <;> exact ⟨rfl, by simp [Pending.width, Pending.size]⟩
  · exact ⟨rfl, by simp [Pending.width, Pending.size]⟩
  · cases found

/-- The words of an access are entries of the store. -/
theorem Pending.access?_words {op : Pending} {space : Space} {index : Nat} {x : Nat × Word} {address : Nat}
    {value : BitVec 64} (stored : (op.stores space)[index]? = some x)
    (found : op.access? index = some (address, value)) :
    (address, value.extractLsb' 0 32) ∈ op.stores space ∧
      (op.width = 8 → (address + 4, value.extractLsb' 32 32) ∈ op.stores space) := by
  have low (word : Word) : (word.setWidth 64).extractLsb' 0 32 = word := by
    refine BitVec.eq_of_toNat_eq ?_
    have := word.isLt
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have halves (high low : Word) : (high ++ low).extractLsb' 0 32 = low ∧ (high ++ low).extractLsb' 32 32 = high :=
    ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩
  unfold Pending.access? at found
  split at found
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true, low]
      exact ⟨List.mem_of_getElem? here, fun wide => by simp [Pending.width] at wide⟩
    · simp at stored
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true, low]
      exact ⟨List.mem_of_getElem? here, fun wide => by
        simp only [Pending.width, Pending.size] at wide; split at wide <;> omega⟩
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨first, here, second, next, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true, (halves _ _).1, (halves _ _).2, ← follows]
      exact ⟨List.mem_of_getElem? here, fun _ => List.mem_of_getElem? next⟩
    · simp at stored
  · cases found

end AMDGPU
