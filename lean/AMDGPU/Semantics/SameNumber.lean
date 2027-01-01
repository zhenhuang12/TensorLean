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
def IsNaN (code : BitVec 128) : Number → Prop
  | .bits => False
  | .fp16 => F16.decode (code.extractLsb' 0 16) = .nan
  | .bf16 => F32.decode (code.extractLsb' 0 16 ++ (0 : Half)) = .nan
  | .fp32 => F32.decode (code.extractLsb' 0 32) = .nan
  | .fp64 => F64.decode (code.extractLsb' 0 64) = .nan

instance (code : BitVec 128) (number : Number) : Decidable (number.IsNaN code) := by
  cases number <;> unfold IsNaN <;> infer_instance

/-- Number `index` of an access. -/
def part (number : Number) (value : BitVec 128) (index : Nat) : BitVec 128 :=
  (value.extractLsb' (8 * number.bytes * index) (8 * number.bytes)).setWidth 128

/-- Two accesses of `width` bytes hold the same numbers: every code is equal, or a NaN in both. -/
def Same (number : Number) (width : Nat) (a b : BitVec 128) : Prop :=
  number.bytes ∣ width ∧ ∀ index < width / number.bytes,
    number.part a index = number.part b index ∨
      number.IsNaN (number.part a index) ∧ number.IsNaN (number.part b index)

instance (number : Number) (width : Nat) (a b : BitVec 128) : Decidable (number.Same width a b) := by
  unfold Same; infer_instance

theorem Same.symm {number : Number} {width : Nat} {a b : BitVec 128} (same : number.Same width a b) :
    number.Same width b a :=
  ⟨same.1, fun index small => (same.2 index small).imp Eq.symm And.symm⟩

theorem Same.refl {number : Number} {width : Nat} (fits : number.bytes ∣ width) (a : BitVec 128) :
    number.Same width a a := ⟨fits, fun _ _ => .inl rfl⟩

/-- Only the bytes of the access count. -/
theorem part_eq {number : Number} {width index : Nat} (small : index < width / number.bytes) {a b : BitVec 128}
    (same : ∀ bit < 8 * width, a.getLsbD bit = b.getLsbD bit) : number.part a index = number.part b index := by
  refine BitVec.eq_of_getLsbD_eq fun n _ => ?_
  simp only [part, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases within : n < 8 * number.bytes
  · have := Nat.mul_le_of_le_div _ _ _ (show index + 1 ≤ width / number.bytes from small)
    rw [same (8 * number.bytes * index + n) (by nlinarith)]
  · simp [within]

theorem Same.of_bits {number : Number} {width : Nat} {a b a' b' : BitVec 128} (same : number.Same width a b)
    (first : ∀ bit < 8 * width, a.getLsbD bit = a'.getLsbD bit)
    (second : ∀ bit < 8 * width, b.getLsbD bit = b'.getLsbD bit) : number.Same width a' b' :=
  ⟨same.1, fun index small => by
    rw [← part_eq small first, ← part_eq small second]; exact same.2 index small⟩

/-- For words this is `F32.SameNumber`. -/
theorem same_word (a b : Word) :
    Number.fp32.Same 4 (a.setWidth 128) (b.setWidth 128) ↔ F32.SameNumber a b := by
  have part (x : Word) : Number.fp32.part (x.setWidth 128) 0 = x.setWidth 128 := by
    simp only [Number.part, Number.bytes]
    refine BitVec.eq_of_toNat_eq ?_
    have := x.isLt
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero]
    omega
  have low (x : Word) : (x.setWidth 128).extractLsb' 0 32 = x := by
    refine BitVec.eq_of_toNat_eq ?_
    have := x.isLt
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have equal : a.setWidth 128 = b.setWidth 128 ↔ a = b :=
    ⟨fun same => by rw [← low a, ← low b, same], congrArg _⟩
  have only : Number.fp32.Same 4 (a.setWidth 128) (b.setWidth 128) ↔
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

/-- Accesses of 4 bytes are compared by their low words. -/
theorem same_low {a b : BitVec 128} : Number.fp32.Same 4 a b ↔
    F32.SameNumber (a.extractLsb' 0 32) (b.extractLsb' 0 32) := by
  rw [← same_word]
  have low (x : BitVec 128) : ∀ bit < 8 * 4, ((x.extractLsb' 0 32).setWidth 128).getLsbD bit = x.getLsbD bit := by
    intro bit small
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
    simp [show bit < 32 by omega, show bit < 128 by omega]
  exact ⟨fun same => same.of_bits (fun bit small => (low a bit small).symm) fun bit small => (low b bit small).symm,
    fun same => same.of_bits (low a) (low b)⟩

/-- Accesses of whole words are compared word by word. -/
theorem same_words {n : Nat} {a b : BitVec 128}
    (same : ∀ k < n, F32.SameNumber (a.extractLsb' (32 * k) 32) (b.extractLsb' (32 * k) 32)) :
    Number.fp32.Same (4 * n) a b := by
  refine ⟨Dvd.intro n rfl, fun index small => ?_⟩
  have less : index < n := by simpa [Number.bytes] using small
  have word := ((same_word _ _).mpr (same index less)).2 0 (by decide)
  have whole (x : BitVec 128) :
      Number.fp32.part ((x.extractLsb' (32 * index) 32).setWidth 128) 0 = Number.fp32.part x index := by
    refine BitVec.eq_of_getLsbD_eq fun n _ => ?_
    simp only [Number.part, Number.bytes, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases within : n < 32
    · simp [within, show n < 128 by omega]
    · simp [within]
  rwa [whole, whole] at word

end Number

/-- The address and value of the access that entry `index` of the stored words belongs to. Only accesses of
1, 2, 4, 8 and 16 bytes have a value here, which are the widths of PTX. -/
def Pending.access? (op : Pending) (index : Nat) : Option (Nat × BitVec 128) :=
  match op with
  | .store _ writes 1 | .nstore _ _ writes => writes[index]?.map fun entry => (entry.1, entry.2.setWidth 128)
  | .store _ writes 2 => do
    let a ← writes[index / 2 * 2]?
    let b ← writes[index / 2 * 2 + 1]?
    if b.1 = a.1 + 4 then some (a.1, (b.2 ++ a.2).setWidth 128) else none
  | .store _ writes 4 => do
    let a ← writes[index / 4 * 4]?
    let b ← writes[index / 4 * 4 + 1]?
    let c ← writes[index / 4 * 4 + 2]?
    let d ← writes[index / 4 * 4 + 3]?
    if b.1 = a.1 + 4 ∧ c.1 = a.1 + 8 ∧ d.1 = a.1 + 12 then some (a.1, d.2 ++ c.2 ++ b.2 ++ a.2) else none
  | _ => none

/-- The entries of an access have four bytes or less. -/
theorem Pending.access?_size {op : Pending} {index : Nat} {access : Nat × BitVec 128}
    (found : op.access? index = some access) : op.size = min 4 op.width ∧ op.width ∈ [1, 2, 4, 8, 16] := by
  unfold Pending.access? at found
  split at found
  · exact ⟨rfl, by simp [Pending.width]⟩
  · rename_i short _
    cases short <;> exact ⟨rfl, by simp [Pending.width, Pending.size]⟩
  · exact ⟨rfl, by simp [Pending.width]⟩
  · exact ⟨rfl, by simp [Pending.width]⟩
  · cases found

/-- The words of an access are entries of the store. -/
theorem Pending.access?_words {op : Pending} {space : Space} {index : Nat} {x : Nat × Word} {address : Nat}
    {value : BitVec 128} (stored : (op.stores space)[index]? = some x)
    (found : op.access? index = some (address, value)) (k : Nat) (small : 4 * k < op.width) :
    (address + 4 * k, value.extractLsb' (32 * k) 32) ∈ op.stores space := by
  have low (word : Word) : (word.setWidth 128).extractLsb' 0 32 = word := by
    refine BitVec.eq_of_toNat_eq ?_
    have := word.isLt
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have two (b a : Word) : ((b ++ a).setWidth 128).extractLsb' (32 * 0) 32 = a ∧
      ((b ++ a).setWidth 128).extractLsb' (32 * 1) 32 = b := by
    constructor <;> refine BitVec.eq_of_getLsbD_eq fun n less => ?_ <;>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    · simp [show n < 32 from less, show n < 128 by omega]
    · simp [show n < 32 from less, show 32 + n < 128 by omega]
  have four (d c b a : Word) : (d ++ c ++ b ++ a : BitVec 128).extractLsb' (32 * 0) 32 = a ∧
      (d ++ c ++ b ++ a : BitVec 128).extractLsb' (32 * 1) 32 = b ∧
      (d ++ c ++ b ++ a : BitVec 128).extractLsb' (32 * 2) 32 = c ∧
      (d ++ c ++ b ++ a : BitVec 128).extractLsb' (32 * 3) 32 = d := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine BitVec.eq_of_getLsbD_eq fun n less => ?_ <;>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    · simp [show n < 32 from less]
    · simp [show n < 32 from less]
    · simp [show n < 32 from less, show ¬64 + n < 32 by omega, show 64 + n - 32 = 32 + n by omega]
    · simp [show n < 32 from less, show ¬96 + n < 32 by omega, show 96 + n - 32 = 64 + n by omega,
        show ¬64 + n < 32 by omega, show 64 + n - 32 = 32 + n by omega]
  unfold Pending.access? at found
  split at found
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    obtain rfl : k = 0 := by simp only [Pending.width] at small; omega
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true, low, Nat.mul_zero, Nat.add_zero]
      exact List.mem_of_getElem? here
    · simp at stored
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    obtain rfl : k = 0 := by
      simp only [Pending.width, Pending.size] at small; split at small <;> omega
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true, low, Nat.mul_zero, Nat.add_zero]
      exact List.mem_of_getElem? here
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨a, atA, b, atB, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true]
      have less : k < 2 := by simp only [Pending.width] at small; omega
      match k with
      | 0 => rw [(two _ _).1]; exact List.mem_of_getElem? atA
      | 1 => rw [(two _ _).2, ← follows]; exact List.mem_of_getElem? atB
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨a, atA, b, atB, c, atC, d, atD, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    obtain ⟨second, third, fourth⟩ := follows
    simp only [Pending.stores] at stored ⊢
    split at stored <;> rename_i eq
    · simp only [eq, ite_true]
      have less : k < 4 := by simp only [Pending.width] at small; omega
      match k with
      | 0 => rw [(four _ _ _ _).1]; exact List.mem_of_getElem? atA
      | 1 => rw [(four _ _ _ _).2.1, ← second]; exact List.mem_of_getElem? atB
      | 2 => rw [(four _ _ _ _).2.2.1, ← third]; exact List.mem_of_getElem? atC
      | 3 => rw [(four _ _ _ _).2.2.2, ← fourth]; exact List.mem_of_getElem? atD
    · simp at stored
  · cases found

end AMDGPU
