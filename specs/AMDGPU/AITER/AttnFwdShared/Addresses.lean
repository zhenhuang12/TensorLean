import AMDGPU.AITER.AttnFwdShared.Contract
import AMDGPU.AITER.AttnFwdShared.Run
import AMDGPU.Lowering.Contract.Lower
import AMDGPU.Symbolic.MetaTheory.StoredWords

/-! The linear forms of a run are the places of tensor elements. -/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run

/-- What the registers of wave `i` of the group with ids `x`, `y` and `z` hold when the main code starts. -/
structure Ready (L : Dispatch) (before : Memory) (x y z i : ℕ) (env : Env) : Prop where
  global : env.global = before
  base : (pair (env.regs.sgpr 0) (env.regs.sgpr 1)).toNat = L.kernargBase
  args : ∀ k < 14, env.regs.sgpr (2 + k) = L.kernarg.read (4 * k)
  first : env.regs.sgpr 16 = BitVec.ofNat 32 x
  second : env.regs.sgpr 17 = BitVec.ofNat 32 y
  third : env.regs.sgpr 18 = BitVec.ofNat 32 z
  item : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)

def atomBase (L : Dispatch) (z n : ℕ) : Word :=
  if n = 1 then BitVec.ofNat 32 z else L.kernarg.read (strides.getD (n - 2) 0)

/-- The words that the forms are about. -/
def atoms (L : Dispatch) (z n : ℕ) : Word :=
  if n < 20 then atomBase L z n else atomBase L z 1 * atomBase L z (n - 20)

variable {L : Dispatch} {before : Memory} {x y z i : ℕ} {env : Env}

theorem read_kernarg (kernarg : L.KernargIn abi before) {offset : ℕ} (small : offset + 4 ≤ 168) :
    before.read (L.kernargBase + offset) = L.kernarg.read offset := by
  have byte (k : ℕ) (inside : k < 168) : before (L.kernargBase + k) = L.kernarg k := kernarg k inside
  simp only [Memory.read, Nat.add_assoc]
  rw [byte _ (by omega), byte _ (by omega), byte _ (by omega), byte _ (by omega)]

theorem atom_value (L : Dispatch) (z a : ℕ) : (⟨0, [(a, 1)]⟩ : Affine).value (atoms L z) = atoms L z a := by
  simp [Affine.value]

theorem bare_holds (ready : Ready L before x y z i env) : (bare y i).Holds (atoms L z) env where
  sgpr index form found := by
    simp only [bare] at found
    split at found
    · subst index
      cases found
      exact ready.second
    · cases found
  item := ready.item
  argument _ _ found := by cases found
  product _ _ _ found := by cases found

theorem known_holds (kernarg : L.KernargIn abi before) (ready : Ready L before x y z i env) :
    (Run.known x y i).Holds (atoms L z) env where
  sgpr index form found := by
    simp only [Run.known] at found
    split at found <;> cases found
    · exact (ready.args 10 (by decide)).trans (atom_value L z 2).symm
    · exact (ready.args 11 (by decide)).trans (atom_value L z 3).symm
    · exact (ready.args 12 (by decide)).trans (atom_value L z 4).symm
    · exact (ready.args 13 (by decide)).trans (atom_value L z 5).symm
    · exact ready.first
    · exact ready.second
    · exact ready.third.trans (atom_value L z 1).symm
  item := ready.item
  argument offset form found := by
    rw [ready.base, ready.global]
    simp only [Run.known] at found
    split at found <;> cases found <;>
      · rw [atom_value]
        exact read_kernarg kernarg (by decide)
  product a b c found := by
    simp only [Run.known] at found
    split at found
    · rename_i one
      cases found
      obtain ⟨rfl, small⟩ := one
      simp [atoms, small]
    · split at found
      · rename_i one
        cases found
        obtain ⟨rfl, small⟩ := one
        simp [atoms, small, mul_comm]
      · cases found

/-! ### Sizes -/

theorem stride_word {offset : ℕ} (nonneg : 0 ≤ stride L offset) :
    stride L offset = ((L.kernarg.read offset).toNat : ℤ) := by
  have bound := (L.kernarg.read offset).isLt
  simp only [stride, loadInt, Width.bytes, Width.bits, Contract.loadNat_word] at nonneg ⊢
  split
  · rename_i high
    rw [ite_eq_left high] at nonneg
    norm_num at nonneg
    omega
  · rfl

theorem pointer_words (offset : ℕ) : pointer L offset =
    (L.kernarg.read offset).toNat + 2 ^ 32 * (L.kernarg.read (offset + 4)).toNat := by
  rw [pointer, Contract.loadNat_double, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (by exact BitVec.isLt _),
    Nat.shiftLeft_eq]
  omega

theorem filter_total (atoms : ℕ → Word) (constant : ℕ) (terms : List (ℕ × ℕ)) :
    (⟨constant, terms.filter fun term => !term.2.beq 0⟩ : Affine).total atoms =
      (⟨constant, terms⟩ : Affine).total atoms := by
  simp only [Affine.total]
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rw [List.filter_cons]
    split
    · rw [List.foldr_cons, List.foldr_cons, ih]
    · rename_i zero
      have zero : term.2 = 0 := by simpa using zero
      rw [ih, List.foldr_cons, zero, Nat.zero_mul, Nat.zero_add]

/-- The bytes before the end of row `row` of head `x` of batch `z`, in a storage of less than 2 GiB. -/
theorem offset_bound {heads B x z row a b c last scale : ℕ} (inside : z < B) (among : x < heads) (rowSmall : row ≤ last)
    (small : (((B : ℤ) - 1) * a + ((heads : ℤ) - 1) * b + (last * c + 128 : ℕ)) * scale < 2147483648) :
    (z * a + x * b + row * c + 128) * scale < 2147483648 := by
  have batch : z * a ≤ (B - 1) * a := Nat.mul_le_mul_right a (by omega)
  have head : x * b ≤ (heads - 1) * b := Nat.mul_le_mul_right b (by omega)
  have rows : row * c ≤ last * c := Nat.mul_le_mul_right c rowSmall
  have small : ((B - 1) * a + (heads - 1) * b + (last * c + 128)) * scale < 2147483648 := by
    zify [show 1 ≤ B by omega, show 1 ≤ heads by omega]
    push_cast at small
    exact small
  exact lt_of_le_of_lt (Nat.mul_le_mul_right scale (by omega)) small

theorem sum_bound {B x z a b rows scale : ℕ} (inside : z < B) (two : x < 2)
    (small : (((B : ℤ) - 1) * a + b + rows) * scale < 2147483648) :
    (z * a + (x * b + rows)) * scale < 2147483648 := by
  have batch : z * a ≤ (B - 1) * a := Nat.mul_le_mul_right a (by omega)
  have head : x * b ≤ 1 * b := Nat.mul_le_mul_right b (by omega)
  have small : ((B - 1) * a + b + rows) * scale < 2147483648 := by
    zify [show 1 ≤ B by omega]
    exact small
  exact lt_of_le_of_lt (Nat.mul_le_mul_right scale (by omega)) small

theorem batch_product {z a scale rest : ℕ} (positive : 0 < scale) (small : (z * a + rest) * scale < 2147483648)
    {word : Word} (same : word.toNat = a) (zSmall : z < 2 ^ 32) : (BitVec.ofNat 32 z * word).toNat = z * a := by
  have le : z * a ≤ (z * a + rest) * scale := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ positive)
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt zSmall, same]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt le (lt_trans small (by norm_num)))

/-- A row's form is its byte offset, which is inside the storage. -/
theorem rowForm_value {heads B head rows batch oz oh om limit : ℕ} (headAtom : atoms L z head = L.kernarg.read oh)
    (rowAtom : atoms L z rows = L.kernarg.read om)
    (batchAtom : atoms L z batch = BitVec.ofNat 32 z * L.kernarg.read oz)
    (z0 : 0 ≤ stride L oz) (h0 : 0 ≤ stride L oh) (m0 : 0 ≤ stride L om) (small : Small L heads B limit oz oh om)
    (inside : z < B) (zSmall : z < 2 ^ 32) (among : x < heads) {row column : ℕ} (rowSmall : row < limit)
    (columnSmall : column < 128) :
    ((((rowForm 2 head rows batch x row column).value (atoms L z)).toNat : ℕ) : ℤ) =
        (z * stride L oz + x * stride L oh + row * stride L om + column) * 2 ∧
      (z * stride L oz + x * stride L oh + row * stride L om + 128) * 2 < 2147483648 := by
  unfold Small at small
  have sameZ := stride_word z0
  have sameH := stride_word h0
  have sameM := stride_word m0
  generalize hz : (L.kernarg.read oz).toNat = a at sameZ
  generalize hh : (L.kernarg.read oh).toNat = b at sameH
  generalize hm : (L.kernarg.read om).toNat = c at sameM
  rw [sameZ, sameH, sameM] at small ⊢
  have limit : (z * a + x * b + row * c + 128) * 2 < 2147483648 :=
    offset_bound (scale := 2) (last := limit - 1) inside among (by omega) (by
      push_cast [Nat.cast_sub (show 1 ≤ limit by omega)]
      linarith)
  have product := batch_product (scale := 2) (rest := x * b + row * c + 128) (by decide)
    (by simpa only [Nat.add_assoc] using limit) hz zSmall
  have total : (rowForm 2 head rows batch x row column).total (atoms L z) =
      (z * a + x * b + row * c + column) * 2 := by
    rw [rowForm, filter_total]
    simp only [Affine.total, List.foldr_cons, List.foldr_nil, headAtom, rowAtom, batchAtom, product, hh, hm]
    ring
  constructor
  · have value := Affine.toNat_value (atoms := atoms L z) (x := rowForm 2 head rows batch x row column)
      (by rw [total]; norm_num; omega)
    rw [value, total]
    push_cast
    ring
  · exact_mod_cast limit

theorem sumForm_value {B lane queries first : ℕ} (z0 : 0 ≤ stride L 128) (h0 : 0 ≤ stride L 132)
    (small : (((B : ℤ) - 1) * stride L 128 + stride L 132 + queries) * 4 < 2 ^ 31) (inside : z < B)
    (zSmall : z < 2 ^ 32) (two : x < 2) (wave : i ≤ 1) (rowSmall : first + (64 * i + lane) < queries) :
    ((((sumForm queries first x i lane).value (atoms L z)).toNat : ℕ) : ℤ) =
        (z * stride L 128 + x * stride L 132 + (first + (64 * i + lane) : ℕ)) * 4 ∧
      (z * stride L 128 + x * stride L 132 + queries) * 4 < 2147483648 := by
  have headAtom : atoms L z 15 = L.kernarg.read 132 := by simp [atoms, atomBase, strides]
  have batchAtom : atoms L z 34 = BitVec.ofNat 32 z * L.kernarg.read 128 := by simp [atoms, atomBase, strides]
  have sameZ := stride_word z0
  have sameH := stride_word h0
  generalize hz : (L.kernarg.read 128).toNat = a at sameZ
  generalize hh : (L.kernarg.read 132).toNat = b at sameH
  rw [sameZ, sameH] at small ⊢
  have limit : (z * a + (x * b + queries)) * 4 < 2147483648 :=
    sum_bound inside two (by push_cast; norm_num at small ⊢; linarith)
  have product := batch_product (scale := 4) (rest := x * b + queries) (by decide) limit hz zSmall
  have total : (sumForm queries first x i lane).total (atoms L z) =
      (z * a + x * b + (first + (64 * i + lane))) * 4 := by
    rw [sumForm, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr wave, blt_iff.mpr rowSmall⟩), filter_total]
    simp only [Affine.total, List.foldr_cons, List.foldr_nil, headAtom, batchAtom, product, hh]
    ring
  constructor
  · have value := Affine.toNat_value (atoms := atoms L z) (x := sumForm queries first x i lane)
      (by rw [total]; norm_num; omega)
    rw [value, total]
    push_cast
    ring
  · rw [← Nat.add_assoc] at limit
    exact_mod_cast limit

theorem sumForm_outside {lane queries first : ℕ} (wave : ¬(i ≤ 1 ∧ first + (64 * i + lane) < queries)) :
    ((sumForm queries first x i lane).value (atoms L z)).toNat = 2147483648 := by
  rw [sumForm, ite_eq_right (by rwa [Bool.and_eq_true, Nat.ble_eq, blt_iff])]
  rfl

theorem outside_value : (outside.value (atoms L z)).toNat = 2147483648 := rfl

/-- The base of a buffer whose high word is masked is the pointer. -/
theorem pointer_pair {offset : ℕ} (small : pointer L offset < 2 ^ 48) :
    (pair (L.kernarg.read offset) (L.kernarg.read (offset + 4) &&& 65535)).toNat = pointer L offset := by
  rw [pointer_words] at small ⊢
  have low := (L.kernarg.read offset).isLt
  have high : (L.kernarg.read (offset + 4)).toNat < 2 ^ 16 := by omega
  have same : L.kernarg.read (offset + 4) &&& 65535 = L.kernarg.read (offset + 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) high
  rw [same]
  simp only [pair, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  omega

end AMDGPU.AITER.AttnFwdShared
