import AMDGPU.AITER.DqConvertDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Proofs of the statements in `DqConvertDomain.lean`. -/

namespace AMDGPU.AITER.DqConvert

open Input

theorem no_remainder : NoRemainderExpected := by
  intro target x _
  constructor
  · cases h : decision target x <;> simp only [reduceCtorEq, true_or, or_true, false_or]
    by_cases exact : ∀ b < x.batch, ∀ h < x.heads, ∀ i < x.length b, x.RowExact target b h i
    · exact .inl ⟨h, exact⟩
    · push Not at exact
      exact .inr ⟨h, exact⟩
  · rintro ⟨⟨_, exact⟩, _, b, hb, h, hh, i, hi, wrong⟩
    exact wrong (exact b hb h hh i hi)

theorem low_of_lt {value : Nat} (small : value < 2 ^ 32) : low value = value :=
  Nat.mod_eq_of_lt small

theorem low_lt (value : Nat) : low value < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem signed24_of_lt {value : Nat} (small : value < 2 ^ 23) : signed24 value = value := by
  have : value % 2 ^ 24 = value := Nat.mod_eq_of_lt (by omega)
  rw [signed24, this, ite_eq_left small]
  exact_mod_cast this

theorem pairOffset_of_lt {row r : Nat} (small : row < 2 ^ 23) (inside : r < 64) :
    pairOffset row r = r * row := by
  have split : r / 4 * 4 + r % 2 + r % 4 / 2 * 2 = r := by omega
  have bound : r * row < 2 ^ 32 := by nlinarith
  unfold pairOffset
  rw [low_of_lt (by omega : row < 2 ^ 32), signed24_of_lt small]
  have whole : ((r / 4 * 4 : Nat) * (row : Int) + (r % 2 : Nat) * row +
      (r % 4 / 2 * 2 : Nat) * (row : Int)) = ((r * row : Nat) : Int) := by
    rw [← add_mul, ← add_mul]
    push_cast
    congr 1
    exact_mod_cast split
  push_cast at whole ⊢
  rw [whole]
  exact_mod_cast Nat.mod_eq_of_lt bound

theorem row_split (i row : Nat) : i / 64 * 64 * row + i % 64 * row = i * row := by
  rw [← add_mul]; congr 1; omega

theorem loadRow_le {x : Input} (domain : InDomain x) : x.loadRow ≤ 512 := by
  have := domain.headDim; unfold loadRow; omega

theorem scale_le {a b : Nat} (row : Nat) (le : a ≤ b) : a * row ≤ b * row :=
  Nat.mul_le_mul_right row le

theorem storeRecords_enough {target : Target} {x : Input} {b i : Nat}
    (wide : 2 * x.headDim ≤ x.storeRow) (narrow : x.storeRow < 2 ^ 23) (hi : i < x.length b)
    (sequence : target = .gfx942 → x.length b * x.storeRow < 2 ^ 32) :
    i % 64 * x.storeRow + 2 * x.headDim ≤ x.storeRecords target b i := by
  have next := Nat.succ_mul (i % 64) x.storeRow
  unfold Input.storeRecords
  cases target
  · have low := low_of_lt (value := min (x.length b - i / 64 * 64) 64 * x.storeRow)
      (by have := scale_le x.storeRow (Nat.min_le_right (x.length b - i / 64 * 64) 64); omega)
    have := scale_le x.storeRow
      (by omega : (i % 64).succ ≤ min (x.length b - i / 64 * 64) 64)
    simp only [ite_true]
    omega
  · have fits := scale_le x.storeRow (Nat.sub_le (x.length b) (i / 64 * 64))
    have low := low_of_lt (fits.trans_lt (sequence rfl))
    have := scale_le x.storeRow (by omega : (i % 64).succ ≤ x.length b - i / 64 * 64)
    simp only [reduceCtorEq, ite_false]
    omega

theorem loadRecords_enough {x : Input} {b i : Nat} (hi : i < x.length b)
    (sequence : x.length b * x.loadRow < 2 ^ 32) :
    i % 64 * x.loadRow + 4 * x.headDim ≤ x.loadRecords b i := by
  have next := Nat.succ_mul (i % 64) x.loadRow
  have whole : 4 * x.headDim = x.loadRow := rfl
  have fits := scale_le x.loadRow (Nat.sub_le (x.length b) (i / 64 * 64))
  have := scale_le x.loadRow (by omega : (i % 64).succ ≤ x.length b - i / 64 * 64)
  rw [Input.loadRecords, low_of_lt (fits.trans_lt sequence)]
  omega

theorem storeOffset_exact {target : Target} {x : Input} (domain : InDomain x)
    (bounds : Bounds target x) {b h i : Nat} (hb : b < x.batch) (hh : h < x.heads)
    (hi : i < x.length b) : x.storeOffset target b h i = x.storeExact b h i := by
  have narrow := bounds.row.2
  have row := row_split i x.storeRow
  have last := scale_le x.storeRow (by omega : i / 64 * 64 + i % 64 ≤ x.length b)
  rw [add_mul] at last
  have next := Nat.succ_mul h x.storeHead
  have heads := scale_le x.storeHead hh
  unfold storeOffset storeExact base
  rw [pairOffset_of_lt narrow (Nat.mod_lt i (by decide)), low_of_lt bounds.head,
    low_of_lt (by omega : x.storeRow < 2 ^ 32)]
  cases target
  · have tile : i / 64 * low (64 * x.storeRow) = i / 64 * 64 * x.storeRow := by
      rw [low_of_lt (by omega), mul_assoc]
    simp only [ite_true, reduceCtorEq, false_and, ite_false, tile]
    cases kind : x.varlen
    · rw [low_of_lt (bounds.batch kind)]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [ite_true]
      omega
  · have sequence := (bounds.sequence b hb).2 rfl
    have tile : low (i / 64 * 64 * x.storeRow) = i / 64 * 64 * x.storeRow :=
      low_of_lt (by omega)
    simp only [reduceCtorEq, ite_false, true_and, tile]
    cases kind : x.varlen
    · have fixed := (bounds.fixed rfl kind).2
      rw [← domain.fixed kind b] at fixed
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [low_of_lt (bounds.batch kind),
        low_of_lt (by omega : h * x.storeHead < 2 ^ 32), low_of_lt (by omega)]
      omega
    · simp only [ite_true, Bool.true_eq_false, ite_false]
      omega

theorem loadOffset_exact {target : Target} {x : Input} (domain : InDomain x)
    (bounds : Bounds target x) {b h i : Nat} (hb : b < x.batch) (hh : h < x.heads)
    (hi : i < x.length b) : x.loadOffset target b h i = x.loadExact b h i := by
  have row := row_split i x.loadRow
  have last := scale_le x.loadRow (by omega : i / 64 * 64 + i % 64 + 1 ≤ x.length b)
  rw [add_mul, add_mul] at last
  have sequence := (bounds.sequence b hb).1
  have next := Nat.succ_mul h x.loadHead
  have heads := scale_le x.loadHead hh
  have tile : low (i / 64 * 64 * x.loadRow) = i / 64 * 64 * x.loadRow := low_of_lt (by omega)
  unfold loadOffset loadExact base
  rw [tile]
  cases target
  · simp only [ite_true, reduceCtorEq, false_and, ite_false]
    omega
  · simp only [reduceCtorEq, ite_false, true_and]
    rw [low_of_lt (bounds.loadHead rfl)]
    cases kind : x.varlen
    · have fixed := (bounds.fixed rfl kind).1
      have head : x.loadHead = x.length b * x.loadRow := by
        simp [Input.loadHead, kind, domain.fixed kind b]
      have whole : x.loadBatch = x.heads * x.loadHead := rfl
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [low_of_lt fixed, low_of_lt (by omega : h * x.loadHead < 2 ^ 32), low_of_lt (by omega)]
      omega
    · simp only [ite_true, Bool.true_eq_false, ite_false]
      omega

theorem bounds_suffice : BoundsSufficeExpected := by
  intro target x domain chosen bounds
  refine ⟨chosen, fun b hb h hh i hi => ⟨storeOffset_exact domain bounds hb hh hi, ?_,
    loadOffset_exact domain bounds hb hh hi, loadRecords_enough hi (bounds.sequence b hb).1⟩⟩
  rw [pairOffset_of_lt bounds.row.2 (Nat.mod_lt i (by decide))]
  exact storeRecords_enough bounds.row.1 bounds.row.2 hi (bounds.sequence b hb).2

theorem low_ne {value : Nat} (large : 2 ^ 32 ≤ value) : low value < value :=
  (low_lt value).trans_le large

theorem pairOffset_zero (row : Nat) : pairOffset row 0 = 0 := by simp [pairOffset]

theorem pairOffset_lt (row r : Nat) : pairOffset row r < 2 ^ 32 := by
  unfold pairOffset
  have := Int.emod_lt_of_pos
    ((r / 4 * 4 : Nat) * (low row : Int) + (r % 2 : Nat) * (low row : Int) +
      (r % 4 / 2 * 2 : Nat) * signed24 (low row)) (by decide : (0 : Int) < 2 ^ 32)
  push_cast at this ⊢
  omega

/-- From 2^23 bytes between rows on, row 2 or row 4 of a tile is misplaced. -/
theorem pairOffset_wrong {row : Nat} (large : 2 ^ 23 ≤ row) :
    pairOffset row 2 ≠ 2 * row ∨ pairOffset row 4 ≠ 4 * row := by
  by_cases huge : 2 ^ 30 ≤ row
  · have := pairOffset_lt row 4
    exact .inr (by omega)
  · refine .inl ?_
    have small : low row = row := low_of_lt (by omega)
    unfold pairOffset signed24
    rw [small]
    norm_num
    split <;> omega

/-- The first head of the first tile starts at the sequence, whatever the row stride is, unless the
sequence itself is misplaced. -/
theorem storeOffset_first (target : Target) (x : Input) (b i : Nat) (first : i < 64) :
    x.storeOffset target b 0 i =
      (if x.varlen then x.first b * low x.storeRow else b * low x.storeBatch) +
        pairOffset x.storeRow i := by
  have tile : i / 64 = 0 := by omega
  have inside : i % 64 = i := by omega
  cases target <;> simp [storeOffset, base, tile, inside, low]

theorem row_limit (target : Target) (x : Input) (chosen : decision target x = .dqConvert)
    (large : 2 ^ 23 ≤ x.storeRow) (heads : 0 < x.heads)
    (long : ∃ b < x.batch, 4 < x.length b) : Misaddressed target x := by
  obtain ⟨b, hb, long⟩ := long
  by_contra served
  have exact (i : Nat) (hi : i < 5) : x.storeOffset target b 0 i = x.storeExact b 0 i := by
    by_contra wrong
    exact served ⟨chosen, b, hb, 0, heads, i, by omega, fun row => wrong row.1⟩
  have zero := exact 0 (by decide)
  have two := exact 2 (by decide)
  have four := exact 4 (by decide)
  rw [storeOffset_first target x b _ (by decide)] at zero two four
  simp only [storeExact, pairOffset_zero, Nat.zero_mul, Nat.add_zero] at zero two four
  rcases pairOffset_wrong large with wrong | wrong <;> omega

theorem head_limit (target : Target) (x : Input) (chosen : decision target x = .dqConvert)
    (large : 2 ^ 32 ≤ x.storeHead) (heads : 1 < x.heads)
    (sequence : ∃ b < x.batch, 0 < x.length b) : Misaddressed target x := by
  obtain ⟨b, hb, long⟩ := sequence
  by_contra served
  have exact (h : Nat) (hh : h < 2) : x.storeOffset target b h 0 = x.storeExact b h 0 := by
    by_contra wrong
    exact served ⟨chosen, b, hb, h, by omega, 0, long, fun row => wrong row.1⟩
  have zero := exact 0 (by decide)
  have one := exact 1 (by decide)
  have small := low_lt x.storeHead
  have again : low (low x.storeHead) = low x.storeHead := low_of_lt small
  have none : low 0 = 0 := rfl
  cases target <;> cases kind : x.varlen <;>
    simp only [storeOffset, storeExact, base, kind, pairOffset_zero, again, none, Nat.zero_div,
      Nat.zero_mod, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, reduceCtorEq, false_and,
      true_and, and_true, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false] at zero one <;>
    omega

theorem batch_limit (target : Target) (x : Input) (chosen : decision target x = .dqConvert)
    (large : 2 ^ 32 ≤ x.storeBatch) (kind : x.varlen = false) (heads : 0 < x.heads)
    (batch : 1 < x.batch) (long : 0 < x.length 1) : Misaddressed target x := by
  refine ⟨chosen, 1, batch, 0, heads, 0, long, fun row => ?_⟩
  have place := row.1
  rw [storeOffset_first target x 1 0 (by decide)] at place
  have := low_lt x.storeBatch
  simp [storeExact, kind, pairOffset_zero] at place
  omega

theorem accumulator_limit (x : Input) (chosen : decision .gfx942 x = .dqConvert)
    (kind : x.varlen = false) (batch : 0 < x.batch)
    (far : ∃ h < x.heads, ∃ i < x.length 0,
      2 ^ 32 ≤ h * x.loadHead + i / 64 * 64 * x.loadRow) : Misaddressed .gfx942 x := by
  obtain ⟨h, hh, i, hi, far⟩ := far
  refine ⟨chosen, 0, batch, h, hh, i, hi, fun row => ?_⟩
  have place := row.2.2.1
  have split := row_split i x.loadRow
  have := low_lt (low (i / 64 * 64 * x.loadRow) + low (h * low x.loadHead))
  simp only [loadOffset, loadExact, base, kind, reduceCtorEq, ite_false, and_self, ite_true,
    Bool.false_eq_true, Nat.zero_mul, Nat.zero_add] at place
  omega

theorem limits : LimitsExpected where
  row := row_limit
  head := head_limit
  batch := batch_limit
  accumulator := accumulator_limit

end AMDGPU.AITER.DqConvert
