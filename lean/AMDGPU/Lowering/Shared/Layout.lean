import AMDGPU.Lowering.Shared.LayoutSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AMDGPU.Shared

open Spec Layout

theorem elem_types_expected : ElemTypesExpected := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun name other => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  unfold ElemType.ofName?
  split <;> simp_all

theorem expr_arithmetic_expected : ExprArithmeticExpected :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem expr_text_expected : ExprTextExpected := by
  intro a b c name k
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

theorem fast_divmod_fields_expected : FastDivmodFieldsExpected := by
  intro divisor multiplier shift
  have shifted : ((32 : ℤ) + shift).toNat = 32 + shift := by omega
  have next : ((shift : ℤ) + 1).toNat = shift + 1 := by omega
  simp only [Holds, Expr.fastDivmod, intValue, fastDivmodFields, String.reduceAppend,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, shifted, next, Int.toNat_natCast]
  by_cases small : divisor ≤ 1
  · simp [small]
  · have ceiling : ((2 : ℤ) ^ (32 + shift) + divisor - 1).tdiv divisor =
        (((2 ^ (32 + shift) + divisor - 1) / divisor : ℕ) : ℤ) := by
      have : (2 : ℤ) ^ (32 + shift) + divisor - 1 = ((2 ^ (32 + shift) + divisor - 1 : ℕ) : ℤ) := by
        have : 0 < 2 ^ (32 + shift) := by positivity
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [this]
      norm_cast
    have low : (2 : ℤ) ^ shift < divisor ↔ 2 ^ shift < divisor := by norm_cast
    have high : (divisor : ℤ) ≤ 2 ^ (shift + 1) ↔ divisor ≤ 2 ^ (shift + 1) := by norm_cast
    have large : ¬(divisor : ℤ) ≤ 1 := by exact_mod_cast small
    have same (a b : ℕ) : (a : ℤ) = b ↔ a = b := Nat.cast_inj
    simp only [ceiling, same, low, high, large, small]
    simp [and_assoc]

theorem fast_divmod_quotient_expected : FastDivmodQuotientExpected := by
  intro d m s n large bound holds
  obtain ⟨-, high, value⟩ : 2 ^ s < d ∧ d ≤ 2 ^ (s + 1) ∧ m = (2 ^ (32 + s) + d - 1) / d := by
    simpa [Nat.not_le.mpr large] using (fast_divmod_fields_expected d m s).mp holds
  have positive : 0 < 2 ^ (32 + s) := by positivity
  -- `d * m` exceeds the power of two by a remainder below `d`.
  have split := Nat.div_add_mod (2 ^ (32 + s) + d - 1) d
  have small := Nat.mod_lt (2 ^ (32 + s) + d - 1) (by omega : 0 < d)
  rw [← value] at split
  obtain ⟨r, product, below⟩ : ∃ r, d * m = 2 ^ (32 + s) + r ∧ r < d :=
    ⟨d - 1 - (2 ^ (32 + s) + d - 1) % d, by omega, by omega⟩
  have error : r * n < 2 ^ (32 + s) := by
    calc r * n ≤ r * 2 ^ 31 := Nat.mul_le_mul_left r bound.le
      _ < 2 ^ (s + 1) * 2 ^ 31 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (32 + s) := by rw [← pow_add]; congr 1; omega
  have quotient := Nat.div_add_mod n d
  have remainder := Nat.mod_lt n (by omega : 0 < d)
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  generalize 2 ^ (32 + s) = power at *
  have expand : d * (n * m) = n * power + r * n := by
    rw [Nat.mul_left_comm, product]; ring
  have parts : n * power = d * (n / d * power) + n % d * power := by
    conv_lhs => rw [← quotient]
    ring
  have positive' : 0 < d := by omega
  apply Nat.div_eq_of_lt_le
  · refine Nat.le_of_mul_le_mul_left ?_ positive'
    rw [expand, parts]
    omega
  · refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    have last := Nat.mul_le_mul_right power (Nat.succ_le_of_lt remainder)
    have next : d * ((n / d + 1) * power) = d * (n / d * power) + d * power := by ring
    rw [expand, parts, next]
    rw [Nat.succ_mul] at last
    omega

theorem shape_expected : ShapeExpected := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem optional_entries_expected : OptionalEntriesExpected := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem entry_types_expected : EntryTypesExpected :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem tolerance_met_expected : ToleranceMetExpected := by
  intro a b format
  simp [Tolerance.MetByEqual, Tolerance.elementMetByEqual]

theorem input_entries_expected : InputEntriesExpected := fun _ _ => rfl

theorem output_entries_expected : OutputEntriesExpected := fun _ _ => rfl

theorem allocated_entries_expected : AllocatedEntriesExpected := fun _ _ => rfl

theorem box_entries_expected : BoxEntriesExpected := fun _ _ => rfl

theorem launch_entries_expected : LaunchEntriesExpected :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem condition_entries_expected : ConditionEntriesExpected := fun _ => ⟨rfl, rfl⟩

theorem comparison_entries_expected : ComparisonEntriesExpected := ⟨rfl, fun _ => rfl⟩

theorem read_as_expected : ReadAsExpected :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩

theorem modifiers_expected : ModifiersExpected := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem layout_defaults_expected : LayoutDefaultsExpected := fun _ _ _ => ⟨rfl, rfl⟩

end AMDGPU.Shared
