import AMDGPU.AITER.AttnFwd
import AMDGPU.Lowering.LoweredSimp

/-!
The expressions of a layout in numbers, for any binding. A tensor of bf16 rows has an element at `cell`, and a tensor
with one fp32 number for each row at `entry`.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausalShared

open Lowering AMDGPU.AITER.AttnFwd Spec Spec.Numerics

/-- The stride at a byte offset of the kernarg segment. -/
def stride (L : Dispatch) (offset : ℕ) : ℤ := loadInt L.kernarg offset .w32 true

def pointer (L : Dispatch) (offset : ℕ) : ℕ := loadNat L.kernarg offset 8

/-- Element `(b, i, h, d)` of the bf16 tensor with its pointer and the strides of its batches, heads and
rows at these offsets. -/
def cell (L : Dispatch) (base z h m : ℕ) (b i head d : ℤ) : ℤ :=
  pointer L base + (b * stride L z + head * stride L h + i * stride L m + d) * 2

/-- Number `(b, h, i)` of the fp32 tensor with its pointer and the strides of its batches and heads at these
offsets. -/
def entry (L : Dispatch) (base z h : ℕ) (b head i : ℤ) : ℤ :=
  pointer L base + (b * stride L z + head * stride L h + i) * 4

/-- The bf16 number at an address is `x`. -/
def HoldsBf16 (memory : Memory) (address : ℤ) (x : ℝ) : Prop :=
  0 ≤ address ∧ ∃ value, floatValue .bf16 (loadNat memory address.toNat 2) = some value ∧
    value.cast = ExtReal.ofReal x

/-- The fp32 number at an address is `x`. -/
def HoldsFp32 (memory : Memory) (address : ℤ) (x : ℝ) : Prop :=
  0 ≤ address ∧ ∃ value, floatValue .fp32 (loadNat memory address.toNat 4) = some value ∧
    value.cast = ExtReal.ofReal x

variable {binding : Binding} {L : Dispatch} {memory : Memory}

theorem int_var {name : String} {offset : ℕ}
    (bound : binding name = some (.kernarg offset (.int .w32 true))) :
    srcVar (𝕜 := ℝ) binding L name = some (.int (stride L offset)) := by
  rw [srcVar, bound]
  exact load_int _ _ _ _

theorem const_var {name : String} {k : ℤ} (bound : binding name = some (.compileTime k)) :
    srcVar (𝕜 := ℝ) binding L name = some (.int k) := by
  rw [srcVar, bound]

theorem pointer_var {name : String} {offset : ℕ} {type : SrcType}
    (bound : binding name = some (.kernarg offset (.pointer type))) :
    srcVar (𝕜 := ℝ) binding L name = some (.pointer (pointer L offset) type) := by
  rw [srcVar, bound]
  rfl

/-- The expression of an element's place. -/
def placeExpr (tensor z h m d : String) (b i head c : ℤ) : Layout.Expr :=
  .add (.var tensor) (.add (.add (.add (.mul (.lit b) (.var z)) (.mul (.lit head) (.var h)))
    (.mul (.lit i) (.var m))) (.mul (.lit c) (.var d)))

theorem eval_place {tensor z h m d : String} {base oz oh om : ℕ}
    (pointed : binding tensor = some (.kernarg base (.pointer (.float .bf16))))
    (first : binding z = some (.kernarg oz (.int .w32 true)))
    (second : binding h = some (.kernarg oh (.int .w32 true)))
    (third : binding m = some (.kernarg om (.int .w32 true)))
    (last : binding d = some (.compileTime 1)) (b i head c : ℤ) :
    eval (𝕜 := ℝ) binding L memory (placeExpr tensor z h m d b i head c) =
      some (.pointer (cell L base oz oh om b i head c) (.float .bf16)) := by
  simp only [placeExpr, eval, pointer_var pointed, int_var first, int_var second, int_var third,
    const_var last, SrcValue.mul, SrcValue.add, Option.bind_eq_bind, Option.bind_some, SrcType.width?,
    floatWidth_bf16, Option.map_some, Width.bytes, cell, mul_one, Nat.cast_ofNat]

/-- The expression of the place of a number for each row. -/
def entryExpr (tensor z h m : String) (b head i : ℤ) : Layout.Expr :=
  .add (.var tensor) (.add (.add (.mul (.lit b) (.var z)) (.mul (.lit head) (.var h))) (.mul (.lit i) (.var m)))

theorem eval_entry {tensor z h m : String} {base oz oh : ℕ}
    (pointed : binding tensor = some (.kernarg base (.pointer (.float .fp32))))
    (first : binding z = some (.kernarg oz (.int .w32 true)))
    (second : binding h = some (.kernarg oh (.int .w32 true)))
    (last : binding m = some (.compileTime 1)) (b head i : ℤ) :
    eval (𝕜 := ℝ) binding L memory (entryExpr tensor z h m b head i) =
      some (.pointer (entry L base oz oh b head i) (.float .fp32)) := by
  simp only [entryExpr, eval, pointer_var pointed, int_var first, int_var second, const_var last, SrcValue.mul,
    SrcValue.add, Option.bind_eq_bind, Option.bind_some, SrcType.width?, floatWidth_fp32, Option.map_some,
    Width.bytes, entry, mul_one, Nat.cast_ofNat]

theorem holds_fp32 {address : ℤ} {x : ℝ}
    (h : SrcValue.Same (𝕜 := ℝ) (deref memory (some (.pointer address (.float .fp32)))) (srcValue x)) :
    HoldsFp32 memory address x := by
  rw [srcValue_real] at h
  exact (read_float_eq floatWidth_fp32 _ _ _).mp ((same_read_float _ _ _ _).mp h)

theorem holds_bf16 {address : ℤ} {x : ℝ}
    (h : SrcValue.Same (𝕜 := ℝ) (deref memory (some (.pointer address (.float .bf16)))) (srcValue x)) :
    HoldsBf16 memory address x := by
  rw [srcValue_real] at h
  exact (read_float_eq floatWidth_bf16 _ _ _).mp ((same_read_float _ _ _ _).mp h)

/-- A condition that holds. -/
def Truthy (binding : Binding) (L : Dispatch) (memory : Memory) (e : Layout.Expr) : Prop :=
  ∃ z, (eval (𝕜 := ℝ) binding L memory e).bind SrcValue.toInt = some z ∧ z ≠ 0

theorem truthy_and {a b : Layout.Expr} :
    Truthy binding L memory (.and a b) ↔ Truthy binding L memory a ∧ Truthy binding L memory b := by
  unfold Truthy
  simp only [eval]
  rcases eval (𝕜 := ℝ) binding L memory a with _ | a
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases a.toInt with _ | a
  · simp
  by_cases zero : a = 0
  · simp [zero, SrcValue.toInt]
  rcases eval (𝕜 := ℝ) binding L memory b with _ | b
  · simp [zero]
  simp only [Option.bind_some]
  rcases b.toInt with _ | b
  · simp [zero]
  by_cases none : b = 0 <;> simp [zero, none, SrcValue.toInt]

theorem same_true {a b : Layout.Expr}
    (h : SrcValue.Same (eval (𝕜 := ℝ) binding L memory (.and a b)) (srcValue true)) :
    Truthy binding L memory a ∧ Truthy binding L memory b := by
  rw [← truthy_and]
  rw [srcValue_bool] at h
  unfold Truthy
  have int : ∀ x, eval (𝕜 := ℝ) binding L memory (.and a b) = some x → ∃ z, x = .int z := by
    intro x
    simp only [eval]
    rcases eval (𝕜 := ℝ) binding L memory a with _ | a
    · simp
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases a.toInt with _ | a
    · simp
    by_cases zero : a = 0
    · simp only [zero, ite_true, Option.pure_def, Option.bind_some, Option.some.injEq]
      rintro rfl
      exact ⟨_, rfl⟩
    rcases eval (𝕜 := ℝ) binding L memory b with _ | b
    · simp [zero]
    simp only [Option.bind_some, zero, ite_false]
    rcases b.toInt with _ | b
    · simp
    simp only [Option.pure_def, Option.bind_some, Option.some.injEq]
    rintro rfl
    exact ⟨_, rfl⟩
  rcases found : eval (𝕜 := ℝ) binding L memory (.and a b) with _ | x
  · rw [found] at h
    simp [SrcValue.Same] at h
  · obtain ⟨z, rfl⟩ := int x found
    rw [found] at h
    simp only [ite_true, same_int_iff] at h
    exact ⟨z, rfl, by omega⟩

theorem truthy_le {a b : Layout.Expr} {x y : ℤ} (left : eval (𝕜 := ℝ) binding L memory a = some (.int x))
    (right : eval (𝕜 := ℝ) binding L memory b = some (.int y)) :
    Truthy binding L memory (.le a b) ↔ x ≤ y := by
  by_cases le : x ≤ y <;> simp [Truthy, eval, left, right, compareOp, intOp, SrcValue.toInt, le]

theorem truthy_lt {a b : Layout.Expr} {x y : ℤ}
    (left : (eval (𝕜 := ℝ) binding L memory a).bind SrcValue.toInt = some x)
    (right : eval (𝕜 := ℝ) binding L memory b = some (.int y)) :
    Truthy binding L memory (.lt a b) ↔ x < y := by
  rcases found : eval (𝕜 := ℝ) binding L memory a with _ | v
  · simp [found] at left
  · rw [found] at left
    rw [Option.bind_some] at left
    have value : intOp (fun x y => (decide (x < y)).toInt) (some v) (some (.int y)) =
        some (.int (decide (x < y)).toInt) := by
      rw [intOp, Option.bind_eq_bind, Option.bind_some, left]
      rfl
    simp only [Truthy, eval, found, right, compareOp, value]
    by_cases lt : x < y <;> simp [SrcValue.toInt, lt]

theorem eval_power (n : ℕ) {k : ℤ} (same : k = n) :
    eval (𝕜 := ℝ) binding L memory (.pow (.lit 2) (.lit k)) = some (.int (2 ^ n)) := by
  subst same
  simp [eval, SrcValue.toInt]

theorem nonneg_stride {name : String} {offset : ℕ}
    (bound : binding name = some (.kernarg offset (.int .w32 true))) :
    Truthy binding L memory (.le (.lit 0) (.var name)) ↔ 0 ≤ stride L offset :=
  truthy_le rfl (int_var bound)

theorem below_48 {name : String} {offset : ℕ} {type : SrcType}
    (bound : binding name = some (.kernarg offset (.pointer type))) :
    Truthy binding L memory (.lt (.var name) (.pow (.lit 2) (.lit 48))) ↔ pointer L offset < 2 ^ 48 := by
  rw [truthy_lt (x := pointer L offset) (by simp only [eval, pointer_var bound]; rfl) (eval_power (k := 48) 48 rfl)]
  exact_mod_cast Iff.rfl

/-- The conjunction of a list of conditions, as the layout writes it. -/
def allOf (first : Layout.Expr) : List Layout.Expr → Layout.Expr
  | [] => first
  | second :: rest => .and first (allOf second rest)

theorem truthy_allOf {rest : List Layout.Expr} {first : Layout.Expr} :
    Truthy binding L memory (allOf first rest) ↔ ∀ e ∈ first :: rest, Truthy binding L memory e := by
  induction rest generalizing first with
  | nil => simp [allOf]
  | cons second rest ih => simp only [allOf, truthy_and, ih, List.forall_mem_cons]

theorem conditions {first second : Layout.Expr} {rest : List Layout.Expr}
    (h : SrcValue.Same (eval (𝕜 := ℝ) binding L memory (allOf first (second :: rest))) (srcValue true)) :
    ∀ e ∈ first :: second :: rest, Truthy binding L memory e :=
  truthy_allOf.mp (truthy_and.mpr (same_true h))

end AMDGPU.AITER.BwdNoncausalShared
