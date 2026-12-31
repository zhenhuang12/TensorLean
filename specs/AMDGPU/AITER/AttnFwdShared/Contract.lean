import AMDGPU.AITER.AttnFwdBuildsProof
import AMDGPU.Lowering.LoweredSimp

/-!
What a launch of a dense build with 2 heads of size 128 is, in numbers, for any numbers of queries and keys.
`Launched` lists the grid, the strides, the place of every element and its value, as `Build.memSpec` states
them of a launch.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Lowering AMDGPU.AITER.AttnFwd Spec Spec.Numerics

/-- Whether each of the 2 heads of queries has a head of keys and values of its own, or both share one. -/
inductive Sharing where
  | own
  | shared
  deriving DecidableEq

namespace Sharing

abbrev keyHeads : Sharing → ℕ
  | .own => 2
  | .shared => 1

/-- The heads of queries for each head of keys. -/
abbrev group : Sharing → ℕ
  | .own => 1
  | .shared => 2

theorem heads (share : Sharing) : share.keyHeads * share.group = 2 := by cases share <;> rfl

theorem keyHeads_le (share : Sharing) : share.keyHeads ≤ 2 := by cases share <;> decide

theorem head_small (share : Sharing) {h : ℕ} (small : h < 2) : h / share.group < share.keyHeads := by
  cases share
  · exact (Nat.div_one h).symm ▸ small
  · exact Nat.div_lt_of_lt_mul small

/-- A head of queries, as the specification counts them. -/
def query (share : Sharing) (h : Fin 2) : Fin (share.keyHeads * share.group) := Fin.cast share.heads.symm h

/-- The head of keys and values that belongs to a head of queries. -/
def key (share : Sharing) (h : Fin 2) : Fin share.keyHeads := ⟨h / share.group, share.head_small h.isLt⟩

end Sharing

/-- The build with 2 heads of size 128. `divide` tells whether the strides of the log-sum-exp are multiples
of 16. -/
abbrev dense (share : Sharing) (queries keys : ℕ) (divide : Bool) : Build :=
  ⟨2, share.keyHeads, 128, queries, keys, 11863283 / 134217728, divide⟩

abbrev bindingOf (build : Build) : Binding := .ofVars build.vars

/-- The stride at a byte offset of the kernarg segment. -/
def stride (L : Dispatch) (offset : ℕ) : ℤ := loadInt L.kernarg offset .w32 true

def pointer (L : Dispatch) (offset : ℕ) : ℕ := loadNat L.kernarg offset 8

/-- Element `(b, i, h, d)` of the bf16 tensor with its pointer and the strides of its batches, heads and
rows at these offsets. -/
def cell (L : Dispatch) (base z h m : ℕ) (b i head d : ℤ) : ℤ :=
  pointer L base + (b * stride L z + head * stride L h + i * stride L m + d) * 2

def lseCell (L : Dispatch) (b head i : ℤ) : ℤ :=
  pointer L 24 + (b * stride L 128 + head * stride L 132 + i) * 4

/-- The bf16 number at an address is `x`. -/
def HoldsBf16 (memory : Memory) (address : ℤ) (x : ℝ) : Prop :=
  0 ≤ address ∧ ∃ value, floatValue .bf16 (loadNat memory address.toNat 2) = some value ∧
    value.cast = ExtReal.ofReal x

/-- The storage of a tensor of `B` batches of `heads` heads of `rows` rows has less than 2 GiB. -/
def Small (L : Dispatch) (heads B rows z h m : ℕ) : Prop :=
  (((B : ℤ) - 1) * stride L z + ((heads : ℤ) - 1) * stride L h + ((rows : ℤ) - 1) * stride L m + 128) * 2 < 2 ^ 31

/-- The offsets of the strides that the kernel uses. -/
def strides : List ℕ := [40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 128, 132]

/-- The strides of the inputs and of the output, which are multiples of 16. -/
def tensorStrides : List ℕ := [40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84]

variable {share : Sharing} {queries keys : ℕ} {divide : Bool}

abbrev Input (share : Sharing) (queries keys B : ℕ) := Inputs ℝ B share.keyHeads share.group 128 queries keys

structure Launched (L : Dispatch) (memory : Memory) (queries keys B : ℕ) (input : Input share queries keys B) : Prop where
  gridX : L.groups.x = 2
  gridY : L.groups.y = (queries + 127) / 128
  gridZ : L.groups.z = B
  nonneg : ∀ offset ∈ strides, 0 ≤ stride L offset
  smallQ : Small L 2 B queries 40 44 48
  smallK : Small L share.keyHeads B keys 52 56 60
  smallV : Small L share.keyHeads B keys 64 68 72
  smallO : Small L 2 B queries 76 80 84
  smallLse : (((B : ℤ) - 1) * stride L 128 + stride L 132 + queries) * 4 < 2 ^ 31
  pointers : ∀ offset ∈ [0, 8, 16, 24, 32], pointer L offset < 2 ^ 48
  q : ∀ b i h d, HoldsBf16 memory (cell L 0 40 44 48 b.val i.val h.val d.val) (input.q b i (share.query h) d)
  k : ∀ b j g d, HoldsBf16 memory (cell L 8 52 56 60 b.val j.val g.val d.val) (input.k b j g d)
  v : ∀ b j g d, HoldsBf16 memory (cell L 16 64 68 72 b.val j.val g.val d.val) (input.v b j g d)
  scale : input.scale_softmax = 11863283 / 134217728
  softcap : input.softcap = 0
  alibi : input.alibi_slopes.isSome = false
  left : input.window_size_left = -1
  right : input.window_size_right = -1
  sizeQ : ∀ b i h d, |input.q b i h d| ≤ 6
  sizeK : ∀ b j g d, |input.k b j g d| ≤ 6
  sizeV : ∀ b j g d, |input.v b j g d| ≤ 6

variable {L : Dispatch} {memory : Memory} {build : Build}

/-! ### Source expressions -/

theorem int_var {name : String} {offset : ℕ}
    (given : bindingOf build name = some (.kernarg offset (.int .w32 true))) :
    srcVar (𝕜 := ℝ) (bindingOf build) L name = some (.int (stride L offset)) := by
  rw [srcVar, given]
  exact load_int _ _ _ _

theorem const_var {name : String} {k : ℤ} (given : bindingOf build name = some (.compileTime k)) :
    srcVar (𝕜 := ℝ) (bindingOf build) L name = some (.int k) := by
  rw [srcVar, given]

theorem pointer_var {name : String} {offset : ℕ} {type : SrcType}
    (given : bindingOf build name = some (.kernarg offset (.pointer type))) :
    srcVar (𝕜 := ℝ) (bindingOf build) L name = some (.pointer (pointer L offset) type) := by
  rw [srcVar, given]
  rfl

/-- The expression of an element's place. -/
def placeExpr (tensor z h m d : String) (b i head c : ℤ) : Layout.Expr :=
  .add (.var tensor) (.add (.add (.add (.mul (.lit b) (.var z)) (.mul (.lit head) (.var h)))
    (.mul (.lit i) (.var m))) (.mul (.lit c) (.var d)))

theorem eval_place {tensor z h m d : String} {base oz oh om : ℕ}
    (pointed : bindingOf build tensor = some (.kernarg base (.pointer (.float .bf16))))
    (first : bindingOf build z = some (.kernarg oz (.int .w32 true)))
    (second : bindingOf build h = some (.kernarg oh (.int .w32 true)))
    (third : bindingOf build m = some (.kernarg om (.int .w32 true)))
    (last : bindingOf build d = some (.compileTime 1)) (b i head c : ℤ) :
    eval (𝕜 := ℝ) (bindingOf build) L memory (placeExpr tensor z h m d b i head c) =
      some (.pointer (cell L base oz oh om b i head c) (.float .bf16)) := by
  simp only [placeExpr, eval, pointer_var pointed, int_var first, int_var second, int_var third,
    const_var last, SrcValue.mul, SrcValue.add, Option.bind_eq_bind, Option.bind_some, SrcType.width?,
    floatWidth_bf16, Option.map_some, Width.bytes, cell, mul_one, Nat.cast_ofNat]

theorem eval_lse (b head i : ℤ) :
    eval (𝕜 := ℝ) (bindingOf build) L memory (.add (.var "LSE") (.add (.add (.mul (.lit b) (.var "stride_lse_z"))
      (.mul (.lit head) (.var "stride_lse_h"))) (.mul (.lit i) (.var "stride_lse_m")))) =
      some (.pointer (lseCell L b head i) (.float .fp32)) := by
  simp only [eval, pointer_var (name := "LSE") rfl, int_var (name := "stride_lse_z") rfl,
    int_var (name := "stride_lse_h") rfl, const_var (name := "stride_lse_m") rfl, SrcValue.mul, SrcValue.add,
    Option.bind_eq_bind, Option.bind_some, SrcType.width?, floatWidth_fp32, Option.map_some, Width.bytes,
    lseCell, mul_one, Nat.cast_ofNat]

theorem holds_bf16 {address : ℤ} {x : ℝ}
    (h : SrcValue.Same (𝕜 := ℝ) (deref memory (some (.pointer address (.float .bf16)))) (srcValue x)) :
    HoldsBf16 memory address x := by
  rw [srcValue_real] at h
  exact (read_float_eq floatWidth_bf16 _ _ _).mp ((same_read_float _ _ _ _).mp h)

/-- A condition that holds. -/
def Truthy (build : Build) (L : Dispatch) (memory : Memory) (e : Layout.Expr) : Prop :=
  ∃ z, (eval (𝕜 := ℝ) (bindingOf build) L memory e).bind SrcValue.toInt = some z ∧ z ≠ 0

theorem truthy_and {a b : Layout.Expr} :
    Truthy build L memory (.and a b) ↔ Truthy build L memory a ∧ Truthy build L memory b := by
  unfold Truthy
  simp only [eval]
  rcases eval (𝕜 := ℝ) (bindingOf build) L memory a with _ | a
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases a.toInt with _ | a
  · simp
  by_cases zero : a = 0
  · simp [zero, SrcValue.toInt]
  rcases eval (𝕜 := ℝ) (bindingOf build) L memory b with _ | b
  · simp [zero]
  simp only [Option.bind_some]
  rcases b.toInt with _ | b
  · simp [zero]
  by_cases none : b = 0 <;> simp [zero, none, SrcValue.toInt]

theorem same_true {a b : Layout.Expr}
    (h : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf build) L memory (.and a b)) (srcValue true)) :
    Truthy build L memory a ∧ Truthy build L memory b := by
  rw [← truthy_and]
  rw [srcValue_bool] at h
  unfold Truthy
  have int : ∀ x, eval (𝕜 := ℝ) (bindingOf build) L memory (.and a b) = some x → ∃ z, x = .int z := by
    intro x
    simp only [eval]
    rcases eval (𝕜 := ℝ) (bindingOf build) L memory a with _ | a
    · simp
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases a.toInt with _ | a
    · simp
    by_cases zero : a = 0
    · simp only [zero, ite_true, Option.pure_def, Option.bind_some, Option.some.injEq]
      rintro rfl
      exact ⟨_, rfl⟩
    rcases eval (𝕜 := ℝ) (bindingOf build) L memory b with _ | b
    · simp [zero]
    simp only [Option.bind_some, zero, ite_false]
    rcases b.toInt with _ | b
    · simp
    simp only [Option.pure_def, Option.bind_some, Option.some.injEq]
    rintro rfl
    exact ⟨_, rfl⟩
  rcases found : eval (𝕜 := ℝ) (bindingOf build) L memory (.and a b) with _ | x
  · rw [found] at h
    simp [SrcValue.Same] at h
  · obtain ⟨z, rfl⟩ := int x found
    rw [found] at h
    simp only [ite_true, same_int_iff] at h
    exact ⟨z, rfl, by omega⟩

theorem truthy_le {a b : Layout.Expr} {x y : ℤ} (left : eval (𝕜 := ℝ) (bindingOf build) L memory a = some (.int x))
    (right : eval (𝕜 := ℝ) (bindingOf build) L memory b = some (.int y)) :
    Truthy build L memory (.le a b) ↔ x ≤ y := by
  by_cases le : x ≤ y <;> simp [Truthy, eval, left, right, compareOp, intOp, SrcValue.toInt, le]

theorem truthy_lt {a b : Layout.Expr} {x y : ℤ}
    (left : (eval (𝕜 := ℝ) (bindingOf build) L memory a).bind SrcValue.toInt = some x)
    (right : eval (𝕜 := ℝ) (bindingOf build) L memory b = some (.int y)) :
    Truthy build L memory (.lt a b) ↔ x < y := by
  rcases found : eval (𝕜 := ℝ) (bindingOf build) L memory a with _ | v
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
    eval (𝕜 := ℝ) (bindingOf build) L memory (.pow (.lit 2) (.lit k)) = some (.int (2 ^ n)) := by
  subst same
  simp [eval, SrcValue.toInt]

theorem nonneg_stride {name : String} {offset : ℕ}
    (given : bindingOf build name = some (.kernarg offset (.int .w32 true))) :
    Truthy build L memory (.le (.lit 0) (.var name)) ↔ 0 ≤ stride L offset :=
  truthy_le rfl (int_var given)

theorem below_48 {name : String} {offset : ℕ} {type : SrcType}
    (given : bindingOf build name = some (.kernarg offset (.pointer type))) :
    Truthy build L memory (.lt (.var name) (.pow (.lit 2) (.lit 48))) ↔ pointer L offset < 2 ^ 48 := by
  rw [truthy_lt (x := pointer L offset) (by simp only [eval, pointer_var given]; rfl) (eval_power (k := 48) 48 rfl)]
  exact_mod_cast Iff.rfl

/-- The expression of a storage's size in bytes. -/
def sizeExpr (B rows D : ℕ) (heads z h m : String) : Layout.Expr :=
  .mul (.add (.add (.add (.mul (.sub (.lit B) (.lit 1)) (.var z)) (.mul (.sub (.var heads) (.lit 1)) (.var h)))
    (.mul (.sub (.lit rows) (.lit 1)) (.var m))) (.lit D)) (.lit 2)

theorem small_storage {count B rows : ℕ} {heads z h m : String} {oz oh om : ℕ}
    (counted : bindingOf build heads = some (.compileTime count))
    (first : bindingOf build z = some (.kernarg oz (.int .w32 true)))
    (second : bindingOf build h = some (.kernarg oh (.int .w32 true)))
    (third : bindingOf build m = some (.kernarg om (.int .w32 true))) :
    Truthy build L memory (.lt (sizeExpr B rows 128 heads z h m) (.pow (.lit 2) (.lit 31))) ↔ Small L count B rows oz oh om := by
  have size : eval (𝕜 := ℝ) (bindingOf build) L memory (sizeExpr B rows 128 heads z h m) =
      some (.int ((((B : ℤ) - 1) * stride L oz + ((count : ℤ) - 1) * stride L oh + ((rows : ℤ) - 1) * stride L om + 128) * 2)) := by
    simp only [sizeExpr, eval, int_var first, int_var second, int_var third, const_var counted, SrcValue.mul,
      SrcValue.add, SrcValue.sub, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq]
    push_cast
    rfl
  exact truthy_lt (by rw [size]; rfl) (eval_power 31 rfl)

/-- The conjunction of a list of conditions, as the layout writes it. -/
def allOf (first : Layout.Expr) : List Layout.Expr → Layout.Expr
  | [] => first
  | second :: rest => .and first (allOf second rest)

theorem truthy_allOf {rest : List Layout.Expr} {first : Layout.Expr} :
    Truthy build L memory (allOf first rest) ↔ ∀ e ∈ first :: rest, Truthy build L memory e := by
  induction rest generalizing first with
  | nil => simp [allOf]
  | cons second rest ih => simp only [allOf, truthy_and, ih, List.forall_mem_cons]

theorem conditions {first second : Layout.Expr} {rest : List Layout.Expr}
    (h : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf build) L memory (allOf first (second :: rest))) (srcValue true)) :
    ∀ e ∈ first :: second :: rest, Truthy build L memory e :=
  truthy_allOf.mp (truthy_and.mpr (same_true h))

/-! ### The entries of the layout -/

section

variable {B Hk G D Lq Lk : ℕ} {state : Unit} {input : Inputs ℝ B Hk G D Lq Lk}

theorem sizes_of (h : LaunchHolds ℝ (spec B Hk G D Lq Lk) (bindingOf (dense share queries keys divide)) L state input memory) :
    Hk = share.keyHeads ∧ G = share.group ∧ D = 128 ∧ Lq = queries ∧ Lk = keys := by
  have get := fun k (lt : k < 20) => h.2 _ (List.getElem_mem
    (l := ((spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout.get rfl).inputs) (n := k) lt)
  have number {name : String} {k : ℤ} {n : ℕ} (given : bindingOf (dense share queries keys divide) name = some (.compileTime k))
      (same : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory (.var name)) (srcValue n)) : k = n := by
    rw [srcValue_nat, eval, const_var given] at same
    exact (same_int_iff _ _).mp same
  have heads : (2 : ℤ) = (Hk * G : ℕ) := number (name := "HQ") rfl (get 8 (by decide) ())
  have keyHeads : (share.keyHeads : ℤ) = Hk := number (name := "HK") rfl (get 9 (by decide) ())
  have dim : (128 : ℤ) = D := number (name := "ACTUAL_BLOCK_DMODEL_QK") rfl (get 10 (by decide) ())
  have sameQueries : (queries : ℤ) = Lq := number (name := "MAX_SEQLENS_Q") rfl (get 12 (by decide) ())
  have sameKeys : (keys : ℤ) = Lk := number (name := "MAX_SEQLENS_K") rfl (get 13 (by decide) ())
  obtain rfl : Hk = share.keyHeads := by omega
  refine ⟨rfl, ?_, by omega, by omega, by omega⟩
  have heads : 2 = share.keyHeads * G := by exact_mod_cast heads
  cases share <;> simp only [Sharing.keyHeads, Sharing.group] at heads ⊢ <;> omega

end

set_option maxRecDepth 100000 in
attribute [local irreducible] eval in
theorem pointers_of {B : ℕ} {state : Unit} {input : Input share queries keys B}
    (h : LaunchHolds ℝ (spec B share.keyHeads share.group 128 queries keys) (bindingOf (dense share queries keys divide)) L state input memory) :
    ∀ e ∈ ["Q", "K", "V", "LSE", "Out"].map fun name => Layout.Expr.lt (.var name) (.pow (.lit 2) (.lit 48)),
      Truthy (dense share queries keys divide) L memory e :=
  conditions (first := .lt (.var "Q") (.pow (.lit 2) (.lit 48))) (second := .lt (.var "K") (.pow (.lit 2) (.lit 48)))
    (rest := ["V", "LSE", "Out"].map fun name => .lt (.var name) (.pow (.lit 2) (.lit 48)))
    (h.2 _ (List.getElem_mem (l := ((spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).Layout.get rfl).inputs) (n := 19)
      (show 19 < 20 by decide)) ())

theorem eval_tiles (share : Sharing) (queries keys : ℕ) (divide : Bool) :
    eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory
      (.div (.sub (.add (.var "MAX_SEQLENS_Q") (.var "BLOCK_M")) (.lit 1)) (.var "BLOCK_M")) =
        some (.int ((queries + 127) / 128 : ℕ)) := by
  simp only [eval, const_var (build := dense share queries keys divide) (name := "MAX_SEQLENS_Q") rfl,
    const_var (build := dense share queries keys divide) (name := "BLOCK_M") rfl]
  have total : (queries : ℤ) + 128 - 1 = ((queries + 127 : ℕ) : ℤ) := by push_cast; ring
  have quotient : ((queries : ℤ) + 128 - 1).tdiv 128 = ((queries + 127) / 128 : ℕ) := by
    rw [total]
    exact (Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)).trans (Int.natCast_div _ _).symm
  rw [← quotient]
  rfl

set_option maxRecDepth 100000 in
theorem launched {B : ℕ} {state : Unit} {input : Input share queries keys B}
    (h : LaunchHolds ℝ (spec B share.keyHeads share.group 128 queries keys) (bindingOf (dense share queries keys divide)) L state input memory) :
    Launched L memory queries keys B input := by
  have get := fun k (lt : k < 20) => h.2 _ (List.getElem_mem
    (l := ((spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).Layout.get rfl).inputs) (n := k) lt)
  have grid (axis : Axis) {e : Layout.Expr} {name : String} {k : ℤ}
      (given : bindingOf (dense share queries keys divide) name = some (.dispatch (.groups axis)))
      (value : eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory e = some (.int k))
      (same : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory (.eq (.var name) e)) (srcValue true)) :
      L.groups.along axis = k := by
    have first : srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L name = some (.int (L.groups.along axis)) := by
      rw [srcVar, given]
      rfl
    rw [srcValue_bool] at same
    simp only [eval, first, value, intOp, SrcValue.toInt, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, ite_true, same_int_iff] at same
    by_contra other
    rw [ite_eq_right other] at same
    cases same
  have fixed {name : String} {k n : ℤ} (given : bindingOf (dense share queries keys divide) name = some (.compileTime k))
      (same : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory (.var name)) (srcValue n)) : k = n := by
    rw [srcValue_int, eval, const_var given] at same
    exact (same_int_iff _ _).mp same
  have real {e : Layout.Expr} {x y : ℝ} (value : eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory e = some (.real (.ofReal x)))
      (same : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory e) (srcValue y)) : y = x := by
    rw [srcValue_real, value, same_real_iff] at same
    exact (ExtReal.ofReal_injective same).symm
  have ranges := (pre_expected _ _ _ _ _ _ _).mp h.1
  have signs := conditions (first := .le (.lit 0) (.var "stride_qz")) (second := .le (.lit 0) (.var "stride_qh"))
    (rest := ["stride_qm", "stride_kz", "stride_kh", "stride_kn", "stride_vz", "stride_vh", "stride_vk",
      "stride_oz", "stride_oh", "stride_om", "stride_lse_z", "stride_lse_h"].map fun name => .le (.lit 0) (.var name))
    (get 17 (by decide) ())
  have small := conditions
    (first := .lt (sizeExpr B queries 128 "HQ" "stride_qz" "stride_qh" "stride_qm") (.pow (.lit 2) (.lit 31)))
    (second := .lt (sizeExpr B keys 128 "HK" "stride_kz" "stride_kh" "stride_kn") (.pow (.lit 2) (.lit 31)))
    (rest := [.lt (sizeExpr B keys 128 "HK" "stride_vz" "stride_vh" "stride_vk") (.pow (.lit 2) (.lit 31)),
      .lt (sizeExpr B queries 128 "HQ" "stride_oz" "stride_oh" "stride_om") (.pow (.lit 2) (.lit 31)),
      .lt (.mul (.add (.add (.mul (.sub (.lit B) (.lit 1)) (.var "stride_lse_z")) (.mul (.sub (.var "HQ") (.lit 1))
        (.var "stride_lse_h"))) (.lit (queries : ℕ))) (.lit 4)) (.pow (.lit 2) (.lit 31))])
    (get 18 (by decide) ())
  have low := pointers_of h
  have tiles : L.groups.y = (queries + 127) / 128 := by
    have value := eval_tiles (L := L) (memory := memory) share queries keys divide
    exact Int.ofNat.inj (grid .y (name := "gridDim.y") rfl value (get 14 (by decide) ⟨1, ()⟩))
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at signs small low
  have qPlace b i h d := eval_place (build := dense share queries keys divide) (L := L) (memory := memory) (tensor := "Q") (z := "stride_qz") (h := "stride_qh") (m := "stride_qm") (d := "stride_qk") rfl rfl rfl rfl rfl b i h d
  have kPlace b i h d := eval_place (build := dense share queries keys divide) (L := L) (memory := memory) (tensor := "K") (z := "stride_kz") (h := "stride_kh") (m := "stride_kn") (d := "stride_kk") rfl rfl rfl rfl rfl b i h d
  have vPlace b i h d := eval_place (build := dense share queries keys divide) (L := L) (memory := memory) (tensor := "V") (z := "stride_vz") (h := "stride_vh") (m := "stride_vk") (d := "stride_vn") rfl rfl rfl rfl rfl b i h d
  exact {
    gridX := by exact_mod_cast grid .x (e := .var "HQ") rfl (const_var rfl) (get 14 (by decide) ⟨0, ()⟩)
    gridY := tiles
    gridZ := by exact_mod_cast grid .z rfl (k := B) rfl (get 14 (by decide) ⟨2, ()⟩)
    nonneg := by
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := signs
      simp only [strides, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(nonneg_stride rfl).mp s1, (nonneg_stride rfl).mp s2, (nonneg_stride rfl).mp s3,
        (nonneg_stride rfl).mp s4, (nonneg_stride rfl).mp s5, (nonneg_stride rfl).mp s6,
        (nonneg_stride rfl).mp s7, (nonneg_stride rfl).mp s8, (nonneg_stride rfl).mp s9,
        (nonneg_stride rfl).mp s10, (nonneg_stride rfl).mp s11, (nonneg_stride rfl).mp s12,
        (nonneg_stride rfl).mp s13, (nonneg_stride rfl).mp s14⟩
    smallQ := (small_storage rfl rfl rfl rfl).mp small.1
    smallK := (small_storage rfl rfl rfl rfl).mp small.2.1
    smallV := (small_storage rfl rfl rfl rfl).mp small.2.2.1
    smallO := (small_storage rfl rfl rfl rfl).mp small.2.2.2.1
    smallLse := (truthy_lt (by
      simp only [eval, int_var (name := "stride_lse_z") rfl, int_var (name := "stride_lse_h") rfl,
        const_var (name := "HQ") rfl, SrcValue.mul, SrcValue.add, SrcValue.sub, Option.bind_eq_bind,
        Option.bind_some, SrcValue.toInt, Option.some.injEq]
      push_cast
      ring) (eval_power (k := 31) 31 rfl)).mp small.2.2.2.2
    pointers := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(below_48 rfl).mp low.1, (below_48 rfl).mp low.2.1, (below_48 rfl).mp low.2.2.1,
        (below_48 rfl).mp low.2.2.2.1, (below_48 rfl).mp low.2.2.2.2⟩
    q := fun b i h d => holds_bf16 (qPlace b i h d ▸ get 0 (by decide) ⟨b, i, share.query h, d, ()⟩)
    k := fun b i h d => holds_bf16 (kPlace b i h d ▸ get 1 (by decide) ⟨b, i, h, d, ()⟩)
    v := fun b i h d => holds_bf16 (vPlace b i h d ▸ get 2 (by decide) ⟨b, i, h, d, ()⟩)
    scale := (real (x := 11863283 / 134217728) (e := .var "SM_SCALE") (by
      rw [eval, srcVar, show bindingOf (dense share queries keys divide) "SM_SCALE" = some (.compileTimeReal (11863283 / 134217728)) from rfl]
      norm_num) (get 3 (by decide) ()))
    softcap := by
      have same := get 4 (by decide) ()
      have same : SrcValue.Same (some (.int 0)) (srcValue (𝕜 := ℝ) input.softcap) := same
      rw [srcValue_real] at same
      simpa [SrcValue.Same, ExtReal.ofReal_injective.eq_iff] using same
    alibi := by
      have same : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory (.var "USE_ALIBI"))
        (srcValue input.alibi_slopes.isSome) := get 5 (by decide) ()
      rw [srcValue_bool, eval, const_var (k := 0) rfl, same_int_iff] at same
      by_contra other
      simp [other] at same
    left := (fixed (name := "WINDOW_SIZE_LEFT") rfl (get 6 (by decide) ())).symm
    right := (fixed (name := "WINDOW_SIZE_RIGHT") rfl (get 7 (by decide) ())).symm
    sizeQ := ranges.1
    sizeK := ranges.2.1
    sizeV := ranges.2.2.1 }

/-! ### Places -/

/-- The index of an element of a bf16 tensor. -/
abbrev Place (heads rows B : ℕ) := Fin B × Fin rows × Fin heads × Fin 128

/-- The index of a row of the log-sum-exp. -/
abbrev Row (queries B : ℕ) := Fin B × Fin 2 × Fin queries

variable {B : ℕ}

def qCell (L : Dispatch) (x : Place 2 queries B) : ℤ := cell L 0 40 44 48 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val
def kCell (L : Dispatch) (x : Place share.keyHeads keys B) : ℤ := cell L 8 52 56 60 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val
def vCell (L : Dispatch) (x : Place share.keyHeads keys B) : ℤ := cell L 16 64 68 72 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val
def oCell (L : Dispatch) (x : Place 2 queries B) : ℤ := cell L 32 76 80 84 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val
def lCell (L : Dispatch) (x : Row queries B) : ℤ := lseCell L x.1.val x.2.1.val x.2.2.val

/-- A place of the inputs. -/
def InputCell (L : Dispatch) (share : Sharing) (queries keys B : ℕ) (a : ℤ) : Prop :=
  (∃ x : Place 2 queries B, a = qCell L x) ∨ (∃ x : Place share.keyHeads keys B, a = kCell L x) ∨ ∃ x : Place share.keyHeads keys B, a = vCell L x

/-- What a launch says of the places of its tensors and of the kernarg segment. -/
structure Placement (L : Dispatch) (memory : Memory) (share : Sharing) (queries keys : ℕ) (divide : Bool) (B : ℕ) : Prop where
  groupSize : L.groupSize = ⟨256, 1, 1⟩
  legal : L.Legal abi
  kernarg : L.KernargIn abi memory
  pointers : ∀ offset ∈ [0, 8, 16, 24, 32], 16 ∣ pointer L offset
  strides : ∀ offset ∈ tensorStrides, 16 ∣ stride L offset
  outputs : ∀ x y : Place 2 queries B, x ≠ y → Apart (oCell L x) .w16 (oCell L y) .w16
  rows : ∀ x y : Row queries B, x ≠ y → Apart (lCell L x) .w32 (lCell L y) .w32
  outputRow : ∀ (x : Place 2 queries B) (y : Row queries B), Apart (oCell L x) .w16 (lCell L y) .w32
  outputInput : ∀ (x : Place 2 queries B) a, InputCell L share queries keys B a → Apart (oCell L x) .w16 a .w16
  rowInput : ∀ (x : Row queries B) a, InputCell L share queries keys B a → Apart (lCell L x) .w32 a .w16
  outputKernarg : ∀ (x : Place 2 queries B), ∀ k < 168, Apart (oCell L x) .w16 (L.kernargBase + k : ℕ) .w8
  rowKernarg : ∀ (x : Row queries B), ∀ k < 168, Apart (lCell L x) .w32 (L.kernargBase + k : ℕ) .w8
  writeO : ∀ (x : Place 2 queries B) (byte : ℕ), oCell L x ≤ byte → byte < oCell L x + 2 →
    ((dense share queries keys divide).memSpec ℝ).Writable ℝ L memory byte
  writeL : ∀ (x : Row queries B) (byte : ℕ), lCell L x ≤ byte → byte < lCell L x + 4 →
    ((dense share queries keys divide).memSpec ℝ).Writable ℝ L memory byte
  readInput : ∀ a, InputCell L share queries keys B a → ∀ byte : ℕ, a ≤ byte → byte < a + 2 →
    ((dense share queries keys divide).memSpec ℝ).Readable ℝ L memory byte
  readKernarg : ∀ k < 168, ((dense share queries keys divide).memSpec ℝ).Readable ℝ L memory (L.kernargBase + k)

/-- The layout at the sizes of the build. -/
def layout (share : Sharing) (queries keys B : ℕ) : Layout Unit (Input share queries keys B) (Outputs ℝ B (share.keyHeads * share.group) 128 queries) :=
  (spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).Layout.get rfl

theorem cellAt_bf16 {T : Type} {view : TensorLayout T} {i : Index view.shape} {address : ℤ}
    (placed : view.f_layout.isSome) (value : eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L memory (elementExpr view i) =
      some (.pointer address (.float .bf16))) : CellAt ℝ (bindingOf (dense share queries keys divide)) L memory view i address .w16 :=
  ⟨placed, _, value, floatWidth_bf16⟩

theorem cellAt_o (x : Place 2 queries B) : CellAt ℝ (bindingOf (dense share queries keys divide)) L memory ((layout share queries keys B).outputs[0]'(show 0 < 2 by decide))
    ⟨x.1, x.2.1, share.query x.2.2.1, x.2.2.2, ()⟩ (oCell L x) .w16 :=
  cellAt_bf16 rfl (eval_place (tensor := "Out") (z := "stride_oz") (h := "stride_oh") (m := "stride_om")
    (d := "stride_on") rfl rfl rfl rfl rfl _ _ _ _)

theorem cellAt_l (x : Row queries B) : CellAt ℝ (bindingOf (dense share queries keys divide)) L memory ((layout share queries keys B).outputs[1]'(show 1 < 2 by decide))
    ⟨x.1, share.query x.2.1, x.2.2, ()⟩ (lCell L x) .w32 :=
  ⟨rfl, _, eval_lse _ _ _, floatWidth_fp32⟩

theorem occupies_input {a : ℤ} (inside : InputCell L share queries keys B a) :
    ∃ (j : ℕ) (view : TensorLayout (Unit × Input share queries keys B)), (layout share queries keys B).inputs[j]? = some view ∧ Occupies ℝ (bindingOf (dense share queries keys divide)) L memory view a .w16 := by
  rcases inside with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨0, _, rfl, .inl ⟨⟨x.1, x.2.1, share.query x.2.2.1, x.2.2.2, ()⟩, cellAt_bf16 rfl (eval_place (tensor := "Q")
      (z := "stride_qz") (h := "stride_qh") (m := "stride_qm") (d := "stride_qk") rfl rfl rfl rfl rfl _ _ _ _)⟩⟩
  · exact ⟨1, _, rfl, .inl ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2, ()⟩, cellAt_bf16 rfl (eval_place (tensor := "K")
      (z := "stride_kz") (h := "stride_kh") (m := "stride_kn") (d := "stride_kk") rfl rfl rfl rfl rfl _ _ _ _)⟩⟩
  · exact ⟨2, _, rfl, .inl ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2, ()⟩, cellAt_bf16 rfl (eval_place (tensor := "V")
      (z := "stride_vz") (h := "stride_vh") (m := "stride_vk") (d := "stride_vn") rfl rfl rfl rfl rfl _ _ _ _)⟩⟩

theorem divisible (pre : ((dense share queries keys divide).memSpec ℝ).pre ℝ L memory) {name : String} {z : ℤ} {value : SrcValue ℝ}
    (listed : (name, 16) ∈ (dense share queries keys divide).divisibleBy) (found : srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L name = some value)
    (number : value.toInt = some z) : 16 ∣ z := by
  obtain ⟨value', z', found', number', divides⟩ := pre.divisible _ listed
  change srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L name = _ at found'
  rw [found] at found'
  cases found'
  rw [number] at number'
  cases number'
  exact_mod_cast divides

theorem divisible_stride (pre : ((dense share queries keys divide).memSpec ℝ).pre ℝ L memory) {name : String} {offset : ℕ}
    (listed : (name, 16) ∈ (dense share queries keys divide).divisibleBy) (given : bindingOf (dense share queries keys divide) name = some (.kernarg offset (.int .w32 true))) :
    16 ∣ stride L offset :=
  divisible pre listed (int_var given) rfl

theorem divisible_pointer (pre : ((dense share queries keys divide).memSpec ℝ).pre ℝ L memory) {name : String} {offset : ℕ} {type : SrcType}
    (listed : (name, 16) ∈ (dense share queries keys divide).divisibleBy) (given : bindingOf (dense share queries keys divide) name = some (.kernarg offset (.pointer type))) :
    16 ∣ pointer L offset := by
  exact_mod_cast divisible pre listed (pointer_var given) rfl

/-- Every pointer and every stride of an input or of the output is marked as a multiple of 16. -/
theorem marked : ∀ name ∈ ["Q", "K", "V", "LSE", "Out", "stride_qz", "stride_qh", "stride_qm", "stride_kz",
    "stride_kh", "stride_kn", "stride_vz", "stride_vh", "stride_vk", "stride_oz", "stride_oh", "stride_om"],
    (name, 16) ∈ (dense share queries keys divide).divisibleBy := by
  change ∀ name ∈ _, (name, 16) ∈ AMDGPU.AITER.AttnFwd.divisibleBy.filter fun entry =>
    divide || (entry.1 != "stride_lse_z" && entry.1 != "stride_lse_h")
  cases divide <;> decide

theorem launch_of_pre (pre : ((dense share queries keys divide).memSpec ℝ).pre ℝ L memory) : ∃ B input,
    LaunchHolds ℝ (spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys) (bindingOf (dense share queries keys divide)) L () input memory := by
  obtain ⟨⟨B, Hk, G, D, Lq, Lk⟩, state, input, holds⟩ := pre.holds
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of holds
  exact ⟨B, input, holds⟩

theorem placement (pre : ((dense share queries keys divide).memSpec ℝ).pre ℝ L memory) {input : Input share queries keys B}
    (holds : LaunchHolds ℝ (spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys) (bindingOf (dense share queries keys divide)) L () input memory) :
    Placement L memory share queries keys divide B := by
  have placed : Placed ℝ (bindingOf (dense share queries keys divide)) L memory (layout share queries keys B) abi {} :=
    pre.placed ⟨B, share.keyHeads, share.group, 128, queries, keys⟩ () input holds _ rfl
  have written {view : TensorLayout (Outcome Unit (Input share queries keys B) (Outputs ℝ B (share.keyHeads * share.group) 128 queries))} {i a w} {byte : ℕ}
      (listed : view ∈ (layout share queries keys B).outputs) (at_ : CellAt ℝ (bindingOf (dense share queries keys divide)) L memory view i a w)
      (low : a ≤ byte) (high : byte < a + w.bytes) : ((dense share queries keys divide).memSpec ℝ).Writable ℝ L memory byte :=
    ⟨⟨B, share.keyHeads, share.group, 128, queries, keys⟩, (), input, _, a, w, holds, rfl, ⟨view, listed, .inl ⟨i, at_⟩⟩, low, high⟩
  have kernargCell (k : ℕ) (small : k < 168) : KernargCell L abi (L.kernargBase + k : ℕ) .w8 :=
    ⟨rfl, k, small, by push_cast; rfl⟩
  have first : ((layout share queries keys B).outputs[0]'(show 0 < 2 by decide)) ∈ (layout share queries keys B).outputs := List.getElem_mem _
  have second : ((layout share queries keys B).outputs[1]'(show 1 < 2 by decide)) ∈ (layout share queries keys B).outputs := List.getElem_mem _
  exact {
    groupSize := pre.groupSize
    legal := pre.legal
    kernarg := pre.kernarg
    pointers := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨divisible_pointer pre (name := "Q") (marked _ (by decide)) rfl, divisible_pointer pre (name := "K") (marked _ (by decide)) rfl,
        divisible_pointer pre (name := "V") (marked _ (by decide)) rfl, divisible_pointer pre (name := "LSE") (marked _ (by decide)) rfl,
        divisible_pointer pre (name := "Out") (marked _ (by decide)) rfl⟩
    strides := by
      simp only [tensorStrides, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨divisible_stride pre (name := "stride_qz") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_qh") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_qm") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_kz") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_kh") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_kn") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_vz") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_vh") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_vk") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_oz") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_oh") (marked _ (by decide)) rfl,
        divisible_stride pre (name := "stride_om") (marked _ (by decide)) rfl⟩
    outputs := fun x y other => placed.apartElements 0 0 _ _ rfl rfl _ _ _ _ _ _ (cellAt_o x) (cellAt_o y)
      fun _ same => other (congrArg (fun i : (_ : Fin B) × (_ : Fin queries) × (_ : Fin (share.keyHeads * share.group)) ×
        (_ : Fin 128) × Unit => ((i.1, i.2.1, Fin.cast share.heads i.2.2.1, i.2.2.2.1) : Place 2 queries B)) (eq_of_heq same))
    rows := fun x y other => placed.apartElements 1 1 _ _ rfl rfl _ _ _ _ _ _ (cellAt_l x) (cellAt_l y)
      fun _ same => other (congrArg (fun i : (_ : Fin B) × (_ : Fin (share.keyHeads * share.group)) ×
        (_ : Fin queries) × Unit => ((i.1, Fin.cast share.heads i.2.1, i.2.2.1) : Row queries B)) (eq_of_heq same))
    outputRow := fun x y => placed.apartElements 0 1 _ _ rfl rfl _ _ _ _ _ _ (cellAt_o x) (cellAt_l y)
      fun h => absurd h (by decide)
    outputInput := fun x a inside => by
      obtain ⟨j, view, found, there⟩ := occupies_input (memory := memory) inside
      exact placed.apartInputs 0 j _ view rfl found (by rintro ⟨h, -⟩; cases h) _ _ _ _ (.inl ⟨_, cellAt_o x⟩) there
    rowInput := fun x a inside => by
      obtain ⟨j, view, found, there⟩ := occupies_input (memory := memory) inside
      exact placed.apartInputs 1 j _ view rfl found (by rintro ⟨h, -⟩; cases h) _ _ _ _ (.inl ⟨_, cellAt_l x⟩) there
    outputKernarg := fun x k small =>
      placed.apartKernarg _ first _ _ _ _ (.inl ⟨_, cellAt_o x⟩) (kernargCell k small)
    rowKernarg := fun x k small =>
      placed.apartKernarg _ second _ _ _ _ (.inl ⟨_, cellAt_l x⟩) (kernargCell k small)
    writeO := fun x byte low high => written first (cellAt_o x) low high
    writeL := fun x byte low high => written second (cellAt_l x) low high
    readInput := fun a inside byte low high => by
      obtain ⟨j, view, found, there⟩ := occupies_input (memory := memory) inside
      exact .inr (.inr ⟨⟨B, share.keyHeads, share.group, 128, queries, keys⟩, (), input, _, a, .w16, holds, rfl,
        .inl ⟨view, List.mem_of_getElem? found, .inl there⟩, low, high⟩)
    readKernarg := fun k small => .inl ⟨k, small, rfl⟩ }

end AMDGPU.AITER.AttnFwdShared
