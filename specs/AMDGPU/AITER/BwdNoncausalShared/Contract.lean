import AMDGPU.AITER.BwdNoncausalSatisfiable
import AMDGPU.AITER.BwdNoncausalShared.Expressions

/-!
What a launch of the captured build is, in numbers. `Launched` lists the grid, the strides, the place of every element
and its value, as `BwdNoncausal.memSpec` states them of a launch.
Both targets have the same contract.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausalShared

open Lowering AMDGPU.AITER.BwdNoncausal Spec Spec.Numerics

abbrev binding : Binding := .ofVars vars

/-- The offsets of a bf16 tensor's pointer and of the strides of its batches, heads and rows. -/
structure Matrix where
  base : ℕ
  batch : ℕ
  head : ℕ
  row : ℕ

/-- The offsets of the pointer and the strides of a tensor with one fp32 number for each query. -/
structure Series where
  base : ℕ
  batch : ℕ
  head : ℕ

def Matrix.cell (t : Matrix) (L : Dispatch) (b i h d : ℤ) : ℤ := BwdNoncausalShared.cell L t.base t.batch t.head t.row b i h d
def Series.cell (t : Series) (L : Dispatch) (b h i : ℤ) : ℤ := entry L t.base t.batch t.head b h i

def queries : Matrix := ⟨0, 80, 84, 88⟩
def keys : Matrix := ⟨8, 92, 96, 100⟩
def values : Matrix := ⟨16, 104, 108, 112⟩
def outputGradient : Matrix := ⟨32, 168, 172, 176⟩
def logSums : Series := ⟨64, 152, 156⟩
def deltas : Series := ⟨72, 160, 164⟩

/-- The gradients that the kernel stores. -/
inductive Gradient where
  | dq
  | dk
  | dv
  deriving DecidableEq

def Gradient.matrix : Gradient → Matrix
  | .dq => ⟨40, 116, 120, 124⟩
  | .dk => ⟨48, 128, 132, 136⟩
  | .dv => ⟨56, 140, 144, 148⟩

/-- The gradient of the queries has a row for each query, the others one for each key. -/
def Gradient.rows (Lq Lk : ℕ) : Gradient → ℕ
  | .dq => Lq
  | .dk | .dv => Lk

/-- The storage of a tensor of `B` batches of 2 heads of `rows` rows has less than 2 GiB. -/
def Matrix.Small (t : Matrix) (L : Dispatch) (B rows : ℕ) : Prop :=
  (((B : ℤ) - 1) * stride L t.batch + stride L t.head + ((rows : ℤ) - 1) * stride L t.row + 128) * 2 < 2 ^ 31

def Series.Small (t : Series) (L : Dispatch) (B rows : ℕ) : Prop :=
  (((B : ℤ) - 1) * stride L t.batch + stride L t.head + rows) * 4 < 2 ^ 31

/-- The offsets of the strides that the kernel uses. -/
def strides : List ℕ := [80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152,
  156, 160, 164, 168, 172, 176]

def pointers : List ℕ := [0, 8, 16, 32, 40, 48, 56, 64, 72]

abbrev Input (B Lq Lk : ℕ) := Inputs ℝ B 2 1 128 Lq Lk

/-- The blocks of 64 rows of the longer sequence. -/
def blockCount (Lq Lk : ℕ) : ℕ := (max Lq Lk + 63) / 64

structure Launched (L : Dispatch) (memory : Memory) (B Lq Lk : ℕ) (input : Input B Lq Lk) : Prop where
  gridX : L.groups.x = 2
  gridY : L.groups.y = blockCount Lq Lk
  gridZ : L.groups.z = B
  lengthQ : stride L 204 = Lq
  lengthK : stride L 208 = Lk
  nonneg : ∀ offset ∈ strides, 0 ≤ stride L offset
  smallQ : queries.Small L B Lq
  smallK : keys.Small L B Lk
  smallV : values.Small L B Lk
  smallO : outputGradient.Small L B Lq
  smallOut : ∀ t : Gradient, t.matrix.Small L B (t.rows Lq Lk)
  smallM : logSums.Small L B Lq
  smallD : deltas.Small L B Lq
  pointers : ∀ offset ∈ pointers, pointer L offset < 2 ^ 48
  q : ∀ b i h d, HoldsBf16 memory (queries.cell L b.val i.val h.val d.val) (input.q b i h d)
  k : ∀ b j g d, HoldsBf16 memory (keys.cell L b.val j.val g.val d.val) (input.k b j g d)
  v : ∀ b j g d, HoldsBf16 memory (values.cell L b.val j.val g.val d.val) (input.v b j g d)
  dout : ∀ b i h d, HoldsBf16 memory (outputGradient.cell L b.val i.val h.val d.val) (input.dout b i h d)
  lse : ∀ b h i, HoldsFp32 memory (logSums.cell L b.val h.val i.val) (input.softmax_lse b h i)
  delta : ∀ b h i, HoldsFp32 memory (deltas.cell L b.val h.val i.val) (input.delta b h i)
  scale : SrcValue.Same (srcVar (𝕜 := ℝ) binding L "sm_scale") (srcValue input.scale_softmax)
  softcap : input.softcap = 0
  plain : input.alibi_slopes = none
  left : input.window_size_left = -1
  right : input.window_size_right = -1
  lengths : 0 < B → Lq ≤ 2 ^ 17 ∧ Lk ≤ 2 ^ 17

variable {L : Dispatch} {memory : Memory}

theorem sizes_of {B Hk G D Lq Lk : ℕ} {state : Unit} {input : Inputs ℝ B Hk G D Lq Lk}
    (h : LaunchHolds ℝ (spec B Hk G D Lq Lk) binding L state input memory) : Hk = 2 ∧ G = 1 ∧ D = 128 := by
  have get := fun k (lt : k < 22) => h.2 _ (List.getElem_mem
    (l := ((spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout.get rfl).inputs) (n := k) lt)
  have number {name : String} {k : ℤ} {n : ℕ} (bound : binding name = some (.compileTime k))
      (same : SrcValue.Same (eval (𝕜 := ℝ) binding L memory (.var name)) (srcValue n)) : k = n := by
    rw [srcValue_nat, eval, const_var bound] at same
    exact (same_int_iff _ _).mp same
  have heads : (2 : ℤ) = (Hk * G : ℕ) := number (name := "HQ") rfl (get 11 (by decide) ())
  have keyHeads : (2 : ℤ) = Hk := number (name := "HK") rfl (get 12 (by decide) ())
  have dim : (128 : ℤ) = D := number (name := "ACTUAL_HEAD_DIM_QK") rfl (get 13 (by decide) ())
  obtain rfl : Hk = 2 := by omega
  refine ⟨rfl, ?_, by omega⟩
  push_cast at heads
  omega

/-- The expression of a storage's size in bytes. -/
def sizeExpr (B rows : ℕ) (heads z h m : String) : Layout.Expr :=
  .mul (.add (.add (.add (.mul (.sub (.lit B) (.lit 1)) (.var z)) (.mul (.sub (.var heads) (.lit 1)) (.var h)))
    (.mul (.sub (.lit rows) (.lit 1)) (.var m))) (.lit (128 : ℕ))) (.lit 2)

def entriesExpr (B rows : ℕ) (z h : String) : Layout.Expr :=
  .mul (.add (.add (.mul (.sub (.lit B) (.lit 1)) (.var z)) (.mul (.sub (.var "HQ") (.lit 1)) (.var h)))
    (.lit rows)) (.lit 4)

theorem small_matrix {B rows : ℕ} {heads z h m : String} {t : Matrix}
    (two : binding heads = some (.compileTime 2))
    (first : binding z = some (.kernarg t.batch (.int .w32 true)))
    (second : binding h = some (.kernarg t.head (.int .w32 true)))
    (third : binding m = some (.kernarg t.row (.int .w32 true))) :
    Truthy binding L memory (.lt (sizeExpr B rows heads z h m) (.pow (.lit 2) (.lit 31))) ↔ t.Small L B rows := by
  have size : eval (𝕜 := ℝ) binding L memory (sizeExpr B rows heads z h m) = some (.int ((((B : ℤ) - 1) *
      stride L t.batch + stride L t.head + ((rows : ℤ) - 1) * stride L t.row + 128) * 2)) := by
    simp only [sizeExpr, eval, int_var first, int_var second, int_var third, const_var two, SrcValue.mul,
      SrcValue.add, SrcValue.sub, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq]
    push_cast
    ring
  exact truthy_lt (by rw [size]; rfl) (eval_power 31 rfl)

theorem small_series {B rows : ℕ} {z h : String} {t : Series}
    (first : binding z = some (.kernarg t.batch (.int .w32 true)))
    (second : binding h = some (.kernarg t.head (.int .w32 true))) :
    Truthy binding L memory (.lt (entriesExpr B rows z h) (.pow (.lit 2) (.lit 31))) ↔ t.Small L B rows := by
  have size : eval (𝕜 := ℝ) binding L memory (entriesExpr B rows z h) = some (.int ((((B : ℤ) - 1) *
      stride L t.batch + stride L t.head + rows) * 4)) := by
    simp only [entriesExpr, eval, int_var first, int_var second, const_var (binding := binding) (name := "HQ") rfl, SrcValue.mul,
      SrcValue.add, SrcValue.sub, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq]
    push_cast
    ring
  exact truthy_lt (by rw [size]; rfl) (eval_power 31 rfl)

/-- The number of blocks as the host computes it. -/
def blocksExpr : Layout.Expr :=
  .div (.sub (.add (.ite (.lt (.var "max_seqlen_q") (.var "max_seqlen_k")) (.var "max_seqlen_k") (.var "max_seqlen_q"))
    (.var "BLOCK_N1")) (.lit 1)) (.var "BLOCK_N1")

theorem eval_blocks {Lq Lk : ℕ} (lengthQ : stride L 204 = Lq) (lengthK : stride L 208 = Lk) :
    eval (𝕜 := ℝ) binding L memory blocksExpr = some (.int (blockCount Lq Lk : ℕ)) := by
  have longer : eval (𝕜 := ℝ) binding L memory (.ite (.lt (.var "max_seqlen_q") (.var "max_seqlen_k"))
      (.var "max_seqlen_k") (.var "max_seqlen_q")) = some (.int (max Lq Lk : ℕ)) := by
    simp only [eval, int_var (binding := binding) (name := "max_seqlen_q") (offset := 204) rfl,
      int_var (binding := binding) (name := "max_seqlen_k") (offset := 208) rfl, lengthQ, lengthK, compareOp, intOp, SrcValue.toInt]
    by_cases less : Lq < Lk
    · simp [less, max_eq_right less.le, SrcValue.toInt]
    · simp [less, max_eq_left (Nat.not_lt.mp less), SrcValue.toInt]
  have total : ((max Lq Lk : ℕ) : ℤ) + 64 - 1 = ((max Lq Lk + 63 : ℕ) : ℤ) := by push_cast; ring
  have quotient : (((max Lq Lk : ℕ) : ℤ) + 64 - 1).tdiv 64 = (blockCount Lq Lk : ℕ) := by
    rw [total]
    exact (Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)).trans (Int.natCast_div _ _).symm
  rw [← quotient]
  unfold blocksExpr
  generalize Layout.Expr.ite _ _ _ = longest at longer ⊢
  simp only [eval, longer, const_var (binding := binding) (name := "BLOCK_N1") (k := 64) rfl]
  rfl

set_option maxRecDepth 100000 in
attribute [local irreducible] eval in
theorem pointers_of {B Lq Lk : ℕ} {state : Unit} {input : Input B Lq Lk}
    (h : LaunchHolds ℝ (spec B 2 1 128 Lq Lk) binding L state input memory) :
    ∀ e ∈ ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"].map fun name =>
      Layout.Expr.lt (.var name) (.pow (.lit 2) (.lit 48)), Truthy binding L memory e :=
  conditions (first := .lt (.var "Q") (.pow (.lit 2) (.lit 48))) (second := .lt (.var "K") (.pow (.lit 2) (.lit 48)))
    (rest := ["V", "DO", "DQ", "DK", "DV", "M", "Delta"].map fun name => .lt (.var name) (.pow (.lit 2) (.lit 48)))
    (h.2 _ (List.getElem_mem (l := ((spec (𝕜 := ℝ) B 2 1 128 Lq Lk).Layout.get rfl).inputs) (n := 21)
      (show 21 < 22 by decide)) ())

set_option maxRecDepth 100000 in
attribute [local irreducible] eval in
theorem signs_of {B Lq Lk : ℕ} {state : Unit} {input : Input B Lq Lk}
    (h : LaunchHolds ℝ (spec B 2 1 128 Lq Lk) binding L state input memory) :
    ∀ e ∈ ["stride_qb", "stride_qh", "stride_qm", "stride_kb", "stride_kh", "stride_kn", "stride_vb", "stride_vh",
      "stride_vn", "stride_dqb", "stride_dqh", "stride_dqm", "stride_dkb", "stride_dkh", "stride_dkn", "stride_dvb",
      "stride_dvh", "stride_dvn", "stride_dob", "stride_doh", "stride_dom", "stride_lse_b", "stride_lse_h",
      "stride_delta_b", "stride_delta_h"].map fun name => Layout.Expr.le (.lit 0) (.var name),
      Truthy binding L memory e :=
  conditions (first := .le (.lit 0) (.var "stride_qb")) (second := .le (.lit 0) (.var "stride_qh"))
    (rest := ["stride_qm", "stride_kb", "stride_kh", "stride_kn", "stride_vb", "stride_vh",
      "stride_vn", "stride_dqb", "stride_dqh", "stride_dqm", "stride_dkb", "stride_dkh", "stride_dkn", "stride_dvb",
      "stride_dvh", "stride_dvn", "stride_dob", "stride_doh", "stride_dom", "stride_lse_b", "stride_lse_h",
      "stride_delta_b", "stride_delta_h"].map fun name => .le (.lit 0) (.var name))
    (h.2 _ (List.getElem_mem (l := ((spec (𝕜 := ℝ) B 2 1 128 Lq Lk).Layout.get rfl).inputs) (n := 19)
      (show 19 < 22 by decide)) ())

set_option maxRecDepth 100000 in
attribute [local irreducible] eval in
theorem storages_of {B Lq Lk : ℕ} {state : Unit} {input : Input B Lq Lk}
    (h : LaunchHolds ℝ (spec B 2 1 128 Lq Lk) binding L state input memory) :
    ∀ e ∈ [sizeExpr B Lq "HQ" "stride_qb" "stride_qh" "stride_qm", sizeExpr B Lk "HK" "stride_kb" "stride_kh" "stride_kn",
      sizeExpr B Lk "HK" "stride_vb" "stride_vh" "stride_vn", sizeExpr B Lq "HQ" "stride_dqb" "stride_dqh" "stride_dqm",
      sizeExpr B Lk "HK" "stride_dkb" "stride_dkh" "stride_dkn", sizeExpr B Lk "HK" "stride_dvb" "stride_dvh" "stride_dvn",
      sizeExpr B Lq "HQ" "stride_dob" "stride_doh" "stride_dom", entriesExpr B Lq "stride_lse_b" "stride_lse_h",
      entriesExpr B Lq "stride_delta_b" "stride_delta_h"].map fun size => Layout.Expr.lt size (.pow (.lit 2) (.lit 31)),
      Truthy binding L memory e :=
  conditions (first := .lt (sizeExpr B Lq "HQ" "stride_qb" "stride_qh" "stride_qm") (.pow (.lit 2) (.lit 31)))
    (second := .lt (sizeExpr B Lk "HK" "stride_kb" "stride_kh" "stride_kn") (.pow (.lit 2) (.lit 31)))
    (rest := [sizeExpr B Lk "HK" "stride_vb" "stride_vh" "stride_vn", sizeExpr B Lq "HQ" "stride_dqb" "stride_dqh" "stride_dqm",
      sizeExpr B Lk "HK" "stride_dkb" "stride_dkh" "stride_dkn", sizeExpr B Lk "HK" "stride_dvb" "stride_dvh" "stride_dvn",
      sizeExpr B Lq "HQ" "stride_dob" "stride_doh" "stride_dom", entriesExpr B Lq "stride_lse_b" "stride_lse_h",
      entriesExpr B Lq "stride_delta_b" "stride_delta_h"].map fun size => .lt size (.pow (.lit 2) (.lit 31)))
    (h.2 _ (List.getElem_mem (l := ((spec (𝕜 := ℝ) B 2 1 128 Lq Lk).Layout.get rfl).inputs) (n := 20)
      (show 20 < 22 by decide)) ())

set_option maxRecDepth 100000 in
theorem launched {B Lq Lk : ℕ} {state : Unit} {input : Input B Lq Lk}
    (h : LaunchHolds ℝ (spec B 2 1 128 Lq Lk) binding L state input memory) : Launched L memory B Lq Lk input := by
  have get := fun k (lt : k < 22) => h.2 _ (List.getElem_mem
    (l := ((spec (𝕜 := ℝ) B 2 1 128 Lq Lk).Layout.get rfl).inputs) (n := k) lt)
  have grid (axis : Axis) {e : Layout.Expr} {name : String} {k : ℤ}
      (bound : binding name = some (.dispatch (.groups axis)))
      (value : eval (𝕜 := ℝ) binding L memory e = some (.int k))
      (same : SrcValue.Same (eval (𝕜 := ℝ) binding L memory (.eq (.var name) e)) (srcValue true)) :
      L.groups.along axis = k := by
    have first : srcVar (𝕜 := ℝ) binding L name = some (.int (L.groups.along axis)) := by
      rw [srcVar, bound]
      rfl
    rw [srcValue_bool] at same
    simp only [eval, first, value, intOp, SrcValue.toInt, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, ite_true, same_int_iff] at same
    by_contra other
    rw [ite_eq_right other] at same
    cases same
  have fixed {name : String} {k n : ℤ} (bound : binding name = some (.compileTime k))
      (same : SrcValue.Same (eval (𝕜 := ℝ) binding L memory (.var name)) (srcValue n)) : k = n := by
    rw [srcValue_int, eval, const_var bound] at same
    exact (same_int_iff _ _).mp same
  have length {name : String} {offset n : ℕ} (bound : binding name = some (.kernarg offset (.int .w32 true)))
      (same : SrcValue.Same (eval (𝕜 := ℝ) binding L memory (.var name)) (srcValue n)) : stride L offset = n := by
    rw [srcValue_nat, eval, int_var bound] at same
    exact (same_int_iff _ _).mp same
  have lengthQ : stride L 204 = Lq := length (name := "max_seqlen_q") rfl (get 15 (by decide) ())
  have lengthK : stride L 208 = Lk := length (name := "max_seqlen_k") rfl (get 16 (by decide) ())
  have ranges := (pre_expected _ _ _ _ _ _ _).mp h.1
  have signs := signs_of h
  have small := storages_of h
  have low := pointers_of h
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at signs small low
  have place {tensor z r m d : String} {t : Matrix}
      (pointed : binding tensor = some (.kernarg t.base (.pointer (.float .bf16))))
      (first : binding z = some (.kernarg t.batch (.int .w32 true)))
      (second : binding r = some (.kernarg t.head (.int .w32 true)))
      (third : binding m = some (.kernarg t.row (.int .w32 true)))
      (last : binding d = some (.compileTime 1)) (b i h c : ℤ) :
      eval (𝕜 := ℝ) binding L memory (placeExpr tensor z r m d b i h c) =
        some (.pointer (t.cell L b i h c) (.float .bf16)) := eval_place pointed first second third last b i h c
  have qPlace b i h d := place (t := queries) (tensor := "Q") (z := "stride_qb") (r := "stride_qh") (m := "stride_qm") (d := "stride_qd") rfl rfl rfl rfl rfl b i h d
  have kPlace b i h d := place (t := keys) (tensor := "K") (z := "stride_kb") (r := "stride_kh") (m := "stride_kn") (d := "stride_kd") rfl rfl rfl rfl rfl b i h d
  have vPlace b i h d := place (t := values) (tensor := "V") (z := "stride_vb") (r := "stride_vh") (m := "stride_vn") (d := "stride_vd") rfl rfl rfl rfl rfl b i h d
  have oPlace b i h d := place (t := outputGradient) (tensor := "DO") (z := "stride_dob") (r := "stride_doh") (m := "stride_dom") (d := "stride_dod") rfl rfl rfl rfl rfl b i h d
  have mPlace b h i := eval_entry (binding := binding) (L := L) (memory := memory) (tensor := "M") (z := "stride_lse_b") (h := "stride_lse_h") (m := "stride_lse_m") (base := 64) (oz := 152) (oh := 156) rfl rfl rfl rfl b h i
  have dPlace b h i := eval_entry (binding := binding) (L := L) (memory := memory) (tensor := "Delta") (z := "stride_delta_b") (h := "stride_delta_h") (m := "stride_delta_m") (base := 72) (oz := 160) (oh := 164) rfl rfl rfl rfl b h i
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23,
    s24, s25⟩ := signs
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := small
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := low
  exact {
    gridX := by exact_mod_cast grid .x (e := .var "HK") rfl (const_var rfl) (get 17 (by decide) ⟨0, ()⟩)
    gridY := by exact_mod_cast grid .y rfl (eval_blocks lengthQ lengthK) (get 17 (by decide) ⟨1, ()⟩)
    gridZ := by exact_mod_cast grid .z rfl (k := B) rfl (get 17 (by decide) ⟨2, ()⟩)
    lengthQ, lengthK
    nonneg := by
      simp only [strides, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(nonneg_stride rfl).mp s1, (nonneg_stride rfl).mp s2, (nonneg_stride rfl).mp s3,
        (nonneg_stride rfl).mp s4, (nonneg_stride rfl).mp s5, (nonneg_stride rfl).mp s6,
        (nonneg_stride rfl).mp s7, (nonneg_stride rfl).mp s8, (nonneg_stride rfl).mp s9,
        (nonneg_stride rfl).mp s10, (nonneg_stride rfl).mp s11, (nonneg_stride rfl).mp s12,
        (nonneg_stride rfl).mp s13, (nonneg_stride rfl).mp s14, (nonneg_stride rfl).mp s15,
        (nonneg_stride rfl).mp s16, (nonneg_stride rfl).mp s17, (nonneg_stride rfl).mp s18,
        (nonneg_stride rfl).mp s22, (nonneg_stride rfl).mp s23, (nonneg_stride rfl).mp s24,
        (nonneg_stride rfl).mp s25, (nonneg_stride rfl).mp s19, (nonneg_stride rfl).mp s20,
        (nonneg_stride rfl).mp s21⟩
    smallQ := (small_matrix (t := queries) rfl rfl rfl rfl).mp z1
    smallK := (small_matrix (t := keys) rfl rfl rfl rfl).mp z2
    smallV := (small_matrix (t := values) rfl rfl rfl rfl).mp z3
    smallO := (small_matrix (t := outputGradient) rfl rfl rfl rfl).mp z7
    smallOut := fun t => by
      cases t
      · exact (small_matrix (t := Gradient.dq.matrix) rfl rfl rfl rfl).mp z4
      · exact (small_matrix (t := Gradient.dk.matrix) rfl rfl rfl rfl).mp z5
      · exact (small_matrix (t := Gradient.dv.matrix) rfl rfl rfl rfl).mp z6
    smallM := (small_series (t := logSums) rfl rfl).mp z8
    smallD := (small_series (t := deltas) rfl rfl).mp z9
    pointers := by
      simp only [BwdNoncausalShared.pointers, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(below_48 rfl).mp p1, (below_48 rfl).mp p2, (below_48 rfl).mp p3, (below_48 rfl).mp p4,
        (below_48 rfl).mp p5, (below_48 rfl).mp p6, (below_48 rfl).mp p7, (below_48 rfl).mp p8, (below_48 rfl).mp p9⟩
    q := fun b i h d => holds_bf16 (qPlace b i h d ▸ get 0 (by decide) ⟨b, i, h, d, ()⟩)
    k := fun b i h d => holds_bf16 (kPlace b i h d ▸ get 1 (by decide) ⟨b, i, h, d, ()⟩)
    v := fun b i h d => holds_bf16 (vPlace b i h d ▸ get 2 (by decide) ⟨b, i, h, d, ()⟩)
    dout := fun b i h d => holds_bf16 (oPlace b i h d ▸ get 3 (by decide) ⟨b, i, h, d, ()⟩)
    lse := fun b h i => holds_fp32 (mPlace b h i ▸ get 4 (by decide) ⟨b, h, i, ()⟩)
    delta := fun b h i => holds_fp32 (dPlace b h i ▸ get 5 (by decide) ⟨b, h, i, ()⟩)
    scale := get 6 (by decide) ()
    softcap := by
      have same := get 7 (by decide) ()
      have same : SrcValue.Same (some (.int 0)) (srcValue (𝕜 := ℝ) input.softcap) := same
      rw [srcValue_real] at same
      simpa [SrcValue.Same, ExtReal.ofReal_injective.eq_iff] using same
    plain := by
      have same : SrcValue.Same (some (.int 0)) (srcValue (𝕜 := ℝ) input.alibi_slopes.isSome) := get 8 (by decide) ()
      rw [srcValue_bool, same_int_iff] at same
      cases slopes : input.alibi_slopes with
      | none => rfl
      | some => rw [slopes] at same; cases same
    left := (fixed (name := "WINDOW_SIZE_LEFT") rfl (get 9 (by decide) ())).symm
    right := (fixed (name := "WINDOW_SIZE_RIGHT") rfl (get 10 (by decide) ())).symm
    lengths := fun positive => ranges.2.2.2.2.2.2.2 ⟨0, positive⟩ }

end AMDGPU.AITER.BwdNoncausalShared
