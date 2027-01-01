import AMDGPU.AITER.AttnFwdShared.Contract
import AMDGPU.Lowering.Contract.MemSpec
import AMDGPU.Symbolic.MetaTheory.CodeNumbers

/-!
A launch that the contract of a build with at most 1024 queries and keys admits: one batch whose bytes are all
0, with room for 1024 rows in each head, the three inputs at one address and the outputs and the kernarg
segment at addresses of their own.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared.Sample

open Lowering AMDGPU.AITER.AttnFwd Spec Spec.Numerics

set_option maxRecDepth 100000

/-- The nonzero bytes of the arguments. Pointers are `2 ^ 20`, `3 * 2 ^ 20` for the log-sum-exp and `2 ^ 21`
for the output. Strides are 262144, 131072 and 128, and 2048 and 1024 for the log-sum-exp. -/
def argumentBytes : List (ℕ × BitVec 8) :=
  [(2, 0x10), (10, 0x10), (18, 0x10), (26, 0x30), (34, 0x20), (42, 0x04), (46, 0x02), (48, 0x80), (54, 0x04),
    (58, 0x02), (60, 0x80), (66, 0x04), (70, 0x02), (72, 0x80), (78, 0x04), (82, 0x02), (84, 0x80), (129, 0x08),
    (133, 0x04)]

def kernarg : Memory := fun byte => (argumentBytes.lookup byte).getD 0

def dispatch (queries : ℕ) : Dispatch :=
  { groups := ⟨2, (queries + 127) / 128, 1⟩, groupSize := ⟨256, 1, 1⟩, kernargBase := 4194304, kernarg }

def memory : Memory := fun byte =>
  if 4194304 ≤ byte ∧ byte < 4194304 + 168 then kernarg (byte - 4194304) else 0

theorem outside {byte : ℕ} (low : byte < 4194304) : memory byte = 0 := by
  unfold memory
  exact ite_eq_right (by omega)

/-- The input whose numbers are all 0. -/
def input (share : Sharing) (queries keys : ℕ) : Input share queries keys 1 where
  q _ _ _ _ := 0
  k _ _ _ _ := 0
  v _ _ _ _ := 0
  scale_softmax := 11863283 / 134217728
  softcap := 0
  alibi_slopes := none
  window_size_left := -1
  window_size_right := -1

variable (queries : ℕ) {share : Sharing} {rows keys : ℕ} {divide : Bool}

theorem strides_eq : stride (dispatch queries) 40 = 262144 ∧ stride (dispatch queries) 44 = 131072 ∧ stride (dispatch queries) 48 = 128 ∧
    stride (dispatch queries) 52 = 262144 ∧ stride (dispatch queries) 56 = 131072 ∧ stride (dispatch queries) 60 = 128 ∧
    stride (dispatch queries) 64 = 262144 ∧ stride (dispatch queries) 68 = 131072 ∧ stride (dispatch queries) 72 = 128 ∧
    stride (dispatch queries) 76 = 262144 ∧ stride (dispatch queries) 80 = 131072 ∧ stride (dispatch queries) 84 = 128 ∧
    stride (dispatch queries) 128 = 2048 ∧ stride (dispatch queries) 132 = 1024 := by
  simp only [stride, show (dispatch queries).kernarg = kernarg from rfl]
  decide +kernel

theorem pointers_eq : pointer (dispatch queries) 0 = 1048576 ∧ pointer (dispatch queries) 8 = 1048576 ∧ pointer (dispatch queries) 16 = 1048576 ∧
    pointer (dispatch queries) 24 = 3145728 ∧ pointer (dispatch queries) 32 = 2097152 := by
  simp only [pointer, show (dispatch queries).kernarg = kernarg from rfl]
  decide +kernel

theorem q_cell (b i h d : ℤ) : cell (dispatch queries) 0 40 44 48 b i h d = 1048576 + (b * 262144 + h * 131072 + i * 128 + d) * 2 := by
  obtain ⟨s1, s2, s3, -⟩ := strides_eq queries
  rw [cell, s1, s2, s3, (pointers_eq queries).1]
  rfl

theorem k_cell (b i h d : ℤ) : cell (dispatch queries) 8 52 56 60 b i h d = 1048576 + (b * 262144 + h * 131072 + i * 128 + d) * 2 := by
  obtain ⟨-, -, -, s1, s2, s3, -⟩ := strides_eq queries
  rw [cell, s1, s2, s3, (pointers_eq queries).2.1]
  rfl

theorem v_cell (b i h d : ℤ) : cell (dispatch queries) 16 64 68 72 b i h d = 1048576 + (b * 262144 + h * 131072 + i * 128 + d) * 2 := by
  obtain ⟨-, -, -, -, -, -, s1, s2, s3, -⟩ := strides_eq queries
  rw [cell, s1, s2, s3, (pointers_eq queries).2.2.1]
  rfl

theorem o_cell (b i h d : ℤ) : cell (dispatch queries) 32 76 80 84 b i h d = 2097152 + (b * 262144 + h * 131072 + i * 128 + d) * 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, s1, s2, s3, -⟩ := strides_eq queries
  rw [cell, s1, s2, s3, (pointers_eq queries).2.2.2.2]
  rfl

theorem l_cell (b h i : ℤ) : lseCell (dispatch queries) b h i = 3145728 + (b * 2048 + h * 1024 + i) * 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, s1, s2⟩ := strides_eq queries
  rw [lseCell, s1, s2, (pointers_eq queries).2.2.2.1]
  rfl

/-! ### The launch holds an input -/

theorem zero_number {address : ℤ} (low : 0 ≤ address) (high : address + 2 ≤ 4194304) :
    SrcValue.Same (𝕜 := ℝ) (deref memory (some (.pointer address (.float .bf16)))) (srcValue (0 : ℝ)) := by
  rw [srcValue_real]
  refine (same_read_float _ _ _ _).mpr ((read_float_eq floatWidth_bf16 _ _ _).mpr ⟨low, ExtReal.ofReal 0, ?_, ?_⟩)
  rotate_left
  · change ExtReal.ofReal ((0 : ℚ) : ℝ) = _
    rw [Rat.cast_zero]
  have zero : loadNat memory address.toNat 2 = 0 := by
    simp [loadNat, List.range, List.range.loop, outside (show address.toNat < 4194304 by omega),
      outside (show address.toNat + 1 < 4194304 by omega)]
  change floatValue .bf16 (loadNat memory address.toNat 2) = _
  rw [zero]
  exact (Symbolic.floatValue_ieee rfl 0 0).mpr (by decide +kernel)

theorem holds_all {first second : Layout.Expr} {rest : List Layout.Expr}
    (h : ∀ e ∈ first :: second :: rest, Truthy (dense share queries keys divide) (dispatch queries) memory e) :
    SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (allOf first (second :: rest))) (srcValue true) := by
  obtain ⟨⟨x, value, nonzero⟩, y, value', nonzero'⟩ := truthy_and.mp (truthy_allOf.mpr h)
  obtain ⟨a, ea, ia⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨b, eb, ib⟩ := Option.bind_eq_some_iff.mp value'
  rw [srcValue_bool]
  simp only [allOf, eval, ea, eb, ia, ib, Option.bind_eq_bind, Option.bind_some, nonzero, nonzero', ite_false, ite_true,
    ne_eq, not_false_eq_true, Option.pure_def, same_int_iff]

theorem equal {name : String} {k : ℤ} (bound : bindingOf (dense share queries keys divide) name = some (.compileTime k)) :
    Truthy (dense share queries keys divide) (dispatch queries) memory (.eq (.var name) (.lit k)) := by
  refine ⟨1, ?_, by decide⟩
  simp [eval, const_var bound, intOp, SrcValue.toInt]

theorem positive {name : String} {k : ℤ} (bound : bindingOf (dense share queries keys divide) name = some (.compileTime k)) (above : 0 < k) :
    Truthy (dense share queries keys divide) (dispatch queries) memory (.lt (.lit 0) (.var name)) :=
  (truthy_lt (x := 0) rfl (by rw [eval]; exact const_var bound)).mpr above

theorem small {heads : ℕ} (two : heads ≤ 2) (few : rows ≤ 1024) {oz oh om : ℕ} (z : stride (dispatch queries) oz = 262144) (h : stride (dispatch queries) oh = 131072)
    (m : stride (dispatch queries) om = 128) : Small (dispatch queries) heads 1 rows oz oh om := by
  rw [Small, z, h, m]
  norm_num
  omega

seal memory dispatch eval in
theorem addresses : SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory
    (allOf (.lt (.var "Q") (.pow (.lit 2) (.lit 48))) (["K", "V", "LSE", "Out"].map fun name =>
      .lt (.var name) (.pow (.lit 2) (.lit 48))))) (srcValue true) := by
  obtain ⟨q, k, v, l, o⟩ := pointers_eq queries
  have each {name : String} {offset : ℕ} {type : SrcType}
      (given : bindingOf (dense share queries keys divide) name = some (.kernarg offset (.pointer type)))
      (low : pointer (dispatch queries) offset < 2 ^ 48) := (below_48 (memory := memory) given).mpr low
  refine holds_all (queries := queries) ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨each (name := "Q") rfl (by rw [q]; norm_num), each (name := "K") rfl (by rw [k]; norm_num),
    each (name := "V") rfl (by rw [v]; norm_num), each (name := "LSE") rfl (by rw [l]; norm_num),
    each (name := "Out") rfl (by rw [o]; norm_num)⟩

theorem grid_vars (queries : ℕ) :
    srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) "gridDim.x" = some (.int 2) ∧
    srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) "gridDim.y" =
      some (.int ((queries + 127) / 128 : ℕ)) ∧
    srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) "gridDim.z" = some (.int 1) :=
  ⟨rfl, rfl, rfl⟩

seal memory dispatch eval in
set_option maxHeartbeats 1600000 in
theorem holds (someQueries : 0 < queries) (fewQueries : queries ≤ 1024) (someKeys : 0 < keys) (fewKeys : keys ≤ 1024) :
    LaunchHolds ℝ (spec (𝕜 := ℝ) 1 share.keyHeads share.group 128 queries keys) (bindingOf (dense share queries keys divide)) (dispatch queries) ()
      (input share queries keys) memory := by
  refine ⟨(pre_expected _ _ _ _ _ _ _).mpr ?_, ?_⟩
  · norm_num [input]
    omega
  have signs := strides_eq queries
  have low := pointers_eq queries
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun _ none => nomatch none⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rintro ⟨b, i, h, d, ⟨⟩⟩
    have place := eval_place (build := dense share queries keys divide) (L := dispatch queries) (memory := memory) (tensor := "Q") (z := "stride_qz") (h := "stride_qh")
      (m := "stride_qm") (d := "stride_qk") rfl rfl rfl rfl rfl b i h d
    have two := lt_of_lt_of_eq h.isLt share.heads
    have there := zero_number (address := cell (dispatch queries) 0 40 44 48 b i h d) (by rw [q_cell queries]; omega)
      (by rw [q_cell queries]; omega)
    rw [← place] at there
    exact there
  · rintro ⟨b, i, h, d, ⟨⟩⟩
    have place := eval_place (build := dense share queries keys divide) (L := dispatch queries) (memory := memory) (tensor := "K") (z := "stride_kz") (h := "stride_kh")
      (m := "stride_kn") (d := "stride_kk") rfl rfl rfl rfl rfl b i h d
    have two := lt_of_lt_of_le h.isLt share.keyHeads_le
    have there := zero_number (address := cell (dispatch queries) 8 52 56 60 b i h d) (by rw [k_cell queries]; omega)
      (by rw [k_cell queries]; omega)
    rw [← place] at there
    exact there
  · rintro ⟨b, i, h, d, ⟨⟩⟩
    have place := eval_place (build := dense share queries keys divide) (L := dispatch queries) (memory := memory) (tensor := "V") (z := "stride_vz") (h := "stride_vh")
      (m := "stride_vk") (d := "stride_vn") rfl rfl rfl rfl rfl b i h d
    have two := lt_of_lt_of_le h.isLt share.keyHeads_le
    have there := zero_number (address := cell (dispatch queries) 16 64 68 72 b i h d) (by rw [v_cell queries]; omega)
      (by rw [v_cell queries]; omega)
    rw [← place] at there
    exact there
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "SM_SCALE")) (srcValue (11863283 / 134217728 : ℝ))
    rw [eval, srcVar, show bindingOf (dense share queries keys divide) "SM_SCALE" = some (.compileTimeReal (11863283 / 134217728)) from rfl, srcValue_real,
      same_real_iff]
    norm_num
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.lit 0))
      (srcValue (0 : ℝ))
    rw [srcValue_real, eval]
    simp [SrcValue.Same]
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "USE_ALIBI")) (srcValue false)
    rw [srcValue_bool, eval, const_var (k := 0) rfl, same_int_iff]
    rfl
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "WINDOW_SIZE_LEFT")) (srcValue (-1 : ℤ))
    rw [srcValue_int, eval, const_var (k := -1) rfl, same_int_iff]
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "WINDOW_SIZE_RIGHT")) (srcValue (-1 : ℤ))
    rw [srcValue_int, eval, const_var (k := -1) rfl, same_int_iff]
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "HQ")) (srcValue (share.keyHeads * share.group : ℕ))
    rw [srcValue_nat, eval, const_var (k := 2) rfl, same_int_iff, share.heads]
    rfl
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "HK")) (srcValue share.keyHeads)
    rw [srcValue_nat, eval, const_var (k := share.keyHeads) rfl, same_int_iff]
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "ACTUAL_BLOCK_DMODEL_QK")) (srcValue (128 : ℕ))
    rw [srcValue_nat, eval, const_var (k := 128) rfl, same_int_iff]
    rfl
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "ACTUAL_BLOCK_DMODEL_V")) (srcValue (128 : ℕ))
    rw [srcValue_nat, eval, const_var (k := 128) rfl, same_int_iff]
    rfl
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "MAX_SEQLENS_Q")) (srcValue queries)
    rw [srcValue_nat, eval, const_var (k := queries) rfl, same_int_iff]
  · rintro ⟨⟩
    change SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.var "MAX_SEQLENS_K")) (srcValue keys)
    rw [srcValue_nat, eval, const_var (k := keys) rfl, same_int_iff]
  · rintro ⟨axis, ⟨⟩⟩
    have grid {name : String} {e : Layout.Expr} {k : ℤ} (left : srcVar (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) name = some (.int k))
        (right : eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory e = some (.int k)) :
        SrcValue.Same (eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) memory (.eq (.var name) e)) (srcValue true) := by
      rw [srcValue_bool]
      simp [eval, left, right, intOp, SrcValue.toInt, SrcValue.Same]
    fin_cases axis
    · exact grid (name := "gridDim.x") (e := .var "HQ") (k := 2) (grid_vars queries).1 (by rw [eval]; exact const_var rfl)
    · exact grid (name := "gridDim.y") (k := ((queries + 127) / 128 : ℕ)) (grid_vars queries).2.1 (eval_tiles share queries keys divide)
    · exact grid (name := "gridDim.z") (e := .lit (1 : ℕ)) (k := 1) (grid_vars queries).2.2 (by rw [eval]; rfl)
  · rintro ⟨⟩
    refine holds_all (queries := queries) (share := share) (keys := keys) (divide := divide) (first := .eq (.var "IS_CAUSAL") (.lit 0)) (second := .eq (.var "USE_SLIDING_WINDOW") (.lit 0))
      (rest := ["IS_VARLEN", "IS_FP8", "USE_BIAS", "ENABLE_DROPOUT", "RETURN_SCORES"].map fun name =>
        .eq (.var name) (.lit 0)) ?_
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨equal _ rfl, equal _ rfl, equal _ rfl, equal _ rfl, equal _ rfl, equal _ rfl, equal _ rfl⟩
  · rintro ⟨⟩
    refine holds_all (queries := queries) (share := share) (keys := keys) (divide := divide) (first := .lt (.lit 0) (.var "MAX_SEQLENS_K")) (second := .lt (.lit 0) (.var "HK")) (rest := []) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨positive queries rfl (by exact_mod_cast someKeys), positive queries (k := share.keyHeads) rfl (by cases share <;> decide)⟩
  · rintro ⟨⟩
    refine holds_all (queries := queries) (share := share) (keys := keys) (divide := divide) (first := .le (.lit 0) (.var "stride_qz")) (second := .le (.lit 0) (.var "stride_qh"))
      (rest := ["stride_qm", "stride_kz", "stride_kh", "stride_kn", "stride_vz", "stride_vh", "stride_vk",
        "stride_oz", "stride_oh", "stride_om", "stride_lse_z", "stride_lse_h"].map fun name => .le (.lit 0) (.var name)) ?_
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (nonneg_stride rfl).mpr (by simp only [strides_eq queries]; norm_num)
  · rintro ⟨⟩
    refine holds_all (queries := queries) (keys := keys) (divide := divide)
      (first := .lt (sizeExpr 1 queries 128 "HQ" "stride_qz" "stride_qh" "stride_qm") (.pow (.lit 2) (.lit 31)))
      (second := .lt (sizeExpr 1 keys 128 "HK" "stride_kz" "stride_kh" "stride_kn") (.pow (.lit 2) (.lit 31)))
      (rest := [.lt (sizeExpr 1 keys 128 "HK" "stride_vz" "stride_vh" "stride_vk") (.pow (.lit 2) (.lit 31)),
        .lt (sizeExpr 1 queries 128 "HQ" "stride_oz" "stride_oh" "stride_om") (.pow (.lit 2) (.lit 31)),
        .lt (.mul (.add (.add (.mul (.sub (.lit (1 : ℕ)) (.lit 1)) (.var "stride_lse_z")) (.mul (.sub (.var "HQ") (.lit 1))
          (.var "stride_lse_h"))) (.lit (queries : ℕ))) (.lit 4)) (.pow (.lit 2) (.lit 31))]) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := signs
    refine ⟨(small_storage rfl rfl rfl rfl).mpr (small queries (heads := 2) le_rfl fewQueries s1 s2 s3), (small_storage rfl rfl rfl rfl).mpr (small queries (heads := share.keyHeads) (by cases share <;> decide) fewKeys s4 s5 s6),
      (small_storage rfl rfl rfl rfl).mpr (small queries (heads := share.keyHeads) (by cases share <;> decide) fewKeys s7 s8 s9), (small_storage rfl rfl rfl rfl).mpr (small queries (heads := 2) le_rfl fewQueries s10 s11 s12), ?_⟩
    refine (truthy_lt (x := (1024 + queries) * 4) ?_ (eval_power (k := 31) 31 rfl)).mpr (by norm_num; omega)
    simp only [eval, int_var (name := "stride_lse_z") rfl, int_var (name := "stride_lse_h") rfl,
      const_var (name := "HQ") rfl, SrcValue.mul, SrcValue.add, SrcValue.sub, Option.bind_eq_bind,
      Option.bind_some, SrcValue.toInt, s13, s14]
    norm_num
  · exact fun _ => addresses queries

end AMDGPU.AITER.AttnFwdShared.Sample
