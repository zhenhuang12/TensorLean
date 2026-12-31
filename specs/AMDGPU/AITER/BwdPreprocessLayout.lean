import AMDGPU.AITER.BwdPreprocessSource
import AMDGPU.Lowering.Contract.Placement
import AMDGPU.Lowering.Contract.Unsupported

/-!
What the layout of `BwdPreprocess.Source.spec` says of a launch, in arithmetic: which arguments and
inputs it holds (`holds_iff`), where the host places the tensors (`placed_iff`), and what memory
must hold at exit (`exit_of`).
-/

noncomputable section

namespace AMDGPU.AITER.BwdPreprocess.Source

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Lowering.Contract

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

/-! ### The layout without notation -/

section

variable {T : Type} (B H M D : ℕ)

/-- `Out` or `DO`. -/
def rowView (name sb sh sm sd : String) (tensor : T → Tensor 𝕜 [B, H, M, D]) : TensorLayout T where
  shape := .dim B fun _ => .dim H fun _ => .dim M fun _ => .dim D fun _ => .scalar
  tensor := tensor
  var _ _ _ _ := .var name
  f_layout := some fun b h m d =>
    .add (.add (.add (.mul (.lit (b : ℕ)) (.var sb)) (.mul (.lit (h : ℕ)) (.var sh)))
      (.mul (.lit (m : ℕ)) (.var sm))) (.mul (.lit (d : ℕ)) (.var sd))
  buffer := some name

def deltaView : TensorLayout (Outcome Unit (Inputs 𝕜 B H M D) (Tensor 𝕜 [B, H, M])) where
  shape := .dim B fun _ => .dim H fun _ => .dim M fun _ => .scalar
  tensor outcome := outcome.output
  tolerance := some (.scaled (9 / 2 ^ 24) (1 / 2 ^ 142))
  scale := some fun outcome b h m => ∑ d, |outcome.input.Out b h m d * outcome.input.DO b h m d|
  var _ _ _ := .var "Delta"
  f_layout := some fun b h m => .add (.add (.mul (.lit (b : ℕ)) (.var "stride_delta_b"))
    (.mul (.lit (h : ℕ)) (.var "stride_delta_h"))) (.mul (.lit (m : ℕ)) (.var "stride_delta_m"))
  buffer := some "Delta"

/-- An argument that is a size. -/
def sizeView (size : ℕ) (name : String) : TensorLayout T :=
  { shape := .scalar, tensor := fun _ => size, var := .var name, f_layout := none }

/-- A condition of the host. -/
def holdView (condition : Layout.Expr) : TensorLayout T :=
  { shape := .scalar, tensor := fun _ => true, var := condition, f_layout := none }

def gridView : TensorLayout T where
  shape := .dim 3 fun _ => .scalar
  tensor _ _ := true
  var := Layout.Expr.ofExtents
    (.eq (.var "gridDim.x")
      (.div (.sub (.add (.var "max_seqlen_q") (.var "PRE_BLOCK")) (.lit 1)) (.var "PRE_BLOCK")))
    (.eq (.var "gridDim.y") (.lit B)) (.eq (.var "gridDim.z") (.lit H))
  f_layout := none

def nonneg (name : String) : Layout.Expr := .le (.lit 0) (.var name)

def stridesHold : Layout.Expr :=
  .and (nonneg "stride_ob") (.and (nonneg "stride_oh") (.and (nonneg "stride_om")
    (.and (nonneg "stride_dob") (.and (nonneg "stride_doh") (.and (nonneg "stride_dom")
      (.and (nonneg "stride_delta_b") (nonneg "stride_delta_h")))))))

def last (size : ℕ) (stride : String) : Layout.Expr := .mul (.sub (.lit size) (.lit 1)) (.var stride)

def below (place : Layout.Expr) (bits : ℤ) : Layout.Expr := .lt place (.pow (.lit 2) (.lit bits))

/-- The end of a row tensor's last element in bytes. -/
def rowEnd (sb sh sm : String) : Layout.Expr :=
  .mul (.add (.add (.add (last B sb) (last H sh)) (last M sm)) (.lit D)) (.lit 2)

def deltaEnd : Layout.Expr :=
  .mul (.add (.add (last B "stride_delta_b") (last H "stride_delta_h")) (.lit M)) (.lit 4)

def storageHolds : Layout.Expr :=
  .and (below (rowEnd B H M D "stride_ob" "stride_oh" "stride_om") 31)
    (.and (below (rowEnd B H M D "stride_dob" "stride_doh" "stride_dom") 31)
      (below (deltaEnd B H M) 31))

def pointersHold : Layout.Expr :=
  .and (below (.var "Out") 48) (.and (below (.var "DO") 48) (below (.var "Delta") 48))

def plain : Layout Unit (Inputs 𝕜 B H M D) (Tensor 𝕜 [B, H, M]) where
  inputs := [
    rowView B H M D "Out" "stride_ob" "stride_oh" "stride_om" "stride_od" fun launch => launch.2.Out,
    rowView B H M D "DO" "stride_dob" "stride_doh" "stride_dom" "stride_dod" fun launch => launch.2.DO,
    sizeView M "max_seqlen_q", sizeView D "HEAD_DIM_V", gridView B H, holdView stridesHold,
    holdView (storageHolds B H M D), holdView pointersHold]
  outputs := [deltaView B H M D]

theorem layout_eq : (spec (𝕜 := 𝕜) B H M D).Layout = some (plain B H M D) := rfl

end

/-! ### Arguments -/

/-- The index of row `(b, h, m)` for the three strides at `offset`. -/
def rowIndex (L : Lowering.Dispatch) (offset : ℕ) (b h m : ℤ) : ℤ :=
  b * signedArgument L offset + h * signedArgument L (offset + 4) + m * signedArgument L (offset + 8)

def deltaIndexOf (L : Lowering.Dispatch) (b h m : ℤ) : ℤ :=
  b * signedArgument L 48 + h * signedArgument L 52 + m

/-- Element `d` of a row of `Out` (0, 24) or `DO` (8, 36). -/
def rowPlace (L : Lowering.Dispatch) (pointer strides : ℕ) (b h m d : ℤ) : ℤ :=
  address L pointer + 2 * (rowIndex L strides b h m + d)

def deltaPlace (L : Lowering.Dispatch) (b h m : ℤ) : ℤ := address L 16 + 4 * deltaIndexOf L b h m

/-- What the size, grid and `holds` entries say. -/
structure Host (L : Lowering.Dispatch) (sizes : Sizes) : Prop where
  queries : signedArgument L 56 = sizes.queries
  headDim : sizes.headDim = 128
  rows : L.groups.x = (sizes.queries + 63) / 64
  batch : L.groups.y = sizes.batch
  heads : L.groups.z = sizes.heads
  strides : 0 ≤ signedArgument L 24 ∧ 0 ≤ signedArgument L 28 ∧ 0 ≤ signedArgument L 32 ∧
    0 ≤ signedArgument L 36 ∧ 0 ≤ signedArgument L 40 ∧ 0 ≤ signedArgument L 44 ∧
    0 ≤ signedArgument L 48 ∧ 0 ≤ signedArgument L 52
  storage : (rowIndex L 24 (sizes.batch - 1) (sizes.heads - 1) (sizes.queries - 1) + 128) * 2 < 2 ^ 31 ∧
    (rowIndex L 36 (sizes.batch - 1) (sizes.heads - 1) (sizes.queries - 1) + 128) * 2 < 2 ^ 31 ∧
    (deltaIndexOf L (sizes.batch - 1) (sizes.heads - 1) sizes.queries) * 4 < 2 ^ 31
  pointers : address L 0 < 2 ^ 48 ∧ address L 8 < 2 ^ 48 ∧ address L 16 < 2 ^ 48

/-! ### Values of expressions -/

section

variable {L : Lowering.Dispatch} {memory : Memory}

abbrev value (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (L : Lowering.Dispatch) (memory : Memory)
    (e : Layout.Expr) : Option (SrcValue 𝕜) := eval (.ofVars vars) L memory e

theorem pointer_value {name : String} {offset : ℕ} {type : SrcType}
    (bound : Binding.ofVars vars name = some (.kernarg offset (.pointer type))) :
    value 𝕜 L memory (.var name) = some (.pointer (address L offset) type) := by
  simp only [value, eval, srcVar, bound, load_pointer, loadNat_address]

theorem integer_value {name : String} {offset : ℕ}
    (bound : Binding.ofVars vars name = some (.kernarg offset (.int .w32 true))) :
    value 𝕜 L memory (.var name) = some (.int (signedArgument L offset)) := by
  simp only [value, eval, srcVar, bound, load_int, loadInt_word, signedArgument]

theorem constant_value {name : String} {k : ℤ}
    (bound : Binding.ofVars vars name = some (.compileTime k)) :
    value 𝕜 L memory (.var name) = some (.int k) := by
  simp only [value, eval, srcVar, bound]

open Classical in
/-- A condition with a value, true when `P`. -/
def Truth (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (L : Lowering.Dispatch) (memory : Memory)
    (e : Layout.Expr) (P : Prop) : Prop := value 𝕜 L memory e = some (.int (if P then 1 else 0))

theorem Truth.holds {e : Layout.Expr} {P : Prop} (truth : Truth 𝕜 L memory e P) :
    SrcValue.Same (value 𝕜 L memory e) (some (.int 1)) ↔ P := by
  rw [truth, same_int_iff]
  split <;> simp [*]

theorem Truth.and {a b : Layout.Expr} {P Q : Prop} (first : Truth 𝕜 L memory a P)
    (second : Truth 𝕜 L memory b Q) : Truth 𝕜 L memory (.and a b) (P ∧ Q) := by
  simp only [Truth, value] at *
  simp only [eval, first, second, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt]
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

theorem truth_nonneg {name : String} {offset : ℕ}
    (bound : Binding.ofVars vars name = some (.kernarg offset (.int .w32 true))) :
    Truth 𝕜 L memory (nonneg name) (0 ≤ signedArgument L offset) := by
  have := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) bound
  simp only [Truth, value, nonneg, eval] at *
  by_cases p : 0 ≤ signedArgument L offset <;> simp [this, compareOp, intOp, SrcValue.toInt, p]

theorem truth_below {e : Layout.Expr} {v : SrcValue 𝕜} {k bits : ℤ} (low : 0 ≤ bits)
    (known : value 𝕜 L memory e = some v) (number : v.toInt = some k) :
    Truth 𝕜 L memory (below e bits) (k < 2 ^ bits.toNat) := by
  simp only [Truth, value, below, eval] at *
  rcases v with n | _ | ⟨n, type⟩ | _
  · obtain rfl : n = k := Option.some.inj number
    by_cases p : n < 2 ^ bits.toNat <;> simp [known, compareOp, intOp, SrcValue.toInt, low, p]
  · exact nomatch number
  · obtain rfl : n = k := Option.some.inj number
    by_cases p : n < 2 ^ bits.toNat <;> simp [known, compareOp, intOp, SrcValue.toInt, low, p]
  · exact nomatch number

theorem last_value {size : ℕ} {name : String} {offset : ℕ}
    (bound : Binding.ofVars vars name = some (.kernarg offset (.int .w32 true))) :
    value 𝕜 L memory (last size name) = some (.int ((size - 1) * signedArgument L offset)) := by
  have := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) bound
  simp only [value, last] at *
  simp only [eval] at this
  simp only [eval, this, Option.bind_eq_bind, Option.bind_some, SrcValue.sub, SrcValue.mul]

theorem rowEnd_value {B H M D : ℕ} {sb sh sm : String} {offset : ℕ}
    (boundB : Binding.ofVars vars sb = some (.kernarg offset (.int .w32 true)))
    (boundH : Binding.ofVars vars sh = some (.kernarg (offset + 4) (.int .w32 true)))
    (boundM : Binding.ofVars vars sm = some (.kernarg (offset + 8) (.int .w32 true))) :
    value 𝕜 L memory (rowEnd B H M D sb sh sm) =
      some (.int ((rowIndex L offset (B - 1) (H - 1) (M - 1) + D) * 2)) := by
  have b := last_value (𝕜 := 𝕜) (L := L) (memory := memory) (size := B) boundB
  have h := last_value (𝕜 := 𝕜) (L := L) (memory := memory) (size := H) boundH
  have m := last_value (𝕜 := 𝕜) (L := L) (memory := memory) (size := M) boundM
  simp only [value, rowEnd] at *
  simp only [eval, b, h, m, Option.bind_eq_bind, Option.bind_some, SrcValue.add, SrcValue.mul,
    rowIndex]

theorem deltaEnd_value {B H M : ℕ} : value 𝕜 L memory (deltaEnd B H M) =
    some (.int (deltaIndexOf L (B - 1) (H - 1) M * 4)) := by
  have b := last_value (𝕜 := 𝕜) (L := L) (memory := memory) (size := B) (name := "stride_delta_b")
    (offset := 48) (by decide)
  have h := last_value (𝕜 := 𝕜) (L := L) (memory := memory) (size := H) (name := "stride_delta_h")
    (offset := 52) (by decide)
  simp only [value, deltaEnd] at *
  simp only [eval, b, h, Option.bind_eq_bind, Option.bind_some, SrcValue.add, SrcValue.mul,
    deltaIndexOf]

theorem row_value {T : Type} {B H M D : ℕ} {name sb sh sm sd : String} {pointer offset : ℕ}
    {tensor : T → Tensor 𝕜 [B, H, M, D]}
    (bound : Binding.ofVars vars name = some (.kernarg pointer (.pointer (.float .bf16))))
    (boundB : Binding.ofVars vars sb = some (.kernarg offset (.int .w32 true)))
    (boundH : Binding.ofVars vars sh = some (.kernarg (offset + 4) (.int .w32 true)))
    (boundM : Binding.ofVars vars sm = some (.kernarg (offset + 8) (.int .w32 true)))
    (boundD : Binding.ofVars vars sd = some (.compileTime 1)) (b : Fin B) (h : Fin H) (m : Fin M)
    (d : Fin D) :
    value 𝕜 L memory (elementExpr (rowView B H M D name sb sh sm sd tensor) ⟨b, h, m, d, ()⟩) =
      some (.pointer (rowPlace L pointer offset b h m d) (.float .bf16)) := by
  have p := pointer_value (𝕜 := 𝕜) (L := L) (memory := memory) bound
  have b' := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) boundB
  have h' := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) boundH
  have m' := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) boundM
  have d' := constant_value (𝕜 := 𝕜) (L := L) (memory := memory) boundD
  simp only [value, eval] at p b' h' m' d'
  simp only [value, elementExpr, rowView, entry, eval, p, b', h', m', d', Option.bind_eq_bind,
    Option.bind_some, SrcValue.add, SrcValue.mul, SrcType.width?, floatWidth_bf16, Option.map_some,
    bytes_w16, rowPlace, rowIndex, mul_one, Nat.cast_ofNat, mul_comm (2 : ℤ)]

theorem delta_value {B H M D : ℕ} (b : Fin B) (h : Fin H) (m : Fin M) :
    value 𝕜 L memory (elementExpr (deltaView (𝕜 := 𝕜) B H M D) ⟨b, h, m, ()⟩) =
      some (.pointer (deltaPlace L b h m) (.float .fp32)) := by
  have p := pointer_value (𝕜 := 𝕜) (L := L) (memory := memory) (name := "Delta") (offset := 16)
    (type := .float .fp32) (by decide)
  have b' := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) (name := "stride_delta_b")
    (offset := 48) (by decide)
  have h' := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) (name := "stride_delta_h")
    (offset := 52) (by decide)
  have m' := constant_value (𝕜 := 𝕜) (L := L) (memory := memory) (name := "stride_delta_m")
    (k := 1) (by decide)
  simp only [value, eval] at p b' h' m'
  simp only [value, elementExpr, deltaView, entry, eval, p, b', h', m', Option.bind_eq_bind,
    Option.bind_some, SrcValue.add, SrcValue.mul, SrcType.width?, floatWidth_fp32, Option.map_some,
    bytes_w32, deltaPlace, deltaIndexOf, mul_one, Nat.cast_ofNat, mul_comm (4 : ℤ)]

/-! ### What a launch holds -/

theorem lower_cons {T : Type} (view : TensorLayout T) (views : List (TensorLayout T)) (values : T) :
    lower (𝕜 := 𝕜) (.ofVars vars) L (view :: views) values memory ↔
      lower (𝕜 := 𝕜) (.ofVars vars) L [view] values memory ∧
        lower (𝕜 := 𝕜) (.ofVars vars) L views values memory := by
  simp only [lower, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]

theorem row_holds {T : Type} {B H M D : ℕ} {name sb sh sm sd : String} {pointer offset : ℕ}
    {tensor : T → Tensor 𝕜 [B, H, M, D]}
    (bound : Binding.ofVars vars name = some (.kernarg pointer (.pointer (.float .bf16))))
    (boundB : Binding.ofVars vars sb = some (.kernarg offset (.int .w32 true)))
    (boundH : Binding.ofVars vars sh = some (.kernarg (offset + 4) (.int .w32 true)))
    (boundM : Binding.ofVars vars sm = some (.kernarg (offset + 8) (.int .w32 true)))
    (boundD : Binding.ofVars vars sd = some (.compileTime 1)) (values : T) :
    lower (𝕜 := 𝕜) (.ofVars vars) L [rowView B H M D name sb sh sm sd tensor] values memory ↔
      ∀ (b : Fin B) (h : Fin H) (m : Fin M) (d : Fin D),
        Lowering.read memory (rowPlace L pointer offset b h m d) (.float .bf16) =
          some (.real (.ofReal (tensor values b h m d))) := by
  have place := row_value (𝕜 := 𝕜) (L := L) (memory := memory) (tensor := tensor) bound boundB boundH
    boundM boundD
  simp only [lower, List.mem_singleton, forall_eq]
  change (∀ i : Index (.dim B fun _ => .dim H fun _ => .dim M fun _ => .dim D fun _ => .scalar),
    SrcValue.Same (if absent 𝕜 (entry (.dim B fun _ => .dim H fun _ => .dim M fun _ => .dim D
        fun _ => .scalar) (tensor values) i) then none
      else deref memory (value 𝕜 L memory (elementExpr (rowView B H M D name sb sh sm sd tensor) i)))
    (srcValue (entry (.dim B fun _ => .dim H fun _ => .dim M fun _ => .dim D
        fun _ => .scalar) (tensor values) i))) ↔ _
  simp only [forall_index_dim, forall_index_scalar, place, deref, entry, absent_real, srcValue_real,
    Bool.false_eq_true, ite_false, same_read_float]

theorem size_holds {T : Type} {size : ℕ} {name : String} {k : ℤ} (values : T)
    (known : value 𝕜 L memory (.var name) = some (.int k)) :
    lower (𝕜 := 𝕜) (.ofVars vars) L [sizeView size name] values memory ↔ k = size := by
  simp only [lower, List.mem_singleton, forall_eq]
  change (∀ i : Unit, SrcValue.Same (value 𝕜 L memory (.var name)) (srcValue size)) ↔ _
  rw [known, srcValue_nat]
  simp only [same_int_iff, forall_const]

theorem hold_holds {T : Type} {condition : Layout.Expr} {P : Prop} (values : T)
    (truth : Truth 𝕜 L memory condition P) :
    lower (𝕜 := 𝕜) (.ofVars vars) L [holdView condition] values memory ↔ P := by
  simp only [lower, List.mem_singleton, forall_eq]
  change (∀ i : Unit, SrcValue.Same (value 𝕜 L memory condition) (srcValue true)) ↔ _
  rw [srcValue_bool, forall_const]
  exact truth.holds

theorem grid_holds {T : Type} {B H : ℕ} (values : T) :
    lower (𝕜 := 𝕜) (.ofVars vars) L [gridView B H] values memory ↔
      (L.groups.x : ℤ) = (signedArgument L 56 + 63).tdiv 64 ∧ L.groups.y = B ∧ L.groups.z = H := by
  have m := integer_value (𝕜 := 𝕜) (L := L) (memory := memory) (name := "max_seqlen_q")
    (offset := 56) (by decide)
  have p := constant_value (𝕜 := 𝕜) (L := L) (memory := memory) (name := "PRE_BLOCK") (k := 64)
    (by decide)
  have dim (name : String) (axis : Axis)
      (bound : Binding.ofVars vars name = some (.dispatch (.groups axis))) :
      srcVar (𝕜 := 𝕜) (.ofVars vars) L name = some (.int (L.groups.along axis)) := by
    simp only [srcVar, bound, Dispatch.value]
  simp only [value, eval] at m p
  simp only [lower, List.mem_singleton, forall_eq]
  change (∀ i : Index (.dim 3 fun _ => .scalar), SrcValue.Same (value 𝕜 L memory
    (entry _ (gridView (T := T) B H).var i)) (srcValue true)) ↔ _
  simp only [forall_index_dim, forall_index_scalar, Fin.forall_fin_succ, srcValue_bool, ite_true]
  constructor
  · rintro ⟨x, y, z, -⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [gridView, entry, Layout.Expr.ofExtents, value, eval, m, p, dim "gridDim.x" .x (by decide),
        intOp, SrcValue.toInt, SrcValue.add, SrcValue.sub, same_int_iff, Extent.along,
        show signedArgument L 56 + 64 - 1 = signedArgument L 56 + 63 by ring] using x
    · have y : SrcValue.Same (value 𝕜 L memory (.eq (.var "gridDim.y") (.lit B))) (some (.int 1)) := y
      simpa [value, eval, dim "gridDim.y" .y (by decide), intOp, SrcValue.toInt, same_int_iff,
        Extent.along] using y
    · have z : SrcValue.Same (value 𝕜 L memory (.eq (.var "gridDim.z") (.lit H))) (some (.int 1)) := z
      simpa [value, eval, dim "gridDim.z" .z (by decide), intOp, SrcValue.toInt, same_int_iff,
        Extent.along] using z
  · rintro ⟨x, y, z⟩
    refine ⟨?_, ?_, ?_, fun i => i.elim0⟩
    · simpa [gridView, entry, Layout.Expr.ofExtents, value, eval, m, p, dim "gridDim.x" .x (by decide),
        intOp, SrcValue.toInt, SrcValue.add, SrcValue.sub, same_int_iff, Extent.along,
        show signedArgument L 56 + 64 - 1 = signedArgument L 56 + 63 by ring] using x
    · change SrcValue.Same (value 𝕜 L memory (.eq (.var "gridDim.y") (.lit B))) (some (.int 1))
      simpa [value, eval, dim "gridDim.y" .y (by decide), intOp, SrcValue.toInt, same_int_iff,
        Extent.along] using y
    · change SrcValue.Same (value 𝕜 L memory (.eq (.var "gridDim.z") (.lit H))) (some (.int 1))
      simpa [value, eval, dim "gridDim.z" .z (by decide), intOp, SrcValue.toInt, same_int_iff,
        Extent.along] using z

theorem holds_iff {L : Lowering.Dispatch} {before : Memory} {sizes : Sizes} {state : Unit}
    {input : Inputs 𝕜 sizes.batch sizes.heads sizes.queries sizes.headDim} :
    (memSpec 𝕜).Holds 𝕜 L before sizes state input ↔
      ((∀ b h m d, |input.Out b h m d| ≤ sigmaRange) ∧ ∀ b h m d, |input.DO b h m d| ≤ sigmaRange) ∧
      (∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries) (d : Fin sizes.headDim),
        Lowering.read before (rowPlace L 0 24 b h m d) (.float .bf16) =
          some (.real (.ofReal (input.Out b h m d)))) ∧
      (∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries) (d : Fin sizes.headDim),
        Lowering.read before (rowPlace L 8 36 b h m d) (.float .bf16) =
          some (.real (.ofReal (input.DO b h m d)))) ∧
      Host L sizes := by
  obtain ⟨B, H, M, D⟩ := sizes
  change _ ∧ lower (𝕜 := 𝕜) (.ofVars vars) L (plain (𝕜 := 𝕜) B H M D).inputs (state, input) before ↔ _
  refine and_congr Iff.rfl ?_
  have strides : Truth 𝕜 L before stridesHold _ :=
    .and (truth_nonneg (offset := 24) (by decide)) (.and (truth_nonneg (offset := 28) (by decide))
      (.and (truth_nonneg (offset := 32) (by decide)) (.and (truth_nonneg (offset := 36) (by decide))
        (.and (truth_nonneg (offset := 40) (by decide)) (.and (truth_nonneg (offset := 44) (by decide))
          (.and (truth_nonneg (offset := 48) (by decide)) (truth_nonneg (offset := 52) (by decide))))))))
  have storage : Truth 𝕜 L before (storageHolds B H M D) _ :=
    .and (truth_below (by decide) (rowEnd_value (sb := "stride_ob") (sh := "stride_oh")
        (sm := "stride_om") (offset := 24) (by decide) (by decide) (by decide)) rfl)
      (.and (truth_below (by decide) (rowEnd_value (sb := "stride_dob") (sh := "stride_doh")
          (sm := "stride_dom") (offset := 36) (by decide) (by decide) (by decide)) rfl)
        (truth_below (by decide) deltaEnd_value rfl))
  have pointer (name : String) (offset : ℕ) (type : SrcType)
      (bound : Binding.ofVars vars name = some (.kernarg offset (.pointer type))) :
      Truth 𝕜 L before (below (.var name) 48) _ :=
    truth_below (by decide) (pointer_value bound) rfl
  have pointers : Truth 𝕜 L before pointersHold _ :=
    .and (pointer "Out" 0 (.float .bf16) (by decide)) (.and (pointer "DO" 8 (.float .bf16) (by decide))
      (pointer "Delta" 16 (.float .fp32) (by decide)))
  have queries := integer_value (𝕜 := 𝕜) (L := L) (memory := before) (name := "max_seqlen_q")
    (offset := 56) (by decide)
  have headDim := constant_value (𝕜 := 𝕜) (L := L) (memory := before) (name := "HEAD_DIM_V")
    (k := 128) (by decide)
  simp only [plain]
  rw [lower_cons]; nth_rw 2 [lower_cons]; nth_rw 3 [lower_cons]; nth_rw 4 [lower_cons]
  nth_rw 5 [lower_cons]; nth_rw 6 [lower_cons]; nth_rw 7 [lower_cons]
  rw [row_holds (pointer := 0) (offset := 24) (by decide) (by decide) (by decide) (by decide) (by decide),
    row_holds (pointer := 8) (offset := 36) (by decide) (by decide) (by decide) (by decide) (by decide),
    size_holds _ queries, size_holds _ headDim, grid_holds, hold_holds _ strides,
    hold_holds _ storage, hold_holds _ pointers]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨m, d, ⟨x, y, z⟩, s, t, p⟩
    obtain rfl : D = 128 := by omega
    rw [m, Int.tdiv_eq_ediv_of_nonneg (by omega)] at x
    exact ⟨m, rfl, by simp only; omega, y, z, s, t, by simpa using p⟩
  · rintro ⟨m, d, x, y, z, s, t, p⟩
    obtain rfl : D = 128 := d
    simp only at m x
    refine ⟨m, rfl, ⟨?_, y, z⟩, s, t, by simpa using p⟩
    rw [m, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

/-! ### Where the tensors are -/

/-- An expression loads no value. -/
def loadsNothing : Layout.Expr → Bool
  | .var _ | .lit _ => true
  | .get _ _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b | .ne a b
  | .pow a b | .and a b | .or a b => loadsNothing a && loadsNothing b
  | .as _ a | .not a => loadsNothing a
  | .ite a b c => loadsNothing a && loadsNothing b && loadsNothing c

theorem cellsRead_nil {e : Layout.Expr} (nothing : loadsNothing e = true) :
    cellsRead (𝕜 := 𝕜) (.ofVars vars) L memory e = [] := by
  induction e with
  | var _ | lit _ => rfl
  | get _ _ => exact nomatch nothing
  | as _ a one | not a one => exact one nothing
  | add a b one two | sub a b one two | mul a b one two | div a b one two | mod a b one two
  | lt a b one two | le a b one two | eq a b one two | ne a b one two | pow a b one two =>
    simp only [loadsNothing, Bool.and_eq_true] at nothing
    simp only [cellsRead, one nothing.1, two nothing.2, List.append_nil]
  | and a b one two | or a b one two =>
    simp only [loadsNothing, Bool.and_eq_true] at nothing
    simp only [cellsRead, one nothing.1, two nothing.2, List.nil_append, ite_self]
    split <;> rfl
  | ite c a b first one two =>
    simp only [loadsNothing, Bool.and_eq_true] at nothing
    simp only [cellsRead, first nothing.1.1, one nothing.1.2, two nothing.2, List.nil_append, ite_self]
    split <;> first | rfl | (split <;> rfl)

theorem no_reads {T : Type} {view : TensorLayout T}
    (nothing : ∀ i, loadsNothing (elementExpr view i) = true) (a : ℤ) (w : Width) :
    ¬ReadCell 𝕜 (.ofVars vars) L memory view a w := by
  rintro ⟨i, cell⟩
  rw [cellsRead_nil (nothing i)] at cell
  exact nomatch cell

theorem no_buffer_at {T : Type} {view : TensorLayout T} (raw : view.allocated = none)
    (unsized : ∀ name, view.buffer = some name → bufferDims 𝕜 (.ofVars vars) L name = none)
    (c : List ℤ) (a : ℤ) (w : Width) : ¬BufferCellAt 𝕜 (.ofVars vars) L view c a w := by
  rintro (⟨name, _, _, _, named, _, _, sizes, _⟩ | ⟨_, _, _, _, given, _⟩)
  · rw [unsized name named] at sizes
    exact nomatch sizes
  · simp [allocation, raw] at given

/-- No shape of a tensor is an argument, so no padding is claimed. -/
theorem unsized {name : String} (known : name ∈ ["Out", "DO", "Delta"]) :
    bufferDims 𝕜 (.ofVars vars) L name = none := by
  have rank : ((List.range 8).takeWhile fun k =>
      (Binding.ofVars vars (name ++ "." ++ "shape" ++ "[" ++ toString k ++ "]")).isSome).length = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> decide
  simp only [bufferDims, rank, ite_true]

/-- A view that is an argument or a condition touches no memory. -/
theorem silent {T : Type} {view : TensorLayout T} (unplaced : view.f_layout = none)
    (unnamed : view.buffer = none) (raw : view.allocated = none)
    (nothing : ∀ i, loadsNothing (elementExpr view i) = true) (a : ℤ) (w : Width) :
    ¬Occupies 𝕜 (.ofVars vars) L memory view a w ∧ ¬ReadCell 𝕜 (.ofVars vars) L memory view a w := by
  refine ⟨?_, no_reads nothing a w⟩
  rintro (⟨i, placed, _⟩ | ⟨c, cell⟩)
  · simp [unplaced] at placed
  · exact no_buffer_at raw (fun _ named => by simp [unnamed] at named) c a w cell

theorem cell_iff {T : Type} {view : TensorLayout T} {i : Index view.shape} {p : ℤ} {type : SrcType}
    {width : Width} (placed : view.f_layout.isSome) (stored : type.width? = some width)
    (place : value 𝕜 L memory (elementExpr view i) = some (.pointer p type)) (a : ℤ) (w : Width) :
    CellAt 𝕜 (.ofVars vars) L memory view i a w ↔ a = p ∧ w = width := by
  simp only [value] at place
  simp only [CellAt, place]
  constructor
  · rintro ⟨-, target, same, given⟩
    simp only [Option.some.injEq, SrcValue.pointer.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, Option.some.inj (given.symm.trans stored)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨placed, _, rfl, stored⟩

theorem row_occupies {T : Type} {B H M D : ℕ} {name sb sh sm sd : String} {pointer offset : ℕ}
    {tensor : T → Tensor 𝕜 [B, H, M, D]} (known : name ∈ ["Out", "DO", "Delta"])
    (bound : Binding.ofVars vars name = some (.kernarg pointer (.pointer (.float .bf16))))
    (boundB : Binding.ofVars vars sb = some (.kernarg offset (.int .w32 true)))
    (boundH : Binding.ofVars vars sh = some (.kernarg (offset + 4) (.int .w32 true)))
    (boundM : Binding.ofVars vars sm = some (.kernarg (offset + 8) (.int .w32 true)))
    (boundD : Binding.ofVars vars sd = some (.compileTime 1)) (a : ℤ) (w : Width) :
    Occupies 𝕜 (.ofVars vars) L memory (rowView B H M D name sb sh sm sd tensor) a w ↔
      ∃ (b : Fin B) (h : Fin H) (m : Fin M) (d : Fin D),
        a = rowPlace L pointer offset b h m d ∧ w = .w16 := by
  have cell (b : Fin B) (h : Fin H) (m : Fin M) (d : Fin D) := cell_iff (𝕜 := 𝕜) (L := L) (memory := memory)
    (view := rowView B H M D name sb sh sm sd tensor) (i := ⟨b, h, m, d, ()⟩) rfl rfl
    (row_value bound boundB boundH boundM boundD b h m d) a w
  constructor
  · rintro (⟨⟨b, h, m, d, ⟨⟩⟩, held⟩ | ⟨c, held⟩)
    · exact ⟨b, h, m, d, (cell b h m d).mp held⟩
    · exact absurd held (no_buffer_at rfl (fun _ named => Option.some.inj named ▸ unsized known) c a w)
  · rintro ⟨b, h, m, d, held⟩
    exact .inl ⟨⟨b, h, m, d, ()⟩, (cell b h m d).mpr held⟩

theorem delta_cell {B H M D : ℕ} (b : Fin B) (h : Fin H) (m : Fin M) (a : ℤ) (w : Width) :
    CellAt 𝕜 (.ofVars vars) L memory (deltaView (𝕜 := 𝕜) B H M D) ⟨b, h, m, ()⟩ a w ↔
      a = deltaPlace L b h m ∧ w = .w32 :=
  cell_iff (view := deltaView (𝕜 := 𝕜) B H M D) rfl rfl (delta_value b h m) a w

theorem delta_buffer {B H M D : ℕ} (c : List ℤ) (a : ℤ) (w : Width) :
    ¬BufferCellAt 𝕜 (.ofVars vars) L (deltaView (𝕜 := 𝕜) B H M D) c a w :=
  no_buffer_at rfl (fun _ named => Option.some.inj named ▸ unsized (by decide)) c a w

theorem delta_occupies {B H M D : ℕ} (a : ℤ) (w : Width) :
    Occupies 𝕜 (.ofVars vars) L memory (deltaView (𝕜 := 𝕜) B H M D) a w ↔
      ∃ (b : Fin B) (h : Fin H) (m : Fin M), a = deltaPlace L b h m ∧ w = .w32 := by
  constructor
  · rintro (⟨⟨b, h, m, ⟨⟩⟩, held⟩ | ⟨c, held⟩)
    · exact ⟨b, h, m, (delta_cell b h m a w).mp held⟩
    · exact absurd held (delta_buffer c a w)
  · rintro ⟨b, h, m, held⟩
    exact .inl ⟨⟨b, h, m, ()⟩, (delta_cell b h m a w).mpr held⟩

/-- What an input entry occupies, and that none is found through memory. -/
theorem input_cells {B H M D : ℕ} (view) (member : view ∈ (plain (𝕜 := 𝕜) B H M D).inputs) (a : ℤ)
    (w : Width) : ¬ReadCell 𝕜 (.ofVars vars) L memory view a w ∧
      (Occupies 𝕜 (.ofVars vars) L memory view a w → ∃ (b : Fin B) (h : Fin H) (m : Fin M) (d : Fin D),
        (a = rowPlace L 0 24 b h m d ∨ a = rowPlace L 8 36 b h m d) ∧ w = .w16) := by
  have quiet {view : TensorLayout (Unit × Inputs 𝕜 B H M D)} (unplaced : view.f_layout = none)
      (unnamed : view.buffer = none) (raw : view.allocated = none)
      (nothing : ∀ i, loadsNothing (elementExpr view i) = true) {P : Prop} :
      ¬ReadCell 𝕜 (.ofVars vars) L memory view a w ∧
        (Occupies 𝕜 (.ofVars vars) L memory view a w → P) :=
    ⟨(silent unplaced unnamed raw nothing a w).2,
      fun held => absurd held (silent unplaced unnamed raw nothing a w).1⟩
  simp only [plain, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨no_reads (by rintro ⟨_, _, _, _, _⟩; rfl) a w, fun held => ?_⟩
    obtain ⟨b, h, m, d, place, stored⟩ := (row_occupies (pointer := 0) (offset := 24) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) a w).mp held
    exact ⟨b, h, m, d, .inl place, stored⟩
  · refine ⟨no_reads (by rintro ⟨_, _, _, _, _⟩; rfl) a w, fun held => ?_⟩
    obtain ⟨b, h, m, d, place, stored⟩ := (row_occupies (pointer := 8) (offset := 36) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) a w).mp held
    exact ⟨b, h, m, d, .inr place, stored⟩
  · exact quiet rfl rfl rfl fun _ => rfl
  · exact quiet rfl rfl rfl fun _ => rfl
  · refine quiet rfl rfl rfl ?_
    rintro ⟨axis, _⟩
    fin_cases axis <;> rfl
  · exact quiet rfl rfl rfl fun _ => rfl
  · exact quiet rfl rfl rfl fun _ => rfl
  · exact quiet rfl rfl rfl fun _ => rfl

/-- The host's placement of the three tensors. -/
structure Places (L : Lowering.Dispatch) (sizes : Sizes) (abi : Abi) : Prop where
  rows : ∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries) (d : Fin sizes.headDim),
    Addressable (rowPlace L 0 24 b h m d) .w16 ∧ Addressable (rowPlace L 8 36 b h m d) .w16
  delta : ∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries),
    Addressable (deltaPlace L b h m) .w32
  apartRows : ∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries)
    (b' : Fin sizes.batch) (h' : Fin sizes.heads) (m' : Fin sizes.queries) (d : Fin sizes.headDim),
    Apart (deltaPlace L b h m) .w32 (rowPlace L 0 24 b' h' m' d) .w16 ∧
      Apart (deltaPlace L b h m) .w32 (rowPlace L 8 36 b' h' m' d) .w16
  apartDelta : ∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries)
    (b' : Fin sizes.batch) (h' : Fin sizes.heads) (m' : Fin sizes.queries),
    ¬(b = b' ∧ h = h' ∧ m = m') → Apart (deltaPlace L b h m) .w32 (deltaPlace L b' h' m') .w32
  apartKernarg : ∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries),
    ∀ k < abi.kernargBytes, Apart (deltaPlace L b h m) .w32 (L.kernargBase + (k : ℕ)) .w8

theorem placed_iff {sizes : Sizes} {abi : Abi} : Placed 𝕜 (.ofVars vars) L memory
    (plain (𝕜 := 𝕜) sizes.batch sizes.heads sizes.queries sizes.headDim) abi {} ↔ Places L sizes abi := by
  obtain ⟨B, H, M, D⟩ := sizes
  have out := row_occupies (𝕜 := 𝕜) (L := L) (memory := memory) (B := B) (H := H) (M := M) (D := D)
    (tensor := fun launch : Unit × Inputs 𝕜 B H M D => launch.2.Out) (name := "Out")
    (sb := "stride_ob") (sh := "stride_oh") (sm := "stride_om") (sd := "stride_od") (pointer := 0)
    (offset := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dOut := row_occupies (𝕜 := 𝕜) (L := L) (memory := memory) (B := B) (H := H) (M := M) (D := D)
    (tensor := fun launch : Unit × Inputs 𝕜 B H M D => launch.2.DO) (name := "DO")
    (sb := "stride_dob") (sh := "stride_doh") (sm := "stride_dom") (sd := "stride_dod") (pointer := 8)
    (offset := 36) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have delta := delta_occupies (𝕜 := 𝕜) (L := L) (memory := memory) (B := B) (H := H) (M := M) (D := D)
  have only {P : TensorLayout (Outcome Unit (Inputs 𝕜 B H M D) (Tensor 𝕜 [B, H, M])) → Prop}
      (holds : P (deltaView B H M D)) : ∀ view ∈ (plain (𝕜 := 𝕜) B H M D).outputs, P view := by
    intro view member
    obtain rfl := List.mem_singleton.mp member
    exact holds
  have unread (a : ℤ) (w : Width) :
      ¬ReadCell 𝕜 (.ofVars vars) L memory (deltaView (𝕜 := 𝕜) B H M D) a w :=
    no_reads (by rintro ⟨_, _, _, _⟩; rfl) a w
  constructor
  · intro placed
    refine ⟨fun b h m d => ⟨?_, ?_⟩, fun b h m => ?_, fun b h m b' h' m' d => ⟨?_, ?_⟩,
      fun b h m b' h' m' different => ?_, fun b h m k small => ?_⟩
    · exact placed.inputs _ (.head _) _ _ (.inl ((out _ _).mpr ⟨b, h, m, d, rfl, rfl⟩))
    · exact placed.inputs _ (.tail _ (.head _)) _ _ (.inl ((dOut _ _).mpr ⟨b, h, m, d, rfl, rfl⟩))
    · exact placed.outputs _ (.head _) _ _ (.inl ((delta _ _).mpr ⟨b, h, m, rfl, rfl⟩))
    · exact placed.apartInputs 0 0 _ _ rfl rfl (by simp [StateViews.Shared]) _ _ _ _
        ((delta _ _).mpr ⟨b, h, m, rfl, rfl⟩) ((out _ _).mpr ⟨b', h', m', d, rfl, rfl⟩)
    · exact placed.apartInputs 0 1 _ _ rfl rfl (by simp [StateViews.Shared]) _ _ _ _
        ((delta _ _).mpr ⟨b, h, m, rfl, rfl⟩) ((dOut _ _).mpr ⟨b', h', m', d, rfl, rfl⟩)
    · refine placed.apartElements 0 0 (deltaView B H M D) (deltaView B H M D) rfl rfl ⟨b, h, m, ()⟩
        ⟨b', h', m', ()⟩ _ _ _ _ ((delta_cell b h m _ _).mpr ⟨rfl, rfl⟩)
        ((delta_cell b' h' m' _ _).mpr ⟨rfl, rfl⟩) fun _ same => different ?_
      have ints := congrArg (Index.toInts (shape := .dim B fun _ => .dim H fun _ => .dim M
        fun _ => .scalar)) (eq_of_heq same)
      simp only [Index.toInts, List.cons.injEq, Nat.cast_inj, and_true] at ints
      exact ⟨Fin.ext ints.1, Fin.ext ints.2.1, Fin.ext ints.2.2⟩
    · exact placed.apartKernarg _ (.head _) _ _ _ _ ((delta _ _).mpr ⟨b, h, m, rfl, rfl⟩)
        ⟨rfl, k, small, rfl⟩
  · rintro ⟨rows, space, apartRows, apartDelta, apartKernarg⟩
    refine ⟨fun view member a w held => ?_, only ?_, ?_, ?_, only (only fun different =>
      absurd rfl different), only fun c _ a _ w cell => absurd cell (delta_buffer c a w), only ?_,
      only ?_⟩
    · obtain ⟨quiet, cells⟩ := input_cells view member a w
      obtain ⟨b, h, m, d, place | place, rfl⟩ := cells (held.resolve_right quiet)
      · exact place ▸ (rows b h m d).1
      · exact place ▸ (rows b h m d).2
    · intro a w held
      obtain ⟨b, h, m, rfl, rfl⟩ := (delta a w).mp (held.resolve_right (unread a w))
      exact space b h m
    · intro k j output input foundOut foundIn _ a w b v one two
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? foundOut)
      obtain ⟨b, h, m, rfl, rfl⟩ := (delta a w).mp one
      obtain ⟨b', h', m', d, place | place, rfl⟩ :=
        (input_cells input (List.mem_of_getElem? foundIn) _ v).2 two
      · exact place ▸ (apartRows b h m b' h' m' d).1
      · exact place ▸ (apartRows b h m b' h' m' d).2
    · intro k l one two foundOne foundTwo i j a w b v cellOne cellTwo different
      rcases k with _ | k <;> rcases l with _ | l <;> cases foundOne <;> cases foundTwo
      obtain ⟨b, h, m, ⟨⟩⟩ := i
      obtain ⟨b', h', m', ⟨⟩⟩ := j
      obtain ⟨rfl, rfl⟩ := (delta_cell b h m _ _).mp cellOne
      obtain ⟨rfl, rfl⟩ := (delta_cell b' h' m' _ _).mp cellTwo
      exact apartDelta b h m b' h' m' fun ⟨x, y, z⟩ => different rfl (by subst x y z; rfl)
    · rintro a w b v - (⟨input, member, held⟩ | ⟨other, member, held⟩)
      · exact absurd held (input_cells input member b v).1
      · obtain rfl := List.mem_singleton.mp member
        exact absurd held (unread b v)
    · rintro a w b v held ⟨rfl, k, small, rfl⟩
      obtain ⟨b, h, m, rfl, rfl⟩ := (delta a w).mp held
      exact apartKernarg b h m k small

/-! ### Memory at exit -/

theorem scaled_of {ι : Type} [Fintype ι] {stored exact scale : ι → Option (SrcValue 𝕜)}
    {format : ι → Option FloatFormat} {tol floor : ℚ}
    (close : ∀ i, ∃ a b s : 𝕜, stored i = some (.real (.ofReal a)) ∧
      exact i = some (.real (.ofReal b)) ∧ scale i = some (.real (.ofReal s)) ∧
      |a - b| ≤ (tol : 𝕜) * |s| + (floor : 𝕜)) :
    ToleranceHolds (some (.scaled tol floor)) stored exact scale format := by
  constructor <;> intro i <;> obtain ⟨a, b, s, first, second, third, bound⟩ := close i
  · simp [first, second, SrcValue.toReal?, toReal?_ofReal]
  · simpa [first, second, third, SrcValue.toReal?, toReal?_ofReal] using bound

/-- Results within the tolerance meet the specification. -/
theorem exit_of {after : Memory} {sizes : Sizes} {state : Unit}
    {input : Inputs 𝕜 sizes.batch sizes.heads sizes.queries sizes.headDim}
    (right : ∀ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries), ∃ result : 𝕜,
      Lowering.read after (deltaPlace L b h m) (.float .fp32) = some (.real (.ofReal result)) ∧
      |result - ∑ d, input.Out b h m d * input.DO b h m d| ≤
        ((9 / 2 ^ 24 : ℚ) : 𝕜) * |(∑ d, |input.Out b h m d * input.DO b h m d| : 𝕜)| +
          ((1 / 2 ^ 142 : ℚ) : 𝕜)) :
    ExitHolds 𝕜 (spec sizes.batch sizes.heads sizes.queries sizes.headDim) (.ofVars vars) L state input
      after := by
  obtain ⟨B, H, M, D⟩ := sizes
  change lower (𝕜 := 𝕜) (.ofVars vars) L [deltaView (𝕜 := 𝕜) B H M D] ⟨state, input, state,
    fun b h m => ∑ d, input.Out b h m d * input.DO b h m d⟩ after
  have stored (b : Fin B) (h : Fin H) (m : Fin M) :
      storedValue (𝕜 := 𝕜) (.ofVars vars) L after (deltaView (𝕜 := 𝕜) B H M D) ⟨b, h, m, ()⟩ =
        Lowering.read after (deltaPlace L b h m) (.float .fp32) := by
    change deref after (value 𝕜 L after (elementExpr (deltaView (𝕜 := 𝕜) B H M D) ⟨b, h, m, ()⟩)) = _
    rw [delta_value]
    rfl
  simp only [lower, List.mem_singleton, forall_eq]
  refine scaled_of ?_
  rintro ⟨b, h, m, ⟨⟩⟩
  obtain ⟨result, held, close⟩ := right b h m
  exact ⟨result, _, _, (stored b h m).trans held, srcValue_real _, srcValue_real _, close⟩

end

end AMDGPU.AITER.BwdPreprocess.Source
