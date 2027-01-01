import AMDGPU.AITER.AttnFwdCausal
import AMDGPU.AITER.AttnFwdBuildsProof
import AMDGPU.AITER.AttnFwdSplitProof
import AMDGPU.Lowering.LoweredSimp

/-!
A launch of a causal build is one of the dense build with the same arguments. The two bindings differ only in
`IS_CAUSAL`, which two entries of the layout read: the right end of the window and the flags of the build.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd.Causal

open Spec Spec.Numerics AMDGPU.Lowering

theorem bound_expected : BoundExpected := by
  intro build
  refine ⟨rfl, fun name other => ?_⟩
  have same (entries : List (String × SrcVar)) :
      (entries.map fun entry => if entry.1 = "IS_CAUSAL" then (entry.1, .compileTime 1) else entry).lookup name =
        entries.lookup name := by
    induction entries with
    | nil => rfl
    | cons entry entries ih =>
      rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]
      by_cases causal : entry.1 = "IS_CAUSAL"
      · have different : (name == entry.1) = false := by simpa [causal] using other
        rw [ite_eq_left causal]
        simp only [different]
      · simp [causal]
  have elements : (vars build).flatMap elementVars = build.vars.flatMap elementVars := rfl
  unfold Binding.ofVars
  simp only [List.lookup_append, elements]
  rw [vars, same build.vars]

/-! ### Expressions without the mask -/

/-- The expression reads neither memory nor `IS_CAUSAL`. -/
def spares : Layout.Expr → Bool
  | .var name => name != "IS_CAUSAL"
  | .lit _ => true
  | .get _ _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b | .ne a b | .pow a b
  | .and a b | .or a b => spares a && spares b
  | .as _ p | .not p => spares p
  | .ite c a b => spares c && (spares a && spares b)

section

variable {S S' : Binding} (agree : ∀ name, name ≠ "IS_CAUSAL" → S name = S' name) {L : Dispatch} {memory : Memory}

include agree

theorem eval_same (e : Layout.Expr) (spared : spares e = true) :
    eval (𝕜 := ℝ) S L memory e = eval (𝕜 := ℝ) S' L memory e := by
  induction e <;> simp only [spares, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true] at spared <;>
    simp_all [eval, srcVar]

theorem cell_same {T : Type} {view : TensorLayout T} {i : Index view.shape}
    (spared : spares (elementExpr view i) = true) (a : ℤ) (w : Width) :
    CellAt ℝ S L memory view i a w ↔ CellAt ℝ S' L memory view i a w := by
  unfold CellAt
  rw [eval_same agree _ spared]

omit agree in
theorem reads_nothing (e : Layout.Expr) (spared : spares e = true) : cellsRead (𝕜 := ℝ) S L memory e = [] := by
  induction e <;> simp only [spares, Bool.and_eq_true, Bool.false_eq_true] at spared <;>
    simp_all [cellsRead] <;> (repeat' split) <;> simp_all

/-- What a view says of the launch. -/
def ViewHolds (S : Binding) (L : Dispatch) (memory : Memory) {T : Type} (values : T) (view : TensorLayout T) : Prop :=
  haveI := view.hasSpecEntryType
  ToleranceHolds view.tolerance
    (fun i => if absent ℝ (entry _ (view.tensor values) i) then none
      else storedValue (𝕜 := ℝ) S L memory view i)
    (fun i => srcValue (𝕜 := ℝ) (entry _ (view.tensor values) i))
    (fun i => view.scale.bind fun scale => srcValue (entry _ (scale values) i))
    (storedFormat S L ℝ memory view)

theorem view_same {T : Type} {values : T} {view : TensorLayout T} (spared : ∀ i, spares (elementExpr view i) = true) :
    ViewHolds S L memory values view ↔ ViewHolds S' L memory values view := by
  have value : storedValue (𝕜 := ℝ) S L memory view = storedValue (𝕜 := ℝ) S' L memory view := by
    funext i
    unfold storedValue
    rw [eval_same agree _ (spared i)]
  have format : storedFormat S L ℝ memory view = storedFormat S' L ℝ memory view := by
    funext i
    unfold storedFormat
    rw [eval_same agree _ (spared i)]
  unfold ViewHolds
  rw [value, format]

end

/-! ### The layouts -/

section

variable {B Hk G D Lq Lk : ℕ}

def layout (B Hk G D Lq Lk : ℕ) : Layout Unit (Inputs ℝ B Hk G D Lq Lk) (Outputs ℝ B (Hk * G) D Lq) :=
  (spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout.get rfl

def denseLayout (B Hk G D Lq Lk : ℕ) :
    Layout Unit (Inputs ℝ B Hk G D Lq Lk) (AttnFwd.Outputs ℝ B (Hk * G) D Lq) :=
  (AttnFwd.spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout.get rfl

variable (build : Build) {L : Dispatch} {memory : Memory}

/-- The bindings of the two builds. -/
abbrev masked : Binding := .ofVars (vars build)
abbrev dense : Binding := .ofVars build.vars

theorem agree : ∀ name, name ≠ "IS_CAUSAL" → masked build name = dense build name := (bound_expected build).2

/-- The variable that a view names as its buffer has no shape in either binding, and the view allocates nothing. -/
def Unbuffered {T : Type} (view : TensorLayout T) : Prop :=
  view.allocated = none ∧ ∀ name, view.buffer = some name → ∀ S ∈ [masked build, dense build],
    (S (name ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]")).isSome = false

theorem no_buffer {T : Type} {view : TensorLayout T} (free : Unbuffered build view) {S : Binding}
    (listed : S ∈ [masked build, dense build]) (c : List ℤ) (a : ℤ) (w : Width) : ¬BufferCellAt ℝ S L view c a w := by
  rintro (⟨name, _, _, dims, named, _, _, sizes, _⟩ | ⟨_, _, _, _, given, _⟩)
  · have none : bufferDims ℝ S L name = none := by
      unfold bufferDims
      dsimp only
      rw [show List.range 8 = 0 :: (List.range 7).map (· + 1) from by decide, List.takeWhile_cons,
        free.2 name named S listed]
      rfl
    rw [none] at sizes
    cases sizes
  · simp [allocation, free.1] at given

/-- The two views have the same cells in the two launches, and no cell is read to find them. -/
def SameCells (L : Dispatch) (memory : Memory) {T T' : Type} (view : TensorLayout T) (view' : TensorLayout T') : Prop :=
  (∀ a w, Occupies ℝ (masked build) L memory view a w ↔ Occupies ℝ (dense build) L memory view' a w) ∧
    (∀ a w, ¬ReadCell ℝ (masked build) L memory view a w) ∧ ∀ a w, ¬ReadCell ℝ (dense build) L memory view' a w

theorem tensor_cells {T T' : Type} {view : TensorLayout T} {view' : TensorLayout T'} (free : Unbuffered build view)
    (free' : Unbuffered build view') (spared : ∀ i, spares (elementExpr view i) = true)
    (spared' : ∀ i, spares (elementExpr view' i) = true)
    (same : ∀ a w, (∃ i, CellAt ℝ (dense build) L memory view i a w) ↔ ∃ i, CellAt ℝ (dense build) L memory view' i a w) :
    SameCells build L memory view view' := by
  refine ⟨fun a w => ?_, ?_, ?_⟩
  · refine or_congr ((exists_congr fun i => cell_same (agree build) (spared i) a w).trans (same a w)) (exists_congr fun c => ?_)
    exact iff_of_false (no_buffer build free (by simp) c a w) (no_buffer build free' (by simp) c a w)
  · rintro a w ⟨i, member⟩
    rw [reads_nothing _ (spared i)] at member
    exact List.not_mem_nil member
  · rintro a w ⟨i, member⟩
    rw [reads_nothing _ (spared' i)] at member
    exact List.not_mem_nil member

/-- A scalar whose value depends on the mask. -/
theorem scalar_cells {T T' : Type} {view : TensorLayout T} {view' : TensorLayout T'} (free : Unbuffered build view)
    (free' : Unbuffered build view') (unplaced : view.f_layout = none) (unplaced' : view'.f_layout = none)
    (quiet : ∀ i, cellsRead (𝕜 := ℝ) (masked build) L memory (elementExpr view i) = [])
    (quiet' : ∀ i, cellsRead (𝕜 := ℝ) (dense build) L memory (elementExpr view' i) = []) :
    SameCells build L memory view view' := by
  refine ⟨fun a w => iff_of_false ?_ ?_, ?_, ?_⟩
  · rintro (⟨i, placed, _⟩ | ⟨c, cell⟩)
    · simp [unplaced] at placed
    · exact no_buffer build free (by simp) c a w cell
  · rintro (⟨i, placed, _⟩ | ⟨c, cell⟩)
    · simp [unplaced'] at placed
    · exact no_buffer build free' (by simp) c a w cell
  · rintro a w ⟨i, member⟩
    rw [quiet i] at member
    exact List.not_mem_nil member
  · rintro a w ⟨i, member⟩
    rw [quiet' i] at member
    exact List.not_mem_nil member

theorem unbuffered {T : Type} {view : TensorLayout T} (allocated : view.allocated = none)
    (masked_ : ∀ name, view.buffer = some name →
      (masked build (name ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]")).isSome = false)
    (dense_ : ∀ name, view.buffer = some name →
      (dense build (name ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]")).isSome = false) : Unbuffered build view := by
  refine ⟨allocated, fun name named S listed => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact masked_ name named
  · exact dense_ name named

/-- Closes `Unbuffered build view` for a view of the layouts. -/
macro "unbuffered_entry" : tactic =>
  `(tactic| (
    refine unbuffered _ rfl ?_ ?_ <;>
      first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; rfl)))

/-- Closes `∀ i, spares (elementExpr view i) = true` for a view that does not depend on the mask. -/
macro "spared_entry" : tactic =>
  `(tactic| first
    | exact fun _ => rfl
    | (rintro ⟨axis, ⟨⟩⟩; fin_cases axis <;> rfl))

set_option maxRecDepth 100000 in
theorem inputs_same : List.Forall₂ (fun view view' => SameCells build L memory view view')
    (layout B Hk G D Lq Lk).inputs (denseLayout B Hk G D Lq Lk).inputs := by
  repeat' refine List.Forall₂.cons ?_ ?_
  all_goals first
    | exact List.Forall₂.nil
    | exact tensor_cells build (by unbuffered_entry) (by unbuffered_entry) (by spared_entry) (by spared_entry) fun _ _ => Iff.rfl
    | exact scalar_cells build (by unbuffered_entry) (by unbuffered_entry) rfl rfl (fun _ => rfl) fun _ => rfl

/-- The outputs are at the same expressions, and only the type of the log-sum-exp differs. -/
theorem outputs_same : List.Forall₂ (fun view view' => SameCells build L memory view view')
    (layout B Hk G D Lq Lk).outputs (denseLayout B Hk G D Lq Lk).outputs := by
  refine .cons ?_ (.cons ?_ .nil)
  · exact tensor_cells build (by unbuffered_entry) (by unbuffered_entry) (by spared_entry) (by spared_entry) fun _ _ => Iff.rfl
  · exact tensor_cells build (by unbuffered_entry) (by unbuffered_entry) (by spared_entry) (by spared_entry) fun _ _ => Iff.rfl

/-! ### What a launch holds -/

/-- The input that the dense build sees: the window has no right end. -/
abbrev opened (input : Inputs ℝ B Hk G D Lq Lk) : Inputs ℝ B Hk G D Lq Lk := { input with window_size_right := -1 }

/-- The input of the causal build with the same tensors. -/
abbrev capped (input : Inputs ℝ B Hk G D Lq Lk) : Inputs ℝ B Hk G D Lq Lk := { input with window_size_right := 0 }

theorem int_holds {S : Binding} {e : Layout.Expr} {x y : ℤ} (value : eval (𝕜 := ℝ) S L memory e = some (.int x)) :
    SrcValue.Same (eval (𝕜 := ℝ) S L memory e) (srcValue y) ↔ x = y := by
  rw [value, srcValue_int, same_int_iff]

/-- The flags of the two builds hold. -/
theorem flags_hold (S : Binding) (k : ℤ) (causal : S "IS_CAUSAL" = some (.compileTime k))
    (others : ∀ name ∈ ["USE_SLIDING_WINDOW", "IS_VARLEN", "IS_FP8", "USE_BIAS", "ENABLE_DROPOUT", "RETURN_SCORES"],
      S name = some (.compileTime 0)) :
    SrcValue.Same (eval (𝕜 := ℝ) S L memory (.and (.eq (.var "IS_CAUSAL") (.lit k))
      (.and (.eq (.var "USE_SLIDING_WINDOW") (.lit 0)) (.and (.eq (.var "IS_VARLEN") (.lit 0)) (.and (.eq (.var "IS_FP8") (.lit 0)) 
      (.and (.eq (.var "USE_BIAS") (.lit 0)) (.and (.eq (.var "ENABLE_DROPOUT") (.lit 0)) (.eq (.var "RETURN_SCORES") (.lit 0))))))))) (srcValue true) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at others
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := others
  simp [eval, srcVar, causal, h1, h2, h3, h4, h5, h6, intOp, SrcValue.toInt, srcValue_bool, SrcValue.Same]

theorem lower_forall {T T' : Type} {views : List (TensorLayout T)} {views' : List (TensorLayout T')} {S S' : Binding}
    {values : T} {values' : T'}
    (each : List.Forall₂ (fun view view' => ViewHolds S L memory values view → ViewHolds S' L memory values' view') views views')
    (holds : lower (𝕜 := ℝ) S L views values memory) : lower (𝕜 := ℝ) S' L views' values' memory := by
  induction each with
  | nil => exact fun _ member => nomatch member
  | cons first _ ih =>
    exact List.forall_mem_cons.mpr ⟨first (holds _ List.mem_cons_self), ih fun view member => holds view (List.mem_cons_of_mem _ member)⟩

theorem eval_right : eval (𝕜 := ℝ) (masked build) L memory (.ite (.var "IS_CAUSAL") (.lit 0) (.var "WINDOW_SIZE_RIGHT")) =
    some (.int 0) := by
  simp [eval, srcVar, show masked build "IS_CAUSAL" = some (.compileTime 1) from rfl, SrcValue.toInt]

theorem eval_open {name : String} (given : dense build name = some (.compileTime (-1))) :
    eval (𝕜 := ℝ) (dense build) L memory (.var name) = some (.int (-1)) := by
  rw [eval, srcVar, given]

theorem right_zero {input : Inputs ℝ B Hk G D Lq Lk}
    (holds : LaunchHolds ℝ (spec B Hk G D Lq Lk) (masked build) L () input memory) : input.window_size_right = 0 := by
  have entry := holds.2 _ (List.getElem_mem (l := (layout B Hk G D Lq Lk).inputs) (n := 7) (show 7 < 20 by decide)) ()
  exact ((int_holds (eval_right build)).mp entry).symm

theorem left_open {input : Inputs ℝ B Hk G D Lq Lk}
    (holds : LaunchHolds ℝ (spec B Hk G D Lq Lk) (masked build) L () input memory) : input.window_size_left = -1 := by
  have entry := holds.2 _ (List.getElem_mem (l := (layout B Hk G D Lq Lk).inputs) (n := 6) (show 6 < 20 by decide)) ()
  have value : eval (𝕜 := ℝ) (masked build) L memory (.var "WINDOW_SIZE_LEFT") = some (.int (-1)) := rfl
  exact ((int_holds value).mp entry).symm

theorem right_open {input : Inputs ℝ B Hk G D Lq Lk}
    (holds : LaunchHolds ℝ (AttnFwd.spec B Hk G D Lq Lk) (dense build) L () input memory) : input.window_size_right = -1 := by
  have entry := holds.2 _ (List.getElem_mem (l := (denseLayout B Hk G D Lq Lk).inputs) (n := 7) (show 7 < 20 by decide)) ()
  have value : eval (𝕜 := ℝ) (dense build) L memory (.var "WINDOW_SIZE_RIGHT") = some (.int (-1)) := rfl
  exact ((int_holds value).mp entry).symm

seal eval in
set_option maxRecDepth 100000 in
theorem holds_dense {input : Inputs ℝ B Hk G D Lq Lk}
    (holds : LaunchHolds ℝ (spec B Hk G D Lq Lk) (masked build) L () input memory) :
    LaunchHolds ℝ (AttnFwd.spec B Hk G D Lq Lk) (dense build) L () (opened input) memory := by
  refine ⟨holds.1, lower_forall (views := (layout B Hk G D Lq Lk).inputs) (views' := (denseLayout B Hk G D Lq Lk).inputs) ?_ holds.2⟩
  have keep {view : TensorLayout (Unit × Inputs ℝ B Hk G D Lq Lk)} (spared : ∀ i, spares (elementExpr view i) = true)
      (same : view.tensor ((), input) = view.tensor ((), opened input)) (unscaled : view.scale = none) :
      ViewHolds (masked build) L memory ((), input) view → ViewHolds (dense build) L memory ((), opened input) view := by
    intro h
    have h := (view_same (agree build) spared).mp h
    unfold ViewHolds at h ⊢
    rw [unscaled] at h ⊢
    rw [← same]
    exact h
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (fun _ _ => (int_holds (eval_open build rfl)).mpr rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (by rintro ⟨axis, ⟨⟩⟩; fin_cases axis <;> rfl) rfl rfl) ?_
  refine .cons (fun _ _ => flags_hold (dense build) 0 rfl (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  exact .nil

seal eval in
set_option maxRecDepth 100000 in
theorem holds_masked {input : Inputs ℝ B Hk G D Lq Lk}
    (holds : LaunchHolds ℝ (AttnFwd.spec B Hk G D Lq Lk) (dense build) L () input memory) :
    LaunchHolds ℝ (spec B Hk G D Lq Lk) (masked build) L () (capped input) memory := by
  refine ⟨holds.1, lower_forall (views := (denseLayout B Hk G D Lq Lk).inputs) (views' := (layout B Hk G D Lq Lk).inputs) ?_ holds.2⟩
  have keep {view : TensorLayout (Unit × Inputs ℝ B Hk G D Lq Lk)} (spared : ∀ i, spares (elementExpr view i) = true)
      (same : view.tensor ((), input) = view.tensor ((), capped input)) (unscaled : view.scale = none) :
      ViewHolds (dense build) L memory ((), input) view → ViewHolds (masked build) L memory ((), capped input) view := by
    intro h
    have h := (view_same (agree build) spared).mpr h
    unfold ViewHolds at h ⊢
    rw [unscaled] at h ⊢
    rw [← same]
    exact h
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (fun _ _ => (int_holds (eval_right build)).mpr rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (by rintro ⟨axis, ⟨⟩⟩; fin_cases axis <;> rfl) rfl rfl) ?_
  refine .cons (fun _ _ => flags_hold (masked build) 1 rfl (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  refine .cons (keep (fun _ => rfl) rfl rfl) ?_
  exact .nil

/-! ### Placement -/

variable {abi' abi'' : Abi}

theorem found_same {T T' : Type} {R : TensorLayout T → TensorLayout T' → Prop} {views : List (TensorLayout T)}
    {views' : List (TensorLayout T')} (each : List.Forall₂ R views views') {k : ℕ} {view' : TensorLayout T'}
    (found : views'[k]? = some view') : ∃ view, views[k]? = some view ∧ R view view' := by
  induction each generalizing k with
  | nil => cases found
  | cons first _ ih =>
    cases k with
    | zero => exact ⟨_, rfl, Option.some.inj found ▸ first⟩
    | succ k => exact ih found

theorem member_same {T T' : Type} {R : TensorLayout T → TensorLayout T' → Prop} {views : List (TensorLayout T)}
    {views' : List (TensorLayout T')} (each : List.Forall₂ R views views') {view' : TensorLayout T'}
    (member : view' ∈ views') : ∃ view ∈ views, R view view' := by
  obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨view, there, same⟩ := found_same each found
  exact ⟨view, List.mem_of_getElem? there, same⟩

/-- The cells that a layout must keep apart in a launch, for the two kinds of layouts at once. -/
theorem placed_of {State In Out Out' : Type} {S S' : Binding} {layout : Layout State In Out} {layout' : Layout State In Out'}
    (inputs : List.Forall₂ (fun view view' => (∀ a w, Occupies ℝ S L memory view a w ↔ Occupies ℝ S' L memory view' a w) ∧
      ∀ a w, ¬ReadCell ℝ S' L memory view' a w) layout.inputs layout'.inputs)
    (outputs : List.Forall₂ (fun view view' => (∀ a w, Occupies ℝ S L memory view a w ↔ Occupies ℝ S' L memory view' a w) ∧
      (∀ a w, ¬ReadCell ℝ S' L memory view' a w) ∧ ∀ c a w, ¬BufferCellAt ℝ S' L view' c a w) layout.outputs layout'.outputs)
    (elements : ∀ (k l : ℕ) (one two : TensorLayout (Outcome State In Out')), layout'.outputs[k]? = some one →
      layout'.outputs[l]? = some two → ∀ i j a w b v, CellAt ℝ S' L memory one i a w → CellAt ℝ S' L memory two j b v →
      (k = l → ¬HEq i j) → Apart a w b v)
    (bytes : abi'.kernargBytes = abi''.kernargBytes)
    (placed : Placed ℝ S L memory layout abi' {}) : Placed ℝ S' L memory layout' abi'' {} where
  inputs view' member a w there := by
    obtain ⟨view, listed, same, none⟩ := member_same inputs member
    exact placed.inputs view listed a w (.inl ((same a w).mpr (there.resolve_right (none a w))))
  outputs view' member a w there := by
    obtain ⟨view, listed, same, none, -⟩ := member_same outputs member
    exact placed.outputs view listed a w (.inl ((same a w).mpr (there.resolve_right (none a w))))
  apartInputs k j _ _ foundOut foundIn free a w b v there here := by
    obtain ⟨_, out, sameOut, -⟩ := found_same outputs foundOut
    obtain ⟨_, in_, sameIn, -⟩ := found_same inputs foundIn
    exact placed.apartInputs k j _ _ out in_ free a w b v ((sameOut a w).mpr there) ((sameIn b v).mpr here)
  apartElements := elements
  apartBuffers one member _ _ _ a w _ _ there _ := by
    obtain ⟨_, -, -, -, none⟩ := member_same outputs member
    exact there.elim fun c cell => absurd cell (none c a w)
  apartPadding view member c _ a _ w cell := by
    obtain ⟨_, -, -, -, none⟩ := member_same outputs member
    exact absurd cell (none c a w)
  apartReads _ _ _ _ b v _ read := by
    rcases read with ⟨input, member, cell⟩ | ⟨out, member, cell⟩
    · obtain ⟨_, -, -, none⟩ := member_same inputs member
      exact absurd cell (none b v)
    · obtain ⟨_, -, -, none, -⟩ := member_same outputs member
      exact absurd cell (none b v)
  apartKernarg view' member a w b v there kernarg := by
    obtain ⟨view, listed, same, -⟩ := member_same outputs member
    obtain ⟨wide, k, small, at_⟩ := kernarg
    exact placed.apartKernarg view listed a w b v ((same a w).mpr there) ⟨wide, k, bytes ▸ small, at_⟩

end

/-! ### The expected statements -/

section

variable {B Hk G D Lq Lk : ℕ} (build : Build) {L : Dispatch} {memory : Memory}

theorem output_free (view : TensorLayout (Outcome Unit (Inputs ℝ B Hk G D Lq Lk) (Outputs ℝ B (Hk * G) D Lq)))
    (member : view ∈ (layout B Hk G D Lq Lk).outputs) : Unbuffered build view := by
  rcases List.mem_cons.mp member with rfl | member
  · unbuffered_entry
  · obtain rfl := List.mem_singleton.mp member
    unbuffered_entry

theorem dense_output_free (view : TensorLayout (Outcome Unit (Inputs ℝ B Hk G D Lq Lk) (AttnFwd.Outputs ℝ B (Hk * G) D Lq)))
    (member : view ∈ (denseLayout B Hk G D Lq Lk).outputs) : Unbuffered build view := by
  rcases List.mem_cons.mp member with rfl | member
  · unbuffered_entry
  · obtain rfl := List.mem_singleton.mp member
    unbuffered_entry

theorem placed_dense {privateBytes : ℕ}
    (placed : Placed ℝ (masked build) L memory (layout B Hk G D Lq Lk) { abi with privateBytes } {}) :
    Placed ℝ (dense build) L memory (denseLayout B Hk G D Lq Lk) abi {} := by
  refine placed_of (abi' := { abi with privateBytes }) (abi'' := abi) (List.Forall₂.imp (fun _ _ h => ⟨h.1, h.2.2⟩) (inputs_same build))
    (.cons ?_ (.cons ?_ .nil)) ?_ rfl placed
  · have same := (List.forall₂_cons.mp (outputs_same build (L := L) (memory := memory) (B := B) (Hk := Hk) (G := G) (D := D) (Lq := Lq) (Lk := Lk))).1
    exact ⟨same.1, same.2.2, no_buffer build (dense_output_free build _ List.mem_cons_self) (by simp)⟩
  · have same := (List.forall₂_cons.mp (List.forall₂_cons.mp (outputs_same build (L := L) (memory := memory) (B := B) (Hk := Hk) (G := G) (D := D) (Lq := Lq) (Lk := Lk))).2).1
    exact ⟨same.1, same.2.2, no_buffer build (dense_output_free build _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)⟩
  · intro k l one two foundOne foundTwo i j a w b v first second other
    have bound {k : ℕ} {view} (found : (denseLayout B Hk G D Lq Lk).outputs[k]? = some view) : k < 2 :=
      (List.getElem?_eq_some_iff.mp found).1
    have hk := bound foundOne
    have hl := bound foundTwo
    interval_cases k <;> interval_cases l <;> cases foundOne <;> cases foundTwo
    · exact placed.apartElements 0 0 ((layout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide))
        ((layout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mpr first) ((cell_same (agree build) rfl b v).mpr second) other
    · exact placed.apartElements 0 1 ((layout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide))
        ((layout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mpr first) ((cell_same (agree build) rfl b v).mpr second) other
    · exact placed.apartElements 1 0 ((layout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide))
        ((layout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mpr first) ((cell_same (agree build) rfl b v).mpr second) other
    · exact placed.apartElements 1 1 ((layout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide))
        ((layout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mpr first) ((cell_same (agree build) rfl b v).mpr second) other

theorem placed_masked {privateBytes : ℕ}
    (placed : Placed ℝ (dense build) L memory (denseLayout B Hk G D Lq Lk) abi {}) :
    Placed ℝ (masked build) L memory (layout B Hk G D Lq Lk) { abi with privateBytes } {} := by
  refine placed_of (abi' := abi) (abi'' := { abi with privateBytes }) (List.Forall₂.flip (List.Forall₂.imp (fun _ _ h => ⟨fun a w => (h.1 a w).symm, h.2.1⟩) (inputs_same build)))
    (.cons ?_ (.cons ?_ .nil)) ?_ rfl placed
  · have same := (List.forall₂_cons.mp (outputs_same build (L := L) (memory := memory) (B := B) (Hk := Hk) (G := G) (D := D) (Lq := Lq) (Lk := Lk))).1
    exact ⟨fun a w => (same.1 a w).symm, same.2.1, no_buffer build (output_free build _ List.mem_cons_self) (by simp)⟩
  · have same := (List.forall₂_cons.mp (List.forall₂_cons.mp (outputs_same build (L := L) (memory := memory) (B := B) (Hk := Hk) (G := G) (D := D) (Lq := Lq) (Lk := Lk))).2).1
    exact ⟨fun a w => (same.1 a w).symm, same.2.1, no_buffer build (output_free build _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)⟩
  · intro k l one two foundOne foundTwo i j a w b v first second other
    have bound {k : ℕ} {view} (found : (layout B Hk G D Lq Lk).outputs[k]? = some view) : k < 2 :=
      (List.getElem?_eq_some_iff.mp found).1
    have hk := bound foundOne
    have hl := bound foundTwo
    interval_cases k <;> interval_cases l <;> cases foundOne <;> cases foundTwo
    · exact placed.apartElements 0 0 ((denseLayout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide))
        ((denseLayout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mp first) ((cell_same (agree build) rfl b v).mp second) other
    · exact placed.apartElements 0 1 ((denseLayout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide))
        ((denseLayout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mp first) ((cell_same (agree build) rfl b v).mp second) other
    · exact placed.apartElements 1 0 ((denseLayout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide))
        ((denseLayout B Hk G D Lq Lk).outputs[0]'(show 0 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mp first) ((cell_same (agree build) rfl b v).mp second) other
    · exact placed.apartElements 1 1 ((denseLayout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide))
        ((denseLayout B Hk G D Lq Lk).outputs[1]'(show 1 < 2 by decide)) rfl rfl i j a w b v
        ((cell_same (agree build) rfl a w).mp first) ((cell_same (agree build) rfl b v).mp second) other

end

/-- No name that a build is specialized on is the mask's. -/
theorem divisible_other (build : Build) : ∀ entry ∈ build.divisibleBy, entry.1 ≠ "IS_CAUSAL" := by
  intro entry member
  exact (by decide : ∀ entry ∈ AttnFwd.divisibleBy, entry.1 ≠ "IS_CAUSAL") entry (List.mem_filter.mp member).1

theorem dense_expected : DenseExpected := by
  intro build privateBytes L before
  have variable_ {name : String} (other : name ≠ "IS_CAUSAL") :
      srcVar (𝕜 := ℝ) (masked build) L name = srcVar (𝕜 := ℝ) (dense build) L name := by
    rw [srcVar, srcVar, agree build name other]
  have writable : (memSpec build privateBytes ℝ).Writable ℝ L before = (build.memSpec ℝ).Writable ℝ L before := by
    funext byte
    refine propext ⟨?_, ?_⟩
    · rintro ⟨sizes, ⟨⟩, input, given, a, w, holds, same, ⟨view, member, there⟩, low, high⟩
      cases same
      obtain ⟨view', member', same⟩ := member_same (outputs_same build (L := L) (memory := before)).flip member
      exact ⟨sizes, (), opened input, _, a, w, holds_dense build holds, rfl, ⟨view', member', (same.1 a w).mp there⟩, low, high⟩
    · rintro ⟨sizes, ⟨⟩, input, given, a, w, holds, same, ⟨view, member, there⟩, low, high⟩
      cases same
      obtain ⟨view', member', same⟩ := member_same (outputs_same build (L := L) (memory := before)) member
      exact ⟨sizes, (), capped input, _, a, w, holds_masked build holds, rfl, ⟨view', member', (same.1 a w).mpr there⟩, low, high⟩
  have readable : (memSpec build privateBytes ℝ).Readable ℝ L before = (build.memSpec ℝ).Readable ℝ L before := by
    funext byte
    unfold MemSpec.Readable
    rw [writable]
    refine propext (or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩))
    · rintro ⟨sizes, ⟨⟩, input, given, a, w, holds, same, there, low, high⟩
      cases same
      rcases there with ⟨view, member, there⟩ | ⟨view, member, there⟩
      · obtain ⟨view', member', same⟩ := member_same (inputs_same build (L := L) (memory := before)).flip member
        exact ⟨sizes, (), opened input, _, a, w, holds_dense build holds, rfl,
          .inl ⟨view', member', .inl ((same.1 a w).mp (there.resolve_right (same.2.1 a w)))⟩, low, high⟩
      · obtain ⟨view', -, same⟩ := member_same (outputs_same build (L := L) (memory := before)).flip member
        exact absurd there (same.2.1 a w)
    · rintro ⟨sizes, ⟨⟩, input, given, a, w, holds, same, there, low, high⟩
      cases same
      rcases there with ⟨view, member, there⟩ | ⟨view, member, there⟩
      · obtain ⟨view', member', same⟩ := member_same (inputs_same build (L := L) (memory := before)) member
        exact ⟨sizes, (), capped input, _, a, w, holds_masked build holds, rfl,
          .inl ⟨view', member', .inl ((same.1 a w).mpr (there.resolve_right (same.2.2 a w)))⟩, low, high⟩
      · obtain ⟨view', -, same⟩ := member_same (outputs_same build (L := L) (memory := before)) member
        exact absurd there (same.2.2 a w)
  refine ⟨⟨fun held => ?_, fun held => ?_⟩, ?_, fun after => ?_⟩
  · exact {
      groupSize := held.groupSize
      legal := { held.legal with }
      divisible := fun entry member => by
        obtain ⟨value, z, found, rest⟩ := held.divisible entry member
        exact ⟨value, z, (variable_ (divisible_other build entry member)).symm.trans found, rest⟩
      kernarg := held.kernarg
      holds := by
        obtain ⟨sizes, ⟨⟩, input, holds⟩ := held.holds
        exact ⟨sizes, (), opened input, holds_dense build holds⟩
      placed := fun sizes _ input holds given same => by
        cases same
        exact placed_dense build (held.placed sizes () (capped input) (holds_masked build holds) _ rfl) }
  · exact {
      groupSize := held.groupSize
      legal := { held.legal with }
      divisible := fun entry member => by
        obtain ⟨value, z, found, rest⟩ := held.divisible entry member
        exact ⟨value, z, (variable_ (divisible_other build entry member)).trans found, rest⟩
      kernarg := held.kernarg
      holds := by
        obtain ⟨sizes, ⟨⟩, input, holds⟩ := held.holds
        exact ⟨sizes, (), capped input, holds_masked build holds⟩
      placed := fun sizes _ input holds given same => by
        cases same
        exact placed_masked build (held.placed sizes () (opened input) (holds_dense build holds) _ rfl) }
  · unfold MemSpec.access
    rw [writable, readable]
    rfl
  · unfold MemSpec.frame
    rw [writable]

theorem descriptor_expected : DescriptorExpected := ⟨rfl, rfl⟩

theorem tiled_descriptor_expected : TiledDescriptorExpected := ⟨rfl, rfl⟩

theorem supported_expected : SupportedExpected := by
  intro build privateBytes sizes
  refine check_ok rfl ?_ ?_ <;> repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  all_goals first | exact fun _ member => nomatch member | supported_entry

theorem domain_expected : DomainExpected := by
  intro B Hk G D Lq Lk input
  exact ⟨AttnFwd.domain_expected B Hk G D Lq Lk input, rfl, rfl⟩

theorem mask_expected : MaskExpected := by
  rintro build privateBytes L before sizes ⟨⟩ input holds
  have left := left_open build holds
  have right := right_zero build holds
  refine ⟨left, right, fun b i j => ?_⟩
  have left : (input.problem b).window_size_left = -1 := left
  have right : (input.problem b).window_size_right = 0 := right
  constructor
  · intro sees
    have := sees.2 (by rw [right])
    rw [right] at this
    omega
  · intro low
    refine ⟨fun wide => absurd (left ▸ wide : (0 : ℤ) ≤ -1) (by decide), fun _ => ?_⟩
    rw [right]
    omega

end AMDGPU.AITER.AttnFwd.Causal

end
