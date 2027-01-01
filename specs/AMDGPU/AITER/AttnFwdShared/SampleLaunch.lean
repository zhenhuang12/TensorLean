import AMDGPU.AITER.AttnFwdShared.Sample

/-! The host's placement of the sample launch, and with it the precondition of the contract. -/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared.Sample

open Lowering AMDGPU.AITER.AttnFwd Spec Spec.Numerics

set_option maxRecDepth 100000

variable {share : Sharing} {queries keys : ℕ} {divide : Bool}

/-- The expression reads memory. -/
def loads : Layout.Expr → Bool
  | .var _ | .lit _ => false
  | .get _ _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b | .ne a b | .pow a b
  | .and a b | .or a b => loads a || loads b
  | .as _ p | .not p => loads p
  | .ite c a b => loads c || (loads a || loads b)

theorem reads_nothing {before : Memory} (e : Layout.Expr) (none : loads e = false) :
    cellsRead (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) before e = [] := by
  induction e <;> simp only [loads, Bool.or_eq_false_iff, Bool.true_eq_false] at none <;>
    simp_all [cellsRead] <;> (repeat' split) <;> simp_all

section

variable {T : Type} {view : TensorLayout T} {before : Memory}

theorem no_reads (quiet : ∀ i, loads (elementExpr view i) = false) (a : ℤ) (w : Width) :
    ¬ReadCell ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w := by
  rintro ⟨i, member⟩
  rw [reads_nothing _ (quiet i)] at member
  exact List.not_mem_nil member

/-- The variable that a view names as its buffer has no shape in the binding. -/
def NoShape (share : Sharing) (queries keys : ℕ) (divide : Bool) (view : TensorLayout T) : Prop :=
  ∀ name, view.buffer = some name → ((bindingOf (dense share queries keys divide)) (name ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]")).isSome = false

theorem no_buffer (buffer : NoShape share queries keys divide view) (allocated : view.allocated = none) (c : List ℤ) (a : ℤ) (w : Width) :
    ¬BufferCellAt ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) view c a w := by
  rintro (⟨name, _, _, dims, named, _, _, sizes, _⟩ | ⟨_, _, _, _, given, _⟩)
  · have none : bufferDims ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) name = none := by
      unfold bufferDims
      dsimp only
      rw [show List.range 8 = 0 :: (List.range 7).map (· + 1) from by decide, List.takeWhile_cons, buffer name named]
      rfl
    rw [none] at sizes
    cases sizes
  · simp [allocation, allocated] at given

theorem scalar_free (unplaced : view.f_layout = none) (buffer : NoShape share queries keys divide view) (allocated : view.allocated = none)
    (a : ℤ) (w : Width) : ¬Occupies ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w := by
  rintro (⟨i, placed, _⟩ | ⟨c, cell⟩)
  · simp [unplaced] at placed
  · exact no_buffer buffer allocated c a w cell

/-- The cells of a tensor whose elements are at `place`. -/
theorem tensor_cells (buffer : NoShape share queries keys divide view) (allocated : view.allocated = none) {place : Index view.shape → ℤ}
    {format : FloatFormat} {width : Width} (stored : floatWidth? format = some width)
    (value : ∀ i, eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) before (elementExpr view i) = some (.pointer (place i) (.float format)))
    {a : ℤ} {w : Width} (there : Occupies ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w) : ∃ i, a = place i ∧ w = width := by
  obtain ⟨i, -, target, at_, wide⟩ | ⟨c, cell⟩ := there
  · rw [value i] at at_
    cases at_
    exact ⟨i, rfl, (Option.some.inj (wide.symm.trans stored))⟩
  · exact absurd cell (no_buffer buffer allocated c a w)

theorem cell_place {place : Index view.shape → ℤ}
    {format : FloatFormat} {width : Width} (stored : floatWidth? format = some width)
    (value : ∀ i, eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) before (elementExpr view i) = some (.pointer (place i) (.float format)))
    {i : Index view.shape} {a : ℤ} {w : Width} (there : CellAt ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view i a w) :
    a = place i ∧ w = width := by
  obtain ⟨-, target, at_, wide⟩ := there
  rw [value i] at at_
  cases at_
  exact ⟨rfl, Option.some.inj (wide.symm.trans stored)⟩

end

/-! ### The entries of the layout for one batch -/

/-- The index of an element of an input or of the output. -/
abbrev Element (heads rows : ℕ) := (_ : Fin 1) × (_ : Fin rows) × (_ : Fin heads) × (_ : Fin 128) × Unit

/-- The place of an element in a tensor of the sample that starts at `base`. -/
def place {heads rows : ℕ} (base : ℤ) (i : Element heads rows) : ℤ := base + (i.1.val * 262144 + i.2.2.1.val * 131072 + i.2.1.val * 128 + i.2.2.2.1.val) * 2

theorem place_range {heads rows : ℕ} (two : heads ≤ 2) (few : rows ≤ 1024) (base : ℤ) (i : Element heads rows) : base ≤ place base i ∧ place base i + 2 ≤ base + 524288 := by
  obtain ⟨b, r, h, d, ⟨⟩⟩ := i
  simp only [place]
  omega

theorem place_apart {heads rows : ℕ} (few : rows ≤ 1024) (base : ℤ) {i j : Element heads rows} (other : i ≠ j) : Apart (place base i) .w16 (place base j) .w16 := by
  obtain ⟨b, r, h, d, ⟨⟩⟩ := i
  obtain ⟨b', r', h', d', ⟨⟩⟩ := j
  by_contra overlap
  simp only [Apart, place, Width.bytes] at overlap
  have : r.val = r'.val ∧ h.val = h'.val ∧ d.val = d'.val := by omega
  obtain rfl := Fin.ext this.1
  obtain rfl := Fin.ext this.2.1
  obtain rfl := Fin.ext this.2.2
  obtain rfl := Subsingleton.elim b b'
  exact other rfl

abbrev LseElement (heads rows : ℕ) := (_ : Fin 1) × (_ : Fin heads) × (_ : Fin rows) × Unit

def lsePlace {heads rows : ℕ} (i : LseElement heads rows) : ℤ := 3145728 + (i.1.val * 2048 + i.2.1.val * 1024 + i.2.2.1.val) * 4

theorem lsePlace_range {heads rows : ℕ} (two : heads ≤ 2) (few : rows ≤ 1024) (i : LseElement heads rows) : 3145728 ≤ lsePlace i ∧ lsePlace i + 4 ≤ 3145728 + 8192 := by
  obtain ⟨b, h, r, ⟨⟩⟩ := i
  simp only [lsePlace]
  omega

theorem lsePlace_apart {heads rows : ℕ} (few : rows ≤ 1024) {i j : LseElement heads rows} (other : i ≠ j) : Apart (lsePlace i) .w32 (lsePlace j) .w32 := by
  obtain ⟨b, h, r, ⟨⟩⟩ := i
  obtain ⟨b', h', r', ⟨⟩⟩ := j
  by_contra overlap
  simp only [Apart, lsePlace, Width.bytes] at overlap
  have : r.val = r'.val ∧ h.val = h'.val := by omega
  obtain rfl := Fin.ext this.1
  obtain rfl := Fin.ext this.2
  obtain rfl := Subsingleton.elim b b'
  exact other rfl

/-- An input that no kernel store may touch lies in the 512 KiB from `2 ^ 20`. -/
def InputRange (share : Sharing) (queries keys : ℕ) (divide : Bool) (before : Memory) (view : TensorLayout (Unit × Input share queries keys 1)) : Prop :=
  (∀ a w, Occupies ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w → 1048576 ≤ a ∧ a + w.bytes ≤ 1572864) ∧
    ∀ a w, ¬ReadCell ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w

theorem input_ranges (fewQueries : queries ≤ 1024) (fewKeys : keys ≤ 1024) (before : Memory) : ∀ view ∈ (layout share queries keys 1).inputs, InputRange share queries keys divide before view := by
  have scalar {view : TensorLayout (Unit × Input share queries keys 1)} (unplaced : view.f_layout = none) (buffer : NoShape share queries keys divide view)
      (allocated : view.allocated = none) (quiet : ∀ i, loads (elementExpr view i) = false) : InputRange share queries keys divide before view :=
    ⟨fun a w there => absurd there (scalar_free unplaced buffer allocated a w), no_reads quiet⟩
  have tensor {view : TensorLayout (Unit × Input share queries keys 1)} (buffer : NoShape share queries keys divide view) (allocated : view.allocated = none)
      (quiet : ∀ i, loads (elementExpr view i) = false) {spot : Index view.shape → ℤ}
      (value : ∀ i, eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) before (elementExpr view i) =
        some (.pointer (spot i) (.float .bf16)))
      (range : ∀ i, 1048576 ≤ spot i ∧ spot i + 2 ≤ 1572864) : InputRange share queries keys divide before view := by
    refine ⟨fun a w there => ?_, no_reads quiet⟩
    obtain ⟨i, rfl, rfl⟩ := tensor_cells buffer allocated floatWidth_bf16 value there
    exact range i
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩⟩
  · refine tensor (by rintro _ ⟨⟩; rfl) rfl (fun _ => rfl) (spot := fun i : Element (share.keyHeads * share.group) queries => place 1048576 i) ?_ (fun i => place_range share.heads.le fewQueries _ i)
    rintro ⟨b, i, h, d, ⟨⟩⟩
    refine (eval_place (build := dense share queries keys divide) (tensor := "Q") (z := "stride_qz") (h := "stride_qh") (m := "stride_qm") (d := "stride_qk")
      rfl rfl rfl rfl rfl b i h d).trans ?_
    rw [q_cell queries]
    rfl
  · refine tensor (by rintro _ ⟨⟩; rfl) rfl (fun _ => rfl) (spot := fun i : Element share.keyHeads keys => place 1048576 i) ?_ (fun i => place_range share.keyHeads_le fewKeys _ i)
    rintro ⟨b, i, h, d, ⟨⟩⟩
    refine (eval_place (build := dense share queries keys divide) (tensor := "K") (z := "stride_kz") (h := "stride_kh") (m := "stride_kn") (d := "stride_kk")
      rfl rfl rfl rfl rfl b i h d).trans ?_
    rw [k_cell queries]
    rfl
  · refine tensor (by rintro _ ⟨⟩; rfl) rfl (fun _ => rfl) (spot := fun i : Element share.keyHeads keys => place 1048576 i) ?_ (fun i => place_range share.keyHeads_le fewKeys _ i)
    rintro ⟨b, i, h, d, ⟨⟩⟩
    refine (eval_place (build := dense share queries keys divide) (tensor := "V") (z := "stride_vz") (h := "stride_vh") (m := "stride_vk") (d := "stride_vn")
      rfl rfl rfl rfl rfl b i h d).trans ?_
    rw [v_cell queries]
    rfl
  · repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    all_goals first
      | exact fun _ member => nomatch member
      | exact scalar rfl (by first | (rintro _ ⟨⟩; done) | (rintro _ ⟨⟩; rfl)) rfl fun _ => rfl
      | (refine scalar rfl (by rintro _ ⟨⟩) rfl ?_
         rintro ⟨axis, ⟨⟩⟩
         fin_cases axis <;> rfl)

def output (share : Sharing) (queries keys : ℕ) : TensorLayout (Outcome Unit (Input share queries keys 1) (Outputs ℝ 1 (share.keyHeads * share.group) 128 queries)) := (layout share queries keys 1).outputs[0]'(show 0 < 2 by decide)
def logSum (share : Sharing) (queries keys : ℕ) : TensorLayout (Outcome Unit (Input share queries keys 1) (Outputs ℝ 1 (share.keyHeads * share.group) 128 queries)) := (layout share queries keys 1).outputs[1]'(show 1 < 2 by decide)

theorem output_value (before : Memory) (i : Element (share.keyHeads * share.group) queries) : eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) before (elementExpr (output share queries keys) i) =
    some (.pointer (place 2097152 i) (.float .bf16)) := by
  obtain ⟨b, i, h, d, ⟨⟩⟩ := i
  refine (eval_place (build := dense share queries keys divide) (tensor := "Out") (z := "stride_oz") (h := "stride_oh") (m := "stride_om") (d := "stride_on")
    rfl rfl rfl rfl rfl b i h d).trans ?_
  rw [o_cell queries]
  rfl

theorem logSum_value (before : Memory) (i : LseElement (share.keyHeads * share.group) queries) : eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) (dispatch queries) before (elementExpr (logSum share queries keys) i) =
    some (.pointer (lsePlace i) (.float .fp32)) := by
  obtain ⟨b, h, i, ⟨⟩⟩ := i
  refine (eval_lse (build := dense share queries keys divide) b h i).trans ?_
  rw [l_cell queries]
  rfl

theorem output_cells {before : Memory} {a : ℤ} {w : Width} (there : Occupies ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before (output share queries keys) a w) :
    ∃ i : Element (share.keyHeads * share.group) queries, a = place 2097152 i ∧ w = .w16 :=
  tensor_cells (view := output share queries keys) (by rintro _ ⟨⟩; rfl) rfl floatWidth_bf16 (output_value before) there

theorem logSum_cells {before : Memory} {a : ℤ} {w : Width} (there : Occupies ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before (logSum share queries keys) a w) :
    ∃ i : LseElement (share.keyHeads * share.group) queries, a = lsePlace i ∧ w = .w32 :=
  tensor_cells (view := logSum share queries keys) (by rintro _ ⟨⟩; rfl) rfl floatWidth_fp32 (logSum_value before) there

theorem outputs_cases {P : TensorLayout (Outcome Unit (Input share queries keys 1) (Outputs ℝ 1 (share.keyHeads * share.group) 128 queries)) → Prop} (first : P (output share queries keys))
    (second : P (logSum share queries keys)) : ∀ view ∈ (layout share queries keys 1).outputs, P view :=
  List.forall_mem_cons.mpr ⟨first, List.forall_mem_cons.mpr ⟨second, fun _ member => nomatch member⟩⟩

theorem output_range (fewQueries : queries ≤ 1024) {before : Memory} : ∀ view ∈ (layout share queries keys 1).outputs, ∀ a w, Occupies ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w →
    2097152 ≤ a ∧ a + w.bytes ≤ 3153920 := by
  refine outputs_cases (fun a w there => ?_) fun a w there => ?_
  · obtain ⟨i, rfl, rfl⟩ := output_cells there
    have := place_range share.heads.le fewQueries 2097152 i
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  · obtain ⟨i, rfl, rfl⟩ := logSum_cells there
    have := lsePlace_range share.heads.le fewQueries i
    exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩

theorem output_reads {before : Memory} : ∀ view ∈ (layout share queries keys 1).outputs, ∀ a w, ¬ReadCell ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before view a w :=
  outputs_cases (no_reads fun _ => rfl) (no_reads fun _ => rfl)

theorem output_buffers {before : Memory} : ∀ view ∈ (layout share queries keys 1).outputs, ∀ c a w,
    ¬BufferCellAt ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) view c a w :=
  outputs_cases (no_buffer (by rintro _ ⟨⟩; rfl) rfl) (no_buffer (by rintro _ ⟨⟩; rfl) rfl)

theorem placed (fewQueries : queries ≤ 1024) (fewKeys : keys ≤ 1024) (before : Memory) : Placed ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) before (layout share queries keys 1) abi {} where
  inputs view member a w there := by
    obtain ⟨range, quiet⟩ := input_ranges (divide := divide) fewQueries fewKeys before view member
    have := range a w (there.resolve_right (quiet a w))
    exact ⟨by omega, by omega⟩
  outputs view member a w there := by
    have := output_range fewQueries view member a w (there.resolve_right (output_reads view member a w))
    exact ⟨by omega, by omega⟩
  apartInputs k j out input foundOut foundIn _ a w b v there here := by
    have := output_range fewQueries out (List.mem_of_getElem? foundOut) a w there
    have := (input_ranges (divide := divide) fewQueries fewKeys before input (List.mem_of_getElem? foundIn)).1 b v here
    exact .inr (by omega)
  apartElements k l one two foundOne foundTwo i j a w b v first second other := by
    have bound {k : ℕ} {view} (found : (layout share queries keys 1).outputs[k]? = some view) : k < 2 :=
      (List.getElem?_eq_some_iff.mp found).1
    have hk := bound foundOne
    have hl := bound foundTwo
    interval_cases k <;> interval_cases l
    · obtain rfl : output share queries keys = one := Option.some.inj foundOne
      obtain rfl : output share queries keys = two := Option.some.inj foundTwo
      obtain ⟨rfl, rfl⟩ := cell_place (view := output share queries keys) floatWidth_bf16 (output_value before) first
      obtain ⟨rfl, rfl⟩ := cell_place (view := output share queries keys) floatWidth_bf16 (output_value before) second
      exact place_apart fewQueries _ fun same => other rfl (heq_of_eq same)
    · obtain rfl : output share queries keys = one := Option.some.inj foundOne
      obtain rfl : logSum share queries keys = two := Option.some.inj foundTwo
      obtain ⟨rfl, rfl⟩ := cell_place (view := output share queries keys) floatWidth_bf16 (output_value before) first
      obtain ⟨rfl, rfl⟩ := cell_place (view := logSum share queries keys) floatWidth_fp32 (logSum_value before) second
      have := place_range share.heads.le fewQueries 2097152 i
      have := lsePlace_range share.heads.le fewQueries j
      exact .inl (by simp only [Width.bytes]; omega)
    · obtain rfl : logSum share queries keys = one := Option.some.inj foundOne
      obtain rfl : output share queries keys = two := Option.some.inj foundTwo
      obtain ⟨rfl, rfl⟩ := cell_place (view := logSum share queries keys) floatWidth_fp32 (logSum_value before) first
      obtain ⟨rfl, rfl⟩ := cell_place (view := output share queries keys) floatWidth_bf16 (output_value before) second
      have := place_range share.heads.le fewQueries 2097152 j
      have := lsePlace_range share.heads.le fewQueries i
      exact .inr (by simp only [Width.bytes]; omega)
    · obtain rfl : logSum share queries keys = one := Option.some.inj foundOne
      obtain rfl : logSum share queries keys = two := Option.some.inj foundTwo
      obtain ⟨rfl, rfl⟩ := cell_place (view := logSum share queries keys) floatWidth_fp32 (logSum_value before) first
      obtain ⟨rfl, rfl⟩ := cell_place (view := logSum share queries keys) floatWidth_fp32 (logSum_value before) second
      exact lsePlace_apart fewQueries fun same => other rfl (heq_of_eq same)
  apartBuffers one member _ _ _ a w _ _ there _ :=
    there.elim fun c cell => absurd cell (output_buffers (before := before) one member c a w)
  apartPadding view member c _ a _ w cell := absurd cell (output_buffers (before := before) view member c a w)
  apartReads _ _ _ _ b v _ read := by
    rcases read with ⟨input, member, cell⟩ | ⟨out, member, cell⟩
    · exact absurd cell ((input_ranges (divide := divide) fewQueries fewKeys before input member).2 b v)
    · exact absurd cell (output_reads out member b v)
  apartKernarg view member a w b v there kernarg := by
    have := output_range fewQueries view member a w there
    obtain ⟨-, k, -, rfl⟩ := kernarg
    refine .inl ?_
    have : (dispatch queries).kernargBase = 4194304 := rfl
    omega

/-- The strides of the tensors and those of the arguments that the build does not use. -/
theorem strides_divide : ∀ offset ∈ strides ++ [88, 92, 96, 100, 104, 108, 112, 116, 120, 124],
    (16 : ℤ) ∣ loadInt kernarg offset .w32 true := by decide +kernel

theorem admitted (someQueries : 0 < queries) (fewQueries : queries ≤ 1024) (someKeys : 0 < keys)
    (fewKeys : keys ≤ 1024) : ((dense share queries keys divide).memSpec ℝ).pre ℝ (dispatch queries) memory where
  groupSize := rfl
  legal := by
    change (dispatch queries).Legal abi
    refine ⟨?_, ?_, ⟨rfl, by decide⟩, by change 4194304 % abi.kernargAlign = 0; decide, ?_, by decide, by simp [abi]⟩
    · intro axis; cases axis <;> simp [dispatch, Extent.along] <;> omega
    · intro axis; cases axis <;> simp [dispatch, Extent.along]
    · simp [dispatch, abi]
  divisible := by
    have number {name : String} {offset : ℕ} (bound : bindingOf (dense share queries keys divide) name = some (.kernarg offset (.int .w32 true)))
        (divides : (16 : ℤ) ∣ stride (dispatch queries) offset) : DivisibleAt ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) name 16 :=
      ⟨_, _, int_var bound, rfl, divides⟩
    have address {name : String} {offset : ℕ} {type : SrcType} (bound : bindingOf (dense share queries keys divide) name = some (.kernarg offset (.pointer type)))
        (divides : 16 ∣ pointer (dispatch queries) offset) : DivisibleAt ℝ (bindingOf (dense share queries keys divide)) (dispatch queries) name 16 :=
      ⟨_, _, pointer_var bound, rfl, by exact_mod_cast divides⟩
    suffices all : ∀ entry ∈ AMDGPU.AITER.AttnFwd.divisibleBy, DivisibleAt ℝ (bindingOf (dense share queries keys divide))
        (dispatch queries) entry.1 entry.2 from fun entry member => all entry (List.mem_filter.mp member).1
    refine List.forall_mem_cons.mpr ⟨address (name := "Q") rfl (by simp only [pointers_eq queries]; norm_num), ?_⟩
    refine List.forall_mem_cons.mpr ⟨address (name := "K") rfl (by simp only [pointers_eq queries]; norm_num), ?_⟩
    refine List.forall_mem_cons.mpr ⟨address (name := "V") rfl (by simp only [pointers_eq queries]; norm_num), ?_⟩
    refine List.forall_mem_cons.mpr ⟨address (name := "LSE") rfl (by simp only [pointers_eq queries]; norm_num), ?_⟩
    refine List.forall_mem_cons.mpr ⟨address (name := "Out") rfl (by simp only [pointers_eq queries]; norm_num), ?_⟩
    repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    all_goals first
      | exact fun _ member => nomatch member
      | exact number rfl (strides_divide _ (by decide))
  kernarg := by
    intro k inside
    have inside : k < 168 := inside
    change memory (4194304 + k) = kernarg k
    rw [memory, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  holds := ⟨⟨1, share.keyHeads, share.group, 128, queries, keys⟩, (), input share queries keys, holds queries someQueries fewQueries someKeys fewKeys⟩
  placed := by
    rintro ⟨B, Hk, G, D, Lq, Lk⟩ state input held given same
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of held
    obtain rfl : 1 = B := (AttnFwdShared.launched held).gridZ
    obtain rfl : layout share _ _ 1 = given := Option.some.inj same
    exact placed fewQueries fewKeys memory

end AMDGPU.AITER.AttnFwdShared.Sample
