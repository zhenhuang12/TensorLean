import AMDGPU.AITER.BwdNoncausalShared.Contract

/-!
Which bytes a launch lets the kernel read and write. The elements of the gradients lie apart from each other, from the
inputs and from the kernarg segment.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausalShared

open Lowering AMDGPU.AITER.BwdNoncausal Spec Spec.Numerics

variable {L : Dispatch} {memory : Memory}


/-- The indices of an element of a matrix with `rows` rows. -/
structure Inside (B rows b i h d : ℕ) : Prop where
  batch : b < B
  row : i < rows
  head : h < 2
  column : d < 128

/-- A cell of an input. -/
inductive InputCell (L : Dispatch) (B Lq Lk : ℕ) : ℤ → Width → Prop where
  | q {b i h d} (inside : Inside B Lq b i h d) : InputCell L B Lq Lk (queries.cell L b i h d) .w16
  | k {b i h d} (inside : Inside B Lk b i h d) : InputCell L B Lq Lk (keys.cell L b i h d) .w16
  | v {b i h d} (inside : Inside B Lk b i h d) : InputCell L B Lq Lk (values.cell L b i h d) .w16
  | dout {b i h d} (inside : Inside B Lq b i h d) : InputCell L B Lq Lk (outputGradient.cell L b i h d) .w16
  | lse {b i h : ℕ} (batch : b < B) (row : i < Lq) (head : h < 2) : InputCell L B Lq Lk (logSums.cell L b h i) .w32
  | delta {b i h : ℕ} (batch : b < B) (row : i < Lq) (head : h < 2) : InputCell L B Lq Lk (deltas.cell L b h i) .w32

/-- What a launch says of the places of its tensors and of the kernarg segment. -/
structure Placement (L : Dispatch) (memory : Memory) (B Lq Lk : ℕ) : Prop where
  groupSize : L.groupSize = ⟨256, 1, 1⟩
  legal : L.Legal abi
  kernarg : L.KernargIn abi memory
  pointers : ∀ offset ∈ pointers, 16 ∣ pointer L offset
  strides : ∀ offset ∈ strides, 16 ∣ stride L offset
  lengths : 16 ∣ stride L 204 ∧ 16 ∣ stride L 208
  outputs : ∀ (t t' : Gradient) {b i h d b' i' h' d'}, Inside B (t.rows Lq Lk) b i h d →
    Inside B (t'.rows Lq Lk) b' i' h' d' → ¬(t = t' ∧ b = b' ∧ i = i' ∧ h = h' ∧ d = d') →
    Apart (t.matrix.cell L b i h d) .w16 (t'.matrix.cell L b' i' h' d') .w16
  outputInput : ∀ (t : Gradient) {b i h d}, Inside B (t.rows Lq Lk) b i h d → ∀ a w, InputCell L B Lq Lk a w →
    Apart (t.matrix.cell L b i h d) .w16 a w
  outputKernarg : ∀ (t : Gradient) {b i h d}, Inside B (t.rows Lq Lk) b i h d → ∀ k < 232,
    Apart (t.matrix.cell L b i h d) .w16 (L.kernargBase + k : ℕ) .w8
  write : ∀ (t : Gradient) {b i h d}, Inside B (t.rows Lq Lk) b i h d → ∀ byte : ℕ, t.matrix.cell L b i h d ≤ byte →
    byte < t.matrix.cell L b i h d + 2 → (memSpec ℝ).Writable ℝ L memory byte
  readInput : ∀ a w, InputCell L B Lq Lk a w → ∀ byte : ℕ, a ≤ byte → byte < a + w.bytes →
    (memSpec ℝ).Readable ℝ L memory byte
  readKernarg : ∀ k < 232, (memSpec ℝ).Readable ℝ L memory (L.kernargBase + k)

/-- The layout at the sizes of the build. -/
def layout (B Lq Lk : ℕ) : Layout Unit (Input B Lq Lk) (Outputs ℝ B 2 1 128 Lq Lk) :=
  (spec (𝕜 := ℝ) B 2 1 128 Lq Lk).Layout.get rfl

theorem cellAt_bf16 {T : Type} {view : TensorLayout T} {i : Index view.shape} {address : ℤ}
    (placed : view.f_layout.isSome) (value : eval (𝕜 := ℝ) binding L memory (elementExpr view i) =
      some (.pointer address (.float .bf16))) : CellAt ℝ binding L memory view i address .w16 :=
  ⟨placed, _, value, floatWidth_bf16⟩

theorem cellAt_fp32 {T : Type} {view : TensorLayout T} {i : Index view.shape} {address : ℤ}
    (placed : view.f_layout.isSome) (value : eval (𝕜 := ℝ) binding L memory (elementExpr view i) =
      some (.pointer address (.float .fp32))) : CellAt ℝ binding L memory view i address .w32 :=
  ⟨placed, _, value, floatWidth_fp32⟩

def Gradient.index : Gradient → ℕ
  | .dq => 0
  | .dk => 1
  | .dv => 2

variable {B Lq Lk : ℕ}

theorem cellAt_dq {b i h d : ℕ} (inside : Inside B Lq b i h d) :
    CellAt ℝ binding L memory ((layout B Lq Lk).outputs[0]'(show 0 < 3 by decide))
      ⟨⟨b, inside.batch⟩, ⟨i, inside.row⟩, ⟨h, inside.head⟩, ⟨d, inside.column⟩, ()⟩
      (Gradient.dq.matrix.cell L b i h d) .w16 :=
  cellAt_bf16 rfl (eval_place (tensor := "DQ") (z := "stride_dqb") (h := "stride_dqh") (m := "stride_dqm")
    (d := "stride_dqd") rfl rfl rfl rfl rfl _ _ _ _)

theorem cellAt_dk {b i h d : ℕ} (inside : Inside B Lk b i h d) :
    CellAt ℝ binding L memory ((layout B Lq Lk).outputs[1]'(show 1 < 3 by decide))
      ⟨⟨b, inside.batch⟩, ⟨i, inside.row⟩, ⟨h, inside.head⟩, ⟨d, inside.column⟩, ()⟩
      (Gradient.dk.matrix.cell L b i h d) .w16 :=
  cellAt_bf16 rfl (eval_place (tensor := "DK") (z := "stride_dkb") (h := "stride_dkh") (m := "stride_dkn")
    (d := "stride_dkd") rfl rfl rfl rfl rfl _ _ _ _)

theorem cellAt_dv {b i h d : ℕ} (inside : Inside B Lk b i h d) :
    CellAt ℝ binding L memory ((layout B Lq Lk).outputs[2]'(show 2 < 3 by decide))
      ⟨⟨b, inside.batch⟩, ⟨i, inside.row⟩, ⟨h, inside.head⟩, ⟨d, inside.column⟩, ()⟩
      (Gradient.dv.matrix.cell L b i h d) .w16 :=
  cellAt_bf16 rfl (eval_place (tensor := "DV") (z := "stride_dvb") (h := "stride_dvh") (m := "stride_dvn")
    (d := "stride_dvd") rfl rfl rfl rfl rfl _ _ _ _)

/-- Every gradient is an output of the layout. -/
theorem cellAt (t : Gradient) {b i h d : ℕ} (inside : Inside B (t.rows Lq Lk) b i h d) :
    ∃ view index, (layout B Lq Lk).outputs[t.index]? = some view ∧
      CellAt ℝ binding L memory view index (t.matrix.cell L b i h d) .w16 := by
  cases t
  · exact ⟨_, _, rfl, cellAt_dq inside⟩
  · exact ⟨_, _, rfl, cellAt_dk inside⟩
  · exact ⟨_, _, rfl, cellAt_dv inside⟩

theorem cellAt_lse {b h i : ℕ} (batch : b < B) (head : h < 2) (row : i < Lq) :
    CellAt ℝ binding L memory ((layout B Lq Lk).inputs[4]'(show 4 < 22 by decide))
      ⟨⟨b, batch⟩, ⟨h, head⟩, ⟨i, row⟩, ()⟩ (logSums.cell L b h i) .w32 := by
  have place := eval_entry (binding := binding) (L := L) (memory := memory) (tensor := "M") (z := "stride_lse_b")
    (h := "stride_lse_h") (m := "stride_lse_m") (base := 64) (oz := 152) (oh := 156) rfl rfl rfl rfl b h i
  exact cellAt_fp32 rfl place

theorem cellAt_delta {b h i : ℕ} (batch : b < B) (head : h < 2) (row : i < Lq) :
    CellAt ℝ binding L memory ((layout B Lq Lk).inputs[5]'(show 5 < 22 by decide))
      ⟨⟨b, batch⟩, ⟨h, head⟩, ⟨i, row⟩, ()⟩ (deltas.cell L b h i) .w32 := by
  have place := eval_entry (binding := binding) (L := L) (memory := memory) (tensor := "Delta") (z := "stride_delta_b")
    (h := "stride_delta_h") (m := "stride_delta_m") (base := 72) (oz := 160) (oh := 164) rfl rfl rfl rfl b h i
  exact cellAt_fp32 rfl place

/-- The cell lies in the input of the layout with this number. -/
def LiesIn (L : Dispatch) (memory : Memory) (B Lq Lk j : ℕ) (a : ℤ) (w : Width) : Prop :=
  ∃ view : TensorLayout (Unit × Input B Lq Lk), (layout B Lq Lk).inputs[j]? = some view ∧
    Occupies ℝ binding L memory view a w

theorem lies_lse {b h i : ℕ} (batch : b < B) (head : h < 2) (row : i < Lq) :
    LiesIn L memory B Lq Lk 4 (logSums.cell L b h i) .w32 :=
  ⟨(layout B Lq Lk).inputs[4]'(show 4 < 22 by decide), rfl, .inl ⟨_, cellAt_lse batch head row⟩⟩

theorem lies_delta {b h i : ℕ} (batch : b < B) (head : h < 2) (row : i < Lq) :
    LiesIn L memory B Lq Lk 5 (deltas.cell L b h i) .w32 :=
  ⟨(layout B Lq Lk).inputs[5]'(show 5 < 22 by decide), rfl, .inl ⟨_, cellAt_delta batch head row⟩⟩

theorem lies_q {b i h d : ℕ} (inside : Inside B Lq b i h d) :
    LiesIn L memory B Lq Lk 0 (queries.cell L b i h d) .w16 := by
  have place := eval_place (binding := binding) (L := L) (memory := memory) (tensor := "Q") (z := "stride_qb")
    (h := "stride_qh") (m := "stride_qm") (d := "stride_qd") (base := queries.base) (oz := queries.batch)
    (oh := queries.head) (om := queries.row) rfl rfl rfl rfl rfl b i h d
  exact ⟨(layout B Lq Lk).inputs[0]'(show 0 < 22 by decide), rfl, .inl
    ⟨⟨⟨_, inside.batch⟩, ⟨_, inside.row⟩, ⟨_, inside.head⟩, ⟨_, inside.column⟩, ()⟩, cellAt_bf16 rfl place⟩⟩

theorem lies_k {b i h d : ℕ} (inside : Inside B Lk b i h d) :
    LiesIn L memory B Lq Lk 1 (keys.cell L b i h d) .w16 := by
  have place := eval_place (binding := binding) (L := L) (memory := memory) (tensor := "K") (z := "stride_kb")
    (h := "stride_kh") (m := "stride_kn") (d := "stride_kd") (base := keys.base) (oz := keys.batch)
    (oh := keys.head) (om := keys.row) rfl rfl rfl rfl rfl b i h d
  exact ⟨(layout B Lq Lk).inputs[1]'(show 1 < 22 by decide), rfl, .inl
    ⟨⟨⟨_, inside.batch⟩, ⟨_, inside.row⟩, ⟨_, inside.head⟩, ⟨_, inside.column⟩, ()⟩, cellAt_bf16 rfl place⟩⟩

theorem lies_v {b i h d : ℕ} (inside : Inside B Lk b i h d) :
    LiesIn L memory B Lq Lk 2 (values.cell L b i h d) .w16 := by
  have place := eval_place (binding := binding) (L := L) (memory := memory) (tensor := "V") (z := "stride_vb")
    (h := "stride_vh") (m := "stride_vn") (d := "stride_vd") (base := values.base) (oz := values.batch)
    (oh := values.head) (om := values.row) rfl rfl rfl rfl rfl b i h d
  exact ⟨(layout B Lq Lk).inputs[2]'(show 2 < 22 by decide), rfl, .inl
    ⟨⟨⟨_, inside.batch⟩, ⟨_, inside.row⟩, ⟨_, inside.head⟩, ⟨_, inside.column⟩, ()⟩, cellAt_bf16 rfl place⟩⟩

theorem lies_dout {b i h d : ℕ} (inside : Inside B Lq b i h d) :
    LiesIn L memory B Lq Lk 3 (outputGradient.cell L b i h d) .w16 := by
  have place := eval_place (binding := binding) (L := L) (memory := memory) (tensor := "DO") (z := "stride_dob")
    (h := "stride_doh") (m := "stride_dom") (d := "stride_dod") (base := outputGradient.base) (oz := outputGradient.batch)
    (oh := outputGradient.head) (om := outputGradient.row) rfl rfl rfl rfl rfl b i h d
  exact ⟨(layout B Lq Lk).inputs[3]'(show 3 < 22 by decide), rfl, .inl
    ⟨⟨⟨_, inside.batch⟩, ⟨_, inside.row⟩, ⟨_, inside.head⟩, ⟨_, inside.column⟩, ()⟩, cellAt_bf16 rfl place⟩⟩

theorem occupies_input {a : ℤ} {w : Width} (inside : InputCell L B Lq Lk a w) : ∃ j, LiesIn L memory B Lq Lk j a w := by
  cases inside with
  | q inside => exact ⟨0, lies_q inside⟩
  | k inside => exact ⟨1, lies_k inside⟩
  | v inside => exact ⟨2, lies_v inside⟩
  | dout inside => exact ⟨3, lies_dout inside⟩
  | lse batch row head => exact ⟨4, lies_lse batch head row⟩
  | delta batch row head => exact ⟨5, lies_delta batch head row⟩

theorem divisible (pre : (memSpec ℝ).pre ℝ L memory) {name : String} {z : ℤ} {value : SrcValue ℝ}
    (listed : (name, 16) ∈ divisibleBy) (found : srcVar (𝕜 := ℝ) binding L name = some value)
    (number : value.toInt = some z) : 16 ∣ z := by
  obtain ⟨value', z', found', number', divides⟩ := pre.divisible _ listed
  change srcVar (𝕜 := ℝ) binding L name = _ at found'
  rw [found] at found'
  cases found'
  rw [number] at number'
  cases number'
  exact_mod_cast divides

theorem divisible_stride (pre : (memSpec ℝ).pre ℝ L memory) (name : String) {offset : ℕ}
    (listed : (name, 16) ∈ divisibleBy) (bound : binding name = some (.kernarg offset (.int .w32 true))) :
    16 ∣ stride L offset :=
  divisible pre listed (int_var bound) rfl

theorem divisible_pointer (pre : (memSpec ℝ).pre ℝ L memory) (name : String) {offset : ℕ} {type : SrcType}
    (listed : (name, 16) ∈ divisibleBy) (bound : binding name = some (.kernarg offset (.pointer type))) :
    16 ∣ pointer L offset := by
  exact_mod_cast divisible pre listed (pointer_var bound) rfl

theorem launch_of_pre (pre : (memSpec ℝ).pre ℝ L memory) : ∃ B Lq Lk input,
    LaunchHolds ℝ (spec (𝕜 := ℝ) B 2 1 128 Lq Lk) binding L () input memory := by
  obtain ⟨⟨B, Hk, G, D, Lq, Lk⟩, state, input, holds⟩ := pre.holds
  obtain ⟨rfl, rfl, rfl⟩ := sizes_of holds
  exact ⟨B, Lq, Lk, input, holds⟩

theorem placement (pre : (memSpec ℝ).pre ℝ L memory) {input : Input B Lq Lk}
    (holds : LaunchHolds ℝ (spec (𝕜 := ℝ) B 2 1 128 Lq Lk) binding L () input memory) :
    Placement L memory B Lq Lk := by
  have placed : Placed ℝ binding L memory (layout B Lq Lk) abi {} :=
    pre.placed ⟨B, 2, 1, 128, Lq, Lk⟩ () input holds _ rfl
  have kernargCell (k : ℕ) (small : k < 232) : KernargCell L abi (L.kernargBase + k : ℕ) .w8 :=
    ⟨rfl, k, small, by push_cast; rfl⟩
  exact {
    groupSize := pre.groupSize
    legal := pre.legal
    kernarg := pre.kernarg
    pointers := by
      simp only [BwdNoncausalShared.pointers, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨divisible_pointer pre "Q" (by decide) rfl, divisible_pointer pre "K" (by decide) rfl,
        divisible_pointer pre "V" (by decide) rfl, divisible_pointer pre "DO" (by decide) rfl,
        divisible_pointer pre "DQ" (by decide) rfl, divisible_pointer pre "DK" (by decide) rfl,
        divisible_pointer pre "DV" (by decide) rfl, divisible_pointer pre "M" (by decide) rfl,
        divisible_pointer pre "Delta" (by decide) rfl⟩
    strides := by
      simp only [BwdNoncausalShared.strides, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨divisible_stride pre "stride_qb" (by decide) rfl, divisible_stride pre "stride_qh" (by decide) rfl,
        divisible_stride pre "stride_qm" (by decide) rfl, divisible_stride pre "stride_kb" (by decide) rfl,
        divisible_stride pre "stride_kh" (by decide) rfl, divisible_stride pre "stride_kn" (by decide) rfl,
        divisible_stride pre "stride_vb" (by decide) rfl, divisible_stride pre "stride_vh" (by decide) rfl,
        divisible_stride pre "stride_vn" (by decide) rfl, divisible_stride pre "stride_dqb" (by decide) rfl,
        divisible_stride pre "stride_dqh" (by decide) rfl, divisible_stride pre "stride_dqm" (by decide) rfl,
        divisible_stride pre "stride_dkb" (by decide) rfl, divisible_stride pre "stride_dkh" (by decide) rfl,
        divisible_stride pre "stride_dkn" (by decide) rfl, divisible_stride pre "stride_dvb" (by decide) rfl,
        divisible_stride pre "stride_dvh" (by decide) rfl, divisible_stride pre "stride_dvn" (by decide) rfl,
        divisible_stride pre "stride_lse_b" (by decide) rfl, divisible_stride pre "stride_lse_h" (by decide) rfl,
        divisible_stride pre "stride_delta_b" (by decide) rfl, divisible_stride pre "stride_delta_h" (by decide) rfl,
        divisible_stride pre "stride_dob" (by decide) rfl, divisible_stride pre "stride_doh" (by decide) rfl,
        divisible_stride pre "stride_dom" (by decide) rfl⟩
    lengths := ⟨divisible_stride pre "max_seqlen_q" (by decide) rfl, divisible_stride pre "max_seqlen_k" (by decide) rfl⟩
    outputs := fun t t' {b i h d b' i' h' d'} one two other => by
      have same {rows : ℕ} (one : Inside B rows b i h d) (two : Inside B rows b' i' h' d')
          (equal : (⟨⟨b, one.batch⟩, ⟨i, one.row⟩, ⟨h, one.head⟩, ⟨d, one.column⟩, ()⟩ :
              (_ : Fin B) × (_ : Fin rows) × (_ : Fin 2) × (_ : Fin 128) × Unit) =
            ⟨⟨b', two.batch⟩, ⟨i', two.row⟩, ⟨h', two.head⟩, ⟨d', two.column⟩, ()⟩) :
          b = b' ∧ i = i' ∧ h = h' ∧ d = d' := by
        have first := congrArg (fun x => x.1.val) equal
        have second := congrArg (fun x => x.2.1.val) equal
        have third := congrArg (fun x => x.2.2.1.val) equal
        have fourth := congrArg (fun x => x.2.2.2.1.val) equal
        exact ⟨first, second, third, fourth⟩
      cases t <;> cases t'
      · exact placed.apartElements 0 0 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dq one) (cellAt_dq two)
          fun _ equal => other ⟨rfl, same one two (eq_of_heq equal)⟩
      · exact placed.apartElements 0 1 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dq one) (cellAt_dk two) fun equal => by cases equal
      · exact placed.apartElements 0 2 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dq one) (cellAt_dv two) fun equal => by cases equal
      · exact placed.apartElements 1 0 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dk one) (cellAt_dq two) fun equal => by cases equal
      · exact placed.apartElements 1 1 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dk one) (cellAt_dk two)
          fun _ equal => other ⟨rfl, same one two (eq_of_heq equal)⟩
      · exact placed.apartElements 1 2 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dk one) (cellAt_dv two) fun equal => by cases equal
      · exact placed.apartElements 2 0 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dv one) (cellAt_dq two) fun equal => by cases equal
      · exact placed.apartElements 2 1 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dv one) (cellAt_dk two) fun equal => by cases equal
      · exact placed.apartElements 2 2 _ _ rfl rfl _ _ _ _ _ _ (cellAt_dv one) (cellAt_dv two)
          fun _ equal => other ⟨rfl, same one two (eq_of_heq equal)⟩
    outputInput := fun t {b i h d} inside a w cell => by
      obtain ⟨view, index, listed, there⟩ := cellAt (memory := memory) t inside
      obtain ⟨j, input, found, occupied⟩ := occupies_input (memory := memory) cell
      exact placed.apartInputs t.index j view input listed found (by rintro ⟨h, -⟩; cases h) _ _ _ _ (.inl ⟨_, there⟩)
        occupied
    outputKernarg := fun t {b i h d} inside k small => by
      obtain ⟨view, index, listed, there⟩ := cellAt (memory := memory) t inside
      exact placed.apartKernarg view (List.mem_of_getElem? listed) _ _ _ _ (.inl ⟨_, there⟩) (kernargCell k small)
    write := fun t {b i h d} inside byte low high => by
      obtain ⟨view, index, listed, there⟩ := cellAt (memory := memory) t inside
      exact ⟨⟨B, 2, 1, 128, Lq, Lk⟩, (), input, _, _, .w16, holds, rfl,
        ⟨view, List.mem_of_getElem? listed, .inl ⟨index, there⟩⟩, low, high⟩
    readInput := fun a w cell byte low high => by
      obtain ⟨j, view, found, there⟩ := occupies_input (memory := memory) cell
      exact .inr (.inr ⟨⟨B, 2, 1, 128, Lq, Lk⟩, (), input, _, a, w, holds, rfl,
        .inl ⟨view, List.mem_of_getElem? found, .inl there⟩, low, high⟩)
    readKernarg := fun k small => .inl ⟨k, small, rfl⟩ }

end AMDGPU.AITER.BwdNoncausalShared
