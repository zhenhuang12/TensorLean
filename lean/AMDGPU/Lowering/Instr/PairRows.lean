import AMDGPU.Lowering.Instr.DivideFloat
import AMDGPU.Lowering.Instr.MagnitudeRows
import AMDGPU.Lowering.Instr.PairRowsSpec

/-! Proofs for the rows of `.f32x2`. -/

namespace AMDGPU.Lowering.Rows

theorem pair_row_expected : PairRowExpected := by
  intro code arity temps sregs relation row below dst hold lows highs r lowCount highCount freeLow freeHigh freeFirst freeSecond apart vector scalar
  obtain ⟨r₁, low, run₁, writes₁, value₁, keeps₁⟩ := row hold lows r lowCount freeLow
    (fun index member => (vector index (List.mem_append_left _ member)).1)
    (fun index member => scalar index (List.mem_append_left _ member))
  obtain ⟨r₂, high, run₂, writes₂, value₂, keeps₂⟩ := row (hold + 1) highs r₁ highCount freeHigh
    (fun index member => (vector index (List.mem_append_right _ member)).1)
    (fun index member => scalar index (List.mem_append_right _ member))
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov dst (.vgpr hold))
    (value := fun lane => (r₂.vgpr hold)[lane]) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃) (instr := .vop1 .mov (dst + 1) (.vgpr (hold + 1)))
    (value := fun lane => (r₃.vgpr (hold + 1))[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec below
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec below).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have operand : ∀ lane : Fin 64, highs.map (r₁.vsrc lane) = highs.map (r.vsrc lane) := fun lane => by
    refine List.map_congr_left fun source member => keeps₁.sameSource source (fun index same changed => ?_)
      (fun index same => scalar index (List.mem_append_right _ (same ▸ member))) lane
    obtain ⟨outside, other, -⟩ := vector index (List.mem_append_right _ (same ▸ member))
    exact (List.mem_cons.mp changed).elim other outside
  have before := keeps₁.append keeps₂
  have all := (before.append keeps₃).append keeps₄
  have firstWord : ∀ lane : Fin 64, r.exec[lane] = true → (r₄.vgpr dst)[lane] = low lane := fun lane on => by
    rw [keeps₄.1 dst (by simp), writes₃.active lane (by rw [e₂]; exact on), keeps₂.1 hold (by simp [freeLow]), writes₁.active lane on]
  have secondWord : ∀ lane : Fin 64, r.exec[lane] = true → (r₄.vgpr (dst + 1))[lane] = high lane := fun lane on => by
    rw [writes₄.active lane (by rw [e₃]; exact on), keeps₃.1 (hold + 1) (by simp; omega), writes₂.active lane (by rw [e₁]; exact on)]
  -- An inactive lane keeps every VGPR.
  have inactive : ∀ (index : Nat) (lane : Fin 64), index = dst ∨ index = dst + 1 → r.exec[lane] = false →
      index ∉ temps → (r₄.vgpr index)[lane] = (r.vgpr index)[lane] := fun index lane which off outside => by
    have start : (r₂.vgpr index)[lane] = (r.vgpr index)[lane] := by
      rw [before.1 index (by simp [outside]; omega)]
    rcases which with rfl | rfl
    · have := writes₃ lane
      rw [e₂, off] at this
      rw [keeps₄.1 index (by simp), this]
      exact start
    · have := writes₄ lane
      rw [e₃, off] at this
      rw [this]
      refine Eq.trans ?_ start
      rw [keeps₃.1 (dst + 1) (by simp)]
      rfl
  have wrote : ∀ (index : Nat) (value : Fin 64 → Word), index = dst ∨ index = dst + 1 → index ∉ temps →
      (∀ lane : Fin 64, r.exec[lane] = true → (r₄.vgpr index)[lane] = value lane) → Writes r r₄ index value :=
    fun index value which outside active lane => by
      cases on : r.exec[lane] with
      | true => exact active lane on
      | false => exact inactive index lane which on outside
  refine ⟨r₄, low, high, run₁.append (run₂.append (run₃.append run₄)), wrote dst low (.inl rfl) freeFirst firstWord,
    wrote (dst + 1) high (.inr rfl) freeSecond secondWord, fun lane on => ⟨value₁ lane on, ?_⟩, all.mono ?_ (by simp)⟩
  · rw [← operand lane]
    exact value₂ lane (by rw [e₁]; exact on)
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto

theorem word_row_of_float {code : Nat → List VSrc → List Instr} {arity : Nat} (temps sregs : List Nat)
    {relation : List Word → Word → Prop}
    (row : ∀ (dst : Nat) (sources : List VSrc) (r : Regs), sources.length = arity →
      FloatResult (code dst sources) r dst [] fun lane value => relation (sources.map (r.vsrc lane)) value) :
    WordRow code arity temps sregs relation := by
  intro dst sources r count _ _ _
  obtain ⟨r', value, run, writes, result, keeps⟩ := row dst sources r count
  exact ⟨r', value, run, writes, fun lane _ => result lane, keeps.mono (by simp) (by simp)⟩

theorem pair_op_expected : PairOpExpected := by
  intro op target temp p free
  have free' : p + 4 ≤ execReg := le_trans free (by decide)
  have apart : ∀ dst : Nat, dst ∉ (List.range 7).map (temp + ·) → dst < temp ∨ temp + 7 ≤ dst := fun dst outside => by
    by_contra inside
    exact outside (List.mem_map.mpr ⟨dst - temp, List.mem_range.mpr (by omega), by omega⟩)
  cases op with
  | binary op =>
    refine word_row_of_float _ _ fun dst sources r count => ?_
    match sources, count with
    | [a, b], _ => exact float_binary_expected target op dst a b r
  | neg =>
    refine word_row_of_float _ _ fun dst sources r count => ?_
    match sources, count with
    | [a], _ => exact (float_sign_expected dst a r).1
  | abs =>
    refine word_row_of_float _ _ fun dst sources r count => ?_
    match sources, count with
    | [a], _ => exact (float_sign_expected dst a r).2
  | unary op =>
    intro dst sources r count outside _ _
    have away := apart dst outside
    match sources, count with
    | [a], _ =>
      obtain ⟨r', value, run, writes, result, keeps⟩ := unary_element_expected target op .f32 .f32 false dst a temp p r
        nofun nofun (fun _ => rfl) free' (by omega)
      refine ⟨r', value, run, writes, result, keeps.mono ?_ (by simp)⟩
      exact List.cons_subset_cons _ (List.map_subset _ (List.range_subset.mpr (by decide)))
  | div =>
    intro dst sources r count outside vector _
    match sources, count with
    | [a, b], _ =>
      exact divide_element_expected target .f32 false dst a b temp p r nofun (fun _ => rfl) free (apart dst outside)
        fun same => vector temp (by simp [same]) (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  | smallerMagnitude =>
    obtain ⟨result, ⟨-, -, implemented⟩, value⟩ := smaller_magnitude_expected
    intro dst sources r count outside vector scalar
    have away := apart dst outside
    match sources, count with
    | [a, b], _ =>
      obtain ⟨r', words, masks, run, results, writes, -, keeps⟩ := implemented
        { sources := [a, b], predicates := [], dst, masks := [], temp, maskTemp := p } r
        { source := fun index member => by
            have := apart index (vector index member)
            change index < temp ∨ temp + 5 ≤ index
            omega
          scalar := fun index member => by
            change index < p ∨ p + 4 ≤ index
            by_contra inside
            exact scalar index member (List.mem_append_right _ (List.mem_map.mpr ⟨index - p, List.mem_range.mpr (by omega), by omega⟩))
          predicate := by simp
          result := by
            change dst + 1 ≤ temp ∨ temp + 5 ≤ dst
            omega
          masks := by simp
          apart := by simp
          exec := free' } rfl rfl rfl
      refine ⟨r', fun lane => (words lane).getD 0 0, run, writes 0 (by decide), fun lane on => ?_, keeps.mono ?_ ?_⟩
      · have := (results lane _ rfl).1
        have back : ∀ c : Word, BitVec.ofNat 32 c.toNat = c := fun c => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have same : (words lane).getD 0 0 = result (r.vsrc lane a) (r.vsrc lane b) := by
          have := List.head_eq_of_cons_eq this
          apply BitVec.eq_of_toNat_eq
          refine this.trans ?_
          change (result (BitVec.ofNat 32 (r.vsrc lane a).toNat) (BitVec.ofNat 32 (r.vsrc lane b).toNat)).toNat = _
          rw [back, back]
        change SmallerMagnitude _ _ (F32.decode ((words lane).getD 0 0))
        rw [same]
        exact value _ _
      · intro index member
        change index ∈ (List.range 1).map (dst + ·) ++ (List.range 5).map (temp + ·) at member
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons] at member ⊢
        rcases member with ⟨k, small, same⟩ | ⟨k, small, same⟩
        · exact .inl (by omega)
        · exact .inr ⟨k, by omega, same⟩
      · intro index member
        change index ∈ [] ++ (List.range 4).map (p + ·) at member
        exact List.mem_append_right _ member

theorem pair_extreme_expected : PairExtremeExpected := by
  intro target op dst hold temp p a b r kind free order_ dstApart vector scalar
  have two : op.arity = 2 := by rcases kind with rfl | rfl | rfl <;> rfl
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec_ : @Eq ℕ execReg 126 := rfl
  have block (index : Nat) : index ∈ (List.range 7).map (temp + ·) ↔ temp ≤ index ∧ index < temp + 7 := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨k, small, same⟩ => by omega, fun inside => ⟨index - temp, by omega, by omega⟩⟩
  obtain ⟨r', low, high, run, writesLow, writesHigh, values, keeps⟩ := pair_row_expected _ _ _ _ _ (pair_op_expected op target temp p free)
    (fun index member => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
      omega)
    dst hold [a.1, b.1] [a.2, b.2] r two.symm two.symm (by rw [block]; omega) (by rw [block]; omega) (by rw [block]; omega)
    (by rw [block]; omega) (by omega)
    (fun index member => by
      have := vector index (by simpa using member)
      rw [block]
      omega)
    (fun index member => scalar index (by simpa using member))
  refine ⟨r', low, high, run, writesLow, writesHigh, fun lane on upper => ?_, keeps⟩
  cases upper
  · exact (values lane on).1
  · exact (values lane on).2

theorem pair_max3_expected : PairMax3Expected := by
  intro target dst hold a b c r apart vector
  obtain ⟨r', low, high, run, writesLow, writesHigh, values, keeps⟩ := pair_row_expected (max3Word target) 3 [] []
    (fun operands value => ∀ x y z, F32.order (F32.decode (operands.getD 0 0)) = some x →
      F32.order (F32.decode (operands.getD 1 0)) = some y → F32.order (F32.decode (operands.getD 2 0)) = some z →
      F32.order (F32.decode value) = some (x ⊔ y ⊔ z))
    (word_row_of_float [] [] fun dst sources r count => by
      match sources, count with
      | [a, b, c], _ => exact float_max3_expected target dst a b c r)
    (by simp) dst hold [a.1, b.1, c.1] [a.2, b.2, c.2] r rfl rfl (by simp) (by simp) (by simp) (by simp) apart
    (fun index member => ⟨by simp, vector index (by simpa using member)⟩) (by simp)
  refine ⟨r', low, high, run, writesLow, writesHigh, fun lane on upper => ?_, keeps⟩
  cases upper
  · exact (values lane on).1
  · exact (values lane on).2

theorem pair_predicate_expected : PairPredicateExpected := by
  intro compare unordered
  refine implements (by cases compare <;> cases unordered <;> decide) rfl (by cases compare <;> cases unordered <;> decide) ?_
  intro sources bits count flags expected found
  match sources, count with
  | [a, a', b, b'], _ =>
    cases found
    refine ⟨rfl, ?_⟩
    have low : ∀ c c' : Word, BitVec.ofNat 32 (c.toNat + 2 ^ 32 * c'.toNat) = c := fun c c' => by
      apply BitVec.eq_of_toNat_eq
      have := c.isLt
      rw [BitVec.toNat_ofNat]
      omega
    have high : ∀ c c' : Word, BitVec.ofNat 32 ((c.toNat + 2 ^ 32 * c'.toNat) / 2 ^ 32) = c' := fun c c' => by
      apply BitVec.eq_of_toNat_eq
      have := c.isLt
      have := c'.isLt
      rw [BitVec.toNat_ofNat]
      omega
    change ((compare.pairCode unordered).eval [a, a', b, b'] bits).2 =
      [compare.result unordered (BitVec.ofNat 32 (a.toNat + 2 ^ 32 * a'.toNat)) (BitVec.ofNat 32 (b.toNat + 2 ^ 32 * b'.toNat)),
        compare.result unordered (BitVec.ofNat 32 ((a.toNat + 2 ^ 32 * a'.toNat) / 2 ^ 32))
          (BitVec.ofNat 32 ((b.toNat + 2 ^ 32 * b'.toNat) / 2 ^ 32))]
    rw [low, low, high, high, ← compare_flag, ← compare_flag]
    cases compare <;> cases unordered <;>
      simp only [FloatCompare.pairCode, FloatCompare.steps, FloatCompare.masks, compareFlag] <;> evaluate <;>
      simp only [VCmp.eval] <;> rfl

end AMDGPU.Lowering.Rows
