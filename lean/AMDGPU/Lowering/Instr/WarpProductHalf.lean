import AMDGPU.Lowering.Instr.HalfOrder
import AMDGPU.Lowering.Instr.WarpProduct
import AMDGPU.Lowering.Instr.WarpProductHalfSpec

/-! Proof for `mma.sync` with binary16 accumulators. -/

namespace AMDGPU.Lowering.Rows

/-- An operand whose registers are unchanged is the same factor. -/
theorem WarpProduct.item_congr (p : WarpProduct) {r r' : Regs} (regs : Nat → Nat) (lane : Fin 64) (item : Nat)
    (small : item < if p.shape = .k8Wide then 4 else 8) (same : ∀ k < 4, r'.vgpr (regs k) = r.vgpr (regs k)) :
    p.item r' regs lane item = p.item r regs lane item := by
  unfold WarpProduct.item
  cases shape : p.shape <;> rw [shape] at small <;> simp only [reduceCtorEq, ite_true, ite_false] at small ⊢ <;>
    rw [same _ (by omega)]

theorem placeC_atC : ∀ (l : Fin 32) (item : Fin 4),
    WarpMma.placeC (WarpMma.atC l item).1 (WarpMma.atC l item).2 = (l.val, item.val) := by decide

theorem items_small (shape : WarpMma) :
    (shape.itemsA ≤ if shape = .k8Wide then 4 else 8) ∧ shape.itemsB ≤ if shape = .k8Wide then 4 else 8 := by
  cases shape <;> decide

theorem warp_product_half_expected : WarpProductHalfExpected := by
  intro p r apart
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := widen_half p.row.target .f16 (.inl rfl) (p.w + 0) (.vgpr (p.c 0)) false r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := widen_half p.row.target .f16 (.inl rfl) (p.w + 1) (.vgpr (p.c 0)) true r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := widen_half p.row.target .f16 (.inl rfl) (p.w + 2) (.vgpr (p.c 1)) false r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := widen_half p.row.target .f16 (.inl rfl) (p.w + 3) (.vgpr (p.c 1)) true r₃
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans e₃
  have first := apart.c 0 (by decide)
  have second := apart.c 1 (by decide)
  have widened : ∀ lane : Fin 64, r.exec[lane] = true → ∀ item < 4,
      F32.decode (r₄.vgpr (p.w + item))[lane] = F16.decode (half (r.vgpr (p.c (item / 2)))[lane] (item % 2 == 1)) := by
    intro lane on item small
    have read : ∀ (word : Word) (high : Bool), halfValue .f16 word high = F16.decode (half word high) := fun word high => by
      cases high with
      | false => rfl
      | true =>
        refine congrArg F16.decode (BitVec.eq_of_getLsbD_eq fun i small => ?_)
        simp [half, halfWord]
    have one := value₁ lane on
    have two := value₂ lane (by rw [e₁]; exact on)
    have three := value₃ lane (by rw [e₂]; exact on)
    have four := value₄ lane (by rw [e₃]; exact on)
    simp only [vsrc_vgpr, read] at one two three four
    rw [keeps₁.1 (p.c 0) (by simp; omega)] at two
    rw [keeps₂.1 (p.c 1) (by simp; omega), keeps₁.1 (p.c 1) (by simp; omega)] at three
    rw [keeps₃.1 (p.c 1) (by simp; omega), keeps₂.1 (p.c 1) (by simp; omega), keeps₁.1 (p.c 1) (by simp; omega)] at four
    interval_cases item
    · rw [keeps₄.1 (p.w + 0) (by simp), keeps₃.1 (p.w + 0) (by simp), keeps₂.1 (p.w + 0) (by simp)]
      exact one
    · rw [keeps₄.1 (p.w + 1) (by simp), keeps₃.1 (p.w + 1) (by simp)]
      exact two
    · rw [keeps₄.1 (p.w + 2) (by simp)]
      exact three
    · exact four
  have before : Keeps r r₄ ((List.range 6).map (p.w + ·)) [] :=
    (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono (fun index member => by
      simp only [List.mem_append, List.mem_singleton] at member
      simp only [List.mem_map, List.mem_range]
      rcases member with ((h | h) | h) | h
      · exact ⟨0, by omega, h.symm⟩
      · exact ⟨1, by omega, h.symm⟩
      · exact ⟨2, by omega, h.symm⟩
      · exact ⟨3, by omega, h.symm⟩) (by simp)
  obtain ⟨r₅, run₅, product, -, e₅, keeps₅⟩ := warp_product_expected p.wide r₄ apart.wide
  have e₅ : r₅.exec = r.exec := e₅.trans e₄
  obtain ⟨r₆, low, run₆, writes₆, value₆, keeps₆⟩ := pack_half_expected p.row.target (p.dst 0) (p.w + 4) (.vgpr (p.w + 1))
    (.vgpr (p.w + 0)) r₅ (by simp)
  obtain ⟨r₇, high, run₇, writes₇, value₇, keeps₇⟩ := pack_half_expected p.row.target (p.dst 1) (p.w + 4) (.vgpr (p.w + 3))
    (.vgpr (p.w + 2)) r₆ (by simp)
  have e₆ : r₆.exec = r.exec := (keeps₆.sameExec (by simp)).trans e₅
  have e₇ : r₇.exec = r.exec := (keeps₇.sameExec (by simp)).trans e₆
  have firstDst := apart.result 0 (by decide)
  have secondDst := apart.result 1 (by decide)
  have different := apart.dst
  have places : ∀ index : Nat, index ∈ (List.range 16).map (p.wide.v + ·) ++ (List.range 4).map p.wide.dst →
      (p.row.v ≤ index ∧ index < p.row.v + 16) ∨ p.w ≤ index ∧ index < p.w + 4 := fun index member => by
    simp only [List.mem_append, List.mem_map, List.mem_range] at member
    rcases member with ⟨k, small, same⟩ | ⟨k, small, same⟩
    · have : p.row.v + k = index := same
      omega
    · have : p.w + k = index := same
      omega
  have outside₅ : ∀ reg < 2, r₅.vgpr (p.dst reg) = r₄.vgpr (p.dst reg) := fun reg small => by
    have := apart.result reg small
    exact keeps₅.1 _ fun member => by have := places _ member; omega
  have outside₄ : ∀ index : Nat, index < p.w ∨ p.w + 6 ≤ index → r₄.vgpr index = r.vgpr index := fun index away =>
    before.1 index (by simp only [List.mem_map, List.mem_range, not_exists]; omega)
  refine ⟨r₇, ?_, fun lane full => ?_, fun lane off reg small => ?_, e₇, ?_⟩
  · have := (((run₁.append run₂).append run₃).append run₄).append (run₅.append (run₆.append run₇))
    simpa [WarpProductHalf.code, WarpProductHalf.widen, WarpProductHalf.narrow, List.range_succ] using this
  · have on : r.exec[lane] = true := by
      have := full (lane.val % 32) (Nat.mod_lt _ (by decide))
      have same : WarpProduct.laneOf (lane.val / 32) (lane.val % 32) = lane := Fin.ext (by
        simp only [WarpProduct.laneOf, Fin.ofNat]
        omega)
      simpa only [same] using this
    let C (row col : Nat) : Word :=
      (r₄.vgpr (p.w + (WarpMma.placeC row col).2))[WarpProduct.laneOf (lane.val / 32) (WarpMma.placeC row col).1]
    have cells : ∀ l < 32, ∀ item < 4, C (WarpMma.atC l item).1 (WarpMma.atC l item).2 =
        (r₄.vgpr (p.w + item))[WarpProduct.laneOf (lane.val / 32) l] := fun l small item few => by
      have := placeC_atC ⟨l, small⟩ ⟨item, few⟩
      dsimp only at this
      simp only [C, this]
    refine ⟨C, fun l small item few => ?_, fun A B hA zeroA hB zeroB item few => ?_⟩
    · rw [cells l small item few]
      exact widened _ (full l small) item few
    · have sizes := items_small p.row.shape
      have result := product lane (by rw [e₄]; exact on) A B C
        (fun l small item inside => (hA l small item inside).trans
          (p.row.item_congr p.row.a _ item (lt_of_lt_of_le inside sizes.1) fun k few => outside₄ _ (apart.a k few)).symm)
        zeroA
        (fun l small item inside => (hB l small item inside).trans
          (p.row.item_congr p.row.b _ item (lt_of_lt_of_le inside sizes.2) fun k few => outside₄ _ (apart.b k few)).symm)
        zeroB cells
      have word₀ : (r₇.vgpr (p.dst 0))[lane] = low lane := by
        rw [keeps₇.1 (p.dst 0) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
          writes₆.active lane (by rw [e₅]; exact on)]
      have word₁ : (r₇.vgpr (p.dst 1))[lane] = high lane := writes₇.active lane (by rw [e₆]; exact on)
      have kept : ∀ k : Nat, k < 4 → (r₆.vgpr (p.w + k))[lane] = (r₅.vgpr (p.w + k))[lane] := fun k small => by
        rw [keeps₆.1 (p.w + k) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
      have rounded₀ := value₆ lane
      have rounded₁ := value₇ lane
      simp only [vsrc_vgpr] at rounded₀ rounded₁
      rw [kept 3 (by decide), kept 2 (by decide)] at rounded₁
      have equal := result item few
      interval_cases item
      · change F16.decode (half (r₇.vgpr (p.dst 0))[lane] false) = F16.roundValue (F32.decode _)
        rw [word₀, rounded₀.2]
        exact congrArg (fun word => F16.roundValue (F32.decode word)) equal
      · change F16.decode (half (r₇.vgpr (p.dst 0))[lane] true) = F16.roundValue (F32.decode _)
        rw [word₀, rounded₀.1]
        exact congrArg (fun word => F16.roundValue (F32.decode word)) equal
      · change F16.decode (half (r₇.vgpr (p.dst 1))[lane] false) = F16.roundValue (F32.decode _)
        rw [word₁, rounded₁.2]
        exact congrArg (fun word => F16.roundValue (F32.decode word)) equal
      · change F16.decode (half (r₇.vgpr (p.dst 1))[lane] true) = F16.roundValue (F32.decode _)
        rw [word₁, rounded₁.1]
        exact congrArg (fun word => F16.roundValue (F32.decode word)) equal
  · have start : ∀ reg < 2, (r₅.vgpr (p.dst reg))[lane] = (r.vgpr (p.dst reg))[lane] := fun reg small => by
      rw [outside₅ reg small, outside₄ _ (apart.result reg small).1]
    have wrote₆ := writes₆ lane
    have wrote₇ := writes₇ lane
    rw [e₅, off] at wrote₆
    rw [e₆, off] at wrote₇
    interval_cases reg
    · rw [keeps₇.1 (p.dst 0) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), ← start 0 (by decide)]
      exact wrote₆
    · rw [← start 1 (by decide), ← keeps₆.1 (p.dst 1) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
      exact wrote₇
  · refine (((before.append keeps₅).append keeps₆).append keeps₇).mono (fun index member => ?_) (by
      intro index member
      simpa [WarpProductHalf.wide] using member)
    have cases_ : (p.row.v ≤ index ∧ index < p.row.v + 16) ∨ (p.w ≤ index ∧ index < p.w + 6) ∨ index = p.dst 0 ∨ index = p.dst 1 := by
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · rcases List.mem_append.mp member with member | member
          · simp only [List.mem_map, List.mem_range] at member
            omega
          · have := places index member
            omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        omega
    simp only [List.mem_append, List.mem_map, List.mem_range]
    rcases cases_ with inside | inside | same | same
    · exact .inl ⟨index - p.row.v, by omega, by omega⟩
    · exact .inr (.inl ⟨index - p.w, by omega, by omega⟩)
    · exact .inr (.inr ⟨0, by decide, same.symm⟩)
    · exact .inr (.inr ⟨1, by decide, same.symm⟩)

end AMDGPU.Lowering.Rows
