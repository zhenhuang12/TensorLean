import AMDGPU.Lowering.Instr.GroupSums

/-! `wgmma`: the accumulators of both warps for 16 columns. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

namespace GroupProduct

variable (p : GroupProduct)

/-- The thread and the accumulator with an element, and the place of that accumulator. -/
theorem holder_place : ∀ row column : Fin 16, (holderOf row column).1 < 32 ∧ (holderOf row column).2 < 8 ∧
    groupPlace (holderOf row column).1 (holderOf row column).2 = (row.val, column.val) := by
  decide +kernel

theorem place_holder : ∀ (thread : Fin 32) (item : Fin 8), (groupPlace thread item).1 < 16 ∧ (groupPlace thread item).2 < 16 ∧
    holderOf (groupPlace thread item).1 (groupPlace thread item).2 = (thread.val, item.val) := by
  decide +kernel

/-- The accumulator that an element starts from. -/
def addend (r : Regs) (scale : Word) (columns warp : Nat) (row column : Fin 16) : Word :=
  let holder := holderOf row column
  scale &&& if 8 * columns + holder.2 < p.count then (r.vgpr (p.dst (8 * columns + holder.2)))[Fin.ofNat 64 (32 * warp + holder.1)] else 0

/-- The accumulators in the layout of the matrix instruction. -/
theorem tile_start (apart : p.Apart) {r q : Regs} {words : Nat → Word} {scale : Word} {columns : Nat}
    (ready : p.Ready r words scale columns q) (warp : Nat) (two : warp < 2) :
    ∃ q', Run (gather p.s (p.tile warp) 4 (p.tileOrigin columns warp) ++ (List.range 4).map fun reg =>
        .vop2 .and (p.tile warp + reg) (.scalar (.reg (p.s + 8))) (.vgpr (p.tile warp + reg))) q q' ∧
      Keeps q q' ((List.range 4).map (p.tile warp + ·)) [p.s] ∧ p.TileIs q' warp (p.addend r scale columns warp) := by
  obtain ⟨q₁, run₁, words₁, keeps₁⟩ := gather_expected p.s (p.tile warp) 4 (p.tileOrigin columns warp) q (by
    intro index _ lane register from' found
    simp only [tileOrigin] at found
    split_ifs at found with inside
    cases found
    have := apart.dst _ inside
    simp only [tile]
    omega)
  obtain ⟨q₂, run₂, keeps₂, values⟩ := vector_list
    (fun reg => .vop2 .and (p.tile warp + reg) (.scalar (.reg (p.s + 8))) (.vgpr (p.tile warp + reg))) (p.tile warp + ·)
    (fun reg q lane => q.sgpr (p.s + 8) &&& (q.vgpr (p.tile warp + reg))[lane]) (fun _ _ _ => rfl) q₁ 4 fun reg small q keeps => by
      funext lane
      have same : q.vgpr (p.tile warp + reg) = q₁.vgpr (p.tile warp + reg) := keeps.1 _ (by simp)
      simp only [same, keeps.2 _ List.not_mem_nil]
  refine ⟨q₂, run₁.append run₂, (keeps₁.append keeps₂).mono (by simp) (by simp), fun row column => ?_⟩
  have rowReg : outputReg row < 4 := Nat.mod_lt _ (by decide)
  have on : q₁.exec[outputLane row column] = true := by
    have free := apart.free
    rw [keeps₁.sameExec (by simp; omega)]
    exact ready.exec _
  have value := (values _ rowReg (fun later above _ => by omega) (outputLane row column)).resolve_left fun off => by
    rw [on] at off
    cases off.2
  rw [value.2, words₁ _ rowReg, keeps₁.2 _ (by simp), ready.scale]
  unfold addend
  refine congrArg (scale &&& ·) ?_
  have lane : (outputLane row column).val = column.val + 16 * (row.val / 4) := rfl
  have place : 4 * ((outputLane row column).val / 16) + outputReg row = row.val := by rw [lane, outputReg]; omega
  have col : (outputLane row column).val % 16 = column.val := by rw [lane]; omega
  simp only [tileOrigin, place, col]
  split_ifs with inside
  · have kept := ready.dst _ inside (by omega)
    simp only [Origin.value, kept]
  · rfl

/-- All steps for one warp and 16 columns. -/
theorem tile_performs (apart : p.Apart) {r : Regs} {words : Nat → Word} {scale : Word} (columns warp : Nat) (two : warp < 2)
    (few : columns < 32) (start : Machine Group waves) (ready : p.Ready r words scale columns (start.wave g i).regs) :
    Performs program g i own (p.tileCode columns warp) start fun m =>
      p.Ready r words scale columns (m.wave g i).regs ∧
      (∀ index, ¬p.StepRegs warp index → (m.wave g i).regs.vgpr index = (start.wave g i).regs.vgpr index) ∧ OwnSame own g start m ∧
      ∃ A B : Fin 16 → Nat → Word,
        (∀ row : Fin 16, ∀ k < p.depth, p.ElementA program g start m r words (16 * warp + row) k (A row k)) ∧
        (∀ column : Fin 16, ∀ k < p.depth, p.ElementB program g start m words (16 * columns + column) k (B column k)) ∧
        p.TileIs (m.wave g i).regs warp fun row column => p.sum (p.addend r scale columns warp row column) (A row) (B column) := by
  obtain ⟨q, run, keeps, holds⟩ := p.tile_start apart ready warp two
  have inner : ∀ index ∈ (List.range 4).map (p.tile warp + ·), p.tile warp ≤ index ∧ index < p.tile warp + 4 := by
    intro index member
    obtain ⟨k, below, rfl⟩ := List.mem_map.mp member
    have := List.mem_range.mp below
    omega
  unfold tileCode
  rw [← List.append_assoc]
  refine (Performs.run run).append fun m₀ reach₀ after₀ => ?_
  have state₀ : p.TileState r words scale columns columns warp start (p.addend r scale columns warp) program g i own 0 m₀ := by
    refine ⟨?_, fun index outside => ?_, after₀.same, fun _ _ => 0, fun _ _ => 0, fun _ k below => by omega, fun _ k below => by omega, ?_⟩
    · rw [after₀.regs]
      refine ready.step apart (keeps.mono (List.Subset.refl _) (by simp)) fun index member => ?_
      have := inner index member
      simp only [tile] at this
      unfold scratch
      omega
    · rw [after₀.regs]
      exact keeps.1 index fun member => outside (.inr (.inl (inner index member)))
    · rw [after₀.regs]
      exact holds
  refine (Performs.range p.steps _ _ m₀ state₀ fun n inside m reached state =>
    p.step_performs apart two few n inside m (reach₀.trans reached) state).weaken fun m _ state => ?_
  obtain ⟨ready, others, same, A, B, elementsA, elementsB, tile⟩ := state
  have covers := p.steps_cover
  refine ⟨ready, others, same, A, B, fun row k below => elementsA row k (by omega) below, fun column k below => elementsB column k (by omega) below,
    fun row column => ?_⟩
  rw [tile row column]
  exact p.total_sum apart.types _ _ _ (fun k below => (elementsA row k (by omega) below).small)
    (fun k below => (elementsB column k (by omega) below).1)

end GroupProduct

end AMDGPU.Lowering.Rows
