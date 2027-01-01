import AMDGPU.Lowering.Instr.GroupTiles
import AMDGPU.Lowering.Instr.Groups

/-! Proof for `wgmma.mma_async` as a whole row. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

namespace GroupProduct

variable (p : GroupProduct)

/-! ### Sixteen columns -/

/-- An active lane has the accumulator `item` of the statement. -/
def Done (program : Program) (g : Group) (start m : Machine Group waves) (r : Regs) (words : Nat → Word) (scale : Word)
    (lane : Fin 64) (item : Nat) (value : Word) : Prop :=
  let place := groupPlace (64 * p.upper.toNat + lane.val) item
  ∃ a b : Nat → Word,
    (∀ k < p.depth, p.ElementA program g start m r words (16 * (lane.val / 32) + place.1 % 16) k (a k)) ∧
    (∀ k < p.depth, p.ElementB program g start m words place.2 k (b k)) ∧
    value = p.sum (scale &&& (r.vgpr (p.dst item))[lane]) a b

variable {p}

theorem Done.later {start m m' : Machine Group waves} {r : Regs} {words : Nat → Word} {scale : Word} {lane : Fin 64} {item : Nat}
    {value : Word} (done : p.Done program g start m r words scale lane item value) (reached : m.Reachable program m') :
    p.Done program g start m' r words scale lane item value := by
  obtain ⟨a, b, first, second, sum⟩ := done
  exact ⟨a, b, fun k below => (first k below).later reached, fun k below => SeenElement.later (second k below) reached, sum⟩

variable (p)

/-- After `columns` turns. -/
structure RowState (r : Regs) (words : Nat → Word) (scale : Word) (program : Program) (g : Group) (i : Fin waves)
    (own : Space → Nat → Prop) (start : Machine Group waves) (columns : Nat) (m : Machine Group waves) : Prop where
  ready : p.Ready r words scale columns (m.wave g i).regs
  same : OwnSame own g start m
  on : ∀ lane : Fin 64, r.exec[lane] = true → ∀ item < p.count, item < 8 * columns →
    p.Done program g start m r words scale lane item ((m.wave g i).regs.vgpr (p.dst item))[lane]
  off : ∀ lane : Fin 64, r.exec[lane] = false → ∀ item < p.count, ((m.wave g i).regs.vgpr (p.dst item))[lane] = (r.vgpr (p.dst item))[lane]

/-- The results go to the accumulators of the active lanes. -/
theorem results_run (apart : p.Apart) {r q : Regs} {words : Nat → Word} {scale : Word} {columns : Nat}
    (ready : p.Ready r words scale columns q) :
    ∃ q', Run (gather p.s p.results 8 p.resultOrigin ++ ([.smov64 execReg (.reg (p.s + 2))] ++
        (((List.range (min 8 (p.count - 8 * columns))).map fun item => .vop1 .mov (p.dst (8 * columns + item)) (.vgpr (p.results + item))) ++
          [.smov64 execReg (.lit (BitVec.allOnes 64))]))) q q' ∧
      p.Ready r words scale (columns + 1) q' ∧
      (∀ item < p.count, item < 8 * columns → q'.vgpr (p.dst item) = q.vgpr (p.dst item)) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ item < p.count, (q'.vgpr (p.dst item))[lane] = (q.vgpr (p.dst item))[lane]) ∧
      ∀ lane : Fin 64, r.exec[lane] = true → ∀ item < 8, 8 * columns + item < p.count →
        (q'.vgpr (p.dst (8 * columns + item)))[lane] = (p.resultOrigin item lane).value q := by
  have free := apart.free
  have tiles (item : Nat) (lane : Fin 64) : ∃ index lane', p.resultOrigin item lane = .of index lane' ∧ p.v + 16 ≤ index ∧ index < p.v + 24 := by
    refine ⟨_, _, rfl, ?_⟩
    have rowReg : outputReg (Fin.ofNat 16 (groupPlace (lane.val % 32) item).1) < 4 := Nat.mod_lt _ (by decide)
    simp only [tile]
    omega
  obtain ⟨q₁, run₁, words₁, keeps₁⟩ := gather_expected p.s p.results 8 p.resultOrigin q (by
    intro index _ lane register from' found
    obtain ⟨index, lane', same, low, high⟩ := tiles index lane
    rw [same] at found
    cases found
    simp only [results]
    omega)
  have ready₁ := ready.step apart (keeps₁.mono (List.Subset.refl _) (by simp)) fun index member => by
    obtain ⟨k, below, rfl⟩ := List.mem_map.mp member
    have := List.mem_range.mp below
    simp only [results, scratch]
    omega
  obtain ⟨q₂, run₂, restored, keeps₂⟩ := copy_pair q₁ execReg (p.s + 2)
  have exec₂ : ∀ lane : Fin 64, q₂.exec[lane] = r.exec[lane] := fun lane => by rw [exec_mask, restored, ready₁.saved]
  obtain ⟨q₃, run₃, keeps₃, values⟩ := vector_list
    (fun item => .vop1 .mov (p.dst (8 * columns + item)) (.vgpr (p.results + item))) (fun item => p.dst (8 * columns + item))
    (fun item q lane => (q.vgpr (p.results + item))[lane]) (fun _ _ _ => rfl) q₂ (min 8 (p.count - 8 * columns)) fun item small q keeps => by
      funext lane
      have same : q.vgpr (p.results + item) = q₂.vgpr (p.results + item) := keeps.1 _ fun member => by
        obtain ⟨other, below, equal⟩ := List.mem_map.mp member
        have equal : p.dst (8 * columns + other) = p.results + item := equal
        have := apart.dst (8 * columns + other) (by have := List.mem_range.mp below; omega)
        simp only [results] at equal
        omega
      simp only [same]
  let q₄ := q₃.setAll (writeS64 execReg (BitVec.allOnes 64))
  have run₄ : Run [.smov64 execReg (.lit (BitVec.allOnes 64))] q₃ q₄ := run_single fun _ => rfl
  have keeps₄ : Keeps q₃ q₄ [] [execReg, execReg + 1] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2⟩
  have full₄ : q₄.pair execReg = BitVec.allOnes 64 := pair_setAll_writeS64 q₃ _ _
  have total := (keeps₂.append keeps₃).append keeps₄
  have temps : ∀ index, p.v ≤ index → index < p.v + 44 → q₄.vgpr index = q₁.vgpr index := fun index low high => total.1 _ fun member => by
    simp only [List.nil_append, List.append_nil, List.mem_map, List.mem_range] at member
    obtain ⟨item, below, equal⟩ := member
    have := apart.dst (8 * columns + item) (by omega)
    omega
  have scalars : ∀ index : Nat, @LT.lt Nat instLTNat index execReg → q₄.sgpr index = q₁.sgpr index := fun index below => total.2 _ (by simp; omega)
  have away : ∀ item < p.count, ∀ index, (∀ k, index ≠ p.results + k) → p.v ≤ index → index < p.v + 44 → p.dst item ≠ index := fun item small index _ low high equal => by
    have := apart.dst item small
    omega
  have untouched : ∀ item < p.count, (item < 8 * columns ∨ 8 * columns + 8 ≤ item) → q₄.vgpr (p.dst item) = q.vgpr (p.dst item) := fun item small out => by
    rw [total.1 _ ?_, keeps₁.1 _ ?_]
    · simp only [List.mem_map, List.mem_range, results]
      rintro ⟨k, below, equal⟩
      have := apart.dst item small
      omega
    · simp only [List.nil_append, List.append_nil, List.mem_map, List.mem_range]
      rintro ⟨k, below, equal⟩
      have := apart.apart _ (by omega) _ small equal
      omega
  refine ⟨q₄, run₁.append (run₂.append (run₃.append run₄)), ⟨?_, fun item small above => ?_, full₄, fun lane => ?_, fun lane => ?_,
    fun index small lane => ?_, fun regs place index small => ?_, ?_⟩, fun item small below => untouched item small (.inl below),
    fun lane off item small => ?_, fun lane on item few small => ?_⟩
  · refine ready₁.keeps.trans (total.mono (fun index member => ?_) ?_)
    · simp only [List.nil_append, List.append_nil, List.mem_map, List.mem_range] at member
      obtain ⟨item, below, rfl⟩ := member
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩)
    · simp [sregs]
  · rw [untouched item small (.inr (by omega))]
    exact ready.dst item small (by omega)
  · rw [← ready₁.saved]
    exact mask_eq _ _ _ _ (scalars _ (by omega)) (scalars _ (by omega))
  · rw [← ready₁.lanes lane]
    have same := temps p.v (by omega) (by omega)
    simp only [same]
  · have small : @LT.lt Nat instLTNat index 4 := small
    rw [← ready₁.words index small lane]
    have same := temps (p.descriptors + index) (by simp only [descriptors]; omega) (by simp only [descriptors]; omega)
    simp only [same]
  · have small : @LT.lt Nat instLTNat index 4 := small
    rw [← ready₁.copies regs place index small]
    refine temps _ ?_ ?_
    · change p.v ≤ p.v + 24 + index
      omega
    · change p.v + 24 + index < p.v + 44
      omega
  · rw [← ready₁.scale]
    exact scalars _ (by omega)
  · by_cases out : item < 8 * columns ∨ 8 * columns + 8 ≤ item
    · rw [untouched item small out]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 8 * columns ≤ item by omega)
      have value := (values k (by omega) (fun later above below equal => by
        have := apart.apart _ (by omega) _ small equal
        omega) lane).resolve_right fun on => by
          rw [exec₂, off] at on
          cases on.1
      have first : q₂.vgpr (p.dst (8 * columns + k)) = q.vgpr (p.dst (8 * columns + k)) := by
        rw [keeps₂.1 _ List.not_mem_nil, keeps₁.1 _ ?_]
        simp only [List.mem_map, List.mem_range, results]
        rintro ⟨j, below, equal⟩
        have := apart.dst _ small
        omega
      change (q₃.vgpr (p.dst (8 * columns + k)))[lane] = _
      rw [value.1]
      simp only [first]
  · have value := (values item (by omega) (fun later above below equal => by
      have := apart.apart _ (by omega) _ small equal
      omega) lane).resolve_left fun off => by
        rw [exec₂, on] at off
        cases off.2
    change (q₃.vgpr (p.dst (8 * columns + item)))[lane] = _
    rw [value.2]
    simp only [keeps₂.1 _ List.not_mem_nil]
    exact words₁ item few lane

/-- Where the statement puts an accumulator of these columns. -/
theorem group_place (upper : Nat) (lane : Fin 64) (columns item : Nat) (few : item < 8) :
    (groupPlace (64 * upper + lane.val) (8 * columns + item)).1 = 32 * upper + (16 * (lane.val / 32) + (groupPlace (lane.val % 32) item).1) ∧
      (groupPlace (64 * upper + lane.val) (8 * columns + item)).2 = 16 * columns + (groupPlace (lane.val % 32) item).2 := by
  simp only [groupPlace]
  omega

/-- A lane takes its accumulators from the product of its warp. -/
theorem tile_done {start m : Machine Group waves} {r q : Regs} {words : Nat → Word} {scale : Word} {columns : Nat} (lane : Fin 64) (k : Nat)
    (less : k < 8) (small : 8 * columns + k < p.count) {A B : Fin 16 → Nat → Word}
    (rows : ∀ row : Fin 16, ∀ k < p.depth, p.ElementA program g start m r words (16 * (lane.val / 32) + row) k (A row k))
    (lines : ∀ column : Fin 16, ∀ k < p.depth, p.ElementB program g start m words (16 * columns + column) k (B column k))
    (holds : p.TileIs q (lane.val / 32) fun row column => p.sum (p.addend r scale columns (lane.val / 32) row column) (A row) (B column)) :
    p.Done program g start m r words scale lane (8 * columns + k) ((p.resultOrigin k lane).value q) := by
  obtain ⟨rowSmall, columnSmall, back⟩ := place_holder ⟨lane.val % 32, Nat.mod_lt _ (by decide)⟩ ⟨k, less⟩
  obtain ⟨rowPlace, columnPlace⟩ := group_place p.upper.toNat lane columns k less
  simp only at rowSmall columnSmall back
  have firstRow : Fin.ofNat 16 (groupPlace (lane.val % 32) k).1 = ⟨_, rowSmall⟩ := Fin.ext (Nat.mod_eq_of_lt rowSmall)
  have firstColumn : Fin.ofNat 16 (groupPlace (lane.val % 32) k).2 = ⟨_, columnSmall⟩ := Fin.ext (Nat.mod_eq_of_lt columnSmall)
  have thread : Fin.ofNat 64 (32 * (lane.val / 32) + lane.val % 32) = lane := Fin.ext (by rw [Fin.val_ofNat]; omega)
  have from' : p.addend r scale columns (lane.val / 32) ⟨_, rowSmall⟩ ⟨_, columnSmall⟩ =
      scale &&& (r.vgpr (p.dst (8 * columns + k)))[lane] := by
    unfold addend
    simp only [back, small, ite_true, thread]
  have row : (groupPlace (64 * p.upper.toNat + lane.val) (8 * columns + k)).1 % 16 = (groupPlace (lane.val % 32) k).1 := by
    rw [rowPlace]
    omega
  have value := holds ⟨_, rowSmall⟩ ⟨_, columnSmall⟩
  beta_reduce at value
  rw [from'] at value
  refine ⟨A ⟨_, rowSmall⟩, B ⟨_, columnSmall⟩, fun k below => ?_, fun k below => ?_, ?_⟩
  · rw [row]
    exact rows ⟨_, rowSmall⟩ k below
  · rw [columnPlace]
    exact lines ⟨_, columnSmall⟩ k below
  · rw [← value]
    simp only [resultOrigin, firstRow, firstColumn, Origin.value]

theorem columns_performs (apart : p.Apart) {r : Regs} {words : Nat → Word} {scale : Word} (start : Machine Group waves) (columns : Nat)
    (few : columns < 32) (m : Machine Group waves) (reached : start.Reachable program m)
    (state : p.RowState r words scale program g i own start columns m) :
    Performs program g i own (p.columnsCode columns) m (p.RowState r words scale program g i own start (columns + 1)) := by
  obtain ⟨ready, same, on, off⟩ := state
  unfold columnsCode
  refine (p.tile_performs apart columns 0 (by decide) few m ready).append fun m₁ reach₁ ⟨ready₁, others₁, same₁, A₀, B₀, rowsA₀, rowsB₀, tile₀⟩ => ?_
  refine (p.tile_performs apart columns 1 (by decide) few m₁ ready₁).append fun m₂ reach₂ ⟨ready₂, others₂, same₂, A₁, B₁, rowsA₁, rowsB₁, tile₁⟩ => ?_
  obtain ⟨q, run, ready₃, before, inactive, values⟩ := p.results_run apart ready₂
  refine (Performs.run run).weaken fun m₃ reach₃ after₃ => ?_
  have kept : ∀ item < p.count, (m₂.wave g i).regs.vgpr (p.dst item) = (m.wave g i).regs.vgpr (p.dst item) := fun item small => by
    have := apart.dst item small
    rw [others₂ _ (by simp only [StepRegs, tile]; omega), others₁ _ (by simp only [StepRegs, tile]; omega)]
  have tile₀' : p.TileIs (m₂.wave g i).regs 0 fun row column => p.sum (p.addend r scale columns 0 row column) (A₀ row) (B₀ column) := fun row column => by
    have rowReg : outputReg row < 4 := Nat.mod_lt _ (by decide)
    have still : (m₂.wave g i).regs.vgpr (p.tile 0 + outputReg row) = (m₁.wave g i).regs.vgpr (p.tile 0 + outputReg row) :=
      others₂ _ (by simp only [StepRegs, tile]; omega)
    simp only [still]
    exact tile₀ row column
  refine ⟨by rw [after₃.regs]; exact ready₃, ((same.trans same₁).trans same₂).trans after₃.same, fun lane active item small below => ?_,
    fun lane idle item small => ?_⟩
  · rw [after₃.regs]
    by_cases old : item < 8 * columns
    · rw [before item small old, kept item small]
      exact (on lane active item small old).later (reach₁.trans (reach₂.trans reach₃))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt old)
      have less : k < 8 := by omega
      rw [values lane active k less small]
      have two : lane.val / 32 = 0 ∨ lane.val / 32 = 1 := by omega
      rcases two with zero | one
      · exact p.tile_done lane k less small (by rw [zero]; exact fun row k below => ((rowsA₀ row k below).earlier reached).later (reach₂.trans reach₃))
          (fun column k below => SeenElement.later (SeenElement.earlier (rowsB₀ column k below) reached) (reach₂.trans reach₃))
          (by rw [zero]; exact tile₀')
      · exact p.tile_done lane k less small (by rw [one]; exact fun row k below => ((rowsA₁ row k below).earlier (reached.trans reach₁)).later reach₃)
          (fun column k below => SeenElement.later (SeenElement.earlier (rowsB₁ column k below) (reached.trans reach₁)) reach₃)
          (by rw [one]; exact tile₁)
  · rw [after₃.regs, inactive lane idle item small]
    simp only [kept item small]
    exact off lane idle item small

/-! ### The entry -/

/-- `v_readfirstlane_b32`. The word is known when all active lanes agree. -/
theorem read_first (r : Regs) (dst src : Nat) :
    ∃ r', Run [.readfirstlane dst src] r r' ∧ Keeps r r' [] [dst] ∧
      ∀ value, (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr src)[lane] = value) → (∃ lane : Fin 64, r.exec[lane] = true) →
        r'.sgpr dst = value := by
  refine ⟨_, run_single fun _ => rfl, ⟨fun _ _ => rfl, fun index outside => ?_⟩, fun value same some_ => ?_⟩
  · simp only [List.mem_singleton] at outside
    rw [setAll_cons, setAll_nil, sgpr_set_s, ite_eq_right outside]
  · obtain ⟨lane, on⟩ := some_
    have first := find_first (List.finRange 64) (fun lane => r.exec[lane]) ⟨lane, List.mem_finRange lane, on⟩
    rw [setAll_cons, setAll_nil, sgpr_set_s, ite_eq_left rfl]
    exact same _ first

/-- An operand that the active lanes agree on goes to an SGPR. -/
theorem uniform_run (q : Regs) (source : VSrc) (dst : Nat) (below : dst < execReg) :
    ∃ q', Run [.vop1 .mov p.place source, .readfirstlane dst p.place] q q' ∧ Keeps q q' [p.place] [dst] ∧ q'.exec = q.exec ∧
      ∀ lane : Fin 64, q.exec[lane] = true → (∀ other : Fin 64, q.exec[other] = true → q.vsrc other source = q.vsrc lane source) →
        q'.sgpr dst = q.vsrc lane source := by
  obtain ⟨q₁, run₁, writes, keeps₁⟩ := vector_step (r := q) (instr := .vop1 .mov p.place source) (fun _ => rfl)
  obtain ⟨q₂, run₂, keeps₂, value⟩ := read_first q₁ dst p.place
  have exec : q₁.exec = q.exec := keeps₁.sameExec (by simp)
  refine ⟨q₂, run₁.append run₂, (keeps₁.append keeps₂).mono (by simp) (by simp), (keeps₂.sameExec (by simpa using below)).trans exec,
    fun lane on same => value _ (fun other active => ?_) ⟨lane, by rw [exec]; exact on⟩⟩
  rw [exec] at active
  rw [writes.active other active]
  exact same other active

/-- What the entry finds in the operands of an active lane. -/
structure Operands (r : Regs) (words : Nat → Word) (scale : Word) (lane : Fin 64) : Prop where
  a : match p.placeA with
    | .memory low high _ => words 0 = r.vsrc lane low ∧ words 1 = r.vsrc lane high
    | .registers _ => True
  b : words 2 = r.vsrc lane p.lowB ∧ words 3 = r.vsrc lane p.highB
  scale : scale = if r.mask p.scale lane then 0xffffffff else 0

variable {p} in
theorem Avoids.same {source : VSrc} (avoids : p.Avoids source) {r q : Regs} {sregs : List Nat} (keeps : Keeps r q [p.place] sregs)
    (above : ∀ index ∈ sregs, p.s ≤ index) (lane : Fin 64) : q.vsrc lane source = r.vsrc lane source :=
  keeps.sameSource source (fun index same member => by
    have := avoids.1 index same
    rw [List.mem_singleton.mp member, place] at this
    omega) (fun index same member => by
    have := avoids.2 index same
    have := above index member
    omega) lane

theorem factor_entry (apart : p.Apart) {r q : Regs} (uniform : p.Uniform r) (keeps : Keeps r q [p.place] [p.s + 2, p.s + 3])
    (exec : q.exec = r.exec) :
    ∃ q', Run (match p.placeA with
        | .memory low high _ => [.vop1 .mov p.place low, .readfirstlane (p.s + 4) p.place] ++ [.vop1 .mov p.place high, .readfirstlane (p.s + 5) p.place]
        | .registers _ => []) q q' ∧
      Keeps r q' [p.place] [p.s + 2, p.s + 3, p.s + 4, p.s + 5] ∧ Keeps q q' [p.place] [p.s + 4, p.s + 5] ∧ q'.exec = r.exec ∧
      ∀ lane : Fin 64, r.exec[lane] = true → match p.placeA with
        | .memory low high _ => q'.sgpr (p.s + 4) = r.vsrc lane low ∧ q'.sgpr (p.s + 5) = r.vsrc lane high
        | .registers _ => True := by
  have free := apart.free
  have avoids := apart.a
  unfold Uniform at uniform
  cases place : p.placeA with
  | registers regs => exact ⟨q, .nil q, keeps.mono (by simp) (by simp), (Keeps.refl q).mono (by simp) (by simp), exec, fun _ _ => trivial⟩
  | memory low high kMajor =>
    rw [place] at avoids uniform
    obtain ⟨q₁, run₁, keeps₁, exec₁, value₁⟩ := p.uniform_run q low (p.s + 4) (by omega)
    obtain ⟨q₂, run₂, keeps₂, exec₂, value₂⟩ := p.uniform_run q₁ high (p.s + 5) (by omega)
    have same₁ := avoids.1.same keeps (by simp)
    have same₂ := avoids.2.same ((keeps.append keeps₁).mono (v' := [p.place]) (s' := [p.s + 2, p.s + 3, p.s + 4]) (by simp) (by simp)) (by simp)
    refine ⟨q₂, run₁.append run₂, ((keeps.append keeps₁).append keeps₂).mono (by simp) (by simp), (keeps₁.append keeps₂).mono (by simp) (by simp),
      exec₂.trans (exec₁.trans exec), fun lane on => ⟨?_, ?_⟩⟩
    · rw [keeps₂.2 _ (by simp), value₁ lane (by rw [exec]; exact on) fun other active => ?_, same₁]
      rw [exec] at active
      rw [same₁, same₁]
      exact (uniform other lane active on).1.1
    · rw [value₂ lane (by rw [exec₁, exec]; exact on) fun other active => ?_, same₂]
      rw [exec₁, exec] at active
      rw [same₂, same₂]
      exact (uniform other lane active on).1.2

theorem entry_run (apart : p.Apart) (r : Regs) (uniform : p.Uniform r) :
    ∃ q words scale, Run p.entryCode r q ∧ p.Ready r words scale 0 q ∧
      ∀ lane : Fin 64, r.exec[lane] = true → p.Operands r words scale lane := by
  have free := apart.free
  have scaleAway := apart.scale
  obtain ⟨q₁, run₁, saved₁, keeps₁⟩ := copy_pair r (p.s + 2) execReg
  have exec₁ : q₁.exec = r.exec := keeps₁.sameExec (by simp; omega)
  obtain ⟨q₂, run₂, keeps₂, step₂, exec₂, first⟩ := p.factor_entry apart uniform (keeps₁.mono (by simp) (by simp)) exec₁
  obtain ⟨q₃, run₃, keeps₃, exec₃, value₃⟩ := p.uniform_run q₂ p.lowB (p.s + 6) (by omega)
  have total₃ : Keeps r q₃ [p.place] [p.s + 2, p.s + 3, p.s + 4, p.s + 5, p.s + 6] := (keeps₂.append keeps₃).mono (by simp) (by simp)
  obtain ⟨q₄, run₄, keeps₄, exec₄, value₄⟩ := p.uniform_run q₃ p.highB (p.s + 7) (by omega)
  have total₄ : Keeps r q₄ [p.place] [p.s + 2, p.s + 3, p.s + 4, p.s + 5, p.s + 6, p.s + 7] := (total₃.append keeps₄).mono (by simp) (by simp)
  have execs : q₄.exec = r.exec := exec₄.trans (exec₃.trans exec₂)
  obtain ⟨q₅, run₅, writes₅, keeps₅⟩ := vector_step (r := q₄) (instr := .vcndmask p.place (literal 0) (literal 0xffffffff) p.scale) (fun _ => rfl)
  have exec₅ : q₅.exec = r.exec := (keeps₅.sameExec (by simp)).trans execs
  obtain ⟨q₆, run₆, keeps₆, value₆⟩ := read_first q₅ (p.s + 8) p.place
  have total₆ : Keeps r q₆ [p.place] [p.s + 2, p.s + 3, p.s + 4, p.s + 5, p.s + 6, p.s + 7, p.s + 8] :=
    ((total₄.append keeps₅).append keeps₆).mono (by simp) (by simp)
  let q₇ := q₆.setAll (writeS64 execReg (BitVec.allOnes 64))
  have run₇ : Run [.smov64 execReg (.lit (BitVec.allOnes 64))] q₆ q₇ := run_single fun _ => rfl
  have keeps₇ : Keeps q₆ q₇ [] [execReg, execReg + 1] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2⟩
  have full₇ : q₇.pair execReg = BitVec.allOnes 64 := pair_setAll_writeS64 q₆ _ _
  obtain ⟨q₈, run₈, lanes₈, keeps₈⟩ := gather_expected p.s p.v 1 (fun _ lane => .word (BitVec.ofNat 32 lane.val)) q₇ (by rintro _ _ _ _ _ ⟨⟩)
  have full₈ : q₈.pair execReg = BitVec.allOnes 64 := by
    rw [← full₇]
    simp only [Regs.pair]
    rw [keeps₈.2 execReg (by simp; omega), keeps₈.2 (execReg + 1) (by simp; omega)]
  have on₈ : ∀ lane : Fin 64, q₈.exec[lane] = true := fun lane => by
    rw [exec_mask, Regs.mask, full₈, BitVec.getLsbD_allOnes]
    exact decide_eq_true lane.isLt
  obtain ⟨q₉, run₉, keeps₉, values₉⟩ := vector_list
    (fun index => .vop1 .mov (p.descriptors + index) (.scalar (.reg (p.s + 4 + index)))) (p.descriptors + ·)
    (fun index q _ => q.sgpr (p.s + 4 + index)) (fun _ _ _ => rfl) q₈ 4 fun index small q keeps => by
      funext lane
      simp only [keeps.2 _ List.not_mem_nil]
  obtain ⟨q', run', keeps', copied⟩ : ∃ q', Run (match p.placeA with
      | .memory .. => []
      | .registers regs => (List.range 4).map fun index => .vop1 .mov (p.copies + index) (.vgpr (regs index))) q₉ q' ∧
      Keeps q₉ q' ((List.range 4).map (p.copies + ·)) [] ∧
      ∀ regs, p.placeA = .registers regs → ∀ index < 4, q'.vgpr (p.copies + index) = q₉.vgpr (regs index) := by
    have avoids := apart.a
    cases place : p.placeA with
    | memory low high kMajor => exact ⟨q₉, .nil _, (Keeps.refl _).mono (by simp) (by simp), fun _ impossible => by cases impossible⟩
    | registers regs =>
      rw [place] at avoids
      obtain ⟨q', run', keeps', values⟩ := vector_list (fun index => .vop1 .mov (p.copies + index) (.vgpr (regs index))) (p.copies + ·)
        (fun index q lane => (q.vgpr (regs index))[lane]) (fun _ _ _ => rfl) q₉ 4 fun index small q keeps => by
          funext lane
          have same : q.vgpr (regs index) = q₉.vgpr (regs index) := keeps.1 _ fun member => by
            obtain ⟨other, below, equal⟩ := List.mem_map.mp member
            have equal : p.v + 24 + other = regs index := equal
            have := avoids index small
            have := List.mem_range.mp below
            omega
          simp only [same]
      refine ⟨q', run', keeps', ?_⟩
      rintro _ ⟨⟩ index small
      refine Vector.ext fun lane bound => ?_
      have on₉ : q₉.exec[(⟨lane, bound⟩ : Fin 64)] = true := by rw [keeps₉.sameExec (by simp)]; exact on₈ _
      exact ((values index small (fun later above _ => by omega) ⟨lane, bound⟩).resolve_left fun off => by
        rw [on₉] at off
        cases off.2).2
  have late : Keeps q₇ q' ((List.range 1).map (p.v + ·) ++ ((List.range 4).map (p.descriptors + ·) ++ (List.range 4).map (p.copies + ·))) [p.s] :=
    (keeps₈.append (keeps₉.append keeps')).mono (List.Subset.refl _) (by simp)
  have whole := (total₆.append keeps₇).append late
  have vregs_ : ∀ index ∈ ([p.place] ++ []) ++ ((List.range 1).map (p.v + ·) ++ ((List.range 4).map (p.descriptors + ·) ++
      (List.range 4).map (p.copies + ·))), p.v ≤ index ∧ index < p.v + 44 := fun index member => by
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, List.mem_map, List.mem_range, place, descriptors,
      GroupProduct.copies] at member
    rcases member with rfl | ⟨k, below, rfl⟩ | ⟨k, below, rfl⟩ | ⟨k, below, rfl⟩ <;> omega
  have full' : q'.pair execReg = BitVec.allOnes 64 := by
    rw [← full₇]
    simp only [Regs.pair]
    rw [late.2 execReg (by simp; omega), late.2 (execReg + 1) (by simp; omega)]
  refine ⟨q', fun index => q₇.sgpr (p.s + 4 + index), q₇.sgpr (p.s + 8), ?_, ⟨?_, fun item small _ => ?_, full', fun lane => ?_, fun lane => ?_,
    fun index small lane => ?_, fun regs place index small => ?_, ?_⟩, fun lane on => ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
  · unfold entryCode
    refine run₁.append (Run.append ?_ (run₃.append (run₄.append ((run₅.append (run₆.append run₇)).append (run₈.append (run₉.append run'))))))
    cases place : p.placeA <;> rw [place] at run₂ <;> exact run₂
  · refine whole.mono (fun index member => ?_) (fun index member => ?_)
    · have := vregs_ index member
      exact List.mem_append_left _ (List.mem_map.mpr ⟨index - p.v, List.mem_range.mpr (by omega), by omega⟩)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [sregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range]
      rcases member with (member | member) | member
      · exact .inl ⟨index - p.s, by omega, by omega⟩
      · exact .inr member
      · exact .inl ⟨0, by decide, by omega⟩
  · refine whole.1 _ fun member => ?_
    have := vregs_ _ member
    have := apart.dst item small
    omega
  · have early : q'.mask (p.s + 2) lane = q₁.mask (p.s + 2) lane := by
      refine mask_eq _ _ _ _ ?_ ?_ <;>
        rw [late.2 _ (by simp <;> omega), keeps₇.2 _ (by simp; omega), keeps₆.2 _ (by simp), keeps₅.2 _ List.not_mem_nil,
          keeps₄.2 _ (by simp), keeps₃.2 _ (by simp), step₂.2 _ (by simp)]
    rw [early, saved₁, exec_mask]
  · have same : q'.vgpr p.v = q₈.vgpr p.v := (keeps₉.append keeps').1 _ fun member => by
      simp only [List.mem_append, List.mem_map, List.mem_range, descriptors, GroupProduct.copies] at member
      rcases member with ⟨k, below, equal⟩ | ⟨k, below, equal⟩ <;> omega
    simp only [same]
    exact lanes₈ 0 (by decide) lane
  · have small : @LT.lt Nat instLTNat index 4 := small
    have same : q'.vgpr (p.descriptors + index) = q₉.vgpr (p.descriptors + index) := keeps'.1 _ (by simp [descriptors, GroupProduct.copies]; omega)
    have value := (values₉ index small (fun later above _ => by omega) lane).resolve_left fun off => by
      rw [on₈] at off
      cases off.2
    simp only [same]
    rw [value.2, keeps₈.2 _ (by simp <;> omega)]
  · rw [copied regs place index small]
    have avoids := apart.a
    rw [place] at avoids
    have := avoids index small
    have early : Keeps r q₉ ([p.place] ++ ((List.range 1).map (p.v + ·) ++ (List.range 4).map (p.descriptors + ·))) _ :=
      ((total₆.append keeps₇).append (keeps₈.append keeps₉)).mono (by simp) (List.Subset.refl _)
    refine early.1 _ fun member => ?_
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, descriptors, GroupProduct.place] at member
    rcases member with equal | ⟨k, below, equal⟩ | ⟨k, below, equal⟩ <;> omega
  · rw [late.2 _ (by simp)]
  · have known := first lane on
    cases place : p.placeA with
    | registers regs => trivial
    | memory low high kMajor =>
      rw [place] at known
      have back : ∀ index : Nat, index = p.s + 4 ∨ index = p.s + 5 → q₇.sgpr index = q₂.sgpr index := fun index which => by
        rw [keeps₇.2 _ (by simp; omega), keeps₆.2 _ (by simp; omega), keeps₅.2 _ List.not_mem_nil, keeps₄.2 _ (by simp; omega), keeps₃.2 _ (by simp; omega)]
      exact ⟨(back _ (.inl rfl)).trans known.1, (back _ (.inr rfl)).trans known.2⟩
  · have same := apart.b.1.same keeps₂ (by simp)
    change q₇.sgpr (p.s + 4 + 2) = _
    rw [keeps₇.2 _ (by simp; omega), keeps₆.2 _ (by simp), keeps₅.2 _ List.not_mem_nil, keeps₄.2 _ (by simp),
      value₃ lane (by rw [exec₂]; exact on) fun other active => ?_, same]
    rw [exec₂] at active
    rw [same, same]
    exact (uniform other lane active on).2.1
  · have same := apart.b.2.same total₃ (by simp)
    change q₇.sgpr (p.s + 4 + 3) = _
    rw [keeps₇.2 _ (by simp; omega), keeps₆.2 _ (by simp), keeps₅.2 _ List.not_mem_nil,
      value₄ lane (by rw [exec₃, exec₂]; exact on) fun other active => ?_, same]
    rw [exec₃, exec₂] at active
    rw [same, same]
    exact (uniform other lane active on).2.2.1
  · have mask : ∀ other : Fin 64, q₄.mask p.scale other = r.mask p.scale other := fun other =>
      total₄.sameMask _ (by simp; omega) (by simp; omega) other
    change q₇.sgpr (p.s + 8) = _
    rw [keeps₇.2 _ (by simp; omega)]
    refine value₆ _ (fun other active => ?_) ⟨lane, by rw [exec₅]; exact on⟩
    rw [exec₅] at active
    rw [writes₅.active other (by rw [execs]; exact active)]
    change (if q₄.mask p.scale other then (0xffffffff : Word) else 0) = _
    rw [mask, (uniform other lane active on).2.2.2]

/-- A wave has the registers of its own 64 threads. -/
theorem register_source (r : Regs) (regs : Nat → Nat) (upper row k parts depth bytes : Nat) :
    (fun row => (r.vgpr (regs (groupSource parts depth row k).2.1))[Fin.ofNat 64 (groupSource parts depth row k).1] >>>
        (8 * bytes * (groupSource parts depth row k).2.2) &&& BitVec.ofNat 32 (2 ^ (8 * bytes) - 1)) (32 * upper + row) =
      (r.vgpr (regs (groupSource parts depth row k).2.1))[Fin.ofNat 64 (groupSource parts depth row k).1] >>>
        (8 * bytes * (groupSource parts depth row k).2.2) &&& BitVec.ofNat 32 (2 ^ (8 * bytes) - 1) := by
  have places : (32 * upper + row) % 8 = row % 8 ∧ (32 * upper + row) % 16 = row % 16 ∧ (32 * upper + row) / 16 = 2 * upper + row / 16 := by
    omega
  have thread (rest : Nat) : Fin.ofNat 64 (32 * (2 * upper + row / 16) + 4 * (row % 8) + rest) =
      Fin.ofNat 64 (32 * (row / 16) + 4 * (row % 8) + rest) := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [groupSource, places.1, places.2.1, places.2.2, thread]

end GroupProduct

open GroupProduct in
theorem group_product_expected : GroupProductExpected Group waves := by
  intro program g i own start p apart r uniform
  have sizes := apart.sizes
  obtain ⟨q, words, scale, run, ready, operands⟩ := p.entry_run apart r uniform
  unfold GroupProduct.code
  refine (Performs.run run).append fun m₀ reach₀ after₀ => ?_
  have state₀ : p.RowState r words scale program g i own start 0 m₀ := by
    refine ⟨by rw [after₀.regs]; exact ready, after₀.same, fun _ _ _ _ impossible => by omega, fun lane _ item small => ?_⟩
    have same := ready.dst item small (Nat.zero_le _)
    simp only [after₀.regs, same]
  refine (Performs.range ((p.count + 7) / 8) _ _ m₀ state₀ fun columns inside m reached state =>
    p.columns_performs apart start columns (by omega) m (reach₀.trans reached) state).append fun m₁ reach₁ state => ?_
  obtain ⟨ready₁, same, on, off⟩ := state
  obtain ⟨q', run', restored, keeps'⟩ := copy_pair (m₁.wave g i).regs execReg (p.s + 2)
  refine (Performs.run run').weaken fun m reach after => ?_
  have dst : ∀ item < p.count, (m.wave g i).regs.vgpr (p.dst item) = (m₁.wave g i).regs.vgpr (p.dst item) := fun item _ => by
    rw [after.regs, keeps'.1 _ List.not_mem_nil]
  refine ⟨fun lane active item small => ?_, fun lane idle item small => ?_, same.trans after.same, ?_, ?_⟩
  · obtain ⟨a, b, first, second, value⟩ := (on lane active item small (by omega)).later reach
    have known := operands lane active
    have row : 32 * p.upper.toNat + (16 * (lane.val / 32) + (groupPlace (64 * p.upper.toNat + lane.val) item).1 % 16) =
        (groupPlace (64 * p.upper.toNat + lane.val) item).1 := by
      simp only [groupPlace]
      omega
    refine ⟨a, b, fun k below => ?_, fun k below => ?_, ?_⟩
    · have element := first k below
      have operand := known.a
      unfold ElementA at element
      cases place : p.placeA with
      | memory low high kMajor =>
        rw [place] at element operand
        simp only at element operand ⊢
        rw [operand.1, operand.2, row] at element
        exact element
      | registers regs =>
        rw [place] at element
        simp only at element ⊢
        refine element.trans ((register_source r regs p.upper.toNat _ k (4 / p.a.bytes) p.depth p.a.bytes).symm.trans ?_)
        rw [row]
    · have element := second k below
      unfold ElementB at element
      rw [known.b.1, known.b.2] at element
      exact element
    · have kept := dst item small
      simp only [kept]
      rw [value]
      refine congrArg (fun start => p.sum start a b) ?_
      rw [known.scale]
      split_ifs
      · exact BitVec.allOnes_and
      · exact BitVec.zero_and
  · have kept := dst item small
    simp only [kept]
    exact off lane idle item small
  · rw [after.regs]
    refine Vector.ext fun lane bound => ?_
    change q'.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
    rw [exec_mask, restored, ready₁.saved]
  · rw [after.regs]
    exact (ready₁.keeps.append keeps').mono (by simp) (by simp [GroupProduct.sregs])

end AMDGPU.Lowering.Rows
