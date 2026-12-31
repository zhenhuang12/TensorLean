import AMDGPU.Lowering.Instr.WarpProductSpec
import AMDGPU.Lowering.Instr.Gather
import AMDGPU.Lowering.Instr.Product
import AMDGPU.Lowering.Instr.MatrixRows

/-! Proofs for the moves of accumulators, `tcgen05.ld` and `tcgen05.st`. -/

namespace AMDGPU.Lowering.Rows

theorem tile_load_expected : TileLoadExpected := by
  intro t r low tiles regs differ
  obtain ⟨r₁, run₁, words, keeps₁⟩ := gather_expected t.s t.v t.count
    (fun item lane => .of (t.holder (t.place item lane).1 (t.place item lane).2).1
      (t.holder (t.place item lane).1 (t.place item lane).2).2) r (by
        rintro item small lane _ _ ⟨⟩
        exact tiles item small lane)
  obtain ⟨r₂, run₂, keeps₂, values⟩ := vector_list (fun item => .vop1 .mov (t.regs item) (.vgpr (t.v + item))) t.regs
    (fun item q lane => (q.vgpr (t.v + item))[lane]) (fun _ _ _ => rfl) r₁ t.count fun item small q keeps => by
      funext lane
      have same : q.vgpr (t.v + item) = r₁.vgpr (t.v + item) := keeps.1 _ fun member => by
        obtain ⟨other, below, equal⟩ := List.mem_map.mp member
        have equal : t.regs other = t.v + item := equal
        have := regs other (by have := List.mem_range.mp below; omega)
        omega
      simp only [same]
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simpa using low)
  refine ⟨r₂, run₁.append run₂, fun item small lane => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  have value := values item small (fun later above below equal => by
    have := differ later below item small equal
    omega) lane
  have away : r₁.vgpr (t.regs item) = r.vgpr (t.regs item) := keeps₁.1 _ fun member => by
    obtain ⟨k, below, equal⟩ := List.mem_map.mp member
    have equal : t.v + k = t.regs item := equal
    have := regs item small
    have := List.mem_range.mp below
    omega
  rw [exec] at value
  rcases value with ⟨kept, off⟩ | ⟨on, value⟩
  · rw [off, kept]
    simp only [away]
    rfl
  · rw [on, value, words item small lane]
    rfl

theorem store_entries (t : TileMove) (entries : List (Nat × Fin 64)) (unique : entries.Nodup) (r : Regs)
    (differ : ∀ i ∈ entries, ∀ j ∈ entries, t.holder (t.place i.1 i.2).1 (t.place i.1 i.2).2 =
      t.holder (t.place j.1 j.2).1 (t.place j.1 j.2).2 → i = j)
    (apart : ∀ i ∈ entries, ∀ j ∈ entries, (t.holder (t.place i.1 i.2).1 (t.place i.1 i.2).2).1 ≠ t.regs j.1) :
    ∃ r', Run (entries.flatMap fun entry => t.storeLane entry.1 entry.2) r r' ∧
      (∀ i ∈ entries, (r'.vgpr (t.holder (t.place i.1 i.2).1 (t.place i.1 i.2).2).1)[
        (t.holder (t.place i.1 i.2).1 (t.place i.1 i.2).2).2] = (r.vgpr (t.regs i.1))[i.2]) ∧
      (∀ (register : Nat) (lane : Fin 64), (∀ i ∈ entries, t.holder (t.place i.1 i.2).1 (t.place i.1 i.2).2 ≠ (register, lane)) →
        (r'.vgpr register)[lane] = (r.vgpr register)[lane]) ∧
      ∀ index, index ≠ t.s → r'.sgpr index = r.sgpr index := by
  induction entries generalizing r with
  | nil => exact ⟨r, .nil r, fun _ member => absurd member List.not_mem_nil, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons first rest step =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ := gather_lane t.s (t.holder (t.place first.1 first.2).1 (t.place first.1 first.2).2).1
      (t.holder (t.place first.1 first.2).1 (t.place first.1 first.2).2).2 (.of (t.regs first.1) first.2) r
    obtain ⟨r₂, run₂, values₂, others₂, scalars₂⟩ := step unique r₁
      (fun i inside j inside' => differ i (.tail _ inside) j (.tail _ inside'))
      fun i inside j inside' => apart i (.tail _ inside) j (.tail _ inside')
    refine ⟨r₂, run₁.append run₂, fun i member => ?_, fun register lane outside => ?_, fun index other => ?_⟩
    · rcases List.mem_cons.mp member with rfl | inside
      · refine (others₂ _ _ fun j inside equal => fresh (differ j (.tail _ inside) i (.head _) equal ▸ inside)).trans ?_
        exact (value₁ _).trans (ite_eq_left rfl)
      · rw [values₂ i inside]
        have same : r₁.vgpr (t.regs i.1) = r.vgpr (t.regs i.1) := keeps₁.1 _ (by
          rw [List.mem_singleton]
          exact (apart first (.head _) i (.tail _ inside)).symm)
        simp only [same]
    · rw [others₂ register lane fun i inside => outside i (.tail _ inside)]
      by_cases here : register = (t.holder (t.place first.1 first.2).1 (t.place first.1 first.2).2).1
      · subst here
        rw [value₁, ite_eq_right]
        exact fun equal => outside first (.head _) (Prod.ext rfl equal.symm)
      · have same : r₁.vgpr register = r.vgpr register := keeps₁.1 _ (by simpa using here)
        simp only [same]
    · exact (scalars₂ index other).trans (keeps₁.2 index (by simpa using other))

theorem tile_store_expected : TileStoreExpected := by
  intro t lanes r unique entry stored differ apart
  have members : ∀ i : Nat × Fin 64, i ∈ (List.range t.count).flatMap (fun item => lanes.map (item, ·)) ↔ stored i := by
    rintro ⟨item, lane⟩
    simp [stored]
  obtain ⟨r', run, values, others, scalars⟩ := store_entries t ((List.range t.count).flatMap fun item => lanes.map (item, ·))
    (List.nodup_flatMap.mpr ⟨fun item _ => unique.map fun a b equal => (Prod.mk.inj equal).2,
      (List.nodup_range (n := t.count)).imp fun other => by
        rw [Function.onFun, List.disjoint_left]
        intro i first second
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp first
        obtain ⟨_, -, equal⟩ := List.mem_map.mp second
        exact other (Prod.mk.inj equal).1.symm⟩) r
    (fun i inside j inside' => differ i j ((members i).mp inside) ((members j).mp inside'))
    fun i inside j inside' => apart i ((members i).mp inside) j.1 ((members j).mp inside').1
  exact ⟨r', run, fun i inside => values i ((members i).mpr inside),
    fun register lane outside => others register lane fun i inside => outside i ((members i).mp inside), scalars⟩

theorem tile_holder_expected : TileHolderExpected := by
  intro t apart row column row' column' equal
  have positive : 0 < t.form.side := by rcases side_cases t.form with side | side <;> omega
  obtain ⟨small, rowBack, columnBack⟩ := tile_place t.form _ _ (Nat.mod_lt row positive) (Nat.mod_lt column positive)
  obtain ⟨small', rowBack', columnBack'⟩ := tile_place t.form _ _ (Nat.mod_lt row' positive) (Nat.mod_lt column' positive)
  obtain ⟨registers, lanes⟩ := Prod.mk.inj equal
  have same : (row / t.form.side, column / t.form.side) = (row' / t.form.side, column' / t.form.side) := by
    by_contra other
    have := apart _ _ _ _ other
    omega
  obtain ⟨p, q⟩ := Prod.mk.inj same
  rw [p, q] at registers
  have reg := Nat.add_left_cancel registers
  rw [reg, lanes, rowBack'] at rowBack
  rw [lanes, columnBack'] at columnBack
  have r₁ := Nat.div_add_mod row t.form.side
  have r₂ := Nat.div_add_mod row' t.form.side
  have c₁ := Nat.div_add_mod column t.form.side
  have c₂ := Nat.div_add_mod column' t.form.side
  rw [p, ← rowBack] at r₁
  rw [q, ← columnBack] at c₁
  exact Prod.ext (r₁.symm.trans r₂) (c₁.symm.trans c₂)

end AMDGPU.Lowering.Rows
