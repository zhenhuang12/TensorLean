import AMDGPU.Reconstruct.Commute
import AMDGPU.Semantics.Machine

/-! Loads whose bytes have one visible value return that value in every lane. -/

namespace AMDGPU

theorem Regs.setAll_map_congr {α : Type} (first second : α → RegWrite) (list : List α)
    (h : ∀ x ∈ list, ∀ r : Regs, r.set (first x) = r.set (second x)) (r : Regs) :
    r.setAll (list.map first) = r.setAll (list.map second) := by
  induction list generalizing r with
  | nil => rfl
  | cons x list ih =>
    simp only [Regs.setAll, List.map_cons, List.foldl_cons] at ih ⊢
    rw [h x (by simp), ih fun y hy => h y (by simp [hy])]

namespace Pending

theorem loaded_dst {op : Pending} {views} {write} (h : write ∈ op.loaded views) :
    match write with
    | .s dst _ => dst ∈ op.sregs
    | .v dst _ _ => dst ∈ op.vregs
    | .scc _ => False := by
  cases op with
  | store | nstore | rmw | fill => simp [loaded] at h
  | tload | bload =>
    simp only [loaded, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [vregs]
  | nload =>
    simp only [loaded, List.mem_singleton] at h
    subst h
    simp [vregs]
  | lanewise op =>
    obtain ⟨dst, same, value, rfl⟩ := Atomic.results_dst h
    exact same
  | deliver =>
    simp only [loaded] at h
    split at h
    · simp at h
    · simp only [List.mem_map] at h
      obtain ⟨entry, member, rfl⟩ := h
      have := List.snd_lt_of_mem_zipIdx member
      simp only [vregs, ‹¬_›, ite_false, List.mem_map, List.mem_range]
      exact ⟨entry.2, by simpa using this, rfl⟩
  | sload | vload =>
    simp only [loaded, List.mem_map] at h
    obtain ⟨entry, member, rfl⟩ := h
    have := List.snd_lt_of_mem_zipIdx member
    simp only [sregs, vregs, List.mem_map, List.mem_range]
    exact ⟨entry.2, by simpa using this, rfl⟩

/-- Not a lane-by-lane atomic, whose lanes see each other's effects. -/
def Together (op : Pending) : Prop := ∀ atomic, op ≠ .lanewise atomic

theorem loaded_congr (op : Pending) (views : Nat → Fin 64 → Memory) (memory : Space → Memory)
    (together : op.Together)
    (h : ∀ entry ∈ op.reads, ∀ k < op.size, ∀ word lane,
      views word lane (entry.2 + k) = memory entry.1 (entry.2 + k)) (r : Regs) :
    r.setAll (op.loaded views) = r.setAll (op.regWrites memory) := by
  have word (four : op.size = 4) : ∀ entry ∈ op.reads, ∀ k lane,
      (views k lane).read entry.2 = (memory entry.1).read entry.2 := by
    intro entry member k lane
    have h := fun offset bound => h entry member offset bound k lane
    rw [four] at h
    have zero := h 0 (by omega)
    simp only [Nat.add_zero] at zero
    simp only [Memory.read, h 3 (by omega), h 2 (by omega), h 1 (by omega), zero]
  cases op with
  | lanewise op => exact absurd rfl (together op)
  | store | nstore | rmw | fill | deliver => simp only [loaded, regWrites]
  | bload load =>
    have same : ∀ upper, load.registerFrom views upper = load.register (memory .lds) upper := by
      intro upper
      have at' : ∀ (lane : Fin 64) (part : Fin 8) k, views k lane (load.addresses[lane] + part.val) =
          memory .lds (load.addresses[lane] + part.val) := by
        intro lane part k
        by_cases low : part.val < 4
        · exact h (.lds, load.addresses[lane]) (List.mem_flatMap.mpr ⟨lane, by simp⟩) _ low k lane
        · have := h (.lds, load.addresses[lane] + 4)
            (List.mem_flatMap.mpr ⟨lane, by simp⟩) (part.val - 4)
            (show part.val - 4 < 4 by omega) k lane
          rwa [show load.addresses[lane] + 4 + (part.val - 4) = load.addresses[lane] + part.val by
            omega] at this
      simp only [ByteLoad.registerFrom, ByteLoad.register, at']
    simp only [loaded, regWrites, same]
  | tload dst addresses source =>
    have item : ∀ (lane : Fin 64) (part : Fin 4) k,
        item (views k lane) addresses[lane] part = item (memory .lds) addresses[lane] part := by
      intro lane part k
      have small : part.val / 2 = 0 ∨ part.val / 2 = 1 := by omega
      have low := word rfl (.lds, addresses[lane]) (List.mem_flatMap.mpr ⟨lane, by simp⟩) k lane
      have high := word rfl (.lds, addresses[lane] + 4) (List.mem_flatMap.mpr ⟨lane, by simp⟩) k lane
      simp only at low high
      rcases small with zero | one
      · simp only [Pending.item, zero, Nat.mul_zero, Nat.add_zero, low]
      · simp only [Pending.item, one, Nat.mul_one, high]
    simp only [loaded, regWrites, transposedFrom, transposed, item]
  | nload space load dst mask addresses old =>
    simp only [loaded, regWrites, Regs.setAll, List.foldl_cons, List.foldl_nil, Regs.set]
    rw [mergeLanes_congr]
    intro lane active
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    cases found : addresses[lane.val] with
    | none => rfl
    | some address =>
      refine narrow_congr load _ fun k small => h (space, address) ?_ k small 0 lane
      simp only [reads, List.mem_filterMap]
      exact ⟨lane, List.mem_finRange _, by simp_all⟩
  | sload dst addresses =>
    congr 1
    refine List.map_congr_left fun entry member => ?_
    have := List.fst_mem_of_mem_zipIdx member
    rw [word rfl (.global, entry.1) (by simpa [reads] using this)]
  | vload space dst mask addresses =>
    have single : ∀ entry ∈ addresses.zipIdx, ∀ r : Regs,
        r.set (.v (dst + entry.2) mask
          (Vector.ofFn fun lane => (entry.1[lane].map (views entry.2 lane).read).getD 0)) =
        r.set (.v (dst + entry.2) mask
          (entry.1.map fun address => (address.map (memory space).read).getD 0)) := by
      intro entry member r
      simp only [Regs.set]
      rw [mergeLanes_congr]
      intro lane active
      simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
      cases found : entry.1[lane.val] with
      | none => rfl
      | some address =>
        refine word rfl (space, address) ?_ _ _
        simp only [reads, List.mem_flatMap, List.mem_filterMap]
        refine ⟨entry.1, List.fst_mem_of_mem_zipIdx member, lane, List.mem_finRange _, ?_⟩
        rw [ite_eq_left active]
        simp [found]
    simp only [loaded, regWrites]
    exact Regs.setAll_map_congr _ _ _ single r

theorem reads_space {op : Pending} {entry} (h : entry ∈ op.reads) : entry.1 = op.space := by
  cases op with
  | store | nstore | rmw | deliver => simp [reads] at h
  | lanewise op =>
    obtain ⟨_, -, found⟩ := List.mem_filterMap.mp h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  | tload | bload =>
    simp only [reads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨_, -, rfl | rfl⟩ := h <;> rfl
  | sload =>
    simp only [reads, List.mem_map] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl
  | nload =>
    simp only [reads, List.mem_filterMap] at h
    obtain ⟨lane, -, h⟩ := h
    split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · cases h
  | fill transfer =>
    simp only [reads, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨word, -, lane, -, h⟩ := h
    split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · cases h
  | vload space dst mask addresses =>
    simp only [reads, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨lanes, -, lane, -, h⟩ := h
    split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · cases h

/-- Operations on global memory see the same memory in every barrier interval. -/
theorem regWrites_global {op : Pending} (h : op.space = .global) {memory memory' : Space → Memory}
    (same : memory .global = memory' .global) : op.regWrites memory = op.regWrites memory' := by
  cases op with
  | store | nstore | rmw | fill | deliver => simp only [regWrites]
  | tload | bload => cases h
  | lanewise op =>
    simp only [Pending.space] at h
    simp only [regWrites, h, same]
  | sload => simp only [regWrites, same]
  | vload space | nload space =>
    simp only [Pending.space] at h
    simp only [regWrites, h, same]

theorem stores_eq_nil {op : Pending} {space} (h : op.space ≠ space) : op.stores space = [] := by
  cases op with
  | store | nstore => exact ite_eq_right h
  | _ => rfl

theorem size_pos (op : Pending) : 0 < op.size := by
  cases op with
  | nload _ load => simp only [size, NarrowLoad.size]; split <;> omega
  | nstore _ short => simp only [size]; split <;> omega
  | lanewise op => simp only [size, Atomic.size]; split <;> omega
  | _ => simp [size]

/-- A 64-bit atomic operation is the widest. -/
theorem size_le (op : Pending) (together : op.Together) : op.size ≤ 4 := by
  cases op with
  | nload _ load => simp only [size, NarrowLoad.size]; split <;> omega
  | nstore _ short => simp only [size]; split <;> omega
  | lanewise op => exact absurd rfl (together op)
  | _ => exact Nat.le_refl _

theorem size_atomic {op : Pending} (atomic : op.atomic ≠ none) : op.size = 4 := by
  cases op <;> first | rfl | exact absurd rfl atomic

theorem together {op : Pending} (plain : op.isLate = false) : op.Together := by
  rintro atomic rfl; cases plain

/-- An operation whose values are known at issue writes what it stores. -/
theorem plain_land {op : Pending} (plain : op.isLate = false) :
    (∀ memory order, op.land memory order = memory.put op.size order) ∧
      ∀ space, op.written space = op.stores space := by
  cases op with
  | rmw | lanewise | fill => cases plain
  | _ => exact ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The words of a load into LDS land where `written` says. -/
theorem arrived_written {op : Pending} {views : Nat → Fin 64 → Memory} {space : Space}
    {entry : Nat × Word} (member : entry ∈ op.arrived views space) :
    ∃ value, (entry.1, value) ∈ op.written space := by
  cases op with
  | fill transfer =>
    simp only [arrived] at member
    split at member
    swap
    · cases member
    rename_i lds
    obtain ⟨word, inside, member⟩ := List.mem_flatMap.mp member
    obtain ⟨lane, _, member⟩ := List.mem_filterMap.mp member
    split at member
    swap
    · cases member
    rename_i active
    cases member
    refine ⟨0, ?_⟩
    simp only [written, lds, ite_true]
    exact List.mem_flatMap.mpr ⟨word.1, List.fst_mem_of_mem_zipIdx inside,
      List.mem_filterMap.mpr ⟨lane, List.mem_finRange _, by simp [active]⟩⟩
  | _ => exact ⟨entry.2, member⟩

theorem arrived_nil {op : Pending} {space : Space} (none : op.written space = [])
    (views : Nat → Fin 64 → Memory) : op.arrived views space = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun entry member => ?_
  obtain ⟨value, writes⟩ := arrived_written member
  rw [none] at writes
  cases writes

end Pending

end AMDGPU
