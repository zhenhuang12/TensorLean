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

/-- With one coherent memory a completed load is `regWrites`. -/
theorem loaded_coherent (op : Pending) (memory : Space → Memory) :
    op.loaded (fun _ _ => memory op.space) = op.regWrites memory := by
  cases op with
  | sload | store | rmw | deliver => simp only [loaded, regWrites, space]
  | tload => rfl
  | vload space dst mask addresses =>
    simp only [loaded, regWrites, Pending.space]
    refine List.map_congr_left fun entry _ => ?_
    refine congrArg (RegWrite.v _ _) (Vector.ext fun lane bound => ?_)
    simp only [Vector.getElem_ofFn, Vector.getElem_map, Fin.getElem_fin]

theorem loaded_dst {op : Pending} {views} {write} (h : write ∈ op.loaded views) :
    match write with
    | .s dst _ => dst ∈ op.sregs
    | .v dst _ _ => dst ∈ op.vregs
    | .scc _ => False := by
  cases op with
  | store | rmw => simp [loaded] at h
  | tload =>
    simp only [loaded, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [vregs]
  | sload | vload | deliver =>
    simp only [loaded, List.mem_map] at h
    obtain ⟨entry, member, rfl⟩ := h
    have := List.snd_lt_of_mem_zipIdx member
    simp only [sregs, vregs, List.mem_map, List.mem_range]
    exact ⟨entry.2, by simpa using this, rfl⟩

theorem Disjoint.loaded_not_clash {a b : Pending} (h : a.Disjoint b) {views memory} {x y}
    (hx : x ∈ a.loaded views) (hy : y ∈ b.regWrites memory) : ¬x.Clash y := by
  have hx := loaded_dst hx
  have hy := regWrites_dst hy
  cases x <;> cases y <;> simp only [RegWrite.Clash, not_false_eq_true] at *
  · rintro rfl; exact h.2 _ hx hy
  · rintro rfl; exact h.1 _ hx hy

theorem loaded_congr (op : Pending) (views : Nat → Fin 64 → Memory) (memory : Space → Memory)
    (h : ∀ entry ∈ op.reads, ∀ k < 4, ∀ word lane,
      views word lane (entry.2 + k) = memory entry.1 (entry.2 + k)) (r : Regs) :
    r.setAll (op.loaded views) = r.setAll (op.regWrites memory) := by
  have word : ∀ entry ∈ op.reads, ∀ k lane,
      (views k lane).read entry.2 = (memory entry.1).read entry.2 := by
    intro entry member k lane
    have h := fun offset bound => h entry member offset bound k lane
    have zero := h 0 (by omega)
    simp only [Nat.add_zero] at zero
    simp only [Memory.read, h 3 (by omega), h 2 (by omega), h 1 (by omega), zero]
  cases op with
  | store | rmw | deliver => simp only [loaded, regWrites]
  | tload dst addresses source =>
    have item : ∀ (lane : Fin 64) (part : Fin 4) k,
        item (views k lane) addresses[lane] part = item (memory .lds) addresses[lane] part := by
      intro lane part k
      have small : part.val / 2 = 0 ∨ part.val / 2 = 1 := by omega
      have low := word (.lds, addresses[lane]) (List.mem_flatMap.mpr ⟨lane, by simp⟩) k lane
      have high := word (.lds, addresses[lane] + 4) (List.mem_flatMap.mpr ⟨lane, by simp⟩) k lane
      simp only at low high
      rcases small with zero | one
      · simp only [Pending.item, zero, Nat.mul_zero, Nat.add_zero, low]
      · simp only [Pending.item, one, Nat.mul_one, high]
    simp only [loaded, regWrites, transposedFrom, transposed, item]
  | sload dst addresses =>
    congr 1
    refine List.map_congr_left fun entry member => ?_
    have := List.fst_mem_of_mem_zipIdx member
    rw [word (.global, entry.1) (by simpa [reads] using this)]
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
        refine word (space, address) ?_ _ _
        simp only [reads, List.mem_flatMap, List.mem_filterMap]
        refine ⟨entry.1, List.fst_mem_of_mem_zipIdx member, lane, List.mem_finRange _, ?_⟩
        rw [ite_eq_left active]
        simp [found]
    simp only [loaded, regWrites]
    exact Regs.setAll_map_congr _ _ _ single r

theorem reads_space {op : Pending} {entry} (h : entry ∈ op.reads) : entry.1 = op.space := by
  cases op with
  | store | rmw | deliver => simp [reads] at h
  | tload =>
    simp only [reads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨_, -, rfl | rfl⟩ := h <;> rfl
  | sload =>
    simp only [reads, List.mem_map] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl
  | vload space dst mask addresses =>
    simp only [reads, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨lanes, -, lane, -, h⟩ := h
    split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · cases h

/-- A load depends only on the bytes it reads. -/
theorem regWrites_agree (op : Pending) (memory memory' : Space → Memory) (r : Regs)
    (h : ∀ entry ∈ op.reads, ∀ k < 4,
      memory entry.1 (entry.2 + k) = memory' entry.1 (entry.2 + k)) :
    r.setAll (op.regWrites memory) = r.setAll (op.regWrites memory') := by
  rw [← loaded_coherent op memory]
  refine loaded_congr op _ memory' (fun entry read k bound _ _ => ?_) r
  rw [← h entry read k bound, reads_space read]

/-- Operations on global memory see the same memory in every barrier interval. -/
theorem regWrites_global {op : Pending} (h : op.space = .global) {memory memory' : Space → Memory}
    (same : memory .global = memory' .global) : op.regWrites memory = op.regWrites memory' := by
  cases op with
  | store | rmw | deliver => simp only [regWrites]
  | tload => cases h
  | sload => simp only [regWrites, same]
  | vload space =>
    simp only [Pending.space] at h
    simp only [regWrites, h, same]

theorem stores_eq_nil {op : Pending} {space} (h : op.space ≠ space) : op.stores space = [] := by
  cases op with
  | store target => exact ite_eq_right h
  | _ => rfl

theorem written_eq_nil {op : Pending} {space} (h : op.space ≠ space) : op.written space = [] := by
  cases op with
  | store target | rmw target => exact ite_eq_right h
  | _ => rfl

/-- An operation that is not atomic writes what it stores. -/
theorem plain_land {op : Pending} (plain : op.atomic = none) :
    op.land = Memory.writes ∧ ∀ space, op.written space = op.stores space := by
  cases op with
  | rmw => cases plain
  | _ => exact ⟨rfl, fun _ => rfl⟩

end Pending

end AMDGPU
