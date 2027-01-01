import AMDGPU.Reconstruct.TwinRuns
import AMDGPU.Symbolic.MetaTheory.Elements
import AMDGPU.Symbolic.MetaTheory.Rounds

/-! Accesses that store several words to LDS are aligned if `cellsAligned` accepts them. -/

namespace AMDGPU.Symbolic

open Lanes Separation Wide Timeline

attribute [local irreducible] ones full ofWords pack

variable {atoms : Nat → Word} {env : Env} {G : Graph} {forms : Log (Option Wide)}

theorem cells_aligned (known : Known? atoms env G forms) {low high offset : Id} {data : List (Nat × Id)} {words : Nat}
    (ok : cellsAligned forms offset data words = true) :
    AlignedStores ((SymOp.store low high (.lds offset) data words).denote env G) := by
  unfold cellsAligned at ok
  split at ok
  swap
  · cases ok
  rename_i numbers form
  have number (lane : Fin 64) : Lanes.lane numbers lane = (G.value env offset lane).toNat := by
    rw [constant_of_stands (known _ _ form)]
    exact read_expected _ lane
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range] at ok
  obtain ⟨known, whole, each⟩ := ok
  have known : words = 2 ∨ words = 4 := known.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  have whole := Nat.eq_of_beq_eq_true whole
  intro index entry found
  simp only [SymOp.denote, Address.space, Pending.stores, ite_true, lds_byte, Option.map_some,
    List.filterMap_eq_map'] at found
  have some : 0 < data.length := by
    by_contra none
    have : data = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp at found
  obtain ⟨lane, -, full, entryAt, all⟩ := flatMap_block some _ (fun lane _ => by
    split
    · exact .inl (by simp)
    · exact .inr rfl) found
  have enabled : (laneMask env G low high)[lane] = true := by
    by_contra off
    rw [ite_eq_right off] at full
    exact absurd full.symm (Nat.ne_of_gt some)
  simp only [enabled, ite_true] at all
  obtain ⟨accesses, length⟩ := Nat.dvd_of_mod_eq_zero whole
  have small := Nat.mod_lt index some
  have split := Nat.div_add_mod index data.length
  have block : data.length * (index / data.length) = words * (accesses * (index / data.length)) := by
    rw [length, Nat.mul_assoc]
  have inverse : index / data.length * data.length = words * (accesses * (index / data.length)) := by
    rw [Nat.mul_comm, block]
  generalize accesses * (index / data.length) = before at block inverse
  generalize index % data.length = rest at small split
  have positive : 0 < words := by omega
  have access : rest / words < data.length / words := by
    rw [length, Nat.mul_div_cancel_left _ positive]
    exact Nat.div_lt_of_lt_mul (length ▸ small)
  obtain ⟨follow, aligned⟩ := each _ access
  have aligned := Nat.eq_of_beq_eq_true (aligned lane lane.isLt)
  rw [number] at aligned
  generalize (data.getD (words * (rest / words)) (0, 0)).1 = first at follow aligned
  have parts (k : Nat) (less : k < words) : ∃ value, (((List.finRange 64).flatMap fun lane =>
      if (laneMask env G low high)[lane] = true then data.map fun entry =>
        ((G.value env offset lane).toNat + entry.1, G.value env entry.2 lane) else [])[index / words * words + k]?) =
          Option.some ((G.value env offset lane).toNat + first + 4 * k, value) := by
    have inside : words * (rest / words) + k < data.length := by
      have := Nat.mul_le_mul_left words (Nat.succ_le_of_lt access)
      rw [Nat.mul_succ, length, Nat.mul_div_cancel_left _ positive] at this
      omega
    have place : index / words * words + k = index / data.length * data.length + (words * (rest / words) + k) := by
      rw [inverse, ← split, block, Nat.mul_add_div positive, Nat.add_mul]
      rw [Nat.mul_comm before, Nat.mul_comm (rest / words)]
      omega
    have follows := Nat.eq_of_beq_eq_true (follow k less)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at follows
    refine ⟨G.value env data[words * (rest / words) + k].2 lane, ?_⟩
    rw [place, all _ inside, List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some, follows, Nat.add_assoc]
  refine ⟨(G.value env offset lane).toNat + first, ?_⟩
  simp only [SymOp.denote, Address.space, lds_byte, Option.map_some, List.filterMap_eq_map']
  rcases known with rfl | rfl
  · obtain ⟨a, atA⟩ := parts 0 (by decide)
    obtain ⟨b, atB⟩ := parts 1 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at atA atB
    exact ⟨_, by simp only [Pending.access?, atA, atB, Option.bind_eq_bind, Option.bind_some, ite_true]; rfl, aligned⟩
  · obtain ⟨a, atA⟩ := parts 0 (by decide)
    obtain ⟨b, atB⟩ := parts 1 (by decide)
    obtain ⟨c, atC⟩ := parts 2 (by decide)
    obtain ⟨d, atD⟩ := parts 3 (by decide)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at atA atB atC atD
    exact ⟨_, by simp only [Pending.access?, atA, atB, atC, atD, Option.bind_eq_bind, Option.bind_some, and_self,
      ite_true]; rfl, aligned⟩

/-- An operation that stores to LDS and has a place either has accesses of one word or less, or is aligned. -/
theorem placed_cells {setting : Setting} (known : Known? atoms env G forms) {interval : Nat} {op : SymOp}
    (placed : (Event.access interval op).placed G forms setting.coordinates setting.tensors setting.short
      setting.arguments = true) (stores : (op.denote env G).stores .lds ≠ []) :
    (op.denote env G).width = (op.denote env G).size ∨ AlignedStores (op.denote env G) := by
  unfold Event.placed at placed
  cases op with
  | store low high address data words =>
    cases address with
    | lds offset =>
      rcases Bool.or_eq_true_iff.mp placed with one | wide
      · obtain rfl := Nat.eq_of_beq_eq_true one
        exact .inl rfl
      · exact .inr (cells_aligned known wide)
    | global | buffer => exact absurd rfl stores
  | nstore => exact .inl rfl
  | _ => exact absurd rfl stores

end AMDGPU.Symbolic
