import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Sums
import AMDGPU.Semantics.Atomic

/-! Atomic operations whose lanes address different cells. The order of the lanes does not show. -/

namespace AMDGPU.Atomic

/-- The operation with a single active lane. -/
def only (op : Atomic) (lane : Fin 64) : Atomic :=
  { op with mask := Vector.ofFn fun other : Fin 64 => op.mask[other] && other = lane }

theorem only_address (op : Atomic) (lane : Fin 64) :
    (op.only lane).address? lane = op.address? lane := by simp [only, address?]

theorem only_action (op : Atomic) (lane : Fin 64) : (op.only lane).action = op.action := by
  unfold only; rfl

theorem only_size (op : Atomic) (lane : Fin 64) : (op.only lane).size = op.size := by
  simp only [size, only_action]

theorem only_touches {op : Atomic} {lane : Fin 64} {byte : Nat}
    (touches : (op.only lane).Touches byte) :
    ∃ address, op.address? lane = some address ∧ address ≤ byte ∧ byte < address + op.size := by
  obtain ⟨other, address, found, inside⟩ := touches
  have same : other = lane := by
    by_contra different
    simp [only, address?, different] at found
  rw [same, only_address] at found
  rw [only_size] at inside
  exact ⟨address, found, inside⟩

theorem only_step (op : Atomic) (lane : Fin 64) (memory : Memory) :
    (op.only lane).step memory lane = op.step memory lane := by
  simp only [step, only_address, only_action]

theorem only_upper (op : Atomic) (lane : Fin 64) (memory : Memory) :
    (op.only lane).upper memory lane = op.upper memory lane := by
  unfold upper
  rw [only_address]

theorem step_outside {op : Atomic} {lane : Fin 64} {byte : Nat} (memory : Memory)
    (outside : ∀ address, op.address? lane = some address →
      ¬(address ≤ byte ∧ byte < address + op.size)) :
    (op.step memory lane).1 byte = memory byte := by
  rw [← only_step]
  refine step_untouched (fun touches => ?_) memory lane
  obtain ⟨address, found, inside⟩ := only_touches touches
  exact outside address found inside

/-- A lane sees and changes its own cell only. -/
theorem step_own {op : Atomic} {lane : Fin 64} {a b : Memory}
    (same : ∀ address, op.address? lane = some address → ∀ k < op.size,
      a (address + k) = b (address + k)) :
    (∀ address, op.address? lane = some address → ∀ k < op.size,
      (op.step a lane).1 (address + k) = (op.step b lane).1 (address + k)) ∧
    (op.step a lane).2 = (op.step b lane).2 ∧
      (op.size = 8 → op.upper a lane = op.upper b lane) := by
  have agree : (op.only lane).Agree a b := fun byte touches => by
    obtain ⟨address, found, low, high⟩ := only_touches touches
    have := same address found (byte - address) (by omega)
    rwa [Nat.add_sub_cancel' low] at this
  have steps := step_congr agree lane
  rw [only_step, only_step] at steps
  refine ⟨fun address found k small => steps.1 _ ⟨lane, address, ?_, Nat.le_add_right _ _, ?_⟩,
    steps.2, fun wide => ?_⟩
  · rw [only_address, found]
  · rw [only_size]; exact Nat.add_lt_add_left small _
  · unfold upper
    cases found : op.address? lane with
    | none => rfl
    | some address =>
      simp only [Option.map_some, Option.getD_some]
      exact read_congr agree (by rw [only_address, found])
        (by rw [only_size]; omega)

/-- After the lanes have taken their turns in any order, a cell holds what its lane alone leaves there. -/
theorem run_apart {op : Atomic} (apart : op.Apart) (start : Memory) :
    ∀ (lanes : List (Fin 64)) (memory : Memory), lanes.Nodup →
      (∀ lane ∈ lanes, ∀ address, op.address? lane = some address → ∀ k < op.size,
        memory (address + k) = start (address + k)) →
      ∀ lane address, op.address? lane = some address → ∀ k < op.size,
        op.run memory lanes (address + k) =
          if lane ∈ lanes then (op.step start lane).1 (address + k) else memory (address + k) := by
  intro lanes
  induction lanes with
  | nil => intro _ _ _ _ _ _ _ _; rfl
  | cons first rest ih =>
    intro memory nodup known lane address found k small
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    have away : ∀ other, other ≠ first → ∀ place, op.address? other = some place →
        ∀ k < op.size, (op.step memory first).1 (place + k) = memory (place + k) := by
      intro other different place found k small
      refine step_outside memory fun address here inside => ?_
      have := apart other first place address different found here
      omega
    refine (ih (op.step memory first).1 nodup (fun other member place found k small =>
      (away other (fun same => fresh (same ▸ member)) place found k small).trans
        (known other (List.mem_cons_of_mem _ member) place found k small))
      lane address found k small).trans ?_
    by_cases here : lane = first
    · subst here
      rw [ite_eq_right fresh, ite_eq_left List.mem_cons_self]
      exact (step_own fun place found => known lane List.mem_cons_self place found).1
        address found k small
    · simp only [List.mem_cons, here, false_or, away lane here address found k small]

/-- Every lane returns what memory held before the operation. -/
theorem results_apart {op : Atomic} (apart : op.Apart) (start memory : Memory)
    (known : ∀ lane address, op.address? lane = some address → ∀ k < op.size,
      memory (address + k) = start (address + k)) {order : List (Fin 64)} (nodup : order.Nodup) :
    op.regWrites memory order = op.results fun _ => start := by
  have own : ∀ lane address, op.address? lane = some address → ∀ k < op.size,
      op.run memory (order.takeWhile (· ≠ lane)) (address + k) = start (address + k) := by
    intro lane address found k small
    have fresh : lane ∉ order.takeWhile (· ≠ lane) := fun member => by
      have := List.all_takeWhile (p := (· ≠ lane)) (l := order)
      simpa using List.all_eq_true.mp this lane member
    rw [run_apart apart start _ _ (nodup.sublist (List.takeWhile_sublist _))
      (fun other _ => known other) lane address found k small, ite_eq_right fresh]
    exact known lane address found k small
  have each := fun lane => step_own (own lane)
  unfold regWrites results
  cases action : op.action with
  | word => simp only [fun lane => (each lane).2.1]
  | wide =>
    simp only [fun lane => (each lane).2.1,
      fun lane => (each lane).2.2 (by simp only [size, action])]

theorem mem_lanes {op : Atomic} {lane : Fin 64} {address : Nat}
    (found : op.address? lane = some address) : lane ∈ op.lanes := by
  simp [lanes, found]

end AMDGPU.Atomic
