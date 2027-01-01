import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Lowering.Instr.TensorRow
import AMDGPU.Lowering.Instr.TransferArriveSpec

/-! Proof for a copy that ends with an arrival. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem transfer_arrive_expected : TransferArriveExpected Group waves := by
  intro program g i own start c fill limit addr place expected bytes apart r limitFree addrFree single operands
    owned pc stop placed rests fresh
  obtain ⟨middle, first, second⟩ := PlacedAt.split placed
  rw [List.length_append]
  refine Reaches.append (tensor_row_expected program g i own start c true fill apart
    (fun item member byte writes => by rw [writes.2.2]; exact owned item member ⟨writes.1, writes.2.1⟩) pc middle first rests
      fresh)
    fun mid reached rests' holds => ?_
  obtain ⟨landed, -, exec, keeps⟩ := holds
  refine (arrive_row_expected program g i own mid none limit addr place expected middle stop second rests'.running rests'.pc
    (fun op member => by rw [rests'.idle] at member; cases member) fun lane on => ?_).weaken fun m _ _ arrived => ?_
  · rw [exec] at on
    rw [keeps.1 limit limitFree, keeps.1 addr addrFree]
    exact operands lane on
  · obtain ⟨before, after, takes, -, word, others, groups, globals⟩ := arrived
    refine ⟨mid, before, after, reached, rests'.idle, landed, takes, fun p q asked stands member same held => ?_, others, groups,
      globals⟩
    have next := (word q stands.valid stands.none same held).1
    have count : activeCount (mid.wave g i).regs = 1 := by
      unfold activeCount at single ⊢
      rw [exec]
      exact single
    rw [count] at next
    have ends := (deferred_arrival_expected p q asked stands).2.1 bytes member
    exact ⟨next, ends, (deferred_arrival_expected _ _ _ ends).2.2.2⟩

end AMDGPU.Lowering.Rows
