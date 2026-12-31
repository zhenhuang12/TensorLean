import AMDGPU.Reconstruct.ReloadSpec
import AMDGPU.Reconstruct.Schedule
import AMDGPU.Semantics.MachineReload

/-! Proofs of `ReloadSpec`. -/

namespace AMDGPU

namespace Plan

theorem reload_expected : ReloadExpected := by
  intro Group waves P program access g i x count dst slot size fits active fetch older apart
  refine ⟨_, .reload P active fetch (fun op member => ?_) apart rfl, rfl, rfl, ⟨_, rfl⟩, ?_⟩
  · obtain ⟨first, mask, values, rfl, scratch⟩ := older op member
    exact Pending.scratch_blocks fits scratch
  · simp only [push, Pending.writes_deliver]
    obtain ⟨scalars, -, lanes⟩ := Machine.setAll_block dst x.regs.exec
      (x.regs.block (scratchReg + slot) count) count x.regs
    refine ⟨scalars, fun reg lane => (lanes reg lane).trans ?_⟩
    by_cases inside : dst ≤ reg ∧ reg < dst + count
    · have short : reg - dst < count := by omega
      simp only [Regs.block, short, ite_true, Nat.add_assoc]
    · rw [ite_eq_right fun h => inside h.2, ite_eq_right fun h => inside h.2]

theorem reload_limits_expected : ReloadLimitsExpected := by
  rintro Group waves P program access g i x y count dst slot size fetch ⟨op, member, hazard⟩ next
  have quiet : ∀ {instr size'}, program x.pc = some (instr, size') → x.Quiet instr → False :=
    fun fetch' quiet => by
      cases fetch.symm.trans fetch'
      have := quiet.lgkm op member
      rw [hazard] at this
      cases this
  cases next.moves_none with
  | memory _ fetch' free => exact quiet fetch' free
  | regs _ fetch' clear | wait _ fetch' clear | exit _ fetch' clear => exact quiet fetch' (.of_clear clear)
  | barrier _ fetch' effect => exact quiet fetch' (.of_clear fun op _ => barrier_no_hazard effect op)

/-- What a load from scratch or global memory issues. -/
theorem _root_.AMDGPU.Instr.load_plain {instr : Instr} {r next op} (kind : instr.loadKind?.isSome = true)
    (effect : instr.effect r next = .memory .vm op) : op.isLate = false ∧ ∀ space, op.written space = [] := by
  unfold Instr.loadKind? at kind
  split at kind
  · simp only [Instr.effect, Effect.memory.injEq] at effect
    obtain ⟨-, rfl⟩ := effect
    exact ⟨rfl, fun _ => rfl⟩
  · simp only [Instr.effect] at effect
    split at effect
    · cases effect
    · simp only [Effect.memory.injEq] at effect
      obtain ⟨-, rfl⟩ := effect
      exact ⟨rfl, fun _ => rfl⟩
  all_goals first
    | (simp only [Instr.effect] at effect
       split at effect
       · cases effect
       · rename_i found
         first
         | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found
            cases effect; exact ⟨rfl, fun _ => rfl⟩)
         | (cases found; cases effect; exact ⟨rfl, fun _ => rfl⟩))
    | cases kind

theorem load_step_expected : LoadStepExpected := by
  rintro Group waves P program access g i x y instr size op ⟨old, same⟩ active fetch effect
  have kind : instr.loadKind?.isSome = true := by
    have := (Machine.sameLoad_iff old instr).mp same
    exact this.2 ▸ this.1
  obtain ⟨plain, load⟩ := Instr.load_plain kind effect
  constructor
  · intro next
    have other {instr' size' effect'} (fetch' : program x.pc = some (instr', size'))
        (found : instr'.effect x.regs (x.pc + size') = effect') : effect' = .memory .vm op := by
      cases fetch.symm.trans fetch'
      exact found.symm.trans effect
    cases next.moves_none with
    | memory _ fetch' quiet found holds reads =>
      cases fetch.symm.trans fetch'
      cases effect.symm.trans found
      have vm (old) (member : old ∈ x.vm) := mt (Machine.blocks_iff old instr).mpr (by simp [quiet.vm old member])
      have lgkm (old) (member : old ∈ x.lgkm) := mt (Machine.hazard_iff old instr).mpr (by simp [quiet.lgkm old member])
      refine ⟨fun old member => ?_, fun old member reg writes reads => ?_, fun old member reg writes reads => ?_,
        holds.allowed, reads (Pending.isAtomic_late plain), emit_push (.inl (Pending.isAtomic_late plain))⟩
      · rcases List.mem_append.mp member with member | member
        · exact ⟨fun reg writes reads => vm old member (.inl ⟨reg, writes, reads⟩),
            fun reg writes reads => vm old member (.inr (.inl ⟨reg, writes, reads⟩))⟩
        · exact ⟨fun reg writes reads => lgkm old member (.inr ⟨reg, writes, reads⟩),
            fun reg writes reads => lgkm old member (.inl ⟨reg, writes, .inl reads⟩)⟩
      · by_contra different
        exact vm old member (.inr (.inr ⟨reg, writes, reads, different⟩))
      · exact lgkm old member (.inl ⟨reg, writes, .inr reads⟩)
    | regs _ fetch' _ found | wait _ fetch' _ found | exit _ fetch' _ found | barrier _ fetch' found =>
      cases other fetch' found
  · rintro ⟨free, writes, apart, allowed, reads, rfl⟩
    refine .replace active fetch (fun old member => ?_) (fun old member => ?_) effect allowed load reads plain
    · rw [Bool.eq_false_iff, Ne, Machine.blocks_iff]
      have free := free old (List.mem_append_left _ member)
      rintro (⟨reg, a, b⟩ | ⟨reg, a, b⟩ | ⟨reg, a, b, different⟩)
      · exact free.1 reg a b
      · exact free.2 reg a b
      · exact different (writes old member reg a b)
    · rw [Bool.eq_false_iff, Ne, Machine.hazard_iff]
      have free := free old (List.mem_append_right _ member)
      rintro (⟨reg, a, b | b⟩ | ⟨reg, a, b⟩)
      · exact free.2 reg a b
      · exact apart old member reg a b
      · exact free.1 reg a b

end Plan

end AMDGPU
