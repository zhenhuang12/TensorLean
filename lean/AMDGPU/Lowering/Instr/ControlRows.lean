import AMDGPU.Lowering.Instr.ControlRowsSpec
import AMDGPU.Lowering.Instr.FloatRows
import AMDGPU.Lowering.Instr.ShuffleRows
import AMDGPU.Semantics.MachineLaunchProofs

/-! Proofs for the PTX special registers, `trap` and guarded branches. -/

namespace AMDGPU.Lowering.Rows

theorem gives_one {instr : Instr} {r : Regs} {dst : Nat} {word : Fin 64 → Word} {value : Fin 64 → Nat}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn word)] next)
    (correct : ∀ lane : Fin 64, r.exec[lane] = true → (word lane).toNat = value lane) : Gives [instr] r dst value := by
  obtain ⟨r', run, writes, keeps⟩ := vector_step effect
  refine ⟨r', run, fun lane active => ?_, fun lane off => writes.inactive keeps lane off dst, keeps⟩
  rw [writes.active lane active]
  exact correct lane active

theorem special_register_expected : SpecialRegisterExpected := by
  intro d supported rest g i r dst packed launch held groups active
  obtain ⟨groupX, groupY, groupZ, items⟩ := Dispatch.identifier_expected d supported rest g i
  refine ⟨fun axis needY needZ => ?_, fun axis => ?_, ?_⟩
  · have word : ∀ lane : Fin 64, r.vsrc lane (.vgpr packed) = (launch.vgpr 0)[lane] := fun lane => by
      rw [vsrc_vgpr, held]
    cases axis with
    | x =>
      refine gives_one (fun _ => rfl) fun lane on => ?_
      rw [word]
      change ((0x3ff : Word) &&& _).toNat = _
      rw [BitVec.toNat_and, Nat.and_comm]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 10).trans (items lane (active lane on)).1
    | y =>
      refine gives_one (fun _ => rfl) fun lane on => ?_
      rw [word]
      change (Ops.bfeU32 (launch.vgpr 0)[lane] 10 10).toNat = _
      have field := Ops.bfe_expected.1 (launch.vgpr 0)[lane] 10 10 (by decide) (by decide)
      exact field.trans ((items lane (active lane on)).2.1 (needY rfl))
    | z =>
      refine gives_one (fun _ => rfl) fun lane on => ?_
      rw [word]
      change ((launch.vgpr 0)[lane] >>> 20).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact (items lane (active lane on)).2.2 (needZ rfl)
  · cases axis with
    | x => exact gives_one (fun _ => rfl) fun lane _ => (congrArg BitVec.toNat (groups 0 (by decide : 0 < 3))).trans groupX
    | y => exact gives_one (fun _ => rfl) fun lane _ => (congrArg BitVec.toNat (groups 1 (by decide : 1 < 3))).trans groupY
    | z => exact gives_one (fun _ => rfl) fun lane _ => (congrArg BitVec.toNat (groups 2 (by decide : 2 < 3))).trans groupZ
  · obtain ⟨r₁, run₁, numbers, keeps₁⟩ := lane_number ⟨dst, 0⟩ r
    obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
      (instr := .vop2 .and dst (.scalar (.lit 31)) (.vgpr dst))
      (value := fun lane => VOp2.and.eval 31 (r₁.vgpr dst)[lane]) fun _ => rfl
    have same : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    have off₁ : ∀ lane : Fin 64, r.exec[lane] = false → (r₁.vgpr dst)[lane] = (r.vgpr dst)[lane] := by
      intro lane off
      cases run₁ with
      | cons effect rest =>
        cases rest with
        | cons effect' rest' =>
          cases rest'
          cases effect 0
          cases effect' 0
          have here : r.exec[lane.val] = false := off
          simp [here]
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, fun lane off => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    · rw [writes₂.active lane (by rw [same]; exact on), low_bits, numbers lane on, BitVec.toNat_ofNat]
      simp only [Dispatch.item]
      omega
    · rw [writes₂.inactive keeps₂ lane (by rw [same]; exact off), off₁ lane off]

theorem trap_expected : TrapExpected := by
  intro program access w id size running fetch
  refine ⟨⟨running, ?_⟩, fun w' issue => ?_⟩
  · rw [fetch]
    exact .inr trivial
  · cases issue with
    | regs _ fetch' effect | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect

theorem guarded_branch_expected : GuardedBranchExpected := by
  intro program w w' cond offset size running fetch
  constructor
  · intro issue
    cases issue with
    | regs _ fetch' effect => cases fetch.symm.trans fetch'; cases effect; rfl
    | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · rintro rfl
    exact .regs (writes := []) running fetch rfl

theorem copy_exec (r : Regs) (dst : Nat) :
    ∃ r', Run [.smov64 dst (.reg execReg)] r r' ∧ (∀ lane, r'.mask dst lane = r.mask execReg lane) ∧
      Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [mask_writeS64]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem without_pair (r : Regs) (dst a b : Nat) :
    ∃ r', Run [.sop64 .andn2 dst (.reg a) (.reg b)] r r' ∧
      (∀ lane, r'.mask dst lane = (r.mask a lane && !r.mask b lane)) ∧ Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [setAll_append]
    change Regs.mask (r.setAll (writeS64 dst (r.pair a &&& ~~~r.pair b))) dst lane = _
    rw [mask_writeS64, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true lane.isLt, Bool.true_and]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    rw [setAll_append]
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem guard_lanes_expected : GuardLanesExpected := by
  intro saved p r free apart low
  obtain ⟨a, runA, copied, keepsA⟩ := copy_exec r saved
  obtain ⟨b, runB, both, keepsB⟩ := and_pair a execReg saved p
  obtain ⟨c, runC, rest, keepsC⟩ := without_pair b execReg saved p
  have heldP : ∀ lane, a.mask p lane = r.mask p lane := keepsA.sameMask p
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have heldP' : ∀ lane, b.mask p lane = a.mask p lane := keepsB.sameMask p
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have heldS : ∀ lane, b.mask saved lane = a.mask saved lane := keepsB.sameMask saved
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have heldS' : ∀ lane, c.mask saved lane = b.mask saved lane := keepsC.sameMask saved
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine ⟨b, c, runA.append runB, runC, fun lane => ?_, fun lane => ?_, fun lane => ?_,
    (keepsA.append keepsB).mono (by simp) (by simp), keepsC⟩
  · rw [exec_mask, exec_mask, both, copied, heldP]
  · rw [exec_mask, exec_mask, rest, heldS, copied, heldP', heldP]
  · rw [heldS', heldS, copied, exec_mask]

end AMDGPU.Lowering.Rows
