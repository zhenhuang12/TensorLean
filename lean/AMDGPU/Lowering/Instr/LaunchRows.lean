import AMDGPU.Lowering.Instr.Among
import AMDGPU.Lowering.Instr.ControlRows
import AMDGPU.Lowering.Instr.LaunchRowsSpec
import AMDGPU.Lowering.Instr.Memory

/-! Proofs for the special registers that the launch passes in memory or in user SGPRs. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem word_bytes (memory : Memory) (place : Nat) : (memory.read place).toNat =
    (memory place).toNat + 256 * ((memory (place + 1)).toNat + 256 * ((memory (place + 2)).toNat + 256 * (memory (place + 3)).toNat)) := by
  have b0 := (memory place).isLt
  have b1 := (memory (place + 1)).isLt
  have b2 := (memory (place + 2)).isLt
  rw [Memory.read, BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt b2, ← Nat.shiftLeft_add_eq_or_of_lt b1, ← Nat.shiftLeft_add_eq_or_of_lt b0]
  simp only [Nat.shiftLeft_eq]
  omega

theorem kernarg_word (d : Lowering.Dispatch) (place : Nat) : d.kernargNat place 4 = (d.kernarg.read place).toNat := by
  rw [word_bytes]
  simp [Lowering.Dispatch.kernargNat, List.range_succ]

theorem kernarg_half (d : Lowering.Dispatch) (offset : Nat) (even : offset % 2 = 0) : d.kernargNat offset 2 =
    (d.kernarg.read (4 * (offset / 4))).toNat / 2 ^ (8 * (offset % 4)) % 2 ^ 16 := by
  obtain ⟨q, part, bound, rfl⟩ : ∃ q part, part < 2 ∧ offset = 4 * q + 2 * part := ⟨offset / 4, offset % 4 / 2, by omega, by omega⟩
  have b0 := (d.kernarg (4 * q)).isLt
  have b1 := (d.kernarg (4 * q + 1)).isLt
  have b2 := (d.kernarg (4 * q + 2)).isLt
  have b3 := (d.kernarg (4 * q + 3)).isLt
  rw [show (4 * q + 2 * part) / 4 = q by omega, show (4 * q + 2 * part) % 4 = 2 * part by omega, word_bytes]
  simp only [Lowering.Dispatch.kernargNat, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldr_cons, List.foldr_nil, Nat.add_zero, Nat.mul_zero]
  obtain rfl | rfl : part = 0 ∨ part = 1 := by omega
  all_goals simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow, Nat.div_one, Nat.add_assoc, Nat.reduceAdd]
  all_goals omega

theorem extent_register_expected : ExtentRegisterExpected Group waves := by
  intro program g i own start d abi hidden offset dst s base legal listed aligned free r pointer held
  obtain ⟨inside, value⟩ := legal.hidden _ listed
  obtain ⟨op, effect, lands⟩ := load_param_expected (Group := Group) (waves := waves) r 1 s base (4 * (offset / 4)) 0
  have effect' : ∀ next, (Instr.sload 1 s base (4 * (offset / 4))).effect r next = .memory .lgkm op := by
    intro next
    rw [← effect]
    simp only [Instr.effect]
  have calm : op.spills = [] := by
    simp only [Instr.effect, Effect.memory.injEq] at effect
    rw [← effect.2]
    rfl
  refine (Performs.memory effect' calm).append fun mid reached done => ?_
  obtain ⟨at', rest, result, done⟩ := done
  obtain ⟨words, keeps, global, lds⟩ := lands at' g i rest result done.allowed
  rw [← done.kept, done.regs] at keeps
  rw [← done.kept] at words
  have word : (mid.wave g i).regs.sgpr s = d.kernarg.read (4 * (offset / 4)) := by
    refine (read_bytes d.kernarg _ _ fun k small => ?_).symm
    have seen := (words 0 Nat.zero_lt_one).1 k small
    rw [pointer, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.add_assoc] at seen
    exact (held _ done.before _ _ seen).symm
  have exec : (mid.wave g i).regs.exec = r.exec := keeps.sameExec (by simp; omega)
  have finish : ∀ (instr : Instr) (word : Word), (∀ next, instr.effect (mid.wave g i).regs next =
      .regs [.v dst (mid.wave g i).regs.exec (Vector.ofFn fun _ => word)] next) → word.toNat = d.hiddenValue hidden →
      Performs program g i own [instr] mid fun m =>
        (∀ lane : Fin 64, r.exec[lane] = true → ((m.wave g i).regs.vgpr dst)[lane].toNat = d.hiddenValue hidden) ∧
        (∀ lane : Fin 64, r.exec[lane] = false → ((m.wave g i).regs.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
        OwnSame own g start m ∧ Keeps r (m.wave g i).regs [dst] [s] := by
    intro instr word effect right
    obtain ⟨r', run, writes, keeps'⟩ := vector_step effect
    refine (Performs.run run).weaken fun m _ after => ?_
    rw [after.regs]
    refine ⟨fun lane on => ?_, fun lane off => ?_, (done.own_same fun space byte _ => ?_).trans after.same, (keeps.append keeps').mono (by simp) (by simp)⟩
    · rw [writes.active lane (by rw [exec]; exact on)]
      exact right
    · rw [writes.inactive keeps' lane (by rw [exec]; exact off) dst, keeps.1 dst List.not_mem_nil]
    · cases space
      · exact congrFun global byte
      · exact congrFun (congrFun lds g) byte
  cases hidden with
  | blockCount axis =>
    refine finish _ (d.kernarg.read (4 * (offset / 4))) (fun next => ?_) ?_
    · rw [← word]
      rfl
    · have whole : 4 * (offset / 4) = offset := by
        change offset % 4 = 0 at aligned
        omega
      rw [whole, ← kernarg_word]
      exact value
  | groupSize axis | remainder axis =>
    refine finish _ (Ops.bfeU32 (d.kernarg.read (4 * (offset / 4))) (BitVec.ofNat 32 (8 * (offset % 4))) 16) (fun next => ?_) ?_
    · rw [← word]
      rfl
    · have small : (BitVec.ofNat 32 (8 * (offset % 4)) : Word).toNat = 8 * (offset % 4) := by
        rw [BitVec.toNat_ofNat]
        omega
      rw [Ops.bfe_expected.1 _ _ _ (by rw [small]; omega) (by decide), small]
      exact (kernarg_half d offset aligned).symm.trans value

theorem grid_number_expected : GridNumberExpected := by
  refine ⟨fun abi dst source => by cases source <;> simp [wideRegisterCode], ?_⟩
  intro d abi firmware entry group index wave r dst source code coded enabled starts held
  obtain rfl : source = .gridid := by
    cases source <;> first | rfl | exact absurd coded (by simp [wideRegisterCode])
  obtain rfl := Option.some.inj coded
  have words : ∀ k (small : k < 2), wave.regs.sgpr (abi.dispatchIdAt + k) = (halves d.dispatchId)[k]'(by simpa only [halves, List.length_cons, List.length_nil] using small) := by
    intro k small
    refine starts.user _ _ ?_
    have front : (abi.pointerWords d)[abi.dispatchIdAt + k]? = some ((halves d.dispatchId)[k]'(by simpa only [halves, List.length_cons, List.length_nil] using small)) := by
      unfold Abi.pointerWords Abi.dispatchIdAt
      rw [enabled]
      obtain rfl | rfl : k = 0 ∨ k = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp small)
      all_goals cases abi.dispatchPtr <;> cases abi.queuePtr <;> cases abi.kernargPtr <;> rfl
    cases firmware with
    | plain => exact front
    | preloading =>
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp front
      exact (List.getElem?_append_left inside).trans front
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop1 .mov dst (.scalar (.reg abi.dispatchIdAt)))
    (value := fun _ => r.sgpr abi.dispatchIdAt) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop1 .mov (dst + 1) (.scalar (.reg (abi.dispatchIdAt + 1))))
    (value := fun _ => r₁.sgpr (abi.dispatchIdAt + 1)) fun _ => rfl
  refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  rw [writes₂.active lane (by rw [keeps₁.sameExec (by simp)]; exact on), keeps₂.1 dst (by simp), writes₁.active lane on,
    keeps₁.2 _ List.not_mem_nil, held 1 Nat.one_lt_two, show r.sgpr abi.dispatchIdAt = wave.regs.sgpr (abi.dispatchIdAt + 0) from held 0 Nat.two_pos,
    words 1 Nat.one_lt_two, words 0 Nat.two_pos]
  exact Dispatch.halves_append d.dispatchId

theorem cluster_numbers_expected : ClusterNumbersExpected := by
  intro size cluster inner count small ctaid
  have some_ : 0 < size := by omega
  refine ⟨?_, ?_, Nat.mul_div_cancel _ some_⟩
  · rw [show ctaid = inner + cluster * size from Nat.add_comm _ _, Nat.add_mul_div_right _ _ some_, Nat.div_eq_of_lt small, Nat.zero_add]
  · rw [show ctaid = inner + cluster * size from Nat.add_comm _ _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]

end AMDGPU.Lowering.Rows
