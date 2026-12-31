import AMDGPU.Semantics.MachineReloadSpec
import AMDGPU.Semantics.MachineScratch

/-! Proofs of `MachineReloadSpec`. -/

namespace AMDGPU.Machine

theorem sameLoad_iff (op : Pending) (instr : Instr) :
    SameLoad op instr ↔ op.loadKind?.isSome = true ∧ op.loadKind? = instr.loadKind? := by
  constructor
  · rintro (⟨registers⟩ | _ | ⟨counted⟩)
    · simp [Pending.loadKind?, Instr.loadKind?, registers]
    · exact ⟨rfl, rfl⟩
    · cases counted <;> exact ⟨rfl, rfl⟩
  · rintro ⟨some, same⟩
    have scratch : instr.loadKind? = Option.some .scratch →
        ∃ count dst slot, instr = .scratchLoad count dst slot ∧ dst + count ≤ scratchReg := by
      intro kind
      cases instr with
      | scratchLoad count dst slot =>
        exact ⟨count, dst, slot, rfl, by simpa [Instr.loadKind?] using kind⟩
      | load _ _ address => cases address <;> simp [Instr.loadKind?] at kind
      | _ => simp [Instr.loadKind?] at kind
    have global : instr.loadKind? = Option.some .global →
        (∃ count dst addr resource offset, instr = .bufferLoad count dst addr resource offset) ∨
          ∃ count dst address, instr = .load count dst address ∧ GlobalAddress address := by
      intro kind
      cases instr with
      | bufferLoad => exact .inl ⟨_, _, _, _, _, rfl⟩
      | load _ _ address =>
        cases address <;> first
          | exact .inr ⟨_, _, _, rfl, by constructor⟩
          | simp [Instr.loadKind?] at kind
      | _ => simp [Instr.loadKind?] at kind
    unfold Pending.loadKind? at some same
    split at some
    · obtain ⟨_, _, _, rfl, fits⟩ := scratch same.symm
      exact .scratch fits
    · obtain ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl, counted⟩ := global same.symm
      · exact .buffer
      · exact .global counted
    · cases some

theorem hazard_iff (op : Pending) (instr : Instr) : op.hazard instr = true ↔
    (∃ reg ∈ op.vregs, reg ∈ instr.vreads ∨ reg ∈ instr.vwrites) ∨ ∃ reg ∈ op.sregs, reg ∈ instr.sregs := by
  simp only [Pending.hazard, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Instr.vregs, List.mem_append,
    or_comm]

theorem blocks_iff (op : Pending) (instr : Instr) : op.blocks instr = true ↔
    (∃ reg ∈ op.sregs, reg ∈ instr.sregs) ∨ (∃ reg ∈ op.vregs, reg ∈ instr.vreads) ∨
      ∃ reg ∈ op.vregs, reg ∈ instr.vwrites ∧ ¬SameLoad op instr := by
  unfold Pending.blocks
  by_cases same : SameLoad op instr
  · have none : op.sregs = [] := by cases same <;> rfl
    rw [ite_eq_left ((sameLoad_iff ..).mp same)]
    simp only [List.any_eq_true, List.contains_iff_mem, none, same, not_true_eq_false, and_false, List.not_mem_nil,
      false_and, exists_false, or_false, false_or]
  · rw [ite_eq_right (mt (sameLoad_iff ..).mpr same), hazard_iff]
    simp only [same, not_false_eq_true, and_true, and_or_left, exists_or]
    exact or_comm

theorem register_use_expected : RegisterUseExpected := by
  intro program access w instr size running fetch
  have effects : (w.Blocked instr ∨ match instr.effect w.regs (w.pc + size) with
      | .fault => True
      | .memory _ op => ¬op.Allowed access
      | _ => False) ↔ w.Blocked instr ∨ instr.effect w.regs (w.pc + size) = .fault ∨
        ∃ queue op, instr.effect w.regs (w.pc + size) = .memory queue op ∧ ¬op.Allowed access := by
    refine or_congr_right ?_
    cases instr.effect w.regs (w.pc + size) <;> simp
  unfold Wave.Faulty
  rw [fetch]
  simp only [running, true_and]
  refine effects.trans ?_
  unfold Wave.Blocked
  simp only [blocks_iff, hazard_iff, List.mem_append]
  constructor
  · rintro ((⟨op, member, use⟩ | ⟨op, member, use⟩) | bad)
    · rcases use with use | use | use
      · exact .inl ⟨op, .inl (.inl member), use⟩
      · exact .inr (.inl ⟨op, .inl (.inl member), use⟩)
      · exact .inr (.inr (.inl ⟨op, member, use⟩))
    · have member' : (op ∈ w.vm ∨ op ∈ w.lgkm) ∨ op ∈ w.flat := by tauto
      rcases use with ⟨reg, writes, reads | writes'⟩ | use
      · exact .inr (.inl ⟨op, member', reg, writes, reads⟩)
      · exact .inr (.inr (.inr (.inl ⟨op, member, reg, writes, writes'⟩)))
      · exact .inl ⟨op, member', use⟩
    · exact .inr (.inr (.inr (.inr bad)))
  · rintro (⟨op, member, use⟩ | ⟨op, member, reg, writes, reads⟩ | ⟨op, member, use⟩ | ⟨op, member, reg, use⟩ | bad)
    · rcases member with (member | member) | member
      · exact .inl (.inl ⟨op, member, .inl use⟩)
      · exact .inl (.inr ⟨op, .inl member, .inr use⟩)
      · exact .inl (.inr ⟨op, .inr member, .inr use⟩)
    · rcases member with (member | member) | member
      · exact .inl (.inl ⟨op, member, .inr (.inl ⟨reg, writes, reads⟩)⟩)
      · exact .inl (.inr ⟨op, .inl member, .inl ⟨reg, writes, .inl reads⟩⟩)
      · exact .inl (.inr ⟨op, .inr member, .inl ⟨reg, writes, .inl reads⟩⟩)
    · exact .inl (.inl ⟨op, member, .inr (.inr use)⟩)
    · exact .inl (.inr ⟨op, member, .inl ⟨reg, use.1, .inr use.2⟩⟩)
    · exact .inr bad

/-- A step takes at most the head from the queue of vector memory operations. -/
theorem vm_step {Group : Type} {waves : Nat} [DecidableEq Group] {program : Program} {m m' : Machine Group waves}
    (g : Group) (i : Fin waves) (step : Step program m m') :
    (m.wave g i).vm.length ≤ (m'.wave g i).vm.length ∨
    ∃ op rest result, (m.wave g i).vm = op :: rest ∧ (m'.wave g i).vm = rest ∧ m.Allows g op result ∧
      (m'.wave g i).regs = (m.wave g i).regs.setAll (op.loaded result.views) := by
  have replaced (h : Group) (j : Fin waves) (w : Wave) (less : (m.wave h j).vm.length ≤ w.vm.length) :
      (m.wave g i).vm.length ≤ (Function.update m.wave h (Function.update (m.wave h) j w) g i).vm.length := by
    by_cases group : g = h
    · subst group
      by_cases index : i = j
      · subst index; simpa using less
      · simp [index]
    · simp [group]
  cases step with
  | issue h j issue =>
    refine .inl (replaced h j _ ?_)
    cases issue with
    | @memory _ _ queue => cases queue <;> simp [Wave.enqueue]
    | _ => exact Nat.le_refl _
  | @completeVm h j op rest result head allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      exact .inr ⟨op, rest, result, head, by simp [complete, setWave], allowed, by simp [complete, setWave]⟩
    · refine .inl (Nat.le_of_eq ?_)
      by_cases group : g = h
      · subst group
        have index : i ≠ j := fun index => here (by rw [index])
        simp [complete, setWave, index]
      · simp [complete, setWave, group]
  | completeLgkm h j member first allowed | completeFlat h j member allowed =>
    exact .inl (replaced h j _ (Nat.le_refl _))
  | release h waiting arrived =>
    refine .inl (Nat.le_of_eq ?_)
    by_cases group : g = h
    · subst group
      simp only [openBarrier, Function.update_self]
      split <;> rfl
    · simp [openBarrier, group]

/-- The registers after a load of whole words. -/
theorem loaded_words (r : Regs) (dst : VReg) (mask : Lanes Bool) (addresses : List (Lanes (Option Nat)))
    (views : Nat → Fin 64 → Memory) (reg : Nat) (lane : Fin 64) :
    ((r.setAll ((Pending.vload .global dst mask addresses).loaded views)).vgpr reg)[lane] =
      if mask[lane] = true ∧ dst ≤ reg ∧ reg < dst + addresses.length
      then (((addresses.getD (reg - dst) (Vector.replicate 64 none))[lane]).map (views (reg - dst) lane).read).getD 0
      else (r.vgpr reg)[lane] := by
  let value (k : Nat) : Lanes Word := Vector.ofFn fun lane =>
    (((addresses.getD k (Vector.replicate 64 none))[lane]).map (views k lane).read).getD 0
  have same : (Pending.vload .global dst mask addresses).loaded views =
      ((List.range addresses.length).map value).zipIdx.map fun entry => .v (dst + entry.2) mask entry.1 := by
    refine List.ext_getElem (by simp [Pending.loaded]) fun k small _ => ?_
    have small : k < addresses.length := by simpa [Pending.loaded] using small
    simp [Pending.loaded, value, small]
  rw [same, (setAll_block dst mask value addresses.length r).2.2 reg lane]
  simp [value]

theorem global_overwrite_expected : GlobalOverwriteExpected := by
  intro Group waves _ program m m₁ m₂ g i dst dst' mask mask' addresses addresses' queue first second empty
  rcases vm_step g i first with longer | ⟨op, rest, result, head, left, allowed, regs⟩
  · exfalso
    rw [queue] at longer
    rcases vm_step g i second with longer' | ⟨_, _, _, head', left', -⟩
    · rw [empty] at longer'
      simp only [List.length_cons, List.length_nil] at longer longer'
      omega
    · rw [empty] at left'
      rw [head', ← left'] at longer
      simp at longer
  rw [queue] at head
  cases head
  rcases vm_step g i second with longer' | ⟨op, rest, result', head, -, allowed', regs'⟩
  · rw [empty, left] at longer'
    simp at longer'
  rw [left] at head
  cases head
  refine ⟨result.views, result'.views, allowed.views nofun, allowed'.views nofun, fun reg lane => ?_⟩
  rw [regs', loaded_words, regs, loaded_words]

end AMDGPU.Machine
