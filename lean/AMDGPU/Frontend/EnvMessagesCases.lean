import AMDGPU.Frontend.EnvSpec
import AMDGPU.Reconstruct.Commute

/-! What is said of names, branches, entry points and registers that are not there. -/

namespace AMDGPU.Frontend

theorem symbol_messages_expected : SymbolMessagesExpected := by
  intro sections symbols name kind
  simp only [← beq_eq_decide]
  refine ⟨fun none => ?_, fun several => ?_, fun s only => ⟨fun undefined => ?_, fun owner there =>
    ⟨fun other => ?_, fun isKind isGlobal outside => ?_⟩⟩⟩
  · unfold File.symbol; rw [none]; rfl
  · unfold File.symbol
    split
    · rename_i only; simp [only] at several
    · rename_i none; simp [none] at several
    · rfl
  · unfold File.symbol; rw [only]; dsimp only; rw [undefined]; rfl
  · unfold File.symbol; rw [only]; dsimp only; rw [there]
    have : (s.kind == kind && s.binding == 1) = false := by
      rw [Bool.eq_false_iff]; simpa using other
    simp only [this]; rfl
  · unfold File.symbol; rw [only]; dsimp only; rw [there]
    have checks : (s.kind == kind && s.binding == 1) = true := by simp [isKind, isGlobal]
    have bounds : (decide (owner.address ≤ s.address) && decide (s.address < owner.address + owner.size) &&
        decide (s.address + s.size ≤ owner.address + owner.size)) = false := by
      rw [Bool.eq_false_iff]; simpa [and_assoc] using outside
    simp only [checks, bounds]; rfl

theorem argument_messages_expected : ArgumentMessagesExpected := by
  intro k
  refine ⟨fun index outside => ?_, fun name => ?_⟩
  · unfold Kernel.argument
    rw [List.getElem?_eq_none outside]; rfl
  · simp only [← beq_eq_decide]
    refine ⟨fun none unnamed => ?_, fun none named => ?_, fun several => ?_⟩
    · unfold Kernel.argumentNamed; rw [none]
      have : k.params.all (·.name.isNone) = true := by simpa using unnamed
      simp only [this]; rfl
    · unfold Kernel.argumentNamed; rw [none]
      have : k.params.all (·.name.isNone) = false := by
        obtain ⟨p, member, named⟩ := named
        rw [List.all_eq_false]
        exact ⟨p, member, by simpa using named⟩
      simp only [this]; rfl
    · unfold Kernel.argumentNamed
      split
      · rename_i only; simp [only] at several
      · rename_i none; simp [none] at several
      · rfl

theorem target_messages_expected : TargetMessagesExpected := by
  intro code rest
  refine ⟨rfl, rfl, fun instr size positive => ?_⟩
  have negative : ∀ next : Nat, ∀ offset : ℤ, (next : ℤ) + offset < 0 →
      (some ((next : ℤ) + offset)).any (· < 0) = true := by intro _ _ h; simpa using h
  have ahead : ∀ (next target : Nat) (offset : ℤ), (next : ℤ) + offset = target →
      (some ((next : ℤ) + offset)).any (· < 0) = false ∧ ((next : ℤ) + offset).toNat = target := by
    intro next target offset same; rw [same]; simp
  cases instr
  case endpgm => rfl
  case branch offset =>
    refine ⟨fun front => ?_, fun target same => ?_⟩
    · simp only [checkTargets, isPlain, branchTarget?, negative _ _ front]; rfl
    · obtain ⟨inside, there⟩ := ahead _ _ _ same
      refine ⟨fun bad => ?_, fun good => ?_⟩
      · have bad : Decode.program code target = none := by simpa using bad
        simp only [checkTargets, isPlain, branchTarget?, Instr.successors, isInstruction, inside, there,
          List.find?_cons, bad]
        rfl
      · obtain ⟨entry, good⟩ := Option.isSome_iff_exists.1 good
        simp only [checkTargets, isPlain, branchTarget?, Instr.successors, isInstruction, inside, there,
          List.find?_cons, good]
        rfl
  case cbranch condition offset =>
    refine ⟨fun front => ?_, fun target same => ?_⟩
    · simp only [checkTargets, isPlain, branchTarget?, negative _ _ front]; rfl
    · obtain ⟨inside, there⟩ := ahead _ _ _ same
      refine ⟨fun bad => ?_, fun next bad => ?_, fun next good => ?_⟩
      · have bad : Decode.program code (code.length - (rest.length + 1) + size) = none := by simpa using bad
        simp only [checkTargets, isPlain, branchTarget?, Instr.successors, isInstruction, inside, there,
          List.find?_cons, bad]
        rfl
      all_goals obtain ⟨_, next⟩ := Option.isSome_iff_exists.1 next
      · have bad : Decode.program code target = none := by simpa using bad
        simp only [checkTargets, isPlain, branchTarget?, Instr.successors, isInstruction, inside, there,
          List.find?_cons, next, bad]
        rfl
      · obtain ⟨_, good⟩ := Option.isSome_iff_exists.1 good
        simp only [checkTargets, isPlain, branchTarget?, Instr.successors, isInstruction, inside, there,
          List.find?_cons, next, good]
        rfl
  all_goals
    have same : (rest.drop (size - 1)).head? = rest[size - 1]? := by rw [List.head?_drop]
    refine ⟨fun ⟨entry, here⟩ => ?_, fun nothing => ?_⟩
    · simp only [checkTargets, isPlain, same, here]; rfl
    · have : (rest[size - 1]?).join.isSome = false := by
        rw [Bool.eq_false_iff]
        intro found
        obtain ⟨entry, found⟩ := Option.isSome_iff_exists.1 found
        exact nothing ⟨entry, Option.join_eq_some_iff.1 found⟩
      simp only [checkTargets, isPlain, same, this]; rfl

theorem entry_messages_expected : EntryMessagesExpected := by
  intro k table before after pc code registers entries good bad
  unfold Kernel.checkedCode
  rw [code]
  change errorOf (checkRegisters _ _ _ _ >>= _) = _
  rw [registers, entries]
  have first : ∀ list : List Nat, (∀ other ∈ list, (Decode.program (withoutPadding table) other).isSome) →
      ((list ++ pc :: after).forM fun pc => require (isInstruction (withoutPadding table) pc)
        s!"word {pc}: entry point inside an instruction") =
          .error s!"word {pc}: entry point inside an instruction" := by
    intro list
    induction list with
    | nil =>
      intro _
      have : isInstruction (withoutPadding table) pc = false := by simp [isInstruction, bad]
      change (require _ _ >>= _) = _
      rw [this]; rfl
    | cons head list ih =>
      intro all
      have own : isInstruction (withoutPadding table) head = true := all head List.mem_cons_self
      change (require _ _ >>= _) = _
      rw [own]
      exact ih fun other member => all other (List.mem_cons_of_mem _ member)
  change errorOf (((before ++ pc :: after).forM _) >>= _) = _
  rw [first before good]
  rfl

theorem find_first {α : Type} {test : α → Bool} {before after : List α} {found : α}
    (good : ∀ other ∈ before, test other = false) (own : test found = true) :
    (before ++ found :: after).find? test = some found := by
  rw [List.find?_append, List.find?_eq_none.2 (by simpa using good)]
  simp [own]

theorem hasScalar_iff (a : Launch.Allocation) (r : Nat) : hasScalar a r = true ↔
    r ∈ [106, 107, 124, 126, 127] ∨ r < 102 ∧ r + 6 < a.sgprs := by
  have special : isSpecial r = true ↔ r ∈ [106, 107, 124, 126, 127] := List.contains_iff_mem
  have ordinary : a.hasSgpr r = true ↔ r < 102 ∧ r + 6 < a.sgprs := decide_eq_true_iff
  rw [hasScalar, Bool.or_eq_true, special, ordinary]

theorem hasVector_iff (a : Launch.Allocation) (privateBytes r : Nat) : hasVector a privateBytes r = true ↔
    r < 256 ∧ r < a.accumOffset ∧ r < a.vgprs ∨
    256 ≤ r ∧ r < 512 ∧ a.accumOffset + (r - 256) < a.vgprs ∨
    512 ≤ r ∧ 4 * (r - 512) + 4 ≤ privateBytes := by
  unfold hasVector
  rcases Nat.lt_or_ge r 256 with low | low
  · rw [ite_eq_left (show r < accReg from low)]
    simp only [Launch.Allocation.hasVgpr, decide_eq_true_eq]; omega
  rw [ite_eq_right (show ¬r < accReg from Nat.not_lt.2 low)]
  rcases Nat.lt_or_ge r 512 with middle | middle
  · rw [ite_eq_left (show r < scratchReg from middle)]
    change decide (r - 256 < 256 ∧ a.accumOffset + (r - 256) < a.vgprs) = true ↔ _
    rw [decide_eq_true_iff]; omega
  · rw [ite_eq_right (show ¬r < scratchReg from Nat.not_lt.2 middle)]
    change decide (4 * (r - 512 + 1) ≤ privateBytes) = true ↔ _
    rw [decide_eq_true_iff]; omega

theorem register_messages_expected : RegisterMessagesExpected := by
  intro a privateBytes size rest
  refine ⟨rfl, rfl, fun instr own => ⟨fun before r after named good bad => ?_, fun scalars =>
    ⟨fun before r after named good bad => ?_, fun vectors => ?_⟩⟩⟩
  · have bad := fun own => bad ((hasScalar_iff a r).1 own)
    have found : instr.sregs.find? (!hasScalar a ·) = some r := by
      rw [named]
      exact find_first (fun other member => by simpa using (hasScalar_iff a other).2 (good other member))
        (by simpa using bad)
    simp only [checkRegisters, found]; rfl
  all_goals
    have none_ : instr.sregs.find? (!hasScalar a ·) = none := List.find?_eq_none.2 fun r member => by
      simpa using (hasScalar_iff a r).2 (scalars r member)
  · have bad := fun own => bad ((hasVector_iff a privateBytes r).1 own)
    have found : instr.vregs.find? (!hasVector a privateBytes ·) = some r := by
      rw [named]
      exact find_first
        (fun other member => by simpa using (hasVector_iff a privateBytes other).2 (good other member))
        (by simpa using bad)
    simp only [checkRegisters, none_, found]; rfl
  · have none' : instr.vregs.find? (!hasVector a privateBytes ·) = none :=
      List.find?_eq_none.2 fun r member => by
        simpa using (hasVector_iff a privateBytes r).2 (vectors r member)
    simp only [checkRegisters, none_, none']

theorem named_reads_expected : NamedReadsExpected := Instr.effect_congr

theorem named_writes_expected : NamedWritesExpected := fun _ _ _ _ _ acts =>
  ⟨fun _ _ member => Instr.effect_regs_within acts _ member,
    fun _ _ _ member => Instr.effect_regs_within acts _ member⟩

theorem named_memory_expected : NamedMemoryExpected := fun _ _ _ _ _ acts => Instr.effect_memory_within acts

end AMDGPU.Frontend
