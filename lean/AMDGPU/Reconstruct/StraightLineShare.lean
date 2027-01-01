import AMDGPU.Reconstruct.Outcome
import AMDGPU.Reconstruct.StraightLineMemory

/-!
Straight-line runs whose stores may write shared global cells, or LDS words for which the lanes have
different values. A run is a path of `Plan.NextWith`, and `Plan.Choices` joins the runs of a family.
-/

namespace AMDGPU.StraightLine

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {C : Cells Group waves}
  {program : Program} {access : Access} {g : Group} {i : Fin waves}

/-- The memory operation of a step, if it issues one, is valid by itself or as a store to shared or
mixed bytes. -/
def MemoryValidWith (P : Plan Group waves) (C : Cells Group waves) (access : Access) (g : Group)
    (i : Fin waves) (x : Point) (step : Step) : Prop :=
  step.1.isMemory = true → ∃ queue op,
    step.1.effect x.regs (x.pc + step.2) = .memory queue op ∧
      (P.OpValid access g i x.interval op ∨ P.ShareValid C access g i x.interval op)

theorem MemoryValid.toWith {x : Point} {step : Step} (valid : MemoryValid P access g i x step) :
    MemoryValidWith P C access g i x step :=
  fun kind => (valid kind).imp fun _ => Exists.imp fun _ h => ⟨h.1, .inl h.2⟩

theorem advance_issue {x : Point} {step : Step} {queue : Queue} {op : Pending}
    (effect : step.1.effect x.regs (x.pc + step.2) = .memory queue op) :
    advance P g x step = P.issue g x queue op (x.pc + step.2) := by
  cases queue <;> simp only [advance, effect, Plan.issue]

/-- What the static check says of a step that issues an operation. -/
theorem memory_step {x : Point} {step : Step} {s : Position}
    (h : (position x).step program step = some s) (kind : step.1.isMemory = true) {queue op}
    (effect : step.1.effect x.regs (x.pc + step.2) = .memory queue op) :
    (x.finished = false ∧ program x.pc = some step ∧
      ∀ old ∈ x.vm ++ x.lgkm, old.hazard step.1 = false) ∧
    position (advance P g x step) = s := by
  obtain ⟨instr, size⟩ := step
  unfold Position.step at h
  split at h
  case isFalse => cases h
  rename_i static
  obtain ⟨active, fetch, clear, straight⟩ := static
  refine ⟨⟨active, fetch, clear_sound clear⟩, ?_⟩
  cases instr with
  | sload | dsWrite64 | dsRead32 | bufferLoad | bufferStore | dsWrite =>
    cases h
    have found := effect
    simp only [Instr.effect] at found
    repeat' split at found
    all_goals first
      | (cases found; done)
      | cases found
        simp [advance, effect, position, summary, Pending.vregs, Pending.sregs,
          Instr.loadedV, Instr.loadedS]
  | _ => cases kind

/-- The straight-line check covers no flat instruction. -/
theorem memory_queue {instr : Instr} {r : Regs} {next : Nat} {queue op}
    (kind : instr.isMemory = true) (effect : instr.effect r next = .memory queue op) :
    queue ≠ .flat := by
  rintro rfl
  cases instr with
  | sload | dsWrite64 | dsRead32 | bufferLoad | bufferStore | dsWrite =>
    simp only [Instr.effect] at effect
    repeat' split at effect
    all_goals cases effect
  | _ => cases kind

theorem step_sound_with {x : Point} {step : Step} {s : Position}
    (h : (position x).step program step = some s) (memory : MemoryValidWith P C access g i x step) :
    P.NextWith C program access g i x (advance P g x step) ∧
      position (advance P g x step) = s := by
  by_cases kind : step.1.isMemory = true
  · obtain ⟨queue, op, effect, valid⟩ := memory kind
    obtain ⟨⟨active, fetch, clear⟩, same⟩ := memory_step (P := P) (g := g) h kind effect
    refine ⟨?_, same⟩
    rw [advance_issue effect]
    exact Plan.issue_expected _ _ _ _ _ _ _ _ _ _ _ _ _ active fetch clear effect valid
      fun flat => absurd flat (memory_queue kind effect)
  · obtain ⟨next, same⟩ := step_sound (P := P) (g := g) (access := access) (i := i) h
      fun memory => absurd memory kind
    exact ⟨.plan next, same⟩

/-- `run_sound` for stores to shared and mixed bytes. -/
theorem run_sound_with {steps : List Step} {x : Point} {s : Position}
    (h : (position x).run program steps = some s)
    (memory : ∀ n step, steps[n]? = some step →
      MemoryValidWith P C access g i (pointAt P g steps x n) step) :
    (∀ n < steps.length,
      P.NextWith C program access g i (pointAt P g steps x n) (pointAt P g steps x (n + 1))) ∧
    position (pointAt P g steps x steps.length) = s := by
  induction steps generalizing x with
  | nil => exact ⟨fun _ lt => absurd lt (Nat.not_lt_zero _), Option.some.inj h⟩
  | cons first rest ih =>
    simp only [Position.run] at h
    obtain ⟨s', one, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next, same⟩ := step_sound_with one (memory 0 first rfl)
    rw [← same] at more
    obtain ⟨nexts, final⟩ := ih more fun n step found => memory (n + 1) step (by simpa using found)
    refine ⟨fun n lt => ?_, final⟩
    cases n with
    | zero => exact next
    | succ n => exact nexts n (by simpa using lt)

/-- The operation that `Plan.Choices.adapts` and `ValidWith.mixed_once` name at index `n` is the one
that step `n` issues. -/
theorem issued_step {steps : List Step} {x : Point} {n : Nat} {op : Pending}
    (issued : (pointAt P g steps x (n + 1)).recent = op :: (pointAt P g steps x n).recent) :
    ∃ step queue, steps[n]? = some step ∧ step.1.effect (pointAt P g steps x n).regs
      ((pointAt P g steps x n).pc + step.2) = .memory queue op := by
  cases found : steps[n]? with
  | none =>
    have : pointAt P g steps x (n + 1) = pointAt P g steps x n := by
      simp [pointAt, List.take_add_one, found]
    rw [this] at issued
    exact absurd issued.symm (List.cons_ne_self _ _)
  | some step =>
    rw [pointAt_succ P g found] at issued
    unfold advance at issued
    dsimp only at issued
    split at issued
    case h_2 effect | h_3 effect | h_4 effect => cases issued; exact ⟨step, _, rfl, effect⟩
    case h_6 => simp at issued
    all_goals exact absurd issued.symm (List.cons_ne_self _ _)

/-- An instruction that stores to LDS. -/
def storesLds : Instr → Bool
  | .dsWrite64 .. | .dsWrite .. => true
  | _ => false

theorem effect_stores_none {instr : Instr} {r : Regs} {next : Nat} {queue op}
    (straight : instr.straight = true) (quiet : storesLds instr = false)
    (effect : instr.effect r next = .memory queue op) : op.placed .lds = [] := by
  cases instr with
  | sload | dsRead32 | bufferLoad | bufferStore =>
    simp only [Instr.effect] at effect
    repeat' split at effect
    all_goals first
      | (cases effect; done)
      | (cases effect; rfl)
  | dsWrite64 | dsWrite => cases quiet
  | nop | branch | endpgm | barrier | waitcnt | smov | smov64 | sop2 | sand64 | scselect64
  | scmpEqU32 | readfirstlane | vop1 | vop2 | vop3 | vcmpGtI32 | vcndmask | movDpp | pk2 | pkFma
  | fop2 | addDpp => simp [Instr.effect] at effect
  | _ => cases straight

/-- Before the first LDS store of a run no recent operation stores to LDS. One such store in an
interval then gives `ValidWith.mixed_once`. -/
theorem recent_stores_none {steps : List Step} {x : Point} (first : x.recent = []) {n : Nat}
    (quiet : (steps.take n).all (fun step => step.1.straight && !storesLds step.1) = true) :
    ∀ old ∈ (pointAt P g steps x n).recent, ∀ byte, ¬old.StoresAt .lds byte := by
  induction n with
  | zero => simp [pointAt_zero, first]
  | succ n ih =>
    cases found : steps[n]? with
    | none =>
      have : pointAt P g steps x (n + 1) = pointAt P g steps x n := by
        simp [pointAt, List.take_add_one, found]
      rw [this]
      exact ih (by simpa [List.take_add_one, found] using quiet)
    | some step =>
      simp only [List.take_add_one, found, Option.toList_some, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at quiet
      have ih := ih quiet.1
      have fresh : ∀ {queue op}, step.1.effect (pointAt P g steps x n).regs
          ((pointAt P g steps x n).pc + step.2) = .memory queue op →
          ∀ byte, ¬op.StoresAt .lds byte := by
        rintro queue op effect byte ⟨entry, member, -⟩
        rw [effect_stores_none quiet.2.1 quiet.2.2 effect] at member
        simp at member
      rw [pointAt_succ P g found]
      unfold advance
      dsimp only
      split
      case h_2 effect | h_3 effect | h_4 effect =>
        intro old member
        rcases List.mem_cons.mp member with rfl | member
        · exact fresh effect
        · exact ih old member
      case h_6 => simp
      all_goals exact ih

namespace Trace

variable (T : Trace Group waves) {n : Nat}

/-- An aligned `DS_WRITE_B64` to words of the wave, where lanes may store different values. -/
theorem dsWrite64_valid_mixed {addr data offset size : Nat}
    (words : ∀ lane, ∀ address, address = (T.v n addr lane).toNat + offset ∨
      address = (T.v n addr lane).toNat + offset + 4 →
      address % 4 = 0 ∧ address + 4 ≤ access.ldsBytes ∧
        ∀ k < 4, T.plan.Owned T.group i (T.point n).interval .lds (address + k) ∧
          C.mixed T.group (T.point n).interval (address + k)) :
    MemoryValidWith T.plan C access T.group i (T.point n) (.dsWrite64 addr data offset, size) := by
  obtain ⟨writes, effect, all⟩ := T.dsWrite64_effect (n := n) (addr := addr) (data := data)
    (offset := offset) (size := size)
  refine fun _ => ⟨_, _, effect, .inr (Plan.mixed_store_expected _ _ _ _ _ _ _ _ _ _
    fun entry member => ?_)⟩
  obtain ⟨lane, rfl | rfl⟩ := (all entry).mp member
  · exact words lane _ (.inl rfl)
  · exact words lane _ (.inr rfl)

end Trace

end AMDGPU.StraightLine
