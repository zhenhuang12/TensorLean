import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Plan
import AMDGPU.Semantics.MachineBehaviour

/-!
Every interleaving of a valid plan is free of faults, races and deadlocks, ends after boundedly
many steps, and leaves the planned memory. Loads may return any visible value: a byte that a wave
may read has the same value at launch and at the end, and nobody stores to it.
-/

namespace AMDGPU

/-- Stores whose bytes all have the target's values leave each byte unchanged or on target. -/
theorem Memory.writes_agree (target : Memory) (list : List (Nat × Word))
    (agree : ∀ entry ∈ list, ∀ k < 4, target (entry.1 + k) = wordByte entry.2 k)
    (memory : Memory) (byte : Nat) :
    (memory.writes list byte = memory byte ∨ memory.writes list byte = target byte) ∧
    (memory byte = target byte → memory.writes list byte = target byte) ∧
    ((∃ entry ∈ list, entry.1 ≤ byte ∧ byte < entry.1 + 4) →
      memory.writes list byte = target byte) := by
  induction list generalizing memory with
  | nil => exact ⟨.inl rfl, id, by simp⟩
  | cons entry list ih =>
    have single : memory.write entry.1 entry.2 byte =
        if entry.1 ≤ byte ∧ byte < entry.1 + 4 then target byte else memory byte := by
      unfold Memory.write
      split
      · rename_i inside
        have := agree entry (by simp) (byte - entry.1) (by omega)
        rwa [Nat.add_sub_cancel' inside.1, eq_comm] at this
      · rfl
    obtain ⟨either, kept, covered⟩ :=
      ih (fun e he => agree e (by simp [he])) (memory.write entry.1 entry.2)
    have unfold_writes : memory.writes (entry :: list) = (memory.write entry.1 entry.2).writes list := rfl
    rw [unfold_writes]
    rw [single] at either kept
    by_cases inside : entry.1 ≤ byte ∧ byte < entry.1 + 4
    · rw [ite_eq_left inside] at kept
      exact ⟨.inr (kept rfl), fun _ => kept rfl, fun _ => kept rfl⟩
    · rw [ite_eq_right inside] at either kept
      refine ⟨either, kept, ?_⟩
      rintro ⟨e, he, hb⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hb inside
      · exact covered ⟨e, he, hb⟩

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

def Landed (memory target : Memory) (entries : List (Nat × Word)) : Prop :=
  ∀ entry ∈ entries, ∀ byte, entry.1 ≤ byte → byte < entry.1 + 4 → memory byte = target byte

/-- Outstanding operations of a point write different registers and are valid. -/
structure PointValid (P : Plan Group waves) (access : Access) (g : Group) (i : Fin waves)
    (x : Point) : Prop where
  disjoint : (x.vm ++ x.lgkm).Pairwise Pending.Disjoint
  ops : ∀ op ∈ x.vm ++ x.lgkm, P.OpValid access g i x.interval op

theorem disjoint_of_clear {instr : Instr} {r next queue op} {old : Pending}
    (effect : instr.effect r next = .memory queue op) (clear : old.hazard instr = false) :
    old.Disjoint op := by
  have h := Pending.hazard_eq_false clear
  have h' := Instr.effect_memory_within effect
  exact ⟨fun i hi hj => h.1 i hi (h'.1 i hj), fun i hi hj => h.2 i hi (h'.2 i hj)⟩

/-- Global operations stay valid in later barrier intervals. -/
theorem OpValid.across {g i interval op} (valid : P.OpValid access g i interval op)
    (global : op.space = .global) (later : Nat) : P.OpValid access g i later op where
  allowed := valid.allowed
  reads := by
    rintro ⟨space, address⟩ member k bound
    obtain rfl : space = .global := (Pending.reads_space member).trans global
    exact valid.reads _ member k bound
  stores := by
    rintro (_ | _) entry member k bound
    · exact valid.stores .global entry member k bound
    · rw [Pending.stores_eq_nil (by simp [global])] at member
      simp at member

theorem barrier_no_hazard {instr : Instr} {r next} (effect : instr.effect r next = .barrier)
    (op : Pending) : op.hazard instr = false := by
  cases instr with
  | barrier => simp [Pending.hazard, Instr.vregs, Instr.sregs]
  | _ =>
    simp only [Instr.effect] at effect
    first
    | cases effect
    | (split at effect <;> cases effect)

theorem PointValid.next {g i x y} (valid : PointValid P access g i x)
    (next : P.Next program access g i x y) : PointValid P access g i y := by
  cases next with
  | regs => exact ⟨valid.disjoint, valid.ops⟩
  | vm active fetch clear effect opValid =>
    have apart := fun old h => disjoint_of_clear effect (clear old h)
    have split := List.pairwise_append.mp valid.disjoint
    refine ⟨?_, ?_⟩
    · simp only [List.append_assoc]
      refine List.pairwise_append.mpr ⟨split.1, ?_, ?_⟩
      · exact List.pairwise_append.mpr ⟨by simp, split.2.1, fun a ha b hb => by
          rw [List.mem_singleton.mp ha]; exact (apart b (by simp [hb])).symm⟩
      · intro a ha b hb
        rcases List.mem_append.mp hb with hb | hb
        · rw [List.mem_singleton.mp hb]; exact apart a (by simp [ha])
        · exact split.2.2 a ha b hb
    · intro op h
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl | h
      · exact valid.ops op (by simp [h])
      · exact opValid
      · exact valid.ops op (by simp [h])
  | lgkm active fetch clear effect opValid =>
    have apart := fun old h => disjoint_of_clear effect (clear old h)
    refine ⟨?_, ?_⟩
    · simp only [← List.append_assoc]
      exact List.pairwise_append.mpr ⟨valid.disjoint, by simp, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact apart a ha⟩
    · intro op h
      simp only [← List.append_assoc] at h
      rcases List.mem_append.mp h with h | h
      · exact valid.ops op h
      · rw [List.mem_singleton.mp h]; exact opValid
  | wait =>
    have sub : ∀ vm, (kept vm x.vm).Sublist x.vm := by
      rintro (_ | count)
      · exact List.Sublist.refl _
      · exact List.drop_sublist _ _
    rename_i lgkm _ _ _ _
    have sub' : (if lgkm then [] else x.lgkm).Sublist x.lgkm := by split <;> simp
    exact ⟨valid.disjoint.sublist ((sub _).append sub'), fun op h => valid.ops op (((sub _).append sub').subset h)⟩
  | barrier active fetch effect settled carried =>
    refine ⟨valid.disjoint, fun op h => ?_⟩
    have old := valid.ops op h
    simp only [settled, List.append_nil] at h
    exact old.across (carried op h) _
  | exit => exact ⟨by simp, by simp⟩

theorem Next.active {g i x y} (next : P.Next program access g i x y) : x.finished = false := by
  cases next <;> assumption

theorem Next.interval_le {g i x y} (next : P.Next program access g i x y) :
    x.interval ≤ y.interval := by
  cases next <;> simp

namespace Valid

variable (V : P.Valid program access start path)
include V

theorem pointValid (g : Group) (i : Fin waves) (n : Nat) (le : n ≤ path.length g i) :
    PointValid P access g i (path.point g i n) := by
  induction n with
  | zero => rw [V.points_start]; exact ⟨by simp, by simp⟩
  | succ n ih => exact (ih (by omega)).next (V.next g i n le)

theorem interval_mono (g : Group) (i : Fin waves) {a b : Nat} (le : a ≤ b)
    (bound : b ≤ path.length g i) :
    (path.point g i a).interval ≤ (path.point g i b).interval := by
  induction b, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact (ih (by omega)).trans (V.next g i b bound).interval_le

end Valid

/-- How a machine's wave relates to point `n` of its path. -/
structure WaveInv (P : Plan Group waves) (path : Path Group waves) (g : Group) (i : Fin waves)
    (interval n : Nat) (global lds : Memory) (w : Wave) : Prop where
  bound : n ≤ path.length g i
  interval_eq : (path.point g i n).interval = interval
  vm : w.vm <:+ (path.point g i n).vm
  lgkm : w.lgkm.Sublist (path.point g i n).lgkm
  regs : w.regs.setAll (w.outstanding.flatMap (·.regWrites (P.view g interval))) =
    (path.point g i n).regs
  global_landed : ∀ op ∈ (path.point g i n).issued, op ∈ w.outstanding ∨
    Landed global P.globalEnd (op.stores .global)
  lds_landed : ∀ op ∈ (path.point g i n).recent, op ∈ w.outstanding ∨
    Landed lds (P.ldsAt g (interval + 1)) (op.stores .lds)
  status : match w.status with
    | .running => w.pc = (path.point g i n).pc ∧ (path.point g i n).finished = false
    | .barrier => n < path.length g i ∧ w.lgkm = [] ∧
        (∀ op ∈ (path.point g i n).vm, op.space = .global) ∧
        path.point g i (n + 1) = { path.point g i n with
          pc := w.pc, interval := interval + 1, recent := [], lgkm := [], finished := false }
    | .done => n = path.length g i ∧ w.outstanding = []

structure Inv (P : Plan Group waves) (path : Path Group waves) (interval : Group → Nat)
    (n : Group → Fin waves → Nat) (m : Machine Group waves) : Prop where
  wave : ∀ g i, WaveInv P path g i (interval g) (n g i) m.global (m.lds g) (m.wave g i)
  global : ∀ byte, m.global byte = P.globalStart byte ∨ m.global byte = P.globalEnd byte
  lds : ∀ g byte, m.lds g byte = P.ldsAt g (interval g) byte ∨
    m.lds g byte = P.ldsAt g (interval g + 1) byte
  stale : ∀ byte value, m.stale byte value →
    value = P.globalStart byte ∨ value = P.globalEnd byte

/-- Steps a wave can still take. -/
def weight (path : Path Group waves) (g : Group) (i : Fin waves) (n : Nat) (w : Wave) : Nat :=
  3 * (path.length g i - n) + w.outstanding.length + if w.status = .running then 1 else 0

/-- Instructions a wave at point `n` has issued. A wave at a barrier has issued it. -/
def passed (n : Nat) (w : Wave) : Nat := n + if w.status = .barrier then 1 else 0

theorem WaveInv.mono {g i interval n global lds global' lds'} {w : Wave}
    (inv : WaveInv P path g i interval n global lds w)
    (hg : ∀ byte, global byte = P.globalEnd byte → global' byte = P.globalEnd byte)
    (hl : ∀ byte, lds byte = P.ldsAt g (interval + 1) byte →
      lds' byte = P.ldsAt g (interval + 1) byte) :
    WaveInv P path g i interval n global' lds' w :=
  { inv with
    global_landed := fun op h => (inv.global_landed op h).imp_right fun l e he b h1 h2 => hg b (l e he b h1 h2)
    lds_landed := fun op h => (inv.lds_landed op h).imp_right fun l e he b h1 h2 => hl b (l e he b h1 h2) }

theorem subset_outstanding {w : Wave} {x : Point} (vm : w.vm <:+ x.vm)
    (lgkm : w.lgkm.Sublist x.lgkm) : w.outstanding.Sublist (x.vm ++ x.lgkm) :=
  vm.sublist.append lgkm

theorem flatMap_not_clash {ops : List Pending} {memory memory' : Space → Memory} {op : Pending}
    (h : ∀ old ∈ ops, op.Disjoint old) :
    ∀ a ∈ op.regWrites memory, ∀ b ∈ ops.flatMap (·.regWrites memory'), ¬a.Clash b := by
  intro a ha b hb
  obtain ⟨old, hold, hb⟩ := List.mem_flatMap.mp hb
  exact (h old hold).not_clash ha hb

/-- The next instruction acts on the wave as on its point. -/
theorem WaveInv.effect_eq {g i interval n global lds} {w : Wave}
    (inv : WaveInv P path g i interval n global lds w) (running : w.status = .running)
    {instr : Instr} {size : Nat}
    (clear : ∀ op ∈ (path.point g i n).vm ++ (path.point g i n).lgkm, op.hazard instr = false) :
    instr.effect w.regs (w.pc + size) =
      instr.effect (path.point g i n).regs ((path.point g i n).pc + size) := by
  have status := inv.status
  rw [running] at status
  rw [← status.1]
  have clear' : ∀ op ∈ w.outstanding, op.hazard instr = false := fun op h =>
    clear op ((subset_outstanding inv.vm inv.lgkm).subset h)
  refine Instr.effect_congr _ _ _ _ (fun r hr => ?_) (fun r hr => ?_) ?_ <;> rw [← inv.regs]
  · refine (Regs.setAll_sgpr _ _ _ fun v hv => ?_).symm
    obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
    exact (Pending.hazard_eq_false (clear' op hop)).2 r (Pending.regWrites_dst hv) hr
  · refine (Regs.setAll_vgpr _ _ _ fun m v hv => ?_).symm
    obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
    exact (Pending.hazard_eq_false (clear' op hop)).1 r (Pending.regWrites_dst hv) hr
  · refine (Regs.setAll_scc _ _ fun v hv => ?_).symm
    obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
    exact Pending.regWrites_dst hv

section Steps

variable (V : P.Valid program access start path)
include V

theorem running_lt {g i interval n global lds} {w : Wave}
    (inv : WaveInv P path g i interval n global lds w) (running : w.status = .running) :
    n < path.length g i := by
  have status := inv.status
  rw [running] at status
  rcases Nat.lt_or_ge n (path.length g i) with h | h
  · exact h
  · have : n = path.length g i := Nat.le_antisymm inv.bound h
    rw [this, V.finished] at status
    exact absurd status.2 (by simp)

/-- Issuing an instruction moves a wave to its next point, or to the barrier it waits at. -/
theorem WaveInv.issue {g i interval n global lds} {w w' : Wave}
    (inv : WaveInv P path g i interval n global lds w) (step : Machine.Issue program w w') :
    ∃ n', WaveInv P path g i interval n' global lds w' ∧
      weight path g i n' w' < weight path g i n w ∧ passed n' w' = passed n w + 1 := by
  have running : w.status = .running := by cases step <;> assumption
  have lt := running_lt V inv running
  have next := V.next g i n lt
  have status := inv.status
  rw [running] at status
  obtain ⟨pc_eq, -⟩ := status
  have eq := inv.interval_eq
  generalize hy : path.point g i (n + 1) = y at next
  have same : ∀ {instr size instr' size'}, program w.pc = some (instr, size) →
      program (path.point g i n).pc = some (instr', size') → instr = instr' ∧ size = size' := by
    intro _ _ _ _ a b
    rw [pc_eq, b] at a
    simp only [Option.some.injEq, Prod.mk.injEq] at a
    exact ⟨a.1.symm, a.2.symm⟩
  cases next with
  | @regs instr size writes pc active fetch clear effect =>
    have key : ∀ {instr' size'}, program w.pc = some (instr', size') →
        instr'.effect w.regs (w.pc + size') = .regs writes pc := by
      intro _ _ f
      obtain ⟨rfl, rfl⟩ := same f fetch
      rw [inv.effect_eq running clear, effect]
    cases step with
    | regs _ f e =>
      rw [key f] at e
      cases e
      refine ⟨n + 1, ?_, by simp only [weight, Wave.outstanding, running]; omega,
        by simp [passed, running]⟩
      refine { bound := lt, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_, global_landed := ?_, lds_landed := ?_, status := ?_ }
        <;> simp only [hy, running]
      · exact eq
      · exact inv.vm
      · exact inv.lgkm
      · rw [← inv.regs]
        refine Regs.setAll_comm _ _ _ fun a ha b hb => ?_
        obtain ⟨op, hop, hb⟩ := List.mem_flatMap.mp hb
        exact Pending.within_not_clash (clear op ((subset_outstanding inv.vm inv.lgkm).subset hop))
          (Instr.effect_regs_within effect a ha) hb
      · exact inv.global_landed
      · exact inv.lds_landed
      · exact ⟨trivial, active⟩
    | memory _ f e | wait _ f e | barrier _ f e | exit _ f e => rw [key f] at e; cases e
  | @vm instr size op active fetch clear effect opValid =>
    have key : ∀ {instr' size'}, program w.pc = some (instr', size') → size' = size ∧
        instr'.effect w.regs (w.pc + size') = .memory .vm op := by
      intro _ _ f
      obtain ⟨rfl, rfl⟩ := same f fetch
      exact ⟨rfl, by rw [inv.effect_eq running clear, effect]⟩
    cases step with
    | memory _ f e =>
      obtain ⟨rfl, k⟩ := key f
      rw [k] at e
      cases e
      refine ⟨n + 1, ?_, by simp [weight, Wave.enqueue, Wave.outstanding, running]; omega,
        by simp [passed, Wave.enqueue, running]⟩
      refine { bound := lt, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_, global_landed := ?_, lds_landed := ?_, status := ?_ }
        <;> simp only [hy, running, Wave.enqueue]
      · exact eq
      · obtain ⟨before, h⟩ := inv.vm
        exact ⟨before, by rw [← h, List.append_assoc]⟩
      · exact inv.lgkm
      · have apart : ∀ old ∈ w.lgkm, op.Disjoint old := fun old h =>
          (disjoint_of_clear effect (clear old (List.mem_append_right _ (inv.lgkm.subset h)))).symm
        have commute := Regs.setAll_comm
          (w.regs.setAll (w.vm.flatMap (·.regWrites (P.view g interval)))) _ _
          (flatMap_not_clash (memory := P.view g interval) (memory' := P.view g interval) apart)
        rw [← inv.regs, eq]
        simp only [Wave.outstanding, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Regs.setAll_append]
        exact commute
      · intro o h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inl (by simp [Wave.outstanding])
        · refine (inv.global_landed o h).imp_left fun h => ?_
          simp only [Wave.outstanding, List.mem_append] at h ⊢
          tauto
      · intro o h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inl (by simp [Wave.outstanding])
        · refine (inv.lds_landed o h).imp_left fun h => ?_
          simp only [Wave.outstanding, List.mem_append] at h ⊢
          tauto
      · exact ⟨by rw [pc_eq], active⟩
    | regs _ f e | wait _ f e | barrier _ f e | exit _ f e => rw [(key f).2] at e; cases e
  | @lgkm instr size op active fetch clear effect opValid =>
    have key : ∀ {instr' size'}, program w.pc = some (instr', size') → size' = size ∧
        instr'.effect w.regs (w.pc + size') = .memory .lgkm op := by
      intro _ _ f
      obtain ⟨rfl, rfl⟩ := same f fetch
      exact ⟨rfl, by rw [inv.effect_eq running clear, effect]⟩
    cases step with
    | memory _ f e =>
      obtain ⟨rfl, k⟩ := key f
      rw [k] at e
      cases e
      refine ⟨n + 1, ?_, by simp [weight, Wave.enqueue, Wave.outstanding, running]; omega,
        by simp [passed, Wave.enqueue, running]⟩
      refine { bound := lt, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_, global_landed := ?_, lds_landed := ?_, status := ?_ }
        <;> simp only [hy, running, Wave.enqueue]
      · exact eq
      · exact inv.vm
      · exact inv.lgkm.append (List.Sublist.refl _)
      · rw [← inv.regs, eq]
        simp only [Wave.outstanding, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Regs.setAll_append]
      · intro o h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inl (by simp [Wave.outstanding])
        · refine (inv.global_landed o h).imp_left fun h => ?_
          simp only [Wave.outstanding, List.mem_append] at h ⊢
          tauto
      · intro o h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inl (by simp [Wave.outstanding])
        · refine (inv.lds_landed o h).imp_left fun h => ?_
          simp only [Wave.outstanding, List.mem_append] at h ⊢
          tauto
      · exact ⟨by rw [pc_eq], active⟩
    | regs _ f e | wait _ f e | barrier _ f e | exit _ f e => rw [(key f).2] at e; cases e
  | @wait instr size vm lgkm active fetch clear effect =>
    have key : ∀ {instr' size'}, program w.pc = some (instr', size') → size' = size ∧
        instr'.effect w.regs (w.pc + size') = .wait vm lgkm := by
      intro _ _ f
      obtain ⟨rfl, rfl⟩ := same f fetch
      exact ⟨rfl, by rw [inv.effect_eq running clear, effect]⟩
    cases step with
    | wait _ f e waited =>
      obtain ⟨rfl, k⟩ := key f
      rw [k] at e
      cases e
      refine ⟨n + 1, ?_, by simp only [weight, Wave.outstanding, running]; omega,
        by simp [passed, running]⟩
      refine { bound := lt, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_, global_landed := ?_, lds_landed := ?_, status := ?_ }
        <;> simp only [hy, running]
      · exact eq
      · cases vm with
        | none => exact inv.vm
        | some count =>
          refine List.suffix_of_suffix_length_le inv.vm (List.drop_suffix _ _) ?_
          have := waited.1 count rfl
          have := inv.vm.length_le
          simp only [kept, List.length_drop]
          omega
      · split
        · rw [waited.2 ‹_›]
        · exact inv.lgkm
      · exact inv.regs
      · exact inv.global_landed
      · exact inv.lds_landed
      · exact ⟨by rw [pc_eq], active⟩
    | regs _ f e | memory _ f e | barrier _ f e | exit _ f e => rw [(key f).2] at e; cases e
  | @barrier instr size active fetch effect settled carried =>
    have none_left : w.lgkm = [] := by
      have := inv.lgkm
      rwa [settled, List.sublist_nil] at this
    have key : ∀ {instr' size'}, program w.pc = some (instr', size') → size' = size ∧
        instr'.effect w.regs (w.pc + size') = .barrier := by
      intro _ _ f
      obtain ⟨rfl, rfl⟩ := same f fetch
      exact ⟨rfl, by rw [inv.effect_eq running fun op _ => barrier_no_hazard effect op, effect]⟩
    cases step with
    | barrier _ f e =>
      obtain ⟨rfl, k⟩ := key f
      refine ⟨n, { inv with status := ⟨lt, none_left, carried, ?_⟩ }, by
        simp only [weight, Wave.outstanding, running]; simp, by simp [passed, running]⟩
      rw [hy, ← eq, pc_eq]
      simp only [settled, active]
    | regs _ f e | memory _ f e | wait _ f e | exit _ f e => rw [(key f).2] at e; cases e
  | @exit instr size active fetch clear effect =>
    have key : ∀ {instr' size'}, program w.pc = some (instr', size') →
        instr'.effect w.regs (w.pc + size') = .exit := by
      intro _ _ f
      obtain ⟨rfl, rfl⟩ := same f fetch
      rw [inv.effect_eq running clear, effect]
    cases step with
    | exit _ f e idle =>
      have last : n + 1 = path.length g i := by
        rcases Nat.lt_or_ge (n + 1) (path.length g i) with h | h
        · have := (V.next g i (n + 1) h).active
          rw [hy] at this
          simp at this
        · omega
      have vm_nil : w.vm = [] := (List.append_eq_nil_iff.mp idle).1
      have lgkm_nil : w.lgkm = [] := (List.append_eq_nil_iff.mp idle).2
      refine ⟨n + 1, ?_, by simp only [weight, Wave.outstanding, running]; simp; omega,
        by simp [passed, running]⟩
      refine { bound := lt, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_, global_landed := ?_, lds_landed := ?_, status := ?_ }
        <;> simp only [hy]
      · exact eq
      · rw [vm_nil]
      · rw [lgkm_nil]
      · exact inv.regs
      · exact inv.global_landed
      · exact inv.lds_landed
      · exact ⟨last, idle⟩
    | regs _ f e | memory _ f e | wait _ f e | barrier _ f e => rw [key f] at e; cases e

/-- Completing an outstanding operation keeps a wave at its point. -/
theorem WaveInv.complete {g i interval n} {m : Machine Group waves} {w : Wave}
    {result : Completion}
    (inv : WaveInv P path g i interval n m.global (m.lds g) w)
    {op : Pending} {rest : Wave} {before after : List Pending}
    (ops : w.outstanding = before ++ op :: after) (rest_ops : rest.outstanding = before ++ after)
    (vm : rest.vm <:+ w.vm) (lgkm : rest.lgkm.Sublist w.lgkm)
    (views : ∀ entry ∈ op.reads, ∀ k < 4, ∀ word lane, result.views word lane (entry.2 + k) =
      P.view g interval entry.1 (entry.2 + k))
    (order : ∀ space, (result.order space).Perm (op.stores space))
    (regs : rest.regs = w.regs) (pc : rest.pc = w.pc) (status : rest.status = w.status) :
    WaveInv P path g i interval n (m.global.writes (result.order .global))
      ((m.lds g).writes (result.order .lds))
      { rest with regs := rest.regs.setAll (op.loaded result.views) } ∧
    weight path g i n { rest with regs := rest.regs.setAll (op.loaded result.views) } <
      weight path g i n w := by
  have sub := subset_outstanding inv.vm inv.lgkm
  have pv := V.pointValid g i n inv.bound
  have member : op ∈ w.outstanding := by rw [ops]; simp
  have valid := pv.ops op (sub.subset member)
  rw [inv.interval_eq] at valid
  have pair := pv.disjoint.sublist sub
  rw [ops] at pair
  have apart : ∀ old ∈ before, op.Disjoint old := fun old h =>
    ((List.pairwise_append.mp pair).2.2 old h op (by simp)).symm
  have landG := Memory.writes_agree P.globalEnd (result.order .global)
    (fun e he k hk => (valid.stores .global e ((order _).subset he) k hk).2) m.global
  have landL := Memory.writes_agree (P.ldsAt g (interval + 1)) (result.order .lds)
    (fun e he k hk => (valid.stores .lds e ((order _).subset he) k hk).2) (m.lds g)
  refine ⟨?_, ?_⟩
  · refine { bound := inv.bound, interval_eq := inv.interval_eq, vm := vm.trans inv.vm
             lgkm := lgkm.trans inv.lgkm, regs := ?_, global_landed := ?_, lds_landed := ?_, status := ?_ }
    · rw [← inv.regs, regs, Pending.loaded_congr op _ _ views]
      have : Wave.outstanding { rest with
          regs := w.regs.setAll (op.regWrites (P.view g interval)) } = before ++ after := rest_ops
      rw [this, ops]
      simp only [List.flatMap_append, List.flatMap_cons, Regs.setAll_append]
      rw [Regs.setAll_comm _ _ _ (flatMap_not_clash apart)]
    · intro o h
      rcases inv.global_landed o h with h | h
      · rw [ops] at h
        have split : o = op ∨ o ∈ before ++ after := by
          simp only [List.mem_append, List.mem_cons] at h ⊢; tauto
        rcases split with rfl | h
        · exact .inr fun e he b h1 h2 => (landG b).2.2 ⟨e, (order _).symm.subset he, h1, h2⟩
        · exact .inl (by rw [← rest_ops] at h; exact h)
      · exact .inr fun e he b h1 h2 => (landG b).2.1 (h e he b h1 h2)
    · intro o h
      rcases inv.lds_landed o h with h | h
      · rw [ops] at h
        have split : o = op ∨ o ∈ before ++ after := by
          simp only [List.mem_append, List.mem_cons] at h ⊢; tauto
        rcases split with rfl | h
        · exact .inr fun e he b h1 h2 => (landL b).2.2 ⟨e, (order _).symm.subset he, h1, h2⟩
        · exact .inl (by rw [← rest_ops] at h; exact h)
      · exact .inr fun e he b h1 h2 => (landL b).2.1 (h e he b h1 h2)
    · have old := inv.status
      simp only [status, pc]
      cases hs : w.status with
      | running => simp only [hs] at old ⊢; exact old
      | barrier =>
        simp only [hs] at old ⊢
        exact ⟨old.1, List.sublist_nil.mp (old.2.1 ▸ lgkm), old.2.2⟩
      | done => simp only [hs] at old; rw [old.2] at member; simp at member
  · have fewer : w.outstanding.length = rest.outstanding.length + 1 := by
      rw [ops, rest_ops, List.length_append, List.length_append, List.length_cons]; rfl
    unfold weight
    rw [fewer, status]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.lt_succ_self _) _) _

theorem Inv.initial : Inv P path (fun _ => 0) (fun _ _ => 0) start := by
  refine ⟨fun g i => ?_, fun byte => .inl (by rw [V.global_start]), fun g byte =>
    .inl (by rw [V.lds_start]), fun byte value h => absurd h (V.stale_start byte value)⟩
  have active : (path.point g i 0).finished = false := by rw [V.points_start]
  rw [V.waves_start]
  refine { bound := Nat.zero_le _, interval_eq := ?_, vm := List.nil_suffix, lgkm := List.nil_sublist _
           regs := rfl, global_landed := ?_, lds_landed := ?_, status := ⟨rfl, active⟩ } <;>
    rw [V.points_start]
  · simp
  · simp

/-- Finished waves have passed every barrier, and waiting waves have not. -/
theorem Inv.done_interval {interval n} {m : Machine Group waves} (inv : Inv P path interval n m)
    {g i} (done : (m.wave g i).status = .done) : interval g = path.barriers g := by
  have status := (inv.wave g i).status
  rw [done] at status
  rw [← (inv.wave g i).interval_eq, status.1, V.barriers]

theorem Inv.barrier_interval {interval n} {m : Machine Group waves}
    (inv : Inv P path interval n m) {g i} (waiting : (m.wave g i).status = .barrier) :
    interval g < path.barriers g := by
  have status := (inv.wave g i).status
  rw [waiting] at status
  have := V.interval_mono g i status.1 (Nat.le_refl _)
  rw [status.2.2.2, V.barriers] at this
  exact this

variable [DecidableEq Group]

omit V in
theorem Inv.setWave {interval n} {m : Machine Group waves} (inv : Inv P path interval n m)
    (g : Group) (i : Fin waves) {w : Wave} {n' : Nat} {global' lds' : Memory}
    {stale' : Nat → BitVec 8 → Prop}
    (new : WaveInv P path g i (interval g) n' global' lds' w)
    (hg : ∀ byte, (global' byte = m.global byte ∨ global' byte = P.globalEnd byte) ∧
      (m.global byte = P.globalEnd byte → global' byte = P.globalEnd byte))
    (hl : ∀ byte, (lds' byte = m.lds g byte ∨ lds' byte = P.ldsAt g (interval g + 1) byte) ∧
      (m.lds g byte = P.ldsAt g (interval g + 1) byte →
        lds' byte = P.ldsAt g (interval g + 1) byte))
    (hs : ∀ byte value, stale' byte value → m.stale byte value ∨ value = m.global byte) :
    Inv P path interval (Function.update n g (Function.update (n g) i n'))
      ({ m with global := global', lds := Function.update m.lds g lds', stale := stale' }.setWave
        g i w) := by
  refine ⟨fun h j => ?_, fun byte => ?_, fun h byte => ?_, fun byte value h =>
    (hs byte value h).elim (inv.stale byte value) fun e => e ▸ inv.global byte⟩
  · simp only [Machine.setWave]
    by_cases hh : h = g
    · subst hh
      simp only [Function.update_self]
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using new
      · simp only [Function.update_of_ne hj]
        exact (inv.wave h j).mono (fun b => (hg b).2) fun b => (hl b).2
    · simp only [Function.update_of_ne hh]
      exact (inv.wave h j).mono (fun b => (hg b).2) fun _ => id
  · rcases (hg byte).1 with h | h
    · exact (inv.global byte).imp h.trans h.trans
    · exact .inr h
  · simp only [Machine.setWave]
    by_cases hh : h = g
    · subst hh
      simp only [Function.update_self]
      rcases (hl byte).1 with e | e
      · exact (inv.lds h byte).imp e.trans e.trans
      · exact .inr e
    · simp only [Function.update_of_ne hh]
      exact inv.lds h byte

/-- Steps the machine can still take. -/
def total [Fintype Group] (path : Path Group waves) (n : Group → Fin waves → Nat)
    (m : Machine Group waves) : Nat := ∑ g, ∑ i, weight path g i (n g i) (m.wave g i)

omit V in
theorem total_setWave_lt [Fintype Group] {n} {m m' : Machine Group waves} (g : Group)
    (i : Fin waves) {w : Wave} {n' : Nat}
    (wave : m'.wave = Function.update m.wave g (Function.update (m.wave g) i w))
    (less : weight path g i n' w < weight path g i (n g i) (m.wave g i)) :
    total path (Function.update n g (Function.update (n g) i n')) m' < total path n m := by
  refine Finset.sum_lt_sum (fun h _ => ?_) ⟨g, Finset.mem_univ _, ?_⟩ <;> rw [wave]
  · by_cases hh : h = g
    · subst hh
      simp only [Function.update_self]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using less.le
      · simp only [Function.update_of_ne hj]; exact Nat.le_refl _
    · simp only [Function.update_of_ne hh]; exact Nat.le_refl _
  · simp only [Function.update_self]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using less.le
      · simp only [Function.update_of_ne hj]; exact Nat.le_refl _
    · simpa only [Function.update_self] using less

omit [DecidableEq Group] in
theorem Inv.outstanding_valid {interval n} {m : Machine Group waves}
    (inv : Inv P path interval n m) {g : Group} {i : Fin waves} {op : Pending}
    (member : op ∈ (m.wave g i).outstanding) : P.OpValid access g i (interval g) op := by
  have w := inv.wave g i
  have := (V.pointValid g i _ w.bound).ops op ((subset_outstanding w.vm w.lgkm).subset member)
  rwa [w.interval_eq] at this

omit [DecidableEq Group] in
/-- Every value a load may see on the bytes it reads is the planned one. -/
theorem Inv.views_eq {interval n} {m : Machine Group waves} (inv : Inv P path interval n m)
    {g : Group} {i : Fin waves} {op : Pending} (member : op ∈ (m.wave g i).outstanding)
    {result : Completion} (allowed : m.Allows g op result) :
    ∀ entry ∈ op.reads, ∀ k < 4, ∀ word lane, result.views word lane (entry.2 + k) =
      P.view g (interval g) entry.1 (entry.2 + k) := by
  rintro ⟨space, address⟩ read k bound word lane
  obtain ⟨free, same⟩ := (inv.outstanding_valid V member).reads _ read k bound
  obtain rfl := Pending.reads_space read
  rcases allowed.views word lane (address + k) with now | ⟨global, old⟩ |
    ⟨h, j, shared, other, issued, entry, stored, offset, small, place, value⟩
  · rw [now]
    generalize op.space = space at *
    cases space with
    | global => exact (inv.global _).elim id fun e => e.trans same
    | lds => exact (inv.lds g _).elim id fun e => e.trans same
  · generalize op.space = space at *
    subst global
    exact (inv.stale _ _ old).elim id fun e => e.trans same
  · have owned := ((inv.outstanding_valid V issued).stores _ entry stored offset small).1
    rw [← place] at owned
    generalize op.space = space at *
    cases space with
    | global => exact absurd (owned.symm.trans free) (Option.some_ne_none _)
    | lds =>
      cases shared rfl
      exact absurd (owned.symm.trans free) (Option.some_ne_none _)

omit [DecidableEq Group] in
/-- Landing stores leaves each byte unchanged or on its planned value. -/
theorem Inv.landing {interval n} {m : Machine Group waves} (inv : Inv P path interval n m)
    {g : Group} {i : Fin waves} {op : Pending} (member : op ∈ (m.wave g i).outstanding)
    {result : Completion} (allowed : m.Allows g op result) :
    (∀ byte, (m.global.writes (result.order .global) byte = m.global byte ∨
        m.global.writes (result.order .global) byte = P.globalEnd byte) ∧
      (m.global byte = P.globalEnd byte →
        m.global.writes (result.order .global) byte = P.globalEnd byte)) ∧
    ∀ byte, ((m.lds g).writes (result.order .lds) byte = m.lds g byte ∨
        (m.lds g).writes (result.order .lds) byte = P.ldsAt g (interval g + 1) byte) ∧
      (m.lds g byte = P.ldsAt g (interval g + 1) byte →
        (m.lds g).writes (result.order .lds) byte = P.ldsAt g (interval g + 1) byte) := by
  have valid := inv.outstanding_valid V member
  constructor <;> intro byte
  · have := Memory.writes_agree P.globalEnd (result.order .global) (fun entry stored k bound =>
      (valid.stores .global entry ((allowed.order _).subset stored) k bound).2) m.global byte
    exact ⟨this.1, this.2.1⟩
  · have := Memory.writes_agree (P.ldsAt g (interval g + 1)) (result.order .lds)
      (fun entry stored k bound =>
        (valid.stores .lds entry ((allowed.order _).subset stored) k bound).2) (m.lds g) byte
    exact ⟨this.1, this.2.1⟩

omit V in
theorem passed_setWave {n : Group → Fin waves → Nat} {m m' : Machine Group waves} (g : Group)
    (i : Fin waves) {w : Wave} {n' : Nat}
    (wave : m'.wave = Function.update m.wave g (Function.update (m.wave g) i w)) (h : Group)
    (j : Fin waves) :
    passed (Function.update n g (Function.update (n g) i n') h j) (m'.wave h j) =
      if (h, j) = (g, i) then passed n' w else passed (n h j) (m.wave h j) := by
  rw [wave]
  by_cases group : h = g
  · subst group
    by_cases index : j = i
    · subst index; simp
    · simp [index]
  · simp [group]

/-- A step of the machine keeps the invariant, and only issuing passes an instruction. -/
theorem Inv.act [Fintype Group] {interval n} {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (positive : 0 < waves) (inv : Inv P path interval n m)
    (acts : agent.Acts program m m') :
    ∃ interval' n', Inv P path interval' n' m' ∧ total path n' m' < total path n m ∧
      ∀ h j, (agent = .issue h j →
          passed (n' h j) (m'.wave h j) = passed (n h j) (m.wave h j) + 1) ∧
        (agent ≠ .issue h j → passed (n' h j) (m'.wave h j) = passed (n h j) (m.wave h j)) := by
  cases agent with
  | issue g i =>
    obtain ⟨w, issue, rfl⟩ := acts
    obtain ⟨n', new, less, count⟩ := (inv.wave g i).issue V issue
    refine ⟨interval, _, ?_, total_setWave_lt g i rfl less, fun h j => ?_⟩
    rotate_left
    · rw [passed_setWave g i rfl]
      constructor
      · rintro ⟨⟩
        rw [ite_eq_left rfl, count]
      · intro other
        rw [ite_eq_right fun same => other (by cases same; rfl)]
    have := inv.setWave g i new (fun _ => ⟨.inl rfl, id⟩) (fun _ => ⟨.inl rfl, id⟩)
      (stale' := m.stale) fun _ _ => .inl
    simpa only [Function.update_eq_self] using this
  | vm g i =>
    obtain ⟨op, rest, result, head, allowed, rfl⟩ := acts
    have member : op ∈ (m.wave g i).outstanding := by simp [Wave.outstanding, head]
    obtain ⟨new, less⟩ := (inv.wave g i).complete V
      (op := op) (rest := { m.wave g i with vm := rest }) (before := [])
      (after := rest ++ (m.wave g i).lgkm) (by simp [Wave.outstanding, head])
      (by simp [Wave.outstanding]) (by rw [head]; exact List.suffix_cons _ _)
      (List.Sublist.refl _) (inv.views_eq V member allowed) allowed.order rfl rfl rfl
    obtain ⟨hg, hl⟩ := inv.landing V member allowed
    refine ⟨interval, _, inv.setWave g i new hg hl fun _ _ => id,
      total_setWave_lt g i rfl less, fun h j => ⟨fun same => (by cases same), fun _ => ?_⟩⟩
    rw [passed_setWave g i rfl]
    split
    · rename_i same; cases same; rfl
    · rfl
  | lgkm g i position =>
    obtain ⟨before, op, after, result, -, split, allowed, rfl⟩ := acts
    have member : op ∈ (m.wave g i).outstanding := by simp [Wave.outstanding, split]
    obtain ⟨new, less⟩ := (inv.wave g i).complete V
      (op := op) (rest := { m.wave g i with lgkm := before ++ after })
      (before := (m.wave g i).vm ++ before) (after := after)
      (by simp [Wave.outstanding, split]) (by simp [Wave.outstanding]) (List.suffix_refl _)
      (by rw [split]; exact (List.Sublist.refl _).append (List.sublist_cons_self _ _))
      (inv.views_eq V member allowed) allowed.order rfl rfl rfl
    obtain ⟨hg, hl⟩ := inv.landing V member allowed
    refine ⟨interval, _, inv.setWave g i new hg hl fun _ _ => id,
      total_setWave_lt g i rfl less, fun h j => ⟨fun same => (by cases same), fun _ => ?_⟩⟩
    rw [passed_setWave g i rfl]
    split
    · rename_i same; cases same; rfl
    · rfl
  | barrier g =>
    obtain ⟨waiting, stopped, rfl⟩ := acts
    -- Waves that ended passed every barrier, so nobody has ended while one wave waits.
    have arrived : ∀ i, (m.wave g i).status = .barrier := by
      obtain ⟨j, waits⟩ := waiting
      intro i
      cases h : (m.wave g i).status with
      | running => exact absurd h (stopped i)
      | barrier => rfl
      | done =>
        have := inv.barrier_interval V waits
        have := inv.done_interval V h
        omega
    simp only [Machine.openBarrier, arrived, ↓reduceIte]
    have at_barrier : ∀ i, n g i < path.length g i ∧ (m.wave g i).lgkm = [] ∧
        (∀ op ∈ (path.point g i (n g i)).vm, op.space = .global) ∧
        path.point g i (n g i + 1) = { path.point g i (n g i) with
          pc := (m.wave g i).pc, interval := interval g + 1, recent := [], lgkm := []
          finished := false } := fun i => by
      have := (inv.wave g i).status
      rwa [arrived i] at this
    -- What a waiting wave still has outstanding stores nothing to LDS.
    have carried : ∀ i, ∀ op ∈ (m.wave g i).outstanding, op.space = .global := by
      intro i op member
      simp only [Wave.outstanding, (at_barrier i).2.1, List.append_nil] at member
      exact (at_barrier i).2.2.1 op ((inv.wave g i).vm.subset member)
    -- Every LDS byte that changes in this interval has landed.
    have landed : ∀ byte, m.lds g byte = P.ldsAt g (interval g + 1) byte := by
      intro byte
      rcases V.lds_covered g (interval g) (inv.barrier_interval V (arrived ⟨0, positive⟩)) byte with
        same | ⟨i, k, bound, before, after, op, member, entry, stored, low, high⟩
      · rcases inv.lds g byte with h | h
        · exact h.trans same.symm
        · exact h
      · have here := (inv.wave g i).interval_eq
        have next : (path.point g i (n g i + 1)).interval = interval g + 1 := by
          rw [(at_barrier i).2.2.2]
        have : k = n g i := by
          rcases Nat.lt_trichotomy k (n g i) with h | h | h
          · have := V.interval_mono g i (a := k + 1) h (inv.wave g i).bound
            omega
          · exact h
          · have := V.interval_mono g i (a := n g i + 1) h bound.le
            omega
        subst this
        rcases (inv.wave g i).lds_landed op member with h | h
        · rw [Pending.stores_eq_nil (by simp [carried i op h])] at stored
          simp at stored
        · exact h entry stored byte low high
    refine ⟨Function.update interval g (interval g + 1),
      Function.update n g fun i => n g i + 1, ⟨fun h i => ?_, inv.global, fun h byte => ?_, inv.stale⟩, ?_,
      fun h j => ⟨fun same => (by cases same), fun _ => ?_⟩⟩
    · by_cases hh : h = g
      · subst hh
        simp only [Function.update_self]
        obtain ⟨lt, lgkm_nil, -, next⟩ := at_barrier i
        refine { bound := lt, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_, global_landed := ?_
                 lds_landed := ?_, status := ?_ } <;> simp only [next]
        · exact (inv.wave h i).vm
        · simp [lgkm_nil]
        · have seen : (m.wave h i).outstanding.flatMap
                (·.regWrites (P.view h (interval h + 1))) =
              (m.wave h i).outstanding.flatMap (·.regWrites (P.view h (interval h))) :=
            List.flatMap_congr fun op member => Pending.regWrites_global (carried i op member) rfl
          exact (congrArg _ seen).trans (inv.wave h i).regs
        · exact (inv.wave h i).global_landed
        · simp
        · simp
      · simp only [Function.update_of_ne hh]
        exact inv.wave h i
    · by_cases hh : h = g
      · subst hh
        simp only [Function.update_self]
        exact .inl (landed byte)
      · simp only [Function.update_of_ne hh]
        exact inv.lds h byte
    · refine Finset.sum_lt_sum (fun h _ => ?_) ⟨g, Finset.mem_univ _, ?_⟩
      · by_cases hh : h = g
        · subst hh
          simp only [Function.update_self]
          refine Finset.sum_le_sum fun i _ => ?_
          have := (at_barrier i).1
          simp only [weight, arrived i, Wave.outstanding]
          simp
          omega
        · simp only [Function.update_of_ne hh]; exact Nat.le_refl _
      · simp only [Function.update_self]
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, positive⟩, Finset.mem_univ _⟩ fun i _ => ?_
        have := (at_barrier i).1
        simp only [weight, arrived i, Wave.outstanding]
        simp
        omega
    · by_cases hh : h = g
      · subst hh
        simp [passed, arrived j]
      · simp [hh]

theorem Inv.step [Fintype Group] {interval n} {m m' : Machine Group waves}
    (positive : 0 < waves) (inv : Inv P path interval n m) (step : m.Step program m') :
    ∃ interval' n', Inv P path interval' n' m' ∧ total path n' m' < total path n m := by
  obtain ⟨agent, acts⟩ := (Machine.agent_expected _ _ _ _ _).mp step
  obtain ⟨interval', n', inv, less, -⟩ := inv.act V positive acts
  exact ⟨interval', n', inv, less⟩

theorem Inv.reachable [Fintype Group] (positive : 0 < waves) {m : Machine Group waves}
    (reachable : Machine.Reachable program start m) : ∃ interval n, Inv P path interval n m := by
  induction reachable with
  | start => exact ⟨_, _, Inv.initial V⟩
  | step _ step ih =>
    obtain ⟨_, _, inv⟩ := ih
    obtain ⟨_, _, inv, -⟩ := inv.step V positive step
    exact ⟨_, _, inv⟩

end Steps

end Plan

end AMDGPU
