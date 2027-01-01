import AMDGPU.Lowering.Instr.FairRow
import AMDGPU.Lowering.Instr.Poll

/-!
Rows followed by the steps of a run. `Comes` is the statement of a piece of code: the wave is inside it until it reaches a step
with the property `goal`, and in a fair run it does. Pieces of code are put together by `Comes.append`.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {run : Nat → Machine Group waves}

/-- The wave runs, and its program counter is behind the first instructions `passed` of the code. -/
def Inside (program : Program) (pc : Nat) (code : List Instr) (w : Wave) : Prop :=
  w.status = .running ∧ ∃ passed, passed <+: code ∧ PlacedAt program pc passed w.pc

structure Comes (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (from' pc : Nat)
    (code : List Instr) (goal : Nat → Prop) : Prop where
  safe : ∀ n, from' ≤ n → (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k) ∨ Inside program pc code ((run n).wave g i)
  fair : Machine.Fair program run → ∃ k, from' ≤ k ∧ goal k

theorem PlacedAt.join {first second : List Instr} {pc middle stop : Nat} (left : PlacedAt program pc first middle)
    (right : PlacedAt program middle second stop) : PlacedAt program pc (first ++ second) stop := by
  induction left with
  | nil => exact right
  | cons fetch _ ih => exact .cons fetch (ih right)

theorem Comes.append {from' pc middle : Nat} {first second : List Instr} {between goal : Nat → Prop}
    (placed : PlacedAt program pc first middle) (left : Comes program g i run from' pc first between)
    (right : ∀ k, from' ≤ k → between k → Comes program g i run k middle second goal) :
    Comes program g i run from' pc (first ++ second) goal := by
  refine ⟨fun n later => ?_, fun fair => ?_⟩
  · rcases left.safe n later with ⟨k, after, before, holds⟩ | ⟨running, passed, inside, at_⟩
    · rcases (right k after holds).safe n before with ⟨k', after', before', holds'⟩ | ⟨running, passed, inside, at_⟩
      · exact .inl ⟨k', after.trans after', before', holds'⟩
      · exact .inr ⟨running, first ++ passed, (List.prefix_append_right_inj first).mpr inside, placed.join at_⟩
    · exact .inr ⟨running, passed, inside.trans (List.prefix_append ..), at_⟩
  · obtain ⟨k, after, holds⟩ := left.fair fair
    obtain ⟨k', after', holds'⟩ := (right k after holds).fair fair
    exact ⟨k', after.trans after', holds'⟩

theorem Comes.weaken {from' pc : Nat} {code : List Instr} {goal goal' : Nat → Prop} (comes : Comes program g i run from' pc code goal)
    (weaker : ∀ k, from' ≤ k → goal k → goal' k) : Comes program g i run from' pc code goal' :=
  ⟨fun n later => (comes.safe n later).imp_left fun ⟨k, after, before, holds⟩ => ⟨k, after, before, weaker k after holds⟩,
    fun fair => let ⟨k, after, holds⟩ := comes.fair fair; ⟨k, after, weaker k after holds⟩⟩

/-- What a step does to a running wave. An issue leaves memory. -/
theorem wave_step_memory {m m' : Machine Group waves} (step : m.Step program m') (running : (m.wave g i).status = .running) :
    m'.wave g i = m.wave g i ∨ (Machine.Issue program (m.wave g i) (m'.wave g i) ∧ m'.lds = m.lds ∧ m'.global = m.global ∧
        ∀ byte, m.Private g byte → m'.Private g byte) ∨
      ∃ agent : Machine.Agent Group waves, agent.Acts program m m' ∧ agent.Serves g i := by
  have idle : ∀ issued, Among program g i (fun _ _ => False) m issued m' → issued = 0 ∨ issued = 1 →
      m'.wave g i = m.wave g i ∨ (Machine.Issue program (m.wave g i) (m'.wave g i) ∧ m'.lds = m.lds ∧ m'.global = m.global ∧
        ∀ byte, m.Private g byte → m'.Private g byte) ∨
        ∃ agent : Machine.Agent Group waves, agent.Acts program m m' ∧ agent.Serves g i := fun _ _ _ => by
    have apart : ∀ (m : Machine Group waves) (h : Group) (j : Fin waves) (w : Wave), (h, j) ≠ (g, i) →
        (m.setWave h j w).wave g i = m.wave g i := by
      intro m h j w apart
      by_cases group : h = g
      · subst group
        have lanes : i ≠ j := fun same => apart (by rw [same])
        simp [Machine.setWave, lanes]
      · simp [Machine.setWave, Ne.symm group]
    cases step with
    | issue h j issue =>
      by_cases same : (h, j) = (g, i)
      · cases same
        rw [setWave_wave]
        exact .inr (.inl ⟨issue, rfl, rfl, fun _ mine => ⟨mine.own, mine.mine, mine.behind⟩⟩)
      · exact .inl (apart _ h j _ same)
    | release h waiting arrived =>
      by_cases same : h = g
      · subst same
        exact absurd running (arrived i)
      · left
        simp [Machine.openBarrier, Ne.symm same]
    | @completeVm h j op rest result head allowed =>
      by_cases same : (h, j) = (g, i)
      · exact .inr (.inr ⟨.vm h j, ⟨op, rest, result, head, allowed, rfl⟩, same⟩)
      · exact .inl (apart _ h j _ same)
    | @completeLgkm h j before op rest result member first allowed =>
      by_cases same : (h, j) = (g, i)
      · exact .inr (.inr ⟨.lgkm h j before.length, ⟨before, op, rest, result, rfl, member, first, allowed, rfl⟩, same⟩)
      · exact .inl (apart _ h j _ same)
    | @completeFlat h j before op rest result member allowed =>
      by_cases same : (h, j) = (g, i)
      · exact .inr (.inr ⟨.flat h j before.length, ⟨before, op, rest, result, rfl, member, allowed, rfl⟩, same⟩)
      · exact .inl (apart _ h j _ same)
  rcases among_complete_expected program g i (fun _ _ => False) m m m' 0 .start step (fun _ _ _ inside => inside.elim) with among | among
  · exact idle 0 among (.inl rfl)
  · exact idle 1 among (.inr rfl)

/-- The same in an execution. -/
theorem wave_trace_memory {run : Nat → Machine Group waves} (steps : Machine.Trace program run) (n : Nat)
    (running : ((run n).wave g i).status = .running) :
    (run (n + 1)).wave g i = (run n).wave g i ∨ (Machine.Issue program ((run n).wave g i) ((run (n + 1)).wave g i) ∧
        (run (n + 1)).lds = (run n).lds ∧ (run (n + 1)).global = (run n).global ∧ ∀ byte, (run n).Private g byte → (run (n + 1)).Private g byte) ∨
      ∃ agent : Machine.Agent Group waves, agent.Acts program (run n) (run (n + 1)) ∧ agent.Serves g i :=
  (steps n).elim (fun same => .inl (by rw [same])) fun step => wave_step_memory step running

theorem wave_step {m m' : Machine Group waves} (step : m.Step program m') (running : (m.wave g i).status = .running) :
    m'.wave g i = m.wave g i ∨ Machine.Issue program (m.wave g i) (m'.wave g i) ∨
      ∃ agent : Machine.Agent Group waves, agent.Acts program m m' ∧ agent.Serves g i :=
  (wave_step_memory step running).imp_right fun rest => rest.imp_left And.left

theorem wave_trace (steps : Machine.Trace program run) (n : Nat) (running : ((run n).wave g i).status = .running) :
    (run (n + 1)).wave g i = (run n).wave g i ∨ Machine.Issue program ((run n).wave g i) ((run (n + 1)).wave g i) ∨
      ∃ agent : Machine.Agent Group waves, agent.Acts program (run n) (run (n + 1)) ∧ agent.Serves g i :=
  (wave_trace_memory steps n running).imp_right fun rest => rest.imp_left And.left

theorem idle_wave {w : Wave} {agent : Machine.Agent Group waves} {m m' : Machine Group waves} (same : m.wave g i = w)
    (idle : w.outstanding = []) (acts : agent.Acts program m m') (serves : agent.Serves g i) : False := by
  obtain ⟨before, op, after, -, -, member, -⟩ := serves_takes acts serves
  rw [same, idle] at member
  simp at member

/-- The instruction leaves the wave only one way to go on. -/
theorem Comes.issue {k pc size : Nat} {instr : Instr} {w w' : Wave} (steps : Machine.Trace program run)
    (fetch : program pc = some (instr, size)) (here : (run k).wave g i = w) (running : w.status = .running) (at_ : w.pc = pc)
    (idle : w.outstanding = []) (can : Machine.Issue program w w') (only : ∀ next, Machine.Issue program w next → next = w') :
    Comes program g i run k pc [instr] fun k' => k < k' ∧ (run k').wave g i = w' := by
  have next : ∀ n, (run n).wave g i = w → (run (n + 1)).wave g i = w ∨ (run (n + 1)).wave g i = w' := fun n same => by
    rcases wave_trace (g := g) (i := i) steps n (by rw [same]; exact running) with still | issued | ⟨agent, acts, serves⟩
    · exact .inl (still.trans same)
    · rw [same] at issued
      exact .inr (only _ issued)
    · exact (idle_wave same idle acts serves).elim
  refine ⟨fun n later => ?_, fun fair => ?_⟩
  · suffices place : (∃ k', k ≤ k' ∧ k' ≤ n ∧ k < k' ∧ (run k').wave g i = w') ∨ (run n).wave g i = w from
      place.imp_right fun same => by
        rw [same]
        exact ⟨running, [], List.nil_prefix, by rw [at_]; exact .nil _⟩
    induction n, later using Nat.le_induction with
    | base => exact .inr here
    | succ n later step =>
      rcases step with ⟨k', after, before, holds⟩ | same
      · exact .inl ⟨k', after, by omega, holds⟩
      · exact (next n same).symm.imp_left fun there => ⟨n + 1, by omega, le_rfl, by omega, there⟩
  · obtain ⟨n, after, there⟩ := eventually fair (.issue g i) k (fun n => (run n).wave g i = w) (fun n => (run n).wave g i = w') here
      (fun n _ same => next n same) (fun n _ same => ⟨_, w', by rw [same]; exact can, rfl⟩) fun n _ same acts => by
        obtain ⟨w'', issue, equal⟩ := acts
        rw [same] at issue
        rw [equal, setWave_wave]
        exact only _ issue
    exact ⟨n, by omega, after, there⟩

/-- Code that writes only registers. -/
theorem Comes.line {code : List Instr} {r r' : Regs} (line : Run code r r') (steps : Machine.Trace program run) :
    ∀ {k pc stop : Nat}, PlacedAt program pc code stop → Rests g i pc (run k) → ((run k).wave g i).regs = r →
      Comes program g i run k pc code fun k' => Rests g i stop (run k') ∧ ((run k').wave g i).regs = r' := by
  induction line with
  | nil r =>
    intro k pc stop placed rests regs
    cases placed
    exact ⟨fun n later => .inl ⟨k, le_rfl, later, rests, regs⟩, fun _ => ⟨k, le_rfl, rests, regs⟩⟩
  | @cons instr code r r' writes effect _ ih =>
    intro k pc stop placed rests regs
    cases placed with
    | @cons _ _ size _ _ fetch rest =>
      have at_ := rests.pc
      refine Comes.append (first := [instr]) (.cons fetch (.nil _)) (Comes.issue steps fetch rfl rests.running rests.pc rests.idle
        (w' := { (run k).wave g i with regs := r.setAll writes, pc := pc + size })
        ?_ fun next issue => ?_) fun k' _ there => ih rest ⟨?_, ?_, ?_⟩ ?_
      · have := Machine.Issue.regs (program := program) (w := (run k).wave g i) (instr := instr) (size := size)
          rests.running (by rw [at_]; exact fetch) (effect := by rw [regs]; exact effect _)
        rwa [regs, at_] at this
      · cases issue with
        | regs _ fetch' effect' =>
          rw [at_] at fetch' effect'
          cases fetch.symm.trans fetch'
          rw [regs, effect] at effect'
          cases effect'
          rw [regs]
        | memory _ fetch' effect' | wait _ fetch' effect' | barrier _ fetch' effect' | exit _ fetch' effect' =>
          rw [at_] at fetch' effect'
          cases fetch.symm.trans fetch'
          rw [regs, effect] at effect'
          cases effect'
      all_goals rw [there.2]
      · exact rests.running
      · exact rests.idle

/-- `s_waitcnt` ends when the operations of the wave are complete. They keep `keep`. -/
theorem Comes.settle {k pc size : Nat} {keep : Regs → Prop} (steps : Machine.Trace program run)
    (fetch : program pc = some (waitAll, size)) (running : ((run k).wave g i).status = .running)
    (at_ : ((run k).wave g i).pc = pc) (kept : keep ((run k).wave g i).regs)
    (safe : ∀ op ∈ ((run k).wave g i).outstanding, ∀ (q : Regs) views, keep q → keep (q.setAll (op.loaded views))) :
    Comes program g i run k pc [waitAll] fun k' => Rests g i (pc + size) (run k') ∧ keep ((run k').wave g i).regs := by
  have settles := settle_expected program g i (fun _ _ => False) (run k) keep pc size fetch running at_ kept safe
  have next : ∀ n, Among program g i (fun _ _ => False) (run k) 0 (run n) →
      Among program g i (fun _ _ => False) (run k) 0 (run (n + 1)) ∨
        Rests g i (pc + size) (run (n + 1)) ∧ keep ((run (n + 1)).wave g i).regs := fun n here => by
    rcases here.follow steps (fun _ _ _ inside => inside.elim) with still | issued
    · exact .inl still
    · obtain ⟨mid, -, rest, rests, holds⟩ := settles.passes 1 _ issued le_rfl
      obtain ⟨wave, -⟩ := rest.quiet rfl rests.running rests.idle
      exact .inr ⟨⟨by rw [wave]; exact rests.running, by rw [wave]; exact rests.pc, by rw [wave]; exact rests.idle⟩, by rw [wave]; exact holds⟩
  refine ⟨fun n later => ?_, fun fair => ?_⟩
  · suffices place : (∃ k', k ≤ k' ∧ k' ≤ n ∧ Rests g i (pc + size) (run k') ∧ keep ((run k').wave g i).regs) ∨
        Among program g i (fun _ _ => False) (run k) 0 (run n) from place.imp_right fun here => by
      obtain ⟨status, pc', -, -⟩ := here.settling rfl running kept safe
      exact ⟨status, [], List.nil_prefix, by rw [pc', at_]; exact .nil _⟩
    induction n, later using Nat.le_induction with
    | base => exact .inr .start
    | succ n later step =>
      rcases step with ⟨k', after, before, holds⟩ | here
      · exact .inl ⟨k', after, by omega, holds⟩
      · exact (next n here).symm.imp_left fun there => ⟨n + 1, by omega, le_rfl, there⟩
  · obtain ⟨n, later, issued⟩ := fair_issues (own := fun _ _ => False) ⟨steps, fun _ _ _ _ _ inside => inside.elim, fair⟩ k le_rfl .start running
      fun m before => settles.continues 0 m before Nat.one_pos
    obtain ⟨mid, -, rest, rests, holds⟩ := settles.passes 1 _ issued le_rfl
    obtain ⟨wave, -⟩ := rest.quiet rfl rests.running rests.idle
    exact ⟨n, by omega, ⟨by rw [wave]; exact rests.running, by rw [wave]; exact rests.pc, by rw [wave]; exact rests.idle⟩, by rw [wave]; exact holds⟩

/-- One memory operation and the wait for it. It takes effect at step `t`, and `lands` describes what it does. -/
theorem Comes.memory {k pc stop : Nat} {instr : Instr} {queue : Queue} {op : Pending} {r : Regs}
    {lands : Machine Group waves → Machine Group waves → Prop} (steps : Machine.Trace program run)
    (placed : PlacedAt program pc [instr, waitAll] stop) (rests : Rests g i pc (run k)) (regs : ((run k).wave g i).regs = r)
    (effect : ∀ next, instr.effect r next = .memory queue op) (calm : op.spills = [])
    (effects : ∀ (t : Nat) (rest : Wave) (result : Completion), k ≤ t → (run t).Allows g op result → rest.regs = r →
      lands (run t) ((run t).complete g i op rest result)) :
    Comes program g i run k pc [instr, waitAll] fun n => Rests g i stop (run n) ∧ ∃ t, k < t ∧ t < n ∧
      ((run t).wave g i).outstanding = [op] ∧ ((run t).wave g i).regs = r ∧ ((run (t + 1)).wave g i).outstanding = [] ∧
      lands (run t) (run (t + 1)) ∧ ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs := by
  cases placed with
  | @cons _ _ size _ _ fetch placed =>
  cases placed with
  | @cons _ _ size' _ _ fetch' placed =>
  cases placed
  let w := (run k).wave g i
  let w' : Wave := { w.enqueue queue op with pc := pc + size }
  have at_ : w.pc = pc := rests.pc
  have idle : w.vm = [] ∧ w.lgkm = [] ∧ w.flat = [] := by
    have := rests.idle
    simpa [Wave.outstanding, and_assoc] using this
  have running' : w'.status = .running := by
    have := rests.running
    cases queue <;> exact this
  have regs' : w'.regs = r := (Wave.enqueue_regs calm).trans regs
  have pending : w'.outstanding = [op] := by
    cases queue <;> simp [w', Wave.enqueue, Wave.outstanding, idle]
  refine Comes.append (first := [instr]) (second := [waitAll]) (.cons fetch (.nil _)) (Comes.issue steps fetch rfl rests.running at_ rests.idle
    (w' := w') ?_ fun next issue => ?_) fun k₁ after there => ?_
  · have := Machine.Issue.memory (program := program) (w := w) (instr := instr) (size := size) (queue := queue) (op := op)
      rests.running (by rw [at_]; exact fetch) (by rw [show w.regs = r from regs]; exact effect _)
    rwa [at_] at this
  · cases issue with
    | memory _ fetch' effect' =>
      change program w.pc = _ at fetch'
      rw [at_] at fetch'
      cases fetch.symm.trans fetch'
      change instr.effect w.regs _ = _ at effect'
      rw [show w.regs = r from regs, effect] at effect'
      cases effect'
      change ({ w.enqueue _ _ with pc := w.pc + _ } : Wave) = _
      rw [at_]
    | regs _ fetch' effect' | wait _ fetch' effect' | barrier _ fetch' effect' | exit _ fetch' effect' =>
      change program w.pc = _ at fetch'
      rw [at_] at fetch'
      cases fetch.symm.trans fetch'
      change instr.effect w.regs _ = _ at effect'
      rw [show w.regs = r from regs, effect] at effect'
      cases effect'
  obtain ⟨later₁, there⟩ := there
  -- After the issue the operation is outstanding, or it has taken effect at some step.
  let Waits (n : Nat) : Prop := (run n).wave g i = w'
  let Done (stop n : Nat) : Prop := Rests g i stop (run n) ∧ ∃ t, k < t ∧ t < n ∧ ((run t).wave g i).outstanding = [op] ∧
    ((run t).wave g i).regs = r ∧ ((run (t + 1)).wave g i).outstanding = [] ∧ lands (run t) (run (t + 1)) ∧
    ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs
  have next : ∀ n, k₁ ≤ n → Waits n ∨ Done (pc + size) n →
      (Waits (n + 1) ∨ Done (pc + size) (n + 1)) ∨ Done (pc + size + size') (n + 1) := by
    rintro n later (here | ⟨resting, t, early, before, facts⟩)
    · rcases wave_trace (g := g) (i := i) steps n (by rw [here]; exact running') with still | issued | ⟨agent, acts, serves⟩
      · exact .inl (.inl (still.trans here))
      · rw [here] at issued
        have := (waitAll_issue (size := size') fetch' issued).1
        rw [pending] at this
        cases this
      · obtain ⟨before, op', after', rest, result, member, left, regs₁, status, pc', allowed, equal⟩ := serves_takes acts serves
        rw [here] at member regs₁ status pc'
        rw [pending] at member
        have alone : before = [] ∧ op' = op ∧ after' = [] := by
          cases before with
          | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj member; exact ⟨rfl, rfl, rfl⟩
          | cons head tail => have := congrArg List.length member; simp at this
        obtain ⟨rfl, rfl, rfl⟩ := alone
        have wave := complete_wave (run n) g i op' rest result
        rw [← equal] at wave
        have idle' : ((run (n + 1)).wave g i).outstanding = [] := by rw [wave]; exact left
        refine .inl (.inr ⟨⟨by rw [wave]; exact status.trans running', by rw [wave]; exact pc', idle'⟩, n, by omega, by omega,
          by rw [here]; exact pending, by rw [here]; exact regs', idle', ?_, rfl⟩)
        rw [equal]
        exact effects n rest result (by omega) allowed (regs₁.trans regs')
    · rcases wave_trace (g := g) (i := i) steps n resting.running with still | issued | ⟨agent, acts, serves⟩
      · exact .inl (.inr ⟨⟨by rw [still]; exact resting.running, by rw [still]; exact resting.pc, by rw [still]; exact resting.idle⟩,
          t, early, by omega, by rw [still]; exact facts⟩)
      · obtain ⟨-, equal⟩ := waitAll_issue (size := size') (by rw [resting.pc]; exact fetch') issued
        exact .inr ⟨⟨by rw [equal]; exact resting.running, by rw [equal, ← resting.pc], by rw [equal]; exact resting.idle⟩,
          t, early, by omega, by rw [equal]; exact facts⟩
      · exact (idle_wave rfl resting.idle acts serves).elim
  have place : ∀ n, k₁ ≤ n → (∃ k', k₁ ≤ k' ∧ k' ≤ n ∧ Done (pc + size + size') k') ∨ Waits n ∨ Done (pc + size) n := by
    intro n later
    induction n, later using Nat.le_induction with
    | base => exact .inr (.inl there)
    | succ n later step =>
      rcases step with ⟨k', after, before, holds⟩ | here
      · exact .inl ⟨k', after, by omega, holds⟩
      · exact (next n later here).symm.imp_left fun holds => ⟨n + 1, by omega, le_rfl, holds⟩
  refine ⟨fun n later => (place n later).imp_right fun here => ?_, fun fair => ?_⟩
  · rcases here with here | ⟨resting, -⟩
    · exact ⟨by rw [here]; exact running', [], List.nil_prefix, by rw [here]; exact .nil _⟩
    · exact ⟨resting.running, [], List.nil_prefix, by rw [resting.pc]; exact .nil _⟩
  · obtain ⟨n, later, resting, -⟩ := (Comes.settle (k := k₁) (keep := fun _ => True) steps fetch' (by rw [there]; exact running')
      (by rw [there]) trivial fun _ _ _ _ _ => trivial).fair fair
    rcases place n later with ⟨k', after, -, holds⟩ | here | ⟨resting', facts⟩
    · exact ⟨k', after, holds⟩
    · have := resting.idle
      rw [here, pending] at this
      cases this
    · exact ⟨n, later, resting, facts⟩

end AMDGPU.Lowering.Rows
