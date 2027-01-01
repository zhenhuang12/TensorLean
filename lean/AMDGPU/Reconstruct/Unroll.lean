import AMDGPU.Lowering.Instr.Among
import AMDGPU.Reconstruct.PipelineWork
import AMDGPU.Reconstruct.UnrollSpec

/-! Proofs of the statements in `UnrollSpec`. -/

namespace AMDGPU.Unroll

open Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program flat : Program} {place : Group → Fin waves → Nat → Nat}

def _root_.AMDGPU.Wave.aim (place : Nat → Nat) (w : Wave) : Wave := { w with pc := place w.pc }

theorem enqueue_aim (place : Nat → Nat) (w : Wave) (queue : Queue) (op : Pending) :
    (w.enqueue queue op).aim place = (w.aim place).enqueue queue op := by cases queue <;> rfl

/-- One instruction of each kind. -/
theorem issue_iff {place : Nat → Nat} {w : Wave} (same : w.status = .running → Matches flat program place w) (x : Wave) :
    Issue program (w.aim place) x ↔ ∃ w', Issue flat w w' ∧ x = w'.aim place := by
  constructor
  · intro step
    have running : w.status = .running := by cases step <;> assumption
    have same := same running
    unfold Matches at same
    have fetch : ∃ instr' size', program (place w.pc) = some (instr', size') := by cases step <;> exact ⟨_, _, by assumption⟩
    obtain ⟨instr', size', fetch⟩ := fetch
    rw [fetch] at same
    cases known : flat w.pc with
    | none => rw [known] at same; exact same.elim
    | some entry =>
      obtain ⟨instr, size⟩ := entry
      rw [known] at same
      obtain ⟨effect, next, -⟩ := same
      cases step with
      | regs _ fetch' effect' =>
        cases fetch.symm.trans fetch'
        have effect' := effect.symm.trans effect'
        cases own : instr.effect w.regs (w.pc + size) <;> rw [own] at effect' <;> cases effect'
        exact ⟨_, .regs running known own, rfl⟩
      | memory _ fetch' effect' =>
        cases fetch.symm.trans fetch'
        have effect' := effect.symm.trans effect'
        cases own : instr.effect w.regs (w.pc + size) <;> rw [own] at effect' <;> cases effect'
        refine ⟨_, .memory running known own, ?_⟩
        rw [← enqueue_aim]
        simp only [Wave.aim, next (by simp [own]) (by simp [own])]
      | wait _ fetch' effect' waited =>
        cases fetch.symm.trans fetch'
        have effect' := effect.symm.trans effect'
        cases own : instr.effect w.regs (w.pc + size) <;> rw [own] at effect' <;> cases effect'
        refine ⟨_, .wait running known own waited, ?_⟩
        simp only [Wave.aim, next (by simp [own]) (by simp [own])]
      | barrier _ fetch' effect' =>
        cases fetch.symm.trans fetch'
        have effect' := effect.symm.trans effect'
        cases own : instr.effect w.regs (w.pc + size) <;> rw [own] at effect' <;> cases effect'
        refine ⟨_, .barrier running known own, ?_⟩
        simp only [Wave.aim, next (by simp [own]) (by simp [own])]
      | exit _ fetch' effect' idle =>
        cases fetch.symm.trans fetch'
        have effect' := effect.symm.trans effect'
        cases own : instr.effect w.regs (w.pc + size) <;> rw [own] at effect' <;> cases effect'
        exact ⟨_, .exit running known own idle, rfl⟩
  · rintro ⟨w', step, rfl⟩
    have running : w.status = .running := by cases step <;> assumption
    have same := same running
    unfold Matches at same
    have fetch : ∃ instr size, flat w.pc = some (instr, size) := by cases step <;> exact ⟨_, _, by assumption⟩
    obtain ⟨instr, size, fetch⟩ := fetch
    rw [fetch] at same
    cases known : program (place w.pc) with
    | none => rw [known] at same; exact same.elim
    | some entry =>
      obtain ⟨instr', size'⟩ := entry
      rw [known] at same
      obtain ⟨effect, next, -⟩ := same
      cases step with
      | regs _ fetch' own =>
        cases fetch.symm.trans fetch'
        rw [own] at effect
        exact .regs (w := w.aim place) running known effect
      | @memory _ _ queue _ _ fetch' own =>
        cases fetch.symm.trans fetch'
        rw [own] at effect
        have := Issue.memory (w := w.aim place) running known effect
        rw [← enqueue_aim] at this
        simpa only [Wave.aim, next (by simp [own]) (by simp [own])] using this
      | wait _ fetch' own waited =>
        cases fetch.symm.trans fetch'
        rw [own] at effect
        have := Issue.wait (w := w.aim place) running known effect waited
        have next := next (by simp [own]) (by simp [own])
        simpa only [Wave.aim, next] using this
      | barrier _ fetch' own =>
        cases fetch.symm.trans fetch'
        rw [own] at effect
        have := Issue.barrier (w := w.aim place) running known effect
        have next := next (by simp [own]) (by simp [own])
        simpa only [Wave.aim, next] using this
      | exit _ fetch' own idle =>
        cases fetch.symm.trans fetch'
        rw [own] at effect
        exact .exit (w := w.aim place) running known effect idle

omit [DecidableEq Group] in
theorem allows_iff {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion} :
    (aim place m).Allows g op result ↔ m.Allows g op result :=
  ⟨fun h => ⟨h.views, h.turns, h.base, h.order⟩, fun h => ⟨h.views, h.turns, h.base, h.order⟩⟩

theorem aim_setWave (m : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) :
    aim place (m.setWave g i w) = (aim place m).setWave g i (w.aim (place g i)) := by
  unfold aim setWave
  congr 1
  funext h j
  by_cases same : h = g
  · subst same
    by_cases one : j = i
    · subst one; simp [Wave.aim]
    · simp [Function.update_of_ne one]
  · simp [Function.update_of_ne same]

theorem aim_complete (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave) (result : Completion) :
    aim place (m.complete g i op rest result) = (aim place m).complete g i op (rest.aim (place g i)) result := by
  have awaits : (aim place m).Awaits g i (rest.aim (place g i)) = m.Awaits g i rest := by
    funext kind h wave
    refine propext (exists_congr fun j => and_congr_right fun _ => ?_)
    by_cases same : h = g
    · subst same
      by_cases one : j = i
      · subst one; simp [Wave.aim, Wave.outstanding]
      · simp [Function.update_of_ne one, aim, Wave.aim, Wave.outstanding]
    · simp [Function.update_of_ne same, aim, Wave.aim, Wave.outstanding]
  unfold complete
  rw [awaits]
  exact aim_setWave ..

theorem aim_open (m : Machine Group waves) (g : Group) : aim place (m.openBarrier g) = (aim place m).openBarrier g := by
  unfold aim openBarrier
  congr 1
  funext h j
  by_cases same : h = g
  · subst same
    by_cases waits : (m.wave h j).status = .barrier <;> simp [waits]
  · simp [Function.update_of_ne same]

/-- What an agent does in one machine it does in the other. -/
theorem acts_iff {m : Machine Group waves}
    (same : ∀ g i, (m.wave g i).status = .running → Matches flat program (place g i) (m.wave g i)) (agent : Agent Group waves)
    (x : Machine Group waves) : agent.Acts program (aim place m) x ↔ ∃ next, agent.Acts flat m next ∧ x = aim place next := by
  cases agent with
  | issue g i =>
    constructor
    · rintro ⟨w, step, rfl⟩
      obtain ⟨w', step', rfl⟩ := (issue_iff (same g i) w).1 step
      exact ⟨_, ⟨w', step', rfl⟩, (aim_setWave ..).symm⟩
    · rintro ⟨_, ⟨w', step, rfl⟩, rfl⟩
      exact ⟨_, (issue_iff (same g i) _).2 ⟨w', step, rfl⟩, aim_setWave ..⟩
  | vm g i =>
    constructor
    · rintro ⟨op, rest, result, head, allowed, rfl⟩
      exact ⟨_, ⟨op, rest, result, head, allows_iff.1 allowed, rfl⟩, (aim_complete m g i op { m.wave g i with vm := rest } result).symm⟩
    · rintro ⟨_, ⟨op, rest, result, head, allowed, rfl⟩, rfl⟩
      exact ⟨op, rest, result, head, allows_iff.2 allowed, aim_complete m g i op { m.wave g i with vm := rest } result⟩
  | lgkm g i position =>
    constructor
    · rintro ⟨before, op, after, result, long, split, first, allowed, rfl⟩
      exact ⟨_, ⟨before, op, after, result, long, split, first, allows_iff.1 allowed, rfl⟩, (aim_complete m g i op { m.wave g i with lgkm := before ++ after } result).symm⟩
    · rintro ⟨_, ⟨before, op, after, result, long, split, first, allowed, rfl⟩, rfl⟩
      exact ⟨before, op, after, result, long, split, first, allows_iff.2 allowed, aim_complete m g i op { m.wave g i with lgkm := before ++ after } result⟩
  | flat g i position =>
    constructor
    · rintro ⟨before, op, after, result, long, split, allowed, rfl⟩
      exact ⟨_, ⟨before, op, after, result, long, split, allows_iff.1 allowed, rfl⟩, (aim_complete m g i op { m.wave g i with flat := before ++ after } result).symm⟩
    · rintro ⟨_, ⟨before, op, after, result, long, split, allowed, rfl⟩, rfl⟩
      exact ⟨before, op, after, result, long, split, allows_iff.2 allowed, aim_complete m g i op { m.wave g i with flat := before ++ after } result⟩
  | barrier g =>
    constructor
    · rintro ⟨waits, stopped, rfl⟩
      exact ⟨_, ⟨waits, stopped, rfl⟩, (aim_open ..).symm⟩
    · rintro ⟨_, ⟨waits, stopped, rfl⟩, rfl⟩
      exact ⟨waits, stopped, aim_open ..⟩

theorem step_iff {m : Machine Group waves}
    (same : ∀ g i, (m.wave g i).status = .running → Matches flat program (place g i) (m.wave g i)) (x : Machine Group waves) :
    (aim place m).Step program x ↔ ∃ next, m.Step flat next ∧ x = aim place next := by
  rw [agent_expected]
  simp only [acts_iff same, agent_expected Group waves flat]
  constructor
  · rintro ⟨agent, next, acts, rfl⟩; exact ⟨next, ⟨agent, acts⟩, rfl⟩
  · rintro ⟨next, ⟨agent, acts⟩, rfl⟩; exact ⟨agent, next, acts, rfl⟩

theorem faulty_iff {place : Nat → Nat} {w : Wave} (same : w.status = .running → Matches flat program place w) (access : Access) :
    (w.aim place).Faulty program access ↔ w.Faulty flat access := by
  unfold Wave.Faulty
  refine and_congr_right fun running => ?_
  have same := same running
  unfold Matches at same
  rw [show (w.aim place).pc = place w.pc from rfl, show (w.aim place).regs = w.regs from rfl]
  cases known : flat w.pc <;> cases known' : program (place w.pc) <;> rw [known, known'] at same
  · exact same.elim
  · exact same.elim
  · rename_i entry entry'
    obtain ⟨effect, -, blocked⟩ := same
    simp only
    refine or_congr blocked ?_
    rw [effect]
    cases entry.1.effect w.regs (w.pc + entry.2) <;> rfl

theorem states_expected : StatesExpected := by
  intro Group _ waves program flat place start unrolls
  refine ⟨fun m' => ⟨fun reach => ?_, ?_⟩, fun m reach => ⟨step_iff (unrolls m reach), Iff.rfl, Iff.rfl, fun access => ?_⟩⟩
  · induction reach with
    | start => exact ⟨start, .start, rfl⟩
    | step _ step ih =>
      obtain ⟨m, reach, rfl⟩ := ih
      obtain ⟨next, step', rfl⟩ := (step_iff (unrolls m reach) _).1 step
      exact ⟨next, .step reach step', rfl⟩
  · rintro ⟨m, reach, rfl⟩
    induction reach with
    | start => exact .start
    | step reach step ih => exact .step ih ((step_iff (unrolls _ reach) _).2 ⟨_, step, rfl⟩)
  · exact exists_congr fun g => exists_congr fun i => faulty_iff (unrolls m reach g i) access

/-- What an agent leaves of the places, and of the waves. -/
theorem acts_wave {m next : Machine Group waves} {agent : Agent Group waves} (acts : agent.Acts flat m next) :
    (∃ g i w, agent = .issue g i ∧ Issue flat (m.wave g i) w ∧ next = m.setWave g i w) ∨
      (∀ g i, (next.wave g i).pc = (m.wave g i).pc) ∧ ∀ g i w, Issue flat (m.wave g i) w →
        next.wave g i = m.wave g i ∨ (next.wave g i).outstanding.length < (m.wave g i).outstanding.length := by
  have complete {g : Group} {i : Fin waves} {op : Pending} {rest : Wave} {result : Completion} (pc : rest.pc = (m.wave g i).pc)
      (less : rest.outstanding.length < (m.wave g i).outstanding.length) :
      (∀ h j, ((m.complete g i op rest result).wave h j).pc = (m.wave h j).pc) ∧ ∀ h j w, Issue flat (m.wave h j) w →
        (m.complete g i op rest result).wave h j = m.wave h j ∨
          ((m.complete g i op rest result).wave h j).outstanding.length < (m.wave h j).outstanding.length := by
    have all (h : Group) (j : Fin waves) : (m.complete g i op rest result).wave h j = m.wave h j ∨ h = g ∧ j = i := by
      by_cases same : h = g
      · subst same
        by_cases one : j = i
        · exact .inr ⟨rfl, one⟩
        · left; simp [Machine.complete, setWave, Function.update_of_ne one]
      · left; simp [Machine.complete, setWave, Function.update_of_ne same]
    refine ⟨fun h j => ?_, fun h j _ _ => ?_⟩
    · rcases all h j with same | ⟨rfl, rfl⟩
      · rw [same]
      · rw [Lowering.Rows.complete_wave]; exact pc
    · rcases all h j with same | ⟨rfl, rfl⟩
      · exact .inl same
      · right; rw [Lowering.Rows.complete_wave]; exact less
  cases agent with
  | issue g i => obtain ⟨w, step, rfl⟩ := acts; exact .inl ⟨g, i, w, rfl, step, rfl⟩
  | vm g i =>
    obtain ⟨op, rest, result, head, -, rfl⟩ := acts
    exact .inr (complete rfl (by simp [Wave.outstanding, head]))
  | lgkm g i position =>
    obtain ⟨before, op, after, result, -, split, -, -, rfl⟩ := acts
    exact .inr (complete rfl (by simp [Wave.outstanding, split]))
  | flat g i position =>
    obtain ⟨before, op, after, result, -, split, -, rfl⟩ := acts
    exact .inr (complete rfl (by simp [Wave.outstanding, split]))
  | barrier g =>
    obtain ⟨-, stopped, rfl⟩ := acts
    have all (h : Group) (j : Fin waves) : (m.openBarrier g).wave h j = m.wave h j ∨
        h = g ∧ (m.openBarrier g).wave h j = { m.wave h j with status := .running } := by
      by_cases same : h = g
      · subst same
        by_cases waits : (m.wave h j).status = .barrier
        · right; simp [openBarrier, waits]
        · left; simp [openBarrier, waits]
      · left; simp [openBarrier, Function.update_of_ne same]
    refine .inr ⟨fun h j => ?_, fun h j w step => ?_⟩
    · rcases all h j with same | ⟨-, same⟩ <;> rw [same]
    · have running : (m.wave h j).status = .running := by cases step <;> assumption
      rcases all h j with same | ⟨rfl, -⟩
      · exact .inl same
      · exact absurd running (stopped j)

theorem issue_more {w w' : Wave} (step : Issue flat w w') : w.outstanding.length ≤ w'.outstanding.length := by
  cases step with
  | @memory _ _ queue => cases queue <;> simp [Wave.enqueue, Wave.outstanding]
  | _ => exact le_rfl

/-- If instructions do not leave their wave as it was, the state that an agent leaves fixes the places too. -/
theorem acts_unique {m x y : Machine Group waves} {a b : Agent Group waves}
    (moves : ∀ g i w, Issue flat (m.wave g i) w → w.aim (place g i) ≠ (m.wave g i).aim (place g i))
    (first : a.Acts flat m x) (second : b.Acts flat m y) (same : aim place x = aim place y) : x = y := by
  have waves_ (g : Group) (i : Fin waves) : (x.wave g i).aim (place g i) = (y.wave g i).aim (place g i) :=
    congrFun (congrFun (congrArg Machine.wave same) g) i
  have own {m' : Machine Group waves} {g : Group} {i : Fin waves} {w : Wave} (h : m' = m.setWave g i w) : m'.wave g i = w := by
    subst h; simp [setWave]
  have mixed {x y : Machine Group waves} (waves_ : ∀ g i, (x.wave g i).aim (place g i) = (y.wave g i).aim (place g i)) {g : Group} {i : Fin waves}
      {w : Wave} (step : Issue flat (m.wave g i) w) (here : x = m.setWave g i w)
      (other : y.wave g i = m.wave g i ∨ (y.wave g i).outstanding.length < (m.wave g i).outstanding.length) : False := by
    have at_ := waves_ g i
    rw [own here] at at_
    rcases other with still | less
    · rw [still] at at_
      exact moves g i w step at_
    · have := issue_more step
      have equal := congrArg (fun v : Wave => v.outstanding) at_
      change w.outstanding = (y.wave g i).outstanding at equal
      rw [equal] at this
      omega
  rcases acts_wave first with ⟨g, i, w, rfl, step, here⟩ | ⟨still, kept⟩ <;> rcases acts_wave second with ⟨h, j, w', rfl, step', here'⟩ | ⟨still', kept'⟩
  · by_cases one : (g, i) = (h, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ one
      rw [here, here', Pipeline.issue_after step, Pipeline.issue_after step']
    · refine (mixed waves_ step here (.inl ?_)).elim
      subst here'
      by_cases group : g = h
      · subst group
        have : i ≠ j := fun same => one (by rw [same])
        simp [setWave, Function.update_of_ne this]
      · simp [setWave, Function.update_of_ne group]
  · exact (mixed waves_ step here (kept' g i w step)).elim
  · exact (mixed (fun g i => (waves_ g i).symm) step' here' (kept h j w' step')).elim
  · have : x.wave = y.wave := by
      funext g i
      have at_ := waves_ g i
      have pc : (x.wave g i).pc = (y.wave g i).pc := (still g i).trans (still' g i).symm
      calc x.wave g i = { (x.wave g i).aim (place g i) with pc := (x.wave g i).pc } := rfl
        _ = { (y.wave g i).aim (place g i) with pc := (y.wave g i).pc } := by rw [at_, pc]
        _ = y.wave g i := rfl
    have parts := same
    simp only [aim, Machine.mk.injEq] at parts
    cases x; cases y
    simp_all

theorem executions_expected : ExecutionsExpected := by
  intro Group _ waves program flat place start unrolls run execution
  have next (k : Nat) (m : Machine Group waves) (h : start.Reachable flat m ∧ run k = aim place m) :
      ∃ m', (m.Step flat m' ∨ m' = m ∧ ∀ m', m.Step flat m' → run (k + 1) ≠ aim place m') ∧ start.Reachable flat m' ∧ run (k + 1) = aim place m' := by
    obtain ⟨reach, same⟩ := h
    by_cases moves : ∃ m', m.Step flat m' ∧ run (k + 1) = aim place m'
    · obtain ⟨m', step, same'⟩ := moves
      exact ⟨m', .inl step, .step reach step, same'⟩
    · rcases execution.step k with still | step
      · exact ⟨m, .inr ⟨rfl, fun m' step same' => moves ⟨m', step, same'⟩⟩, reach, still.trans same⟩
      · obtain ⟨m', step, same'⟩ := (step_iff (unrolls m reach) _).1 (same ▸ step)
        exact absurd ⟨m', step, same'⟩ moves
  choose! follow step reach same using next
  let straight (k : Nat) : Machine Group waves := Nat.rec start follow k
  have all (k : Nat) : start.Reachable flat (straight k) ∧ run k = aim place (straight k) := by
    induction k with
    | zero => exact ⟨.start, execution.start⟩
    | succ k ih => exact ⟨reach k _ ih, same k _ ih⟩
  refine ⟨straight, ⟨rfl, fun k => (step k _ (all k)).symm.imp_left And.left⟩, fun k => (all k).2, fun moves fair agent first able => ?_⟩
  obtain ⟨k, late, acts⟩ := fair agent first fun k late => by
    obtain ⟨m', acts⟩ := able k late
    exact ⟨_, (all k).2 ▸ (acts_iff (unrolls _ (all k).1) agent _).2 ⟨m', acts, rfl⟩⟩
  refine ⟨k, late, ?_⟩
  rw [(all k).2, acts_iff (unrolls _ (all k).1)] at acts
  obtain ⟨next, acts, same'⟩ := acts
  have moved := (step k _ (all k)).resolve_right fun still =>
    still.2 next ((agent_expected Group waves flat _ _).2 ⟨agent, acts⟩) same'
  obtain ⟨other, step'⟩ := (agent_expected Group waves flat _ _).1 moved
  have : straight (k + 1) = next :=
    acts_unique (moves _ (all k).1) step' acts ((all (k + 1)).2.symm.trans same')
  rw [this]
  exact acts

theorem local_expected : LocalExpected := by
  intro Group _ waves program flat place start inv first issue complete wake
  suffices all : ∀ m, start.Reachable flat m → ∀ g i, inv g i (m.wave g i) from
    ⟨all, fun matches_ m reach g i running => matches_ g i _ (all m reach g i) running⟩
  intro m reach g i
  induction reach generalizing g i with
  | start => exact first g i
  | @step m m' reach step ih =>
    have move {h : Group} {j : Fin waves} {w : Wave} (holds : inv h j w) : inv g i ((m.setWave h j w).wave g i) := by
      by_cases same : g = h
      · subst same
        by_cases one : i = j
        · subst one; simpa [setWave] using holds
        · simpa [setWave, Function.update_of_ne one] using ih g i
      · simpa [setWave, Function.update_of_ne same] using ih g i
    have done {h : Group} {j : Fin waves} {op : Pending} {rest : Wave} {result : Completion} (member : op ∈ (m.wave h j).outstanding)
        (regs : rest.regs = (m.wave h j).regs) (pc : rest.pc = (m.wave h j).pc) (status : rest.status = (m.wave h j).status)
        (left : ∀ other ∈ rest.outstanding, other ∈ (m.wave h j).outstanding) : inv g i ((m.complete h j op rest result).wave g i) := by
      have := complete h j _ op rest _ (ih h j) member ⟨result.views, rfl⟩ regs pc status left
      by_cases same : g = h
      · subst same
        by_cases one : i = j
        · subst one; rw [Lowering.Rows.complete_wave]; exact this
        · simpa [Machine.complete, setWave, Function.update_of_ne one] using ih g i
      · simpa [Machine.complete, setWave, Function.update_of_ne same] using ih g i
    cases step with
    | issue h j step => exact move (issue h j _ _ (ih h j) step)
    | completeVm h j head =>
      exact done (by simp [Wave.outstanding, head]) rfl rfl rfl fun other mem => by
        simp only [Wave.outstanding, head, List.cons_append, List.mem_cons] at mem ⊢; exact .inr mem
    | completeLgkm h j split =>
      exact done (by simp [Wave.outstanding, split]) rfl rfl rfl fun other mem => by
        simp only [Wave.outstanding, split, List.mem_append, List.mem_cons] at mem ⊢; tauto
    | completeFlat h j split =>
      exact done (by simp [Wave.outstanding, split]) rfl rfl rfl fun other mem => by
        simp only [Wave.outstanding, split, List.mem_append, List.mem_cons] at mem ⊢; tauto
    | release h =>
      by_cases same : g = h
      · subst same
        by_cases waits : (m.wave g i).status = .barrier
        · simpa [openBarrier, waits] using wake g i _ (ih g i) waits
        · simpa [openBarrier, waits] using ih g i
      · simpa [openBarrier, Function.update_of_ne same] using ih g i

end AMDGPU.Unroll
