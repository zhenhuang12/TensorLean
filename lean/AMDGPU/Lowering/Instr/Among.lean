import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.Sync
import AMDGPU.Reconstruct.Coherence

/-! Rules for `Reaches`: register code, a memory operation with its wait, sequences and loops. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

omit [DecidableEq Group] in
theorem OwnSame.refl (m : Machine Group waves) : OwnSame own g m m := fun _ _ _ => ⟨rfl, fun _ => id⟩

omit [DecidableEq Group] in
theorem OwnSame.trans {a b c : Machine Group waves} (first : OwnSame own g a b) (second : OwnSame own g b c) :
    OwnSame own g a c := fun space byte inside =>
  ⟨(second space byte inside).1.trans (first space byte inside).1,
    fun global mine => (second space byte inside).2 global ((first space byte inside).2 global mine)⟩

theorem setWave_memory (m : Machine Group waves) (h : Group) (j : Fin waves) (w : Wave) (space : Space) :
    (m.setWave h j w).memory g space = m.memory g space := by cases space <;> rfl

omit [DecidableEq Group] in
theorem Fresh.keeps {m m' : Machine Group waves} (fresh : Fresh own g m) (same : OwnSame own g m m') : Fresh own g m' :=
  fun byte mine => (same .global byte mine).2 rfl (fresh byte mine)

omit [DecidableEq Group] in
theorem Fresh.current {m : Machine Group waves} (fresh : Fresh own g m) {byte : Nat} (mine : own .global byte) : m.Current g byte :=
  (fresh byte mine).current

/-- Issuing changes no cache. -/
theorem issue_same (m : Machine Group waves) (h : Group) (j : Fin waves) (w : Wave) : OwnSame own g m (m.setWave h j w) :=
  fun space _ _ => ⟨congrFun (setWave_memory m h j w space) _, fun _ mine => ⟨mine.own, mine.mine, mine.behind⟩⟩

omit [DecidableEq Group] in
theorem Clean.later {run : Nat → Machine Group waves} {k k' : Nat} {space : Space} {place : Nat} (clean : Clean run k space place)
    (after : k ≤ k') : Clean run k' space place := fun global n from_ => clean global n (after.trans from_)

omit [DecidableEq Group] in
theorem Clean.current {run : Nat → Machine Group waves} {k n : Nat} {place : Nat} (clean : Clean run k .global place) (after : k ≤ n)
    (g : Group) {b : Nat} (small : b < 4) : (run n).Current g (place + b) := (clean rfl n after b small).current g

/-- A word without plain stores stays written back. -/
theorem clean_of_atomic {run : Nat → Machine Group waves} {k : Nat} {space : Space} {place : Nat}
    (steps : Machine.Trace program run) (first : space = .global → ∀ b < 4, (run k).Settled (place + b))
    (atomic : space = .global → ∀ n, k ≤ n → ∀ h j, ∀ op ∈ ((run n).wave h j).outstanding, ∀ b < 4, ¬op.StoresAt .global (place + b)) :
    Clean run k space place := by
  intro global n after b small
  induction n, after using Nat.le_induction with
  | base => exact first global b small
  | succ n after settled =>
    rcases steps n with same | step
    · rw [same]; exact settled
    · exact settled.step step fun h j op member => atomic global n after h j op member b small

theorem AlwaysClean.later {start m : Machine Group waves} {space : Space} {place : Nat} (clean : AlwaysClean program start space place)
    (reached : start.Reachable program m) : AlwaysClean program m space place :=
  fun global last later => clean global last (reached.trans later)

/-- In one execution. -/
theorem AlwaysClean.run {run : Nat → Machine Group waves} {k : Nat} {space : Space} {place : Nat}
    (clean : AlwaysClean program (run k) space place) (steps : Machine.Trace program run) : Clean run k space place := by
  intro global n after
  refine clean global _ ?_
  induction n, after using Nat.le_induction with
  | base => exact .start
  | succ n _ reached => exact (steps n).elim (fun same => by rw [same]; exact reached) reached.step

theorem serves_step {m m' : Machine Group waves} {agent : Machine.Agent Group waves}
    (acts : agent.Acts program m m') (serves : agent.Serves g i) : m.Step program m' := by
  cases agent with
  | issue | barrier => cases serves
  | vm h j =>
    obtain ⟨op, rest, result, head, allowed, rfl⟩ := acts
    exact .completeVm h j head allowed
  | lgkm h j position =>
    obtain ⟨before, op, after, result, -, member, first, allowed, rfl⟩ := acts
    exact .completeLgkm h j member first allowed
  | flat h j position =>
    obtain ⟨before, op, after, result, -, member, allowed, rfl⟩ := acts
    exact .completeFlat h j member allowed

/-- A completion takes one operation from the wave. -/
theorem serves_takes {m m' : Machine Group waves} {agent : Machine.Agent Group waves}
    (acts : agent.Acts program m m') (serves : agent.Serves g i) :
    ∃ before op after rest result, (m.wave g i).outstanding = before ++ op :: after ∧ rest.outstanding = before ++ after ∧
      rest.regs = (m.wave g i).regs ∧ rest.status = (m.wave g i).status ∧ rest.pc = (m.wave g i).pc ∧
      m.Allows g op result ∧ m' = m.complete g i op rest result := by
  cases agent with
  | issue | barrier => cases serves
  | vm h j =>
    cases serves
    obtain ⟨op, rest, result, head, allowed, rfl⟩ := acts
    exact ⟨[], op, rest ++ (m.wave g i).lgkm ++ (m.wave g i).flat, { m.wave g i with vm := rest }, result, by simp [Wave.outstanding, head],
      by simp [Wave.outstanding], rfl, rfl, rfl, allowed, rfl⟩
  | lgkm h j position =>
    cases serves
    obtain ⟨before, op, after, result, -, member, -, allowed, rfl⟩ := acts
    exact ⟨(m.wave g i).vm ++ before, op, after ++ (m.wave g i).flat, { m.wave g i with lgkm := before ++ after }, result, by simp [Wave.outstanding, member],
      by simp [Wave.outstanding], rfl, rfl, rfl, allowed, rfl⟩
  | flat h j position =>
    cases serves
    obtain ⟨before, op, after, result, -, member, allowed, rfl⟩ := acts
    exact ⟨(m.wave g i).vm ++ (m.wave g i).lgkm ++ before, op, after, { m.wave g i with flat := before ++ after }, result,
      by simp [Wave.outstanding, member], by simp [Wave.outstanding], rfl, rfl, rfl, allowed, rfl⟩

theorem Among.reachable {start m : Machine Group waves} {count : Nat} (run : Among program g i own start count m) :
    start.Reachable program m := by
  induction run with
  | start => exact .start
  | issue _ issue ih => exact ih.step (.issue g i issue)
  | complete _ acts serves ih => exact ih.step (serves_step acts serves)
  | other _ step _ _ ih => exact ih.step step
  | release _ waiting arrived ih => exact ih.step (.release g ⟨i, waiting⟩ arrived)

/-- The wave finds its own global bytes throughout. -/
theorem Among.fresh {start m : Machine Group waves} {count : Nat} (run : Among program g i own start count m)
    (fresh : Fresh own g start) : Fresh own g m := by
  induction run with
  | start => exact fresh
  | issue _ _ ih => exact ih.keeps (issue_same _ _ _ _)
  | complete _ acts serves ih =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, allowed, rfl⟩ := serves_takes acts serves
    exact fun byte mine => (ih byte mine).complete allowed
  | other _ _ _ same ih => exact ih.keeps same
  | release _ _ _ ih => exact fun byte mine => ⟨(ih byte mine).own, (ih byte mine).mine, (ih byte mine).behind⟩

theorem Among.trans {a b c : Machine Group waves} {first second : Nat} (left : Among program g i own a first b)
    (right : Among program g i own b second c) : Among program g i own a (first + second) c := by
  induction right with
  | start => exact left
  | issue _ issue ih => exact ih.issue issue
  | complete _ acts serves ih => exact ih.complete acts serves
  | other _ step wave same ih => exact ih.other step wave same
  | release _ waiting arrived ih => exact ih.release waiting arrived

theorem among_complete_expected : AmongCompleteExpected Group waves := by
  intro program g i own start m m' count run step same
  cases step with
  | issue h j issue =>
    by_cases here : (g, i) = (h, j)
    · cases here
      exact .inr (run.issue issue)
    · exact .inl (run.other (.issue h j issue) (Machine.setWave_other m _ here) (same (Machine.setWave_other m _ here)))
  | completeVm h j head allowed =>
    by_cases here : (h, j) = (g, i)
    · exact .inl (run.complete (agent := .vm h j) ⟨_, _, _, head, allowed, rfl⟩ here)
    · exact .inl (run.other (.completeVm h j head allowed) (Machine.complete_other m _ _ _ (Ne.symm here))
        (same (Machine.complete_other m _ _ _ (Ne.symm here))))
  | completeLgkm h j member first allowed =>
    by_cases here : (h, j) = (g, i)
    · exact .inl (run.complete (agent := .lgkm h j _) ⟨_, _, _, _, rfl, member, first, allowed, rfl⟩ here)
    · exact .inl (run.other (.completeLgkm h j member first allowed) (Machine.complete_other m _ _ _ (Ne.symm here))
        (same (Machine.complete_other m _ _ _ (Ne.symm here))))
  | completeFlat h j member allowed =>
    by_cases here : (h, j) = (g, i)
    · exact .inl (run.complete (agent := .flat h j _) ⟨_, _, _, _, rfl, member, allowed, rfl⟩ here)
    · exact .inl (run.other (.completeFlat h j member allowed) (Machine.complete_other m _ _ _ (Ne.symm here))
        (same (Machine.complete_other m _ _ _ (Ne.symm here))))
  | release h waiting arrived =>
    by_cases here : g = h
    · subst here
      by_cases mine : (m.wave g i).status = .barrier
      · exact .inl (run.release mine arrived)
      · have wave : (m.openBarrier g).wave g i = m.wave g i := by rw [Machine.openBarrier_self, ite_eq_right mine]
        exact .inl (run.other (.release g waiting arrived) wave (same wave))
    · have wave : (m.openBarrier h).wave g i = m.wave g i := by rw [Machine.openBarrier_other _ here]
      exact .inl (run.other (.release h waiting arrived) wave (same wave))

/-- The same in an execution. -/
theorem Among.follow {start : Machine Group waves} {run : Nat → Machine Group waves} {count n : Nat} (steps : Machine.Trace program run)
    (here : Among program g i own start count (run n))
    (same : (run (n + 1)).wave g i = (run n).wave g i → OwnSame own g (run n) (run (n + 1))) :
    Among program g i own start count (run (n + 1)) ∨ Among program g i own start (count + 1) (run (n + 1)) := by
  rcases steps n with still | step
  · exact .inl (by rw [still]; exact here)
  · exact among_complete_expected program g i own start _ _ count here step same

/-- With nothing outstanding, the wave changes only by issuing. -/
theorem Among.quiet {start m : Machine Group waves} {count : Nat} (run : Among program g i own start count m)
    (zero : count = 0) (running : (start.wave g i).status = .running) (idle : (start.wave g i).outstanding = []) :
    m.wave g i = start.wave g i ∧ OwnSame own g start m := by
  induction run with
  | start => exact ⟨rfl, .refl _⟩
  | issue => cases zero
  | other _ _ wave same ih =>
    obtain ⟨before, kept⟩ := ih zero
    exact ⟨wave.trans before, kept.trans same⟩
  | release _ waiting _ ih =>
    rw [(ih zero).1, running] at waiting
    cases waiting
  | @complete _ m m' agent _ acts serves ih =>
    obtain ⟨before, op, after, -, -, member, -⟩ := serves_takes acts serves
    rw [(ih zero).1, idle] at member
    simp at member

/-- The first instruction of an execution. -/
theorem Among.first {start m : Machine Group waves} {count : Nat} (run : Among program g i own start count m)
    (some_ : 0 < count) : ∃ mid w, Among program g i own start 0 mid ∧ Machine.Issue program (mid.wave g i) w ∧
      Among program g i own (mid.setWave g i w) (count - 1) m := by
  induction run with
  | start => cases some_
  | @issue count m w before issue ih =>
    cases count with
    | zero => exact ⟨m, w, before, issue, .start⟩
    | succ count =>
      obtain ⟨mid, w', first, issue', rest⟩ := ih (Nat.succ_pos _)
      exact ⟨mid, w', first, issue', rest.issue issue⟩
  | complete _ acts serves ih =>
    obtain ⟨mid, w', first, issue', rest⟩ := ih some_
    exact ⟨mid, w', first, issue', rest.complete acts serves⟩
  | other _ step wave same ih =>
    obtain ⟨mid, w', first, issue', rest⟩ := ih some_
    exact ⟨mid, w', first, issue', rest.other step wave same⟩
  | release _ waiting arrived ih =>
    obtain ⟨mid, w', first, issue', rest⟩ := ih some_
    exact ⟨mid, w', first, issue', rest.release waiting arrived⟩

/-- `op` completed in `m`, with the registers `r` and the bytes of `own` from `start`. Since then only others
took steps. -/
structure Completed (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (op : Pending)
    (start m : Machine Group waves) (at' : Machine Group waves) (rest : Wave) (result : Completion) : Prop where
  before : start.Reachable program at'
  regs : rest.regs = (start.wave g i).regs
  alone : (at'.wave g i).outstanding = [op]
  same : OwnSame own g start at'
  allowed : at'.Allows g op result
  lands : at'.Step program (at'.complete g i op rest result)
  after : (at'.complete g i op rest result).Reachable program m
  kept : (m.wave g i).regs = ((at'.complete g i op rest result).wave g i).regs
  same' : OwnSame own g (at'.complete g i op rest result) m

/-- An operation that changes no byte of `own`. -/
theorem Completed.own_same {op : Pending} {start m at' : Machine Group waves} {rest : Wave} {result : Completion}
    (done : Completed program g i own op start m at' rest result)
    (quiet : ∀ space byte, own space byte → (at'.complete g i op rest result).memory g space byte = at'.memory g space byte) :
    OwnSame own g start m :=
  (done.same.trans fun space byte mine => ⟨quiet space byte mine, fun _ fresh => fresh.complete done.allowed⟩).trans done.same'

/-- With one operation outstanding, it completes once. -/
theorem Among.one {start m : Machine Group waves} {count : Nat} {op : Pending} (run : Among program g i own start count m)
    (zero : count = 0) (running : (start.wave g i).status = .running) (one : (start.wave g i).outstanding = [op]) :
    (m.wave g i = start.wave g i ∧ OwnSame own g start m) ∨
      ((m.wave g i).status = .running ∧ (m.wave g i).pc = (start.wave g i).pc ∧ (m.wave g i).outstanding = [] ∧
        ∃ at' rest result, Completed program g i own op start m at' rest result) := by
  induction run with
  | start => exact .inl ⟨rfl, .refl _⟩
  | issue => cases zero
  | other before step wave same ih =>
    rcases ih zero with ⟨before, kept⟩ | ⟨status, pc, idle, at', rest, result, done⟩
    · exact .inl ⟨wave.trans before, kept.trans same⟩
    · exact .inr ⟨wave ▸ status, wave ▸ pc, wave ▸ idle, at', rest, result,
        { done with after := done.after.step step, kept := (congrArg Wave.regs wave).trans done.kept
                    same' := done.same'.trans same }⟩
  | release _ waiting _ ih =>
    rcases ih zero with ⟨before, -⟩ | ⟨status, -⟩
    · rw [before, running] at waiting
      cases waiting
    · rw [status] at waiting
      cases waiting
  | @complete _ m m' agent before acts serves ih =>
    have reached := before.reachable
    obtain ⟨earlier, op', later, rest, result, member, left, regs, status, pc, allowed, same⟩ := serves_takes acts serves
    rcases ih zero with ⟨before, kept⟩ | ⟨-, -, idle, -⟩
    · rw [← before, member] at one
      have length := congrArg List.length one
      simp only [List.length_append, List.length_cons, List.length_nil] at length
      have none₁ : earlier = [] := List.eq_nil_of_length_eq_zero (by omega)
      have none₂ : later = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst none₁ none₂
      cases one
      have lands := serves_step acts serves
      subst same
      refine .inr ⟨?_, ?_, ?_, m, rest, result, reached, by rw [regs, before], member, kept, allowed, lands, .start, rfl, .refl _⟩
      · rw [complete_wave]; exact status.trans ((congrArg Wave.status before).trans running)
      · rw [complete_wave, ← before]; exact pc
      · rw [complete_wave]; exact left
    · rw [idle] at member
      simp at member

/-! ### Rules -/

theorem Reaches.weaken {start : Machine Group waves} {count stop : Nat} {post post' : Machine Group waves → Prop}
    (reaches : Reaches program g i own start count stop post)
    (weaker : ∀ m, start.Reachable program m → Rests g i stop m → post m → post' m) :
    Reaches program g i own start count stop post' := by
  refine ⟨fun issued m run enough => ?_, reaches.continues⟩
  obtain ⟨mid, first, second, rests, holds⟩ := reaches.passes issued m run enough
  exact ⟨mid, first, second, rests, weaker mid first.reachable rests holds⟩

theorem Reaches.stay {start : Machine Group waves} {stop : Nat} {post : Machine Group waves → Prop}
    (rests : Rests g i stop start) (holds : post start) : Reaches program g i own start 0 stop post :=
  ⟨fun _ _ run _ => ⟨start, .start, run, rests, holds⟩, fun _ _ _ impossible => absurd impossible (Nat.not_lt_zero _)⟩

theorem Reaches.follow {start : Machine Group waves} {first second middle stop : Nat}
    {between post : Machine Group waves → Prop} (left : Reaches program g i own start first middle between)
    (right : ∀ mid, Among program g i own start first mid → Rests g i middle mid → between mid →
      Reaches program g i own mid second stop post) :
    Reaches program g i own start (first + second) stop post := by
  refine ⟨fun issued m run enough => ?_, fun issued m run few => ?_⟩
  · obtain ⟨mid, run₁, run₂, rests, holds⟩ := left.passes issued m run (by omega)
    obtain ⟨last, run₃, run₄, rests', holds'⟩ := (right mid run₁ rests holds).passes _ m run₂ (by omega)
    exact ⟨last, run₁.trans run₃, by rw [← Nat.sub_sub]; exact run₄, rests', holds'⟩
  · by_cases early : issued < first
    · exact left.continues issued m run early
    · obtain ⟨mid, run₁, run₂, rests, holds⟩ := left.passes issued m run (by omega)
      exact (right mid run₁ rests holds).continues _ m run₂ (by omega)

theorem Reaches.append {start : Machine Group waves} {first second middle stop : Nat}
    {between post : Machine Group waves → Prop} (left : Reaches program g i own start first middle between)
    (right : ∀ mid, start.Reachable program mid → Rests g i middle mid → between mid →
      Reaches program g i own mid second stop post) :
    Reaches program g i own start (first + second) stop post :=
  left.follow fun mid run => right mid run.reachable

/-- What is left of `start` after instructions that write registers only. -/
structure After (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves) (r : Regs) (m : Machine Group waves) : Prop where
  reached : start.Reachable program m
  regs : (m.wave g i).regs = r
  same : OwnSame own g start m

/-- One instruction that writes registers and may jump. -/
theorem Reaches.regs {start : Machine Group waves} {pc size next : Nat} {instr : Instr} {writes : List RegWrite}
    (rests : Rests g i pc start) (fetch : program pc = some (instr, size))
    (effect : instr.effect (start.wave g i).regs (pc + size) = .regs writes next) :
    Reaches program g i own start 1 next (After program g i own start ((start.wave g i).regs.setAll writes)) := by
  have quiet := fun {m} (run : Among program g i own start 0 m) => run.quiet rfl rests.running rests.idle
  refine ⟨fun issued m run enough => ?_, fun issued m run few => ?_⟩
  · obtain ⟨mid, w, before, issue, rest⟩ := run.first enough
    obtain ⟨wave, same⟩ := quiet before
    have w_eq : w = { start.wave g i with regs := (start.wave g i).regs.setAll writes, pc := next } := by
      rw [wave] at issue
      cases issue with
      | regs _ fetch' effect' =>
        rw [rests.pc] at fetch' effect'
        cases fetch.symm.trans fetch'
        cases effect.symm.trans effect'
        rfl
      | memory _ fetch' effect' | wait _ fetch' effect' | barrier _ fetch' effect' | exit _ fetch' effect' =>
        rw [rests.pc] at fetch' effect'
        cases fetch.symm.trans fetch'
        cases effect.symm.trans effect'
    subst w_eq
    have after := before.issue issue
    refine ⟨_, after, rest, ⟨?_, ?_, ?_⟩, after.reachable, ?_, same.trans (issue_same _ _ _ _)⟩
    · rw [setWave_wave]; exact rests.running
    · rw [setWave_wave]
    · rw [setWave_wave]; exact rests.idle
    · rw [setWave_wave]
  · cases Nat.lt_one_iff.mp few
    obtain ⟨wave, -⟩ := quiet run
    exact ⟨_, .issue .start (.regs (wave ▸ rests.running) (by rw [wave, rests.pc]; exact fetch)
      (by rw [wave, rests.pc]; exact effect))⟩

/-- Straight-line register code. -/
theorem Reaches.run {code : List Instr} {r r' : Regs} (run : Run code r r') :
    ∀ {pc stop : Nat} {start : Machine Group waves}, PlacedAt program pc code stop → Rests g i pc start →
      (start.wave g i).regs = r →
      Reaches program g i own start code.length stop (After program g i own start r') := by
  induction run with
  | nil r =>
    rintro pc stop start placed rests rfl
    cases placed
    exact .stay rests ⟨.start, rfl, .refl _⟩
  | @cons instr code r r' writes effect _ ih =>
    rintro pc stop start placed rests rfl
    cases placed with
    | cons fetch rest =>
      rw [List.length_cons, Nat.add_comm]
      refine (Reaches.regs rests fetch (effect _)).append fun mid _ rests' after => ?_
      exact (ih rest rests' after.regs).weaken fun m _ _ last =>
        ⟨after.reached.trans last.reached, last.regs, after.same.trans last.same⟩

theorem waitAll_issue {w w' : Wave} {size : Nat} (fetch : program w.pc = some (waitAll, size))
    (issue : Machine.Issue program w w') : w.outstanding = [] ∧ w' = { w with pc := w.pc + size } := by
  cases issue with
  | wait _ fetch' effect waited =>
    cases fetch.symm.trans fetch'
    cases effect
    have vm : w.vm = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (waited.1 0 rfl))
    exact ⟨by simp [Wave.outstanding, vm, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (waited.2.1 0 rfl)),
      waited.2.2 rfl rfl], rfl⟩
  | regs _ fetch' effect | memory _ fetch' effect | barrier _ fetch' effect | exit _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases effect

theorem waitAll_passes {w : Wave} {size : Nat} (running : w.status = .running)
    (fetch : program w.pc = some (waitAll, size)) (idle : w.outstanding = []) :
    Machine.Issue program w { w with pc := w.pc + size } := by
  obtain ⟨⟨vm, lgkm⟩, flat⟩ : (w.vm = [] ∧ w.lgkm = []) ∧ w.flat = [] := by simpa [Wave.outstanding, and_assoc] using idle
  exact .wait running fetch rfl ⟨fun count _ => by simp [vm], fun count _ => by simp [lgkm], fun _ _ => flat⟩

/-- An outstanding operation can complete. -/
theorem serve_one (m : Machine Group waves) {op : Pending} (one : (m.wave g i).outstanding = [op]) :
    ∃ m' agent, Machine.Agent.Acts program m m' agent ∧ agent.Serves g i := by
  cases vm : (m.wave g i).vm with
  | cons head rest => exact ⟨_, .vm g i, ⟨head, rest, _, vm, m.allows_coherent g head, rfl⟩, rfl⟩
  | nil =>
    cases lgkm : (m.wave g i).lgkm with
    | cons head rest =>
      exact ⟨_, .lgkm g i 0, ⟨[], head, rest, _, rfl, lgkm, .inr (by simp), m.allows_coherent g head, rfl⟩, rfl⟩
    | nil =>
      simp only [Wave.outstanding, vm, lgkm, List.nil_append] at one
      exact ⟨_, .flat g i 0, ⟨[], op, [], _, rfl, one, m.allows_coherent g op, rfl⟩, rfl⟩

/-- A memory operation and the wait for it. -/
theorem Reaches.memory {start : Machine Group waves} {pc stop : Nat} {instr : Instr} {queue : Queue} {op : Pending}
    (rests : Rests g i pc start) (placed : PlacedAt program pc [instr, waitAll] stop)
    (effect : ∀ next, instr.effect (start.wave g i).regs next = .memory queue op)
    (calm : op.spills = [] := by rfl) :
    Reaches program g i own start 2 stop fun m =>
      ∃ at' rest result, Completed program g i own op start m at' rest result := by
  obtain ⟨size, fetch, size', fetch', rfl⟩ : ∃ size, program pc = some (instr, size) ∧
      ∃ size', program (pc + size) = some (waitAll, size') ∧ pc + size + size' = stop := by
    cases placed with
    | cons fetch rest => cases rest with
      | cons fetch' rest => cases rest; exact ⟨_, fetch, _, fetch', rfl⟩
  have quiet := fun {m} (run : Among program g i own start 0 m) => run.quiet rfl rests.running rests.idle
  have issued : ∀ {mid w}, Among program g i own start 0 mid → Machine.Issue program (mid.wave g i) w →
      w = { (start.wave g i).enqueue queue op with pc := pc + size } := by
    intro mid w before issue
    rw [(quiet before).1] at issue
    cases issue with
    | memory _ fetch'' effect' =>
      rw [rests.pc] at fetch'' effect'
      cases fetch.symm.trans fetch''
      cases (effect _).symm.trans effect'
      rw [rests.pc]
    | regs _ fetch'' effect' | wait _ fetch'' effect' | barrier _ fetch'' effect' | exit _ fetch'' effect' =>
      rw [rests.pc] at fetch'' effect'
      cases fetch.symm.trans fetch''
      cases (effect _).symm.trans effect'
  have empty : ((start.wave g i).vm = [] ∧ (start.wave g i).lgkm = []) ∧ (start.wave g i).flat = [] := by
    simpa [Wave.outstanding, and_assoc] using rests.idle
  have one : ({ (start.wave g i).enqueue queue op with pc := pc + size } : Wave).outstanding = [op] := by
    cases queue <;> simp [Wave.enqueue, Wave.outstanding, empty.1.1, empty.1.2, empty.2]
  have status : ({ (start.wave g i).enqueue queue op with pc := pc + size } : Wave).status = .running := by
    cases queue <;> exact rests.running
  have regs : ({ (start.wave g i).enqueue queue op with pc := pc + size } : Wave).regs = (start.wave g i).regs :=
    Wave.enqueue_regs calm
  refine ⟨fun count m run enough => ?_, fun count m run few => ?_⟩
  · obtain ⟨mid, w, before, issue, rest⟩ := run.first (by omega)
    cases issued before issue
    have after := before.issue issue
    obtain ⟨last, w', between, issue', rest'⟩ := rest.first (by omega)
    rcases between.one (op := op) rfl (by rw [setWave_wave]; exact status) (by rw [setWave_wave]; exact one) with
      ⟨wave, -⟩ | ⟨-, pc', idle, at', later, result, done⟩
    · rw [wave, setWave_wave] at issue'
      have := (waitAll_issue fetch' issue').1
      rw [one] at this
      cases this
    · rw [setWave_wave] at pc'
      have passed := waitAll_issue (size := size') (by rw [pc']; exact fetch') issue'
      have final := (after.trans between).issue issue'
      obtain ⟨-, rfl⟩ := passed
      refine ⟨_, final, by rw [show count - 2 = count - 1 - 1 by omega]; exact rest', ⟨?_, ?_, ?_⟩, at', later, result, ?_⟩
      · rw [setWave_wave]; exact issue'.running
      · rw [setWave_wave, pc']
      · rw [setWave_wave]; exact idle
      · exact { before := after.reachable.trans done.before
                regs := by rw [done.regs, setWave_wave, regs]
                alone := done.alone
                same := ((quiet before).2.trans (issue_same _ _ _ _)).trans done.same
                allowed := done.allowed
                lands := done.lands
                after := done.after.step (.issue g i issue')
                kept := by rw [setWave_wave]; exact done.kept
                same' := done.same'.trans (issue_same _ _ _ _) }
  · rcases Nat.lt_or_ge count 1 with zero | positive
    · cases Nat.lt_one_iff.mp zero
      obtain ⟨wave, -⟩ := quiet run
      exact ⟨_, .issue .start (.memory (wave ▸ rests.running) (by rw [wave, rests.pc]; exact fetch)
        (by rw [wave, rests.pc]; exact effect _))⟩
    · obtain rfl : count = 1 := by omega
      obtain ⟨mid, w, before, issue, rest⟩ := run.first Nat.one_pos
      cases issued before issue
      have finish : ∀ m' : Machine Group waves, Among program g i own m 0 m' → (m'.wave g i).status = .running →
          (m'.wave g i).pc = pc + size → (m'.wave g i).outstanding = [] → ∃ m', Among program g i own m 1 m' :=
        fun m' reach running here idle =>
          ⟨_, reach.issue (waitAll_passes running (by rw [here]; exact fetch') idle)⟩
      rcases rest.one (op := op) rfl (by rw [setWave_wave]; exact status) (by rw [setWave_wave]; exact one) with
        ⟨wave, -⟩ | ⟨running, pc', idle, -⟩
      · rw [setWave_wave] at wave
        obtain ⟨m', agent, acts, serves⟩ := serve_one (program := program) (g := g) (i := i) m (op := op)
          (by rw [wave]; exact one)
        have step := Among.complete (own := own) .start acts serves
        rcases step.one (op := op) rfl (by rw [wave]; exact status) (by rw [wave]; exact one) with
          ⟨same, -⟩ | ⟨running, pc', idle, -⟩
        · have shorter : (m'.wave g i).outstanding.length + 1 = (m.wave g i).outstanding.length := by
            obtain ⟨before, op, after, rest, result, member, left, -, -, -, -, rfl⟩ := serves_takes acts serves
            rw [complete_wave, member]
            change rest.outstanding.length + 1 = _
            rw [left]
            simp only [List.length_append, List.length_cons]
            omega
          rw [same] at shorter
          omega
        · exact finish m' step running (by rw [pc', wave]) idle
      · rw [setWave_wave] at pc'
        exact finish m .start running pc' idle

/-- A loop closed by a branch. `state n` holds at the top when `n` more turns follow. -/
theorem Reaches.loop {top branch stop turn : Nat} {state : Nat → Machine Group waves → Prop}
    (body : ∀ n m, Rests g i top m → state (n + 1) m → Reaches program g i own m turn branch fun m' =>
      ∃ instr size, program branch = some (instr, size) ∧
        instr.effect (m'.wave g i).regs (branch + size) = .regs [] (if n = 0 then stop else top) ∧
        ∀ after, After program g i own m' (m'.wave g i).regs after → state n after) :
    ∀ n (start : Machine Group waves), Rests g i top start → state (n + 1) start →
      Reaches program g i own start ((n + 1) * (turn + 1)) stop (state 0) := by
  intro n
  induction n with
  | zero =>
    intro start rests holds
    rw [Nat.zero_add, Nat.one_mul]
    refine (body 0 start rests holds).append fun mid _ rests' next => ?_
    obtain ⟨instr, size, fetch, effect, holds'⟩ := next
    exact (Reaches.regs rests' fetch effect).weaken fun m _ _ after => holds' m after
  | succ n ih =>
    intro start rests holds
    rw [Nat.succ_mul, Nat.add_comm]
    refine Reaches.append (middle := top) (between := state (n + 1)) ?_ fun mid _ rests' holds' => ih mid rests' holds'
    refine (body (n + 1) start rests holds).append fun mid _ rests' next => ?_
    obtain ⟨instr, size, fetch, effect, holds'⟩ := next
    exact (Reaches.regs rests' fetch effect).weaken fun m _ _ after => holds' m after

/-! ### Code at any place -/

theorem PlacedAt.split {first second : List Instr} : ∀ {pc stop : Nat}, PlacedAt program pc (first ++ second) stop →
    ∃ middle, PlacedAt program pc first middle ∧ PlacedAt program middle second stop := by
  induction first with
  | nil => exact fun placed => ⟨_, .nil _, placed⟩
  | cons instr first ih =>
    intro pc stop placed
    cases placed with
    | cons fetch rest =>
      obtain ⟨middle, left, right⟩ := ih rest
      exact ⟨middle, .cons fetch left, right⟩

theorem Performs.append {first second : List Instr} {start : Machine Group waves}
    {between post : Machine Group waves → Prop} (left : Performs program g i own first start between)
    (right : ∀ mid, start.Reachable program mid → between mid → Performs program g i own second mid post) :
    Performs program g i own (first ++ second) start post := by
  intro pc stop placed rests fresh
  obtain ⟨middle, placed₁, placed₂⟩ := PlacedAt.split placed
  rw [List.length_append]
  exact (left pc middle placed₁ rests fresh).follow fun mid run rests' holds =>
    right mid run.reachable holds middle stop placed₂ rests' (run.fresh fresh)

/-- The wave finds its own global bytes at the start. -/
theorem Performs.assume {code : List Instr} {start : Machine Group waves} {post : Machine Group waves → Prop}
    (performs : Fresh own g start → Performs program g i own code start post) : Performs program g i own code start post :=
  fun pc stop placed rests fresh => performs fresh pc stop placed rests fresh

theorem Performs.weaken {code : List Instr} {start : Machine Group waves} {post post' : Machine Group waves → Prop}
    (performs : Performs program g i own code start post)
    (weaker : ∀ m, start.Reachable program m → post m → post' m) : Performs program g i own code start post' :=
  fun pc stop placed rests fresh => (performs pc stop placed rests fresh).weaken fun m reached _ => weaker m reached

theorem Performs.run {code : List Instr} {start : Machine Group waves} {r' : Regs}
    (run : Run code (start.wave g i).regs r') :
    Performs program g i own code start (After program g i own start r') :=
  fun _ _ placed rests _ => Reaches.run run placed rests rfl

theorem Performs.memory {start : Machine Group waves} {instr : Instr} {queue : Queue} {op : Pending}
    (effect : ∀ next, instr.effect (start.wave g i).regs next = .memory queue op)
    (calm : op.spills = [] := by rfl) :
    Performs program g i own [instr, waitAll] start fun m =>
      ∃ at' rest result, Completed program g i own op start m at' rest result :=
  fun _ _ placed rests _ => Reaches.memory rests placed effect calm

/-- Code for each item in turn. `state done` holds after the items `done`. -/
theorem Performs.each {Item : Type} (items : List Item) (code : Item → List Instr)
    (state : List Item → Machine Group waves → Prop) (start : Machine Group waves) (holds : state [] start)
    (turn : ∀ done item rest, items = done ++ item :: rest → ∀ m, start.Reachable program m → state done m →
      Performs program g i own (code item) m (state (done ++ [item]))) :
    Performs program g i own (items.flatMap code) start (state items) := by
  suffices rest : ∀ (rest done : List Item), items = done ++ rest → ∀ m, start.Reachable program m → state done m →
      Performs program g i own (rest.flatMap code) m (state items) from rest items [] rfl start .start holds
  intro rest
  induction rest with
  | nil =>
    intro done split m _ holds pc stop placed rests _
    cases placed
    exact .stay rests (by rw [split, List.append_nil]; exact holds)
  | cons item rest ih =>
    intro done split m reached holds
    rw [List.flatMap_cons]
    refine (turn done item rest split m reached holds).append fun mid reached' holds' => ?_
    exact ih (done ++ [item]) (by rw [split]; simp) mid (reached.trans reached') holds'

end AMDGPU.Lowering.Rows
