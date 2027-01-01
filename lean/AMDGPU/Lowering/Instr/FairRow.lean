import AMDGPU.Lowering.Instr.FairRowSpec
import AMDGPU.Lowering.Instr.ArriveRow

/-! Proofs that the rows end in a fair run. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

theorem serves_shorter {m m' : Machine Group waves} {agent : Machine.Agent Group waves} (acts : agent.Acts program m m')
    (serves : agent.Serves g i) : (m'.wave g i).outstanding.length < (m.wave g i).outstanding.length ∧
      (m'.wave g i).status = (m.wave g i).status := by
  obtain ⟨before, op, after, rest, result, member, left, -, status, -, -, rfl⟩ := serves_takes acts serves
  rw [complete_wave, member]
  refine ⟨?_, status⟩
  change rest.outstanding.length < _
  rw [left]
  simp only [List.length_append, List.length_cons]
  omega

/-- While a wave issues nothing it stays the same or loses an outstanding operation. -/
theorem Among.still {start m : Machine Group waves} {count : Nat} (run : Among program g i own start count m) (zero : count = 0)
    (running : (start.wave g i).status = .running) : (m.wave g i).status = .running ∧
      (m.wave g i = start.wave g i ∨ (m.wave g i).outstanding.length < (start.wave g i).outstanding.length) := by
  induction run with
  | start => exact ⟨running, .inl rfl⟩
  | issue => cases zero
  | other _ _ wave _ ih => rw [wave]; exact ih zero
  | release _ waiting _ ih =>
    rw [(ih zero).1] at waiting
    cases waiting
  | complete _ acts serves ih =>
    obtain ⟨shorter, status⟩ := serves_shorter acts serves
    obtain ⟨before, same | less⟩ := ih zero
    · exact ⟨status.trans before, .inr (by rw [← same]; exact shorter)⟩
    · exact ⟨status.trans before, .inr (shorter.trans less)⟩

/-- A fair run issues an instruction of the wave when the wave can go on. -/
theorem fair_issues {run : Nat → Machine Group waves} {from' count : Nat} (runs : RunsFrom program g i own run from') (k : Nat)
    (later : from' ≤ k) (here : Among program g i own (run from') count (run k)) (running : ((run k).wave g i).status = .running)
    (continues : ∀ m, Among program g i own (run from') count m → ∃ m', Among program g i own m 1 m') :
    ∃ n, k < n ∧ Among program g i own (run from') (count + 1) (run n) := by
  by_contra never
  have quiet : ∀ n, k ≤ n → Among program g i own (run from') count (run n) ∧ ((run n).wave g i).status = .running := by
    intro n after
    induction n, after using Nat.le_induction with
    | base => exact ⟨here, running⟩
    | succ n after step =>
      rcases among_complete_expected program g i own (run n) (run n) (run (n + 1)) 0 .start (runs.steps n)
        (runs.same n (later.trans after)) with still | issued
      · exact ⟨step.1.trans still, (still.still rfl step.2).1⟩
      · exact absurd ⟨n + 1, by omega, step.1.trans issued⟩ never
  have next : ∀ n, k ≤ n → Among program g i own (run n) 0 (run (n + 1)) := fun n after => by
    rcases among_complete_expected program g i own (run n) (run n) (run (n + 1)) 0 .start (runs.steps n)
      (runs.same n (later.trans after)) with still | issued
    · exact still
    · exact absurd ⟨n + 1, by omega, (quiet n after).1.trans issued⟩ never
  -- From some step on the wave does not change.
  obtain ⟨n₀, after₀, least⟩ : ∃ n₀, k ≤ n₀ ∧ ∀ n, k ≤ n →
      ((run n₀).wave g i).outstanding.length ≤ ((run n).wave g i).outstanding.length := by
    have some_ : ∃ length n, k ≤ n ∧ ((run n).wave g i).outstanding.length = length := ⟨_, k, le_rfl, rfl⟩
    classical
    obtain ⟨n, after, same⟩ := Nat.find_spec some_
    exact ⟨n, after, fun n' after' => by rw [same]; exact Nat.find_min' some_ ⟨n', after', rfl⟩⟩
  have fixed : ∀ n, n₀ ≤ n → (run n).wave g i = (run n₀).wave g i := by
    intro n after
    induction n, after using Nat.le_induction with
    | base => rfl
    | succ n after step =>
      rcases ((next n (after₀.trans after)).still rfl (quiet n (after₀.trans after)).2).2 with same | less
      · exact same.trans step
      · have := least (n + 1) (by omega)
        rw [step] at less
        omega
  have stuck (agent : Machine.Agent Group waves) (serves : agent.Serves g i)
      (enabled : ∀ n, n₀ ≤ n → ∃ m', agent.Acts program (run n) m') : False := by
    obtain ⟨n, after, acts⟩ := runs.fair agent n₀ enabled
    have less := (serves_shorter acts serves).1
    rw [fixed n after, fixed (n + 1) (by omega)] at less
    exact lt_irrefl _ less
  cases vm : ((run n₀).wave g i).vm with
  | cons head rest =>
    exact stuck (.vm g i) rfl fun n after => ⟨_, head, rest, _, by rw [fixed n after]; exact vm, (run n).allows_coherent g head, rfl⟩
  | nil => cases lgkm : ((run n₀).wave g i).lgkm with
    | cons head rest =>
      exact stuck (.lgkm g i 0) rfl fun n after => ⟨_, [], head, rest, _, rfl, by rw [fixed n after]; exact lgkm,
        .inr (by simp), (run n).allows_coherent g head, rfl⟩
    | nil => cases flat : ((run n₀).wave g i).flat with
      | cons head rest =>
        exact stuck (.flat g i 0) rfl fun n after => ⟨_, [], head, rest, _, rfl, by rw [fixed n after]; exact flat,
          (run n).allows_coherent g head, rfl⟩
      | nil =>
        have idle : ∀ n, n₀ ≤ n → ((run n).wave g i).outstanding = [] := fun n after => by
          rw [fixed n after, Wave.outstanding, vm, lgkm, flat]; rfl
        obtain ⟨n, after, w, issue, same⟩ := runs.fair (.issue g i) n₀ fun n after => by
          obtain ⟨m', further⟩ := continues (run n) (quiet n (after₀.trans after)).1
          obtain ⟨mid, w, before, issue, -⟩ := further.first Nat.one_pos
          rw [(before.quiet rfl (quiet n (after₀.trans after)).2 (idle n after)).1] at issue
          exact ⟨_, w, issue, rfl⟩
        exact never ⟨n + 1, by omega, by rw [same]; exact (quiet n (after₀.trans after)).1.issue issue⟩

theorem fair_reaches_expected : FairReachesExpected Group waves := by
  intro program g i own run from' count stop post runs awake reaches
  have issues : ∀ issued, issued ≤ count → ∃ n, from' + issued ≤ n ∧ Among program g i own (run from') issued (run n) := by
    intro issued
    induction issued with
    | zero => exact fun _ => ⟨from', le_rfl, .start⟩
    | succ issued step =>
      intro few
      obtain ⟨n, later, here⟩ := step (by omega)
      have running' := awake issued (run n) here (by omega)
      obtain ⟨n', after, further⟩ := fair_issues runs n (by omega) here running' fun m before => reaches.continues issued m before (by omega)
      exact ⟨n', by omega, further⟩
  obtain ⟨n, later, here⟩ := issues count le_rfl
  obtain ⟨mid, first, second, rests, holds⟩ := reaches.passes count (run n) here le_rfl
  rw [Nat.sub_self] at second
  obtain ⟨wave, -⟩ := second.quiet rfl rests.running rests.idle
  exact ⟨n, mid, later, first, second, rests, holds, ⟨by rw [wave]; exact rests.running, by rw [wave]; exact rests.pc, by
    rw [wave]; exact rests.idle⟩⟩

/-- While plain code runs, the rest of it lies ahead of the wave. -/
theorem Among.ahead {start : Machine Group waves} {code : List Instr} {pc stop : Nat} (placed : PlacedAt program pc code stop)
    (rests : Rests g i pc start) (plain : ∀ instr ∈ code, instr.Plain) : ∀ {count m}, Among program g i own start count m → count ≤ code.length →
      (m.wave g i).status = .running ∧ ∃ rest, rest.length + count = code.length ∧ (∀ instr ∈ rest, instr.Plain) ∧
        PlacedAt program (m.wave g i).pc rest stop := by
  intro count m run
  induction run with
  | start => exact fun _ => ⟨rests.running, code, rfl, plain, by rw [rests.pc]; exact placed⟩
  | other _ _ wave _ ih => rw [wave]; exact ih
  | release _ waiting _ ih =>
    intro few
    rw [(ih few).1] at waiting
    cases waiting
  | complete _ acts serves ih =>
    intro few
    obtain ⟨before, op, after, rest, result, member, left, -, status, pc', -, rfl⟩ := serves_takes acts serves
    obtain ⟨running, left', length, easy, here⟩ := ih few
    rw [complete_wave]
    exact ⟨status.trans running, left', length, easy, by change PlacedAt program rest.pc _ _; rw [pc']; exact here⟩
  | @issue count m w _ issue ih =>
    intro few
    obtain ⟨running, rest, length, easy, here⟩ := ih (by omega)
    rw [setWave_wave]
    cases here with
    | nil => simp only [List.length_nil] at length; omega
    | @cons _ instr size rest _ fetch here =>
      have mild := easy instr List.mem_cons_self
      have shorter : rest.length + (count + 1) = code.length := by rw [List.length_cons] at length; omega
      have easy' : ∀ instr ∈ rest, instr.Plain := fun other member => easy other (.tail _ member)
      cases issue with
      | @regs instr' size' writes next _ fetch' effect =>
        cases fetch.symm.trans fetch'
        have next_ : next = (m.wave g i).pc + size := by
          have := mild (m.wave g i).regs ((m.wave g i).pc + size)
          rw [effect] at this
          exact this
        exact ⟨running, rest, shorter, easy', by rw [next_]; exact here⟩
      | memory _ fetch' effect =>
        cases fetch.symm.trans fetch'
        refine ⟨?_, rest, shorter, easy', here⟩
        rw [← running]
        cases ‹Queue› <;> rfl
      | wait _ fetch' effect =>
        cases fetch.symm.trans fetch'
        exact ⟨running, rest, shorter, easy', here⟩
      | barrier _ fetch' effect | exit _ fetch' effect =>
        cases fetch.symm.trans fetch'
        have := mild (m.wave g i).regs ((m.wave g i).pc + size)
        rw [effect] at this
        exact this.elim

theorem awake_expected : AwakeExpected Group waves := by
  intro program g i own start code pc stop placed rests plain issued m run few
  exact (Among.ahead placed rests plain run (by omega)).1

theorem fair_loop_expected : FairLoopExpected Group waves := by
  intro program g i own run from' reached count top branch size offset state post runs fetch back body rests holds
  suffices whole : ∀ left k, reached - k ≤ left → from' ≤ k → Rests g i top (run k) → state ((run k).wave g i).regs →
      ∃ n, k ≤ n ∧ Rests g i (branch + size) (run n) ∧ post ((run n).wave g i).regs from
    whole _ from' le_rfl le_rfl rests holds
  intro left
  induction left with
  | zero => ?_
  | succ left step => ?_
  all_goals
    intro k small later rests holds
    obtain ⟨awake, turn⟩ := body k later rests holds
    have runs' : RunsFrom program g i own run k := ⟨runs.steps, fun n after => runs.same n (later.trans after), runs.fair⟩
    obtain ⟨n, mid, after, first, still, resting, ends, here⟩ :=
      fair_reaches_expected program g i own run k count branch _ runs' awake turn
    obtain ⟨wave, -⟩ := still.quiet rfl resting.running resting.idle
    rw [← wave] at ends
    have effect : (Instr.cbranch .scc1 offset).effect ((run n).wave g i).regs (branch + size) =
        .regs [] (if ((run n).wave g i).regs.scc then top else branch + size) := by
      simp only [Instr.effect, Cond.eval, back]
    have runs'' : RunsFrom program g i own run n :=
      ⟨runs.steps, fun n' after' => runs.same n' (by omega), runs.fair⟩
    obtain ⟨n', mid', after', first', still', resting', ⟨-, regs, -⟩, here'⟩ :=
      fair_reaches_expected program g i own run n 1 _ _ runs'' (fun issued m before few => by
        cases Nat.lt_one_iff.mp few
        exact (before.still rfl here.running).1) (Reaches.regs here fetch effect)
    obtain ⟨wave', -⟩ := still'.quiet rfl resting'.running resting'.idle
    have regs : ((run n').wave g i).regs = ((run n).wave g i).regs := (congrArg Wave.regs wave').trans regs
    rcases ends with ⟨set, again, early⟩ | ⟨clear, done⟩
    · rw [set] at here'
      first
        | omega
        | (obtain ⟨last, far, out⟩ := step n' (by omega) (by omega) here' (by rw [regs]; exact again)
           exact ⟨last, by omega, out⟩)
    · rw [clear] at here'
      exact ⟨n', by omega, here', by rw [regs]; exact done⟩

end AMDGPU.Lowering.Rows
