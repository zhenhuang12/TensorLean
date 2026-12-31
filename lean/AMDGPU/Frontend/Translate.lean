import AMDGPU.Frontend.TranslateSpec

/-! The structured program has the executions of the machine code. -/

namespace AMDGPU.Frontend

open Machine (Agent)

/-- Instructions that neither write registers nor end the program continue with the next one. -/
theorem effect_continues {instr : Instr} {r : Regs} {next : Nat} {effect : Effect}
    (h : instr.effect r next = effect) (stays : effect ≠ .exit ∧ effect ≠ .fault)
    (writes : ∀ list pc, effect ≠ .regs list pc) : next ∈ instr.successors next := by
  subst h
  cases instr <;> simp_all [Instr.effect, Instr.successors]

theorem exits {instr : Instr} {r : Regs} {next : Nat} (h : instr.effect r next = .exit) :
    instr = .endpgm := by
  cases instr
  all_goals
    simp only [Instr.effect, Location.issue] at h
    repeat' split at h
  all_goals first | rfl | simp at h

namespace Flow

variable {program : Program}

theorem append {pc middle : Nat} {before after : List Nat} {stop : Option Nat}
    (first : Flow program pc before (some middle)) (second : Flow program middle after stop) :
    Flow program pc (before ++ after) stop := by
  generalize whole : some middle = goal at first
  induction first with
  | here => cases whole; exact second
  | exit => cases whole
  | step fetch successor _ ih => exact .step fetch successor (ih whole)

end Flow

namespace Stmt

variable {table : Table}

theorem program_eq_head (pc : Nat) :
    Decode.program table pc = ((table.drop pc).head?).join := by
  simp [Decode.program, List.head?_drop]

/-- `straight` finds plain instructions one after the other. -/
theorem straight_cases {stop : Nat} :
    ∀ {inside start : Nat} {list : Table}, straight stop inside start list = true →
      start + inside = stop ∨ ∃ instr size, (list.drop inside).head? = some (some (instr, size + 1)) ∧
        isPlain instr = true ∧
        straight stop 0 (start + inside + (size + 1)) (list.drop (inside + (size + 1))) = true := by
  intro inside
  induction inside with
  | zero =>
    intro start list checked
    cases list with
    | nil => exact .inl (by simpa [straight] using checked)
    | cons entry rest =>
      simp only [straight, Bool.or_eq_true, beq_iff_eq] at checked
      refine checked.imp (by simp) fun later => ?_
      split at later
      · rename_i instr size
        simp only [Bool.and_eq_true] at later
        refine ⟨instr, size, by simp, later.1, ?_⟩
        clear checked
        have strip : ∀ {inside start : Nat} {list : Table},
            straight stop inside start list = true →
              straight stop 0 (start + inside) (list.drop inside) = true := by
          intro inside
          induction inside with
          | zero => intro _ _ h; simpa using h
          | succ inside ih =>
            intro start list h
            cases list with
            | nil => simp [straight] at h
            | cons _ rest =>
              have := ih (by simpa [straight] using h)
              rwa [Nat.add_right_comm] at this
        have := strip later.2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      · simp at later
  | succ inside ih =>
    intro start list checked
    cases list with
    | nil => simp [straight] at checked
    | cons _ rest =>
      have := ih (by simpa [straight] using checked)
      rw [show start + (inside + 1) = start + 1 + inside by omega,
        show inside + 1 + 0 = inside + 1 by omega]
      simpa only [List.drop_succ_cons, Nat.add_right_comm inside 1] using this

/-- What a straight stretch of code says about its first instruction. -/
theorem code_cases {first stop : Nat} (checked : straight stop 0 first (table.drop first) = true) :
    first = stop ∨ ∃ instr size, Decode.program table first = some (instr, size) ∧ 0 < size ∧
      isPlain instr = true ∧ straight stop 0 (first + size) (table.drop (first + size)) = true := by
  rcases straight_cases checked with same | ⟨instr, size, head, plain, later⟩
  · exact .inl same
  · refine .inr ⟨instr, size + 1, ?_, Nat.succ_pos _, plain, ?_⟩
    · rw [program_eq_head]; simpa using congrArg Option.join head
    · simpa [List.drop_drop] using later

/-- Where execution continues after a statement. -/
def Target (next : Nat) (labels : List Nat) : Outcome → Option Nat → Prop
  | .next, stop => stop = some next
  | .leave depth, stop => labels[depth]? = stop ∧ stop.isSome
  | .ended, stop => stop = none
  | .cut, stop => stop.isSome

theorem jump_cases {next pc entry : Nat} {labels : List Nat}
    (h : (Stmt.jump pc).start table next labels = some entry) :
    ∃ offset size, Decode.program table pc = some (.branch offset, size) ∧
      ((pc + size : Nat) + offset).toNat = next ∧ pc = entry := by
  simp only [start] at h
  split at h
  · rename_i offset size fetch
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    exact ⟨offset, size, fetch, h⟩
  · cases h

theorem ite_cases {next pc entry : Nat} {labels : List Nat} {taken otherwise : Stmt}
    (h : (Stmt.ite pc taken otherwise).start table next labels = some entry) :
    ∃ test offset size, Decode.program table pc = some (.cbranch test offset, size) ∧
      taken.start table next labels = some ((pc + size : Nat) + offset).toNat ∧
      otherwise.start table next labels = some (pc + size) ∧ pc = entry := by
  simp only [start] at h
  split at h
  · rename_i test offset size fetch
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    exact ⟨test, offset, size, fetch, h.1.1, h.1.2, h.2⟩
  · cases h

theorem loop_cases {next head entry : Nat} {labels : List Nat} {body : Stmt}
    (h : (Stmt.loop head body).start table next labels = some entry) :
    body.start table head (head :: labels) = some head ∧ head = entry := by
  simpa only [start, Option.ite_none_right_eq_some, Option.some.injEq] using h

theorem exit_cases {next pc entry : Nat} {labels : List Nat}
    (h : (Stmt.exit pc).start table next labels = some entry) :
    ∃ size, Decode.program table pc = some (.endpgm, size) ∧ pc = entry := by
  simp only [start] at h
  split at h
  · rename_i size fetch
    exact ⟨size, fetch, Option.some.inj h⟩
  · cases h

/-- Every execution of a matching statement is one of the machine code. -/
theorem flow_of_run {s : Stmt} {list : List Nat} {outcome : Outcome}
    (run : s.Run (Decode.program table) list outcome) :
    ∀ {next labels entry}, s.start table next labels = some entry →
      ∃ stop, Target next labels outcome stop ∧ Flow (Decode.program table) entry list stop := by
  induction run with
  | cut s => intro _ _ entry _; exact ⟨some entry, rfl, .here _⟩
  | skip =>
    intro next _ entry h
    obtain rfl : next = entry := by simpa [start] using h
    exact ⟨_, rfl, .here _⟩
  | code_done pc =>
    intro next _ entry h
    simp only [start, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨_, rfl, .here _⟩
  | @code_step pc stop instr size rest outcome before fetch run ih =>
    intro next labels entry h
    simp only [start, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, checked⟩, rfl⟩ := h
    rcases code_cases checked with same | ⟨instr', size', fetch', _, plain, later⟩
    · exact absurd same before
    · rw [fetch] at fetch'
      obtain ⟨rfl, rfl⟩ : instr = instr' ∧ size = size' := by simpa using fetch'
      obtain ⟨stop', target, flow⟩ := ih (next := stop) (labels := labels) (entry := pc + size)
        (by simp [start, later])
      exact ⟨stop', target, .step fetch (by simp [successors_of_plain plain]) flow⟩
  | jump pc =>
    intro next labels entry h
    obtain ⟨offset, size, fetch, rfl, rfl⟩ := jump_cases h
    exact ⟨_, rfl, .step fetch (by simp [Instr.successors]) (.here _)⟩
  | seq_next _ _ ihFirst ihSecond =>
    intro next labels entry h
    obtain ⟨middle, second, first⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, rfl, before⟩ := ihFirst first
    obtain ⟨stop, target, after⟩ := ihSecond second
    exact ⟨stop, target, before.append after⟩
  | @seq_stop _ _ _ outcome _ stops ih =>
    intro next labels entry h
    obtain ⟨middle, _, first⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨stop, target, flow⟩ := ih first
    refine ⟨stop, ?_, flow⟩
    cases outcome <;> first | exact absurd rfl stops | exact target
  | taken _ ih =>
    intro next labels entry h
    obtain ⟨test, offset, size, fetch, taken, _, rfl⟩ := ite_cases h
    obtain ⟨stop, target, flow⟩ := ih taken
    exact ⟨stop, target, .step fetch (by simp [Instr.successors]) flow⟩
  | otherwise _ ih =>
    intro next labels entry h
    obtain ⟨test, offset, size, fetch, _, otherwise, rfl⟩ := ite_cases h
    obtain ⟨stop, target, flow⟩ := ih otherwise
    exact ⟨stop, target, .step fetch (by simp [Instr.successors]) flow⟩
  | block_next _ finishes ih =>
    intro next labels entry h
    obtain ⟨stop, target, flow⟩ := ih (show start table next (next :: labels) _ = _ from h)
    refine ⟨stop, ?_, flow⟩
    rcases finishes with rfl | rfl
    · exact target
    · exact target.1.symm
  | block_leave _ ih =>
    intro next labels entry h
    obtain ⟨stop, target, flow⟩ := ih (show start table next (next :: labels) _ = _ from h)
    exact ⟨stop, target, flow⟩
  | block_stop _ stops ih =>
    intro next labels entry h
    obtain ⟨stop, target, flow⟩ := ih (show start table next (next :: labels) _ = _ from h)
    refine ⟨stop, ?_, flow⟩
    rcases stops with rfl | rfl <;> exact target
  | loop_again _ again _ ihBody ihLater =>
    intro next labels entry h
    obtain ⟨body, rfl⟩ := loop_cases h
    obtain ⟨middle, target, before⟩ := ihBody body
    obtain ⟨stop, target', after⟩ := ihLater h
    refine ⟨stop, target', ?_⟩
    rcases again with rfl | rfl
    · cases target; exact before.append after
    · cases target.1; exact before.append after
  | loop_leave _ ih =>
    intro next labels entry h
    obtain ⟨body, rfl⟩ := loop_cases h
    obtain ⟨stop, target, flow⟩ := ih body
    exact ⟨stop, target, flow⟩
  | loop_stop _ stops ih =>
    intro next labels entry h
    obtain ⟨body, rfl⟩ := loop_cases h
    obtain ⟨stop, target, flow⟩ := ih body
    refine ⟨stop, ?_, flow⟩
    rcases stops with rfl | rfl <;> exact target
  | leave depth =>
    intro next labels entry h
    exact ⟨some entry, ⟨h, rfl⟩, .here _⟩
  | exit pc =>
    intro next labels entry h
    obtain ⟨size, fetch, rfl⟩ := exit_cases h
    exact ⟨none, rfl, .exit fetch⟩

/-- The three ways an execution of the machine code can go through a statement: stop inside, end the
program inside, or continue behind it. -/
def Splits (program : Program) (s : Stmt) (next : Nat) (labels list : List Nat) (stop : Option Nat) :
    Prop :=
  (s.Run program list .cut ∧ stop.isSome) ∨ (s.Run program list .ended ∧ stop = none) ∨
  ∃ before after outcome target, list = before ++ after ∧ s.Run program before outcome ∧
    Target next labels outcome (some target) ∧ outcome ≠ .cut ∧ Flow program target after stop ∧
    (s.progress = true → before ≠ [])

theorem Splits.empty {program : Program} {s : Stmt} {next pc : Nat} {labels : List Nat}
    {stop : Option Nat} (flow : Flow program pc [] stop) : Splits program s next labels [] stop := by
  cases flow
  exact .inl ⟨.cut _, rfl⟩

theorem code_splits {next : Nat} {labels list : List Nat} {stop : Option Nat} :
    ∀ {first}, straight next 0 first (table.drop first) = true →
      Flow (Decode.program table) first list stop →
      Splits (Decode.program table) (.code first next) next labels list stop := by
  induction list with
  | nil => intro _ _ flow; exact .empty flow
  | cons pc rest ih =>
    intro first checked flow
    by_cases same : first = next
    · subst same
      exact .inr (.inr ⟨[], _, .next, _, rfl, .code_done _, rfl, by simp, flow, by simp [progress]⟩)
    rcases code_cases checked with same' | ⟨instr, size, fetch, _, plain, later⟩
    · exact absurd same' same
    cases flow with
    | exit fetch' =>
      rw [fetch] at fetch'
      simp only [Option.some.injEq, Prod.mk.injEq] at fetch'
      simp [fetch'.1, isPlain] at plain
    | step fetch' successor flow =>
      rw [fetch] at fetch'
      simp only [Option.some.injEq, Prod.mk.injEq] at fetch'
      obtain ⟨rfl, rfl⟩ := fetch'
      rw [successors_of_plain plain, List.mem_singleton] at successor
      subst successor
      rcases ih later flow with ⟨run, open_⟩ | ⟨run, ended⟩ |
          ⟨before, after, outcome, target, rfl, run, goes, finished, flow, _⟩
      · exact .inl ⟨.code_step same fetch run, open_⟩
      · exact .inr (.inl ⟨.code_step same fetch run, ended⟩)
      · exact .inr (.inr ⟨_ :: before, after, outcome, target, rfl, .code_step same fetch run, goes,
          finished, flow, by simp⟩)

/-- Every execution of the machine code from the start of a matching statement goes through it. -/
theorem splits_of_flow {s : Stmt} : s.loopsProgress = true →
    ∀ {next labels entry list stop}, s.start table next labels = some entry →
      Flow (Decode.program table) entry list stop →
      Splits (Decode.program table) s next labels list stop := by
  induction s with
  | skip =>
    intro _ next _ entry _ _ h flow
    obtain rfl : next = entry := by simpa [start] using h
    exact .inr (.inr ⟨[], _, .next, _, rfl, .skip, rfl, by simp, flow, by simp [progress]⟩)
  | code first last =>
    intro _ next labels entry list stop h flow
    simp only [start, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, checked⟩, rfl⟩ := h
    exact code_splits checked flow
  | jump pc =>
    intro _ next labels entry list stop h flow
    obtain ⟨offset, size, fetch, rfl, rfl⟩ := jump_cases h
    cases flow with
    | here => exact .empty (.here _)
    | exit fetch' => simp [fetch] at fetch'
    | step fetch' successor flow =>
      rw [fetch] at fetch'
      simp only [Option.some.injEq, Prod.mk.injEq] at fetch'
      obtain ⟨rfl, rfl⟩ := fetch'
      simp only [Instr.successors, List.mem_singleton] at successor
      subst successor
      exact .inr (.inr ⟨[_], _, .next, _, rfl, .jump _, rfl, by simp, flow, by simp⟩)
  | seq first second ihFirst ihSecond =>
    intro loops next labels entry list stop h flow
    simp only [loopsProgress, Bool.and_eq_true] at loops
    obtain ⟨middle, startSecond, startFirst⟩ := Option.bind_eq_some_iff.1 h
    rcases ihFirst loops.1 startFirst flow with ⟨run, open_⟩ | ⟨run, ended⟩ |
        ⟨before, after, outcome, target, rfl, run, goes, finished, flow, moves⟩
    · exact .inl ⟨.seq_stop run (by simp), open_⟩
    · exact .inr (.inl ⟨.seq_stop run (by simp), ended⟩)
    by_cases falls : outcome = .next
    · subst falls
      cases goes
      rcases ihSecond loops.2 startSecond flow with ⟨run', open_⟩ | ⟨run', ended⟩ |
          ⟨before', after', outcome, target, rfl, run', goes, finished, flow, _⟩
      · exact .inl ⟨.seq_next run run', open_⟩
      · exact .inr (.inl ⟨.seq_next run run', ended⟩)
      · exact .inr (.inr ⟨before ++ before', after', outcome, target, by simp, .seq_next run run',
          goes, finished, flow, fun p => by simp [moves p]⟩)
    · refine .inr (.inr ⟨before, after, outcome, target, rfl, .seq_stop run falls, ?_, finished,
        flow, moves⟩)
      cases outcome <;> first | exact absurd rfl falls | exact goes
  | ite pc taken otherwise ihTaken ihOtherwise =>
    intro loops next labels entry list stop h flow
    simp only [loopsProgress, Bool.and_eq_true] at loops
    obtain ⟨test, offset, size, fetch, startTaken, startOtherwise, rfl⟩ := ite_cases h
    cases flow with
    | here => exact .empty (.here _)
    | exit fetch' => simp [fetch] at fetch'
    | step fetch' successor flow =>
      rw [fetch] at fetch'
      simp only [Option.some.injEq, Prod.mk.injEq] at fetch'
      obtain ⟨rfl, rfl⟩ := fetch'
      simp only [Instr.successors, List.mem_cons, List.not_mem_nil, or_false] at successor
      rcases successor with rfl | rfl
      · rcases ihOtherwise loops.2 startOtherwise flow with ⟨run, open_⟩ | ⟨run, ended⟩ |
          ⟨before, after, outcome, target, rfl, run, goes, finished, flow, _⟩
        · exact .inl ⟨.otherwise run, open_⟩
        · exact .inr (.inl ⟨.otherwise run, ended⟩)
        · exact .inr (.inr ⟨_ :: before, after, outcome, target, rfl, .otherwise run, goes, finished,
            flow, by simp⟩)
      · rcases ihTaken loops.1 startTaken flow with ⟨run, open_⟩ | ⟨run, ended⟩ |
          ⟨before, after, outcome, target, rfl, run, goes, finished, flow, _⟩
        · exact .inl ⟨.taken run, open_⟩
        · exact .inr (.inl ⟨.taken run, ended⟩)
        · exact .inr (.inr ⟨_ :: before, after, outcome, target, rfl, .taken run, goes, finished,
            flow, by simp⟩)
  | block body ih =>
    intro loops next labels entry list stop h flow
    rcases ih loops (show start table next (next :: labels) _ = _ from h) flow with
      ⟨run, open_⟩ | ⟨run, ended⟩ |
        ⟨before, after, outcome, target, rfl, run, goes, finished, flow, moves⟩
    · exact .inl ⟨.block_stop run (by simp), open_⟩
    · exact .inr (.inl ⟨.block_stop run (by simp), ended⟩)
    refine .inr (.inr ?_)
    match outcome with
    | .next => exact ⟨before, after, .next, target, rfl, .block_next run (by simp), goes, by simp,
        flow, moves⟩
    | .leave 0 => exact ⟨before, after, .next, target, rfl, .block_next run (by simp),
        goes.1.symm, by simp, flow, moves⟩
    | .leave (depth + 1) => exact ⟨before, after, .leave depth, target, rfl, .block_leave run,
        goes, by simp, flow, moves⟩
    | .ended => cases goes
    | .cut => exact absurd rfl finished
  | loop head body ih =>
    intro loops next labels entry list
    simp only [loopsProgress, Bool.and_eq_true] at loops
    induction size : list.length using Nat.strong_induction_on generalizing list with
    | _ count again =>
    intro stop h flow
    obtain ⟨startBody, rfl⟩ := loop_cases h
    rcases ih loops.2 startBody flow with ⟨run, open_⟩ | ⟨run, ended⟩ |
        ⟨before, after, outcome, target, rfl, run, goes, finished, flow, moves⟩
    · exact .inl ⟨.loop_stop run (by simp), open_⟩
    · exact .inr (.inl ⟨.loop_stop run (by simp), ended⟩)
    have moved := moves loops.1
    have repeats : (outcome = .next ∨ outcome = .leave 0) → head = target →
        Splits (Decode.program table) (.loop head body) next labels (before ++ after) stop := by
      rintro continues rfl
      have shorter : after.length < count := by
        have := List.length_pos_iff.2 moved
        rw [← size, List.length_append]; omega
      rcases again _ shorter rfl h flow with ⟨run', open_⟩ | ⟨run', ended⟩ |
          ⟨before', after', outcome', target, rfl, run', goes, finished, flow, _⟩
      · exact .inl ⟨.loop_again run continues run', open_⟩
      · exact .inr (.inl ⟨.loop_again run continues run', ended⟩)
      · exact .inr (.inr ⟨before ++ before', after', outcome', target, by simp,
          .loop_again run continues run', goes, finished, flow, fun _ => by simp [moved]⟩)
    match outcome with
    | .next => exact repeats (by simp) (Option.some.inj goes).symm
    | .leave 0 => exact repeats (by simp) (Option.some.inj goes.1)
    | .leave (depth + 1) => exact .inr (.inr ⟨before, after, .leave depth, target, rfl,
        .loop_leave run, goes, by simp, flow, fun _ => moved⟩)
    | .ended => cases goes
    | .cut => exact absurd rfl finished
  | leave depth =>
    intro _ next labels entry list stop h flow
    exact .inr (.inr ⟨[], _, .leave depth, _, rfl, .leave _, ⟨h, rfl⟩, by simp, flow,
      by simp [progress]⟩)
  | exit pc =>
    intro _ next labels entry list stop h flow
    obtain ⟨size, fetch, rfl⟩ := exit_cases h
    cases flow with
    | here => exact .empty (.here _)
    | exit fetch' => exact .inr (.inl ⟨.exit _, rfl⟩)
    | step fetch' successor flow =>
      rw [fetch] at fetch'
      simp only [Option.some.injEq, Prod.mk.injEq] at fetch'
      obtain ⟨rfl, rfl⟩ := fetch'
      simp [Instr.successors] at successor

end Stmt

theorem structure_expected : StructureExpected := by
  intro table entry s found
  simp only [translate, bind, Except.bind, pure, Except.pure] at found
  repeat' split at found
  all_goals first
    | contradiction
    | (cases found; assumption)

/-- Statement and machine code at the entry point: the end of the code continues nowhere. -/
theorem run_of_flow {table : Table} {entry : Nat} {s : Stmt} (found : s.Matches table entry)
    {list : List Nat} {stop : Option Nat} (flow : Flow (Decode.program table) entry list stop) :
    ∃ outcome, s.Run (Decode.program table) list outcome ∧ (stop = none → outcome = .ended) := by
  rcases Stmt.splits_of_flow found.2 found.1 flow with ⟨run, open_⟩ | ⟨run, _⟩ |
      ⟨before, after, outcome, target, rfl, run, goes, finished, flow, _⟩
  · exact ⟨_, run, fun none => by simp [none] at open_⟩
  · exact ⟨_, run, fun _ => rfl⟩
  cases outcome with
  | next =>
    cases goes
    have outside : Decode.program table table.length = none := by simp [Decode.program]
    cases flow with
    | here => exact ⟨_, by simpa using run, by simp⟩
    | exit fetch => simp [outside] at fetch
    | step fetch => simp [outside] at fetch
  | leave depth => simp [Stmt.Target] at goes
  | ended => cases goes
  | cut => exact absurd rfl finished

theorem translate_expected : TranslateExpected := by
  intro table entry s found
  have checked := structure_expected table entry s found
  refine ⟨fun list => ⟨fun run => ?_, fun flow => ?_⟩, fun list => ⟨?_, ?_⟩⟩
  · obtain ⟨stop, target, flow⟩ := Stmt.flow_of_run run checked.1
    cases target
    exact flow
  · obtain ⟨outcome, run, ends⟩ := run_of_flow checked flow
    exact ends rfl ▸ run
  · rintro ⟨outcome, run⟩
    obtain ⟨stop, _, flow⟩ := Stmt.flow_of_run run checked.1
    exact ⟨stop, flow⟩
  · rintro ⟨stop, flow⟩
    obtain ⟨outcome, run, _⟩ := run_of_flow checked flow
    exact ⟨outcome, run⟩

/-! ### Waves of a machine -/

/-- Where a wave is in the machine code, `none` when it has ended. -/
def position (w : Wave) : Option Nat := if w.status = .done then none else some w.pc

theorem position_issue {program : Program} {w w' : Wave} (step : Machine.Issue program w w') :
    w.status = .running ∧ Flow program w.pc [w.pc] (position w') := by
  cases step with
  | regs running fetch effect =>
    exact ⟨running, by
      simpa [position, running] using .step fetch (Instr.effect_successor effect) (.here _)⟩
  | @memory instr size queue op running fetch effect =>
    refine ⟨running, ?_⟩
    have : (w.enqueue queue op).status = .running := by unfold Wave.enqueue; split <;> exact running
    simpa [position, this] using
      Flow.step fetch (effect_continues effect (by simp) (by simp)) (.here _)
  | wait running fetch effect =>
    exact ⟨running, by
      simpa [position, running] using
        Flow.step fetch (effect_continues effect (by simp) (by simp)) (.here _)⟩
  | barrier running fetch effect =>
    exact ⟨running, by
      simpa [position] using
        Flow.step fetch (effect_continues effect (by simp) (by simp)) (.here _)⟩
  | @exit instr size running fetch effect =>
    refine ⟨running, ?_⟩
    obtain rfl := exits effect
    simpa [position] using Flow.exit fetch

theorem position_other {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}
    {m m' : Machine Group waves} {agent : Agent Group waves} {g : Group} {i : Fin waves}
    (acts : agent.Acts program m m') (different : agent ≠ .issue g i) :
    position (m'.wave g i) = position (m.wave g i) := by
  have completes : ∀ h j op rest result, rest.status = (m.wave h j).status →
      rest.pc = (m.wave h j).pc →
      position ((m.complete h j op rest result).wave g i) = position (m.wave g i) := by
    intro h j op rest result status pc
    simp only [Machine.complete, Machine.setWave, Function.update_apply]
    split
    · rename_i same
      subst same
      simp only [Function.update_apply]
      split
      · rename_i same
        subst same
        simp [position, status, pc]
      · rfl
    · rfl
  cases agent with
  | issue h j =>
    obtain ⟨w, _, rfl⟩ := acts
    simp only [Machine.setWave, Function.update_apply]
    split
    · rename_i same
      subst same
      have : i ≠ j := fun same => different (by rw [same])
      simp [this]
    · rfl
  | vm h j =>
    obtain ⟨op, rest, result, _, _, rfl⟩ := acts
    exact completes _ _ _ _ _ rfl rfl
  | lgkm h j k =>
    obtain ⟨before, op, after, result, _, _, _, _, rfl⟩ := acts
    exact completes _ _ _ _ _ rfl rfl
  | flat h j k =>
    obtain ⟨before, op, after, result, _, _, _, rfl⟩ := acts
    exact completes _ _ _ _ _ rfl rfl
  | barrier h =>
    obtain ⟨_, _, rfl⟩ := acts
    simp only [Machine.openBarrier, Function.update_apply]
    split
    · rename_i same
      subst same
      dsimp only
      split
      · rename_i waiting; simp [position, waiting]
      · rfl
    · rfl

theorem visited_flow {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}
    {start m : Machine Group waves} {g : Group} {i : Fin waves} {list : List Nat}
    (running : (start.wave g i).status = .running) (visited : Visited program start g i list m) :
    Flow program (start.wave g i).pc list (position (m.wave g i)) := by
  induction visited with
  | start => simpa [position, running] using Flow.here _
  | issue _ acts ih =>
    obtain ⟨w, step, rfl⟩ := acts
    have ⟨runs, flow⟩ := position_issue step
    simp only [position, runs, reduceCtorEq, ite_false] at ih
    simpa [Machine.setWave] using ih.append flow
  | other _ acts different ih => rwa [position_other acts different]

theorem wave_expected : WaveExpected := by
  intro table entry s found Group _ waves start m g i list at_entry running visited
  have flow := visited_flow running visited
  rw [at_entry] at flow
  obtain ⟨outcome, run, ends⟩ := run_of_flow (structure_expected table entry s found) flow
  exact ⟨outcome, run, fun done => ends (by simp [position, done])⟩

theorem visited_expected : VisitedExpected := by
  intro Group _ waves program start m reachable g i
  induction reachable with
  | start => exact ⟨[], .start⟩
  | @step m m' _ step ih =>
    obtain ⟨list, visited⟩ := ih
    obtain ⟨agent, acts⟩ : ∃ agent : Agent Group waves, agent.Acts program m m' := by
      cases step with
      | issue h j issue => exact ⟨.issue h j, _, issue, rfl⟩
      | completeVm h j head allowed => exact ⟨.vm h j, _, _, _, head, allowed, rfl⟩
      | completeLgkm h j member first allowed =>
        exact ⟨.lgkm h j _, _, _, _, _, rfl, member, first, allowed, rfl⟩
      | completeFlat h j member allowed => exact ⟨.flat h j _, _, _, _, _, rfl, member, allowed, rfl⟩
      | release h waiting arrived => exact ⟨.barrier h, waiting, arrived, rfl⟩
    by_cases same : agent = .issue g i
    · subst same; exact ⟨_, .issue visited acts⟩
    · exact ⟨_, .other visited acts same⟩

end AMDGPU.Frontend
