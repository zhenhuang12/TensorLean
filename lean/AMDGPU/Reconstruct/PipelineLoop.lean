import AMDGPU.Reconstruct.HandOff
import AMDGPU.Reconstruct.LoopNest
import AMDGPU.Reconstruct.PipelineCopy
import AMDGPU.Reconstruct.PipelineLoopSpec
import AMDGPU.Reconstruct.Streams

/-! Proofs of the statements in `PipelineLoopSpec`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows Unroll

variable {Group : Type} {C : Counters Group}

/-! ### The parts of a routine -/

/-- The code of the parts, one after the other. -/
def Parts.code (C : Counters Group) (p : Parts) : Code := (p.1.flatMap fun x => x.1.1 ++ x.2.code C) ++ p.2.1

theorem join_code (a b : Parts) : (a.join b).code C = a.code C ++ b.code C := by
  obtain ⟨l, t⟩ := a
  obtain ⟨l', t'⟩ := b
  cases l' with
  | nil => simp [Parts.join, Parts.code, Piece.join]
  | cons x rest => simp [Parts.join, Parts.code, Piece.join]

theorem join_acts (a b : Parts) : (a.join b).1.map Prod.snd = a.1.map Prod.snd ++ b.1.map Prod.snd := by
  obtain ⟨l, t⟩ := a
  obtain ⟨l', t'⟩ := b
  cases l' <;> simp [Parts.join]

theorem parts_code (r : Routine) : r.parts.code C = (r.nest C).straight := by
  induction r with
  | work code uses => simp [Routine.parts, Parts.code, Routine.nest, Nest.straight]
  | act a => simp [Routine.parts, Parts.code, Routine.nest, Nest.straight]
  | seq first second ih ih' => rw [Routine.parts, join_code, ih, ih']; rfl
  | loop counter source turns body ih =>
    rw [Routine.parts, join_code, Routine.nest, Nest.straight]
    congr 1
    induction turns with
    | zero => rfl
    | succ turns more =>
      rw [List.replicate_succ, List.foldr_cons, join_code, more, join_code, ih, List.replicate_succ, List.flatten_cons]
      rfl

theorem acts_seq (first second : Routine) : (Routine.seq first second).acts = first.acts ++ second.acts := join_acts ..

theorem acts_loop (counter source turns : Nat) (body : Routine) :
    (Routine.loop counter source turns body).acts = (List.replicate turns body.acts).flatten := by
  rw [Routine.acts, Routine.parts, join_acts]
  show [] ++ _ = _
  rw [List.nil_append]
  induction turns with
  | zero => rfl
  | succ turns more =>
    rw [List.replicate_succ, List.foldr_cons, join_acts, more, join_acts, List.replicate_succ, List.flatten_cons]
    simp [Routine.acts]

/-- The code with the work before each action is that of the parts. -/
theorem parts_work (p : Parts) : workCode C (fun k => ((p.1[k]?.map Prod.fst).getD p.2).1) 0 (p.1.map Prod.snd) =
    p.code C ++ [(.endpgm, 1)] := by
  obtain ⟨l, t⟩ := p
  suffices all : ∀ (before rest : List (Piece × Act)), workCode C (fun k => (((before ++ rest)[k]?.map Prod.fst).getD t).1) before.length
      (rest.map Prod.snd) = Parts.code C (rest, t) ++ [(.endpgm, 1)] from all [] l
  intro before rest
  induction rest generalizing before with
  | nil => simp [workCode, Parts.code]
  | cons x rest ih =>
    have := ih (before ++ [x])
    rw [List.append_assoc, List.length_append] at this
    rw [List.map_cons, workCode]
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    simp [Parts.code]

variable [DecidableEq Group] {waves : Nat} {g : Group}

/-- All pieces are work. -/
def Parts.Works (waves : Nat) (C : Counters Group) (g : Group) (p : Parts) : Prop :=
  (∀ x ∈ p.1, ∃ inside, Serial waves C g x.1.1 x.1.2 inside) ∧ ∃ inside, Serial waves C g p.2.1 p.2.2 inside

theorem works_join {a b : Parts} (first : a.Works waves C g) (second : b.Works waves C g) : (a.join b).Works waves C g := by
  obtain ⟨l, t⟩ := a
  obtain ⟨l', t'⟩ := b
  obtain ⟨all, inside, last⟩ := first
  obtain ⟨all', inside', last'⟩ := second
  cases l' with
  | nil => exact ⟨all, join_expected Group waves C g _ _ _ _ _ _ last last'⟩
  | cons x rest =>
    obtain ⟨inside'', head⟩ := all' _ (.head _)
    refine ⟨fun y mem => ?_, inside', last'⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact all y mem
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact join_expected Group waves C g _ _ _ _ _ _ last head
      · exact all' y (.tail _ mem)

theorem nothing_works : ∃ inside, Serial waves C g [] noUse inside := ⟨_, (no_work_expected Group waves C g []).2⟩

/-- Instructions that only change registers, but not `s0` or `EXEC`. -/
theorem plain_works (code : Code) (positive : ∀ entry ∈ code, 0 < entry.2) (plain : ∀ entry ∈ code, ∀ r : Regs, ∃ writes,
    (∀ next, entry.1.effect r next = .regs writes next) ∧ (r.setAll writes).sgpr 0 = r.sgpr 0 ∧ (r.setAll writes).exec = r.exec) :
    ∃ inside, Serial waves C g code noUse inside :=
  ⟨_, serial_of_steps (holds := fun t _ r => (∃ lane : Fin 64, ∀ other : Fin 64, r.exec[other] = decide (other = lane)) ∧ r.sgpr 0 = BitVec.ofNat 32 t)
    positive (fun _ _ one ticket => ⟨one, ticket⟩) (fun _ _ h => h) fun t n entry get => .regs fun r h => by
      obtain ⟨writes, effect, ticket, exec⟩ := plain entry (List.mem_of_getElem? get) r
      exact ⟨writes, effect, by rw [exec]; exact h.1, ticket.trans h.2⟩⟩

theorem counter_keeps {counter : Nat} (low : 2 < counter) (high : counter < execReg) (r : Regs) (value : Word) (more : List RegWrite)
    (flags : ∀ write ∈ more, ∃ flag, write = .scc flag) :
    (r.setAll (.s counter value :: more)).sgpr 0 = r.sgpr 0 ∧ (r.setAll (.s counter value :: more)).exec = r.exec := by
  have h : Unroll.Holds [(0, r.sgpr 0), (execReg, r.sgpr execReg), (execReg + 1, r.sgpr (execReg + 1))] r := by simp [Unroll.Holds]
  have high' : counter < 126 := high
  have := (h.set (counter := counter) (by simp [execReg]; omega) value more flags).1
  refine ⟨this _ (.head _), ?_⟩
  simp only [Regs.exec, Regs.pair, this _ (.tail _ (.head _)), this _ (.tail _ (.tail _ (.head _)))]

theorem enter_works {counter : Nat} (low : 2 < counter) (high : counter < execReg) (source : Nat) :
    ∃ inside, Serial waves C g (enter counter source 0) noUse inside := by
  refine plain_works _ (by simp [enter]) fun entry mem r => ?_
  simp only [enter, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, fun _ => rfl, counter_keeps low high r _ [] (by simp)⟩
  · exact ⟨_, fun _ => rfl, rfl, rfl⟩
  · exact ⟨[], fun next => by simp [Instr.effect], rfl, rfl⟩

theorem again_works {counter : Nat} (low : 2 < counter) (high : counter < execReg) :
    ∃ inside, Serial waves C g (again counter 0) noUse inside := by
  refine plain_works _ (by simp [again]) fun entry mem r => ?_
  simp only [again, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, fun _ => rfl, counter_keeps low high r _ [_] (by simp)⟩
  · exact ⟨_, fun _ => rfl, rfl, rfl⟩
  · exact ⟨[], fun next => by simp [Instr.effect], rfl, rfl⟩

theorem fit_works {r : Routine} (fit : r.Fit waves C g) : r.parts.Works waves C g ∧ ∀ a ∈ r.acts, a.Single C g := by
  induction r with
  | work code uses => exact ⟨⟨by simp [Routine.parts], fit⟩, by simp [Routine.acts, Routine.parts]⟩
  | act a => exact ⟨⟨by simpa [Routine.parts] using nothing_works, nothing_works⟩, fun b mem => by
      rw [List.mem_singleton.1 (show b ∈ [a] from mem)]; exact fit⟩
  | seq first second ih ih' =>
    obtain ⟨one, acts⟩ := ih fit.1
    obtain ⟨two, acts'⟩ := ih' fit.2
    refine ⟨works_join one two, fun a mem => ?_⟩
    rw [acts_seq] at mem
    exact (List.mem_append.1 mem).elim (acts a) (acts' a)
  | loop counter source turns body ih =>
    obtain ⟨low, high, fit⟩ := fit
    obtain ⟨one, acts⟩ := ih fit
    refine ⟨works_join ⟨by simp, enter_works low high source⟩ ?_, fun a mem => ?_⟩
    · induction turns with
      | zero => exact ⟨by simp, nothing_works⟩
      | succ turns more => exact works_join (works_join one ⟨by simp, again_works low high⟩) more
    · rw [acts_loop] at mem
      obtain ⟨list, mem, here⟩ := List.mem_flatten.1 mem
      rw [List.eq_of_mem_replicate mem] at here
      exact acts a here

/-- No wave is left out. -/
theorem quiet_all (program : Program) (C : Counters Group) (start : Machine Group waves) : Quiet program C id start := by
  intro m m' agent _ acts none
  have local_ := Machine.locality_expected Group waves _ m m' agent acts
  cases agent with
  | vm h j | lgkm h j _ | flat h j _ => exact absurd rfl (none (h, j))
  | issue | barrier =>
    refine ⟨fun o _ => word_same C local_.1 local_.2.1 o, ?_⟩
    obtain ⟨-, -, rfl⟩ := acts
    exact id

theorem routine_expected : RoutineExpected := by
  intro Group _ _ waves program C routine kept facts start launch
  obtain ⟨flat, place, begin, same, laid, unrolls, moves⟩ := nest_expected Group waves program (fun g i => (routine (g, i)).nest C) kept
    (fun g i => facts (g, i)) start ⟨fun g i => launch.proper (g, i), fun g i => launch.inside (g, i), fun g i => launch.laid (g, i),
      fun g i => (launch.between (g, i)).idle, fun g i => launch.holds (g, i)⟩
  refine ⟨flat, place, begin, same, unrolls, moves, ⟨fun i => ?_, fun i => ?_, fun o known => ?_, ?_⟩, quiet_all flat C begin, fun i k => ?_⟩
  · have := laid i.1 i.2
    rw [← parts_code, ← parts_work] at this
    exact this
  · have := launch.between i
    rw [same] at this
    exact ⟨this.running, this.idle, this.one, this.ticket⟩
  · have := launch.zero o known
    rw [same] at this
    exact this
  · have := launch.clean
    rw [same] at this
    exact this
  · obtain ⟨works, -⟩ := fit_works (launch.fit i)
    unfold Routine.piece
    cases get : (routine i).parts.1[k]? with
    | none => exact works.2
    | some x => exact works.1 x (List.mem_of_getElem? get)

/-- What the straight code of the routines gives. -/
structure Straight [Fintype Group] (program : Program) (C : Counters Group) (routine : Group × Fin waves → Routine) (start : Machine Group waves)
    {ι : Type} [Fintype ι] [DecidableEq ι] (site : ι ≃ Group × Fin waves) (P : Model.Plan ι) (flat : Program)
    (place : Group → Fin waves → Nat → Nat) (begin : Machine Group waves) (stages : Stages Group waves ι) : Prop where
  same : start = aim place begin
  unrolls : Unrolls program flat place begin
  moves : Unroll.Moves flat place begin
  counters : stages.counters = C
  sites : stages.site = site
  model : stages.model = routineModel C routine site
  obeys : Obeys flat begin stages
  scheduled : stages.model.Scheduled P
  own : ∀ i k t w, stages.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
    (op.WritesAt space byte → routineUses C routine (site i) k space byte (.of op .write)) ∧
      (op.ReadsAt space byte → routineUses C routine (site i) k space byte (.of op .read))
  /-- A wave has no more actions behind it than it has in its list. -/
  most : ∀ i k t w, stages.stage i k t w → k ≤ (stages.prog i).length

/-- The stages with the bound on the actions. -/
def Stages.bounded {ι : Type} (S : Stages Group waves ι) : Stages Group waves ι :=
  { S with stage := fun i k t w => k ≤ (S.prog i).length ∧ S.stage i k t w }

theorem bounded_obeys {ι : Type} {program : Program} {start : Machine Group waves} {S : Stages Group waves ι} (obeys : Obeys program start S) :
    Obeys program start S.bounded where
  apart := obeys.apart
  expected := obeys.expected
  zero := obeys.zero
  clean := obeys.clean
  first i := ⟨Nat.zero_le _, obeys.first i⟩
  issue i k t w w' stage step := ⟨⟨stage.1, (obeys.issue i k t w w' stage.2 step).1⟩, (obeys.issue i k t w w' stage.2 step).2⟩
  complete i k t m m' agent reached range clean stage acts serves := by
    have next {a : Act} (act : S.model.act (i, k) = some a) : k + 1 ≤ (S.prog i).length := (List.getElem?_eq_some_iff.1 act).1
    obtain ⟨turn, clean'⟩ := obeys.complete i k t m m' agent reached range clean stage.2 acts serves
    refine ⟨?_, clean'⟩
    cases turn with
    | other same after less => exact .other same ⟨stage.1, after⟩ less
    | arrive o amount known act value same after => exact .arrive o amount known act value same ⟨next act, after⟩
    | read o p known act same over again =>
      exact .read o p known act same (fun h => ⟨act.elim next fun h => next h.1, over h⟩) fun h => ⟨stage.1, again h⟩
  alone := obeys.alone
  awake i k t w stage := obeys.awake i k t w stage.2

theorem straight [Fintype Group] {program : Program} {C : Counters Group} {routine : Group × Fin waves → Routine} {kept : List Nat}
    {facts : Group × Fin waves → List (Nat × Word)} {start : Machine Group waves} {ι : Type} [Fintype ι] [DecidableEq ι]
    (site : ι ≃ Group × Fin waves) {P : Model.Plan ι} (launch : Launches program C routine kept facts start)
    (scheduled : (routineModel C routine site).Scheduled P) :
    ∃ flat place begin stages, Straight program C routine start site P flat place begin stages := by
  obtain ⟨flat, place, begin, same, unrolls, moves, ready, quiet, works⟩ := routine_expected Group waves program C routine kept facts start launch
  choose inside serial using works
  obtain ⟨stages, counters, sites, prog, obeys, -, own⟩ := work_expected Group waves ι flat begin C site (fun i => (routine (site i)).acts)
    (fun i k => ((routine (site i)).piece k).1) (fun i k => ((routine (site i)).piece k).2) (fun i => inside (site i)) launch.fits site.injective
    (fun i => (fit_works (launch.fit (site i))).2) (fun i k _ => serial (site i) k)
    ⟨fun i => ready.laid (site i), fun i => ready.between (site i), ready.zero, ready.clean⟩
    fun m m' agent reached acts none => quiet m m' agent reached acts fun x serves => none (site.symm x) (by rw [Equiv.apply_symm_apply]; exact serves)
  have model : stages.model = routineModel C routine site := by unfold Stages.model; rw [counters, prog]; rfl
  exact ⟨flat, place, begin, stages.bounded, same, unrolls, moves, counters, sites, model, bounded_obeys obeys, model ▸ scheduled,
    fun i k t w stage => own i k t w stage.2, fun _ _ _ _ stage => stage.1⟩

theorem routine_ends_expected : RoutineEndsExpected := by
  intro Group _ _ waves program C routine kept facts start ι _ _ site P launch M scheduled
  obtain ⟨flat, place, begin, stages, S⟩ := straight site launch scheduled
  obtain ⟨rfl, unrolls, moves, counters, sites, same, obeys, scheduled, own, most⟩ := S
  have finished {m : Machine Group waves} (done : ∀ i, (stages.wave m i).status = .done) : m.Finished := fun g i => by
    have := done (site.symm (g, i))
    unfold Stages.wave at this
    rw [sites, Equiv.apply_symm_apply] at this
    exact this
  obtain ⟨stops, fair⟩ := ends_expected Group waves ι flat begin stages P obeys scheduled
  obtain ⟨states, steps⟩ := states_expected Group waves program flat place begin unrolls
  refine ⟨fun m reached stuck => ?_, fun run E F => ?_, fun separate m reached => ?_⟩
  · obtain ⟨m, known, rfl⟩ := (states m).1 reached
    obtain ⟨step, -, done, -⟩ := steps m known
    exact done.2 (finished (stops m known fun m' taken => stuck _ ((step _).2 ⟨m', taken, rfl⟩)))
  · obtain ⟨straight, E', all, F'⟩ := executions_expected Group waves program flat place begin unrolls run E
    obtain ⟨n, ended⟩ := fair straight E' (F' moves F)
    refine ⟨n, fun k late => ?_⟩
    rw [all k]
    exact finished fun i => (ended k late i).1
  · obtain ⟨m, known, rfl⟩ := (states m).1 reached
    rw [(steps m known).2.1]
    rintro ⟨g, i, h, j, other, a, memberA, b, memberB, space, byte, near, conflict⟩
    refine separate_expected Group waves ι flat begin stages P
      (fun i k space byte use => k ≤ (stages.prog i).length ∧ routineUses C routine (site i) k space byte use) obeys scheduled
      (fun i k t w stage op member space byte => ⟨fun h => ⟨most i k t w stage, (own i k t w stage op member space byte).1 h⟩,
        fun h => ⟨most i k t w stage, (own i k t w stage op member space byte).2 h⟩⟩) ?_ m known
      (site.symm (g, i)) (site.symm (h, j)) (fun equal => other (site.symm.injective equal)) a ?_ b ?_ space byte ?_ conflict
    · intro i j k l space byte a b other near first second clash
      have prog : stages.prog = M.prog := congrArg Model.prog same
      rw [prog] at first second
      rw [same]
      exact separate i j k l space byte a b other first.1 second.1 (fun lds => by have := near lds; rwa [sites] at this) first.2 second.2 clash
    · unfold Stages.wave; rw [sites, Equiv.apply_symm_apply]; exact memberA
    · unfold Stages.wave; rw [sites, Equiv.apply_symm_apply]; exact memberB
    · intro lds; rw [sites, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact near lds

theorem one_writer_expected : OneWriterExpected := by
  intro Group _ _ waves program C routine kept facts start ι _ _ site P launch scheduled
  obtain ⟨flat, place, begin, stages, S⟩ := straight site launch scheduled
  obtain ⟨rfl, unrolls, moves, counters, sites, same, obeys, scheduled, own, most⟩ := S
  obtain ⟨states, -⟩ := states_expected Group waves program flat place begin unrolls
  have used {m : Machine Group waves} (reached : (aim place begin).Reachable program m) {h : Group} {j : Fin waves} {op : Pending}
      (member : op ∈ (m.wave h j).outstanding) {space : Space} {byte : Nat} (writes : op.WritesAt space byte) :
      ∃ k, routineUses C routine (h, j) k space byte (.of op .write) := by
    obtain ⟨m, known, rfl⟩ := (states m).1 reached
    obtain ⟨s, -, stage, -⟩ := passed_expected Group waves ι flat begin stages P obeys scheduled m known
    have at_ := stage (site.symm (h, j))
    unfold Stages.wave at at_
    rw [sites, Equiv.apply_symm_apply] at at_
    have := (own _ _ _ _ at_ op member space byte).1 writes
    rw [Equiv.apply_symm_apply] at this
    exact ⟨_, this⟩
  have writer (m : Machine Group waves) (reached : (aim place begin).Reachable program m) (m' : Machine Group waves) (g : Group) (space : Space)
      (byte : Nat) (step : m.Step program m') (changed : m'.memory g space byte ≠ m.memory g space byte) :
      ∃ i, (space = .lds → i.1 = g) ∧ m'.wave i.1 i.2 ≠ m.wave i.1 i.2 ∧ ∃ k use, use ≠ .read ∧ routineUses C routine i k space byte use := by
    obtain ⟨h, j, near, moved, op, member, writes, -⟩ := changed_step step changed
    obtain ⟨k, use⟩ := used reached member writes
    exact ⟨(h, j), near, moved, k, _, of_write op, use⟩
  refine fun m reached => ⟨writer m reached, fun g space byte none => ?_, fun g byte mine none => ?_⟩
  · induction reached with
    | start => rfl
    | @step m m' reached step ih =>
      refine Eq.trans ?_ ih
      by_contra changed
      obtain ⟨i, near, -, k, use, writes, used⟩ := writer m reached m' g space byte step changed
      exact writes (none i k use near used)
  · refine (Machine.one_group_expected Group waves program _ m g byte mine reached fun seen first _ h j other op member writes => ?_).2
    obtain ⟨k, use⟩ := used first member writes
    exact of_write op (none (h, j) k _ other use)

theorem routine_cross_group_expected : RoutineCrossGroupExpected := by
  intro Group _ _ waves program C routine kept facts start ι _ _ site P launch launched M scheduled run E
  obtain ⟨flat, place, begin, stages, S⟩ := straight site launch scheduled
  obtain ⟨rfl, unrolls, moves, counters, sites, same, obeys, scheduled, own, most⟩ := S
  obtain ⟨straight, E', all, -⟩ := executions_expected Group waves program flat place begin unrolls run E
  have wave (n : Nat) (h : Group) (w : Fin waves) : ((run n).wave h w).outstanding = ((straight n).wave h w).outstanding := by rw [all n]; rfl
  have used (n : Nat) (i : ι) : ∀ op ∈ ((run n).wave (site i).1 (site i).2).outstanding, ∀ space byte,
      (op.WritesAt space byte → routineUses C routine (site i) ((follow obeys E' n).1.pos i) space byte (.of op .write)) ∧
      (op.ReadsAt space byte → routineUses C routine (site i) ((follow obeys E' n).1.pos i) space byte (.of op .read)) := by
    intro op member
    rw [wave, ← sites] at member
    exact own i _ _ _ ((follow obeys E' n).2.stage i) op member
  refine ⟨fun n => (follow obeys E' n).1, by have ran := follow_run obeys E'; rw [same] at ran; exact ran, fun n => ⟨fun o known => ?_, used n⟩, ?_⟩
  · have here := (follow obeys E' n).2.word o (by rw [counters]; exact known)
    rw [counters, same] at here
    rw [word_same C (m := straight n) (by rw [all n]; rfl) (by rw [all n]; rfl) o]
    exact here
  · intro i k j l byte read apart others
    change Apart (routineModel C routine site) P (i, k) (j, l) at apart
    have others : ∀ h q use, routineUses C routine (site h) q .global byte use → use ≠ .read →
        h = i ∧ q ≤ k ∨ Apart (routineModel C routine site) P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart (routineModel C routine site) P (j, l) (h, q) := others
    rw [← same] at apart others
    have order (n : Nat) := (ordered_expected _ _ P scheduled _ (follow_reachable obeys E' n)).2.2.2
    refine handing E launched (fun _ _ => follow_grows obeys E' i) (fun _ _ => follow_grows obeys E' j) (fun n past => not_yet (order n) apart past) ?_
    intro n arrives before own' h w op member writes
    have here : site (site.symm (h, w)) = (h, w) := site.apply_symm_apply _
    have write := (used n (site.symm (h, w)) op (by rw [here]; exact member) .global byte).1 writes
    obtain ⟨at_, last⟩ := only_writer (uses := fun i => routineUses C routine (site i)) (order n) others arrives before write (of_write op)
    rw [at_] at here
    exact own' last op (by rw [here]; exact member) writes

/-! ### Blocks that keep the counters of the loops -/

theorem loaded_calm {op : Pending} (plain : ∀ dst addresses, op ≠ .sload dst addresses) (views : Nat → Fin 64 → Memory) (r : Regs) :
    (r.setAll (op.loaded views)).sgpr = r.sgpr := by
  have all : ∀ (writes : List RegWrite) (r : Regs), (∀ write ∈ writes, ∃ dst mask value, write = .v dst mask value) →
      (r.setAll writes).sgpr = r.sgpr := by
    intro writes
    induction writes with
    | nil => exact fun _ _ => rfl
    | cons write writes ih =>
      intro r vector
      obtain ⟨dst, mask, value, rfl⟩ := vector _ (.head _)
      exact ih (r.set (.v dst mask value)) fun write mem => vector write (.tail _ mem)
  refine all _ _ fun write mem => ?_
  cases op with
  | sload dst addresses => exact absurd rfl (plain _ _)
  | lanewise op =>
    simp only [Pending.loaded, Atomic.results, List.mem_flatMap] at mem
    obtain ⟨_, _, mem⟩ := mem
    split at mem <;> simp at mem
    · exact ⟨_, _, _, mem⟩
    · rcases mem with rfl | rfl <;> exact ⟨_, _, _, rfl⟩
  | deliver dst mask values =>
    simp only [Pending.loaded] at mem
    split at mem
    · cases mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact ⟨_, _, _, rfl⟩
  | vload space dst mask addresses => obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem; exact ⟨_, _, _, rfl⟩
  | nload | tload | bload =>
    simp only [Pending.loaded, List.mem_cons, List.not_mem_nil, or_false] at mem
    first | exact ⟨_, _, _, mem⟩ | (rcases mem with rfl | rfl <;> exact ⟨_, _, _, rfl⟩)
  | _ => cases mem

/-- The instruction goes on to the next, and leaves the registers between `s2` and `EXEC`. -/
def Calm (instr : Instr) : Prop := ∀ r : Regs,
  (∃ writes, (∀ next, instr.effect r next = .regs writes next) ∧ ∀ s : Nat, 2 < s → s < execReg → (r.setAll writes).sgpr s = r.sgpr s) ∨
  ∃ effect, (∀ next, instr.effect r next = effect) ∧ (∀ writes pc, effect ≠ .regs writes pc) ∧ effect ≠ .exit ∧
    ∀ queue op, effect = .memory queue op → ∀ dst addresses, op ≠ .sload dst addresses

theorem calm_waits {instr : Instr} {vm lgkm : Option Nat} (effect : ∀ r next, instr.effect r next = .wait vm lgkm) : Calm instr :=
  fun r => .inr ⟨_, effect r, nofun, nofun, nofun⟩

theorem calm_issue {instr : Instr} (effect : ∀ r : Regs, ∃ result, (∀ next, instr.effect r next = result) ∧ (result = .fault ∨
    ∃ queue op, result = .memory queue op ∧ ∀ dst addresses, op ≠ .sload dst addresses)) : Calm instr := fun r => by
  obtain ⟨result, same, rfl | ⟨queue, op, rfl, plain⟩⟩ := effect r
  · exact .inr ⟨_, same, nofun, nofun, nofun⟩
  · refine .inr ⟨_, same, nofun, nofun, fun queue' op' equal => ?_⟩
    cases equal; exact plain

theorem calm_steady {kept : List Nat} {code : Code} (apart : ∀ s ∈ kept, 2 < s ∧ s < execReg) {n : Nat} {entry : Instr × Nat}
    (get : code[n]? = some entry) (calm : Calm entry.1) (r : Regs) :
    (∃ writes stop, stop ≤ code.length ∧ stop ≠ n ∧ (∀ start, entry.1.effect r (start + words (code.take (n + 1))) =
      .regs writes (start + words (code.take stop))) ∧ ∀ s ∈ kept, (r.setAll writes).sgpr s = r.sgpr s) ∨
    ∃ effect, (∀ next, entry.1.effect r next = effect) ∧ (∀ writes pc, effect ≠ .regs writes pc) ∧ effect ≠ .exit ∧
      ∀ queue op, effect = .memory queue op → ∀ views (r : Regs), ∀ s ∈ kept, (r.setAll (op.loaded views)).sgpr s = r.sgpr s := by
  rcases calm r with ⟨writes, effect, same⟩ | ⟨effect, same, plain, exit, loads⟩
  · exact .inl ⟨writes, n + 1, (List.getElem?_eq_some_iff.1 get).1, Nat.succ_ne_self n, fun start => effect _, fun s mem => same s (apart s mem).1 (apart s mem).2⟩
  · exact .inr ⟨effect, same, plain, exit, fun queue op here views r s _ => congrFun (loaded_calm (loads queue op here) views r) s⟩

theorem set_low {dst : Nat} (low : dst ≤ 2) (r : Regs) (value : Word) (s : Nat) (h : 2 < s) : (r.setAll [.s dst value]).sgpr s = r.sgpr s :=
  Function.update_of_ne (fun equal : s = dst => absurd (equal ▸ low) (Nat.not_le.2 h)) _ _

omit [DecidableEq Group] in
theorem calm_touch (C : Counters Group) (o : Nat) (op : AtomicOp) (data : Word) : ∀ entry ∈ touch C o op data, Calm entry.1 := by
  intro entry mem
  simp only [touch, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun r => .inl ⟨_, fun _ => rfl, fun _ _ _ => rfl⟩
  · exact fun r => .inl ⟨_, fun _ => rfl, fun _ _ _ => rfl⟩
  · exact fun r => .inl ⟨_, fun _ => rfl, fun _ _ _ => rfl⟩
  · refine calm_issue fun r => ⟨(Instr.atomic op (some 4) (C.address o) 2 0).effect r 0, fun _ => rfl, ?_⟩
    simp only [Instr.effect]
    split
    · exact .inl rfl
    · rename_i location _
      unfold Location.issue
      split
      · refine .inr ⟨_, _, rfl, fun dst addresses => ?_⟩
        unfold Atomic.pending
        split
        · split <;> nofun
        · nofun
      · exact .inl rfl
  · exact calm_waits fun _ _ => rfl
  · exact fun r => .inl ⟨_, fun _ => rfl, fun s low _ => set_low (by decide) r _ s low⟩
  · exact fun r => .inl ⟨_, fun _ => rfl, fun _ _ _ => rfl⟩

theorem branch_step (r : Regs) (n : Nat) (h : 9 ≤ n) : (Instr.cbranch .scc0 (-9)).effect r n = .regs [] (if r.scc then n else n - 9) := by
  simp only [Instr.effect, Cond.eval]
  by_cases scc : r.scc = true
  · simp [scc]
  · rw [Bool.not_eq_true] at scc
    simp only [scc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    congr 1; omega

/-- The end of a wait. -/
def pollEnd (source : SSrc) : Code := [(.scselect32 1 (.lit 1) (.lit 0), 1), (.scmp .lgU32 (.reg 1) source, 1), (.cbranch .scc0 (-9), 1)]

theorem act_steady {kept : List Nat} (C : Counters Group) (a : Act) (apart : ∀ s ∈ kept, 2 < s ∧ s < execReg) : Steady kept (a.code C) := by
  refine ⟨code_positive C a, fun n entry get r => ?_⟩
  by_cases calm : Calm entry.1
  · exact calm_steady apart get calm r
  have mem := List.mem_of_getElem? get
  have late : entry ∉ touch C a.counter a.op (a.data C) := fun mem => calm (calm_touch C _ _ _ entry mem)
  have pick (dst : Nat) (low : dst ≤ 2) : Calm (.scselect32 dst (.lit 1) (.lit 0)) := fun r =>
    .inl ⟨_, fun _ => rfl, fun s more _ => set_low low r _ s more⟩
  have shape : (∃ o amount, a = .arrive o amount) ∨ ∃ source, a.code C = touch C a.counter a.op (a.data C) ++ pollEnd source := by
    cases a with
    | arrive o amount => exact .inl ⟨_, _, rfl⟩
    | parity | round => exact .inr ⟨_, rfl⟩
  rcases shape with ⟨o, amount, rfl⟩ | ⟨source, here⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact absurd mem late
    · rw [List.mem_singleton.1 mem] at calm; exact absurd (pick 0 (by decide)) calm
  · have low : n < 10 := by
      have := (List.getElem?_eq_some_iff.1 get).1
      rw [here] at this; exact this
    have last : n = 9 := by
      by_contra other
      have small : n < 9 := by omega
      rw [here] at get
      interval_cases n
      iterate 7
        cases get
        exact late (by simp [touch])
      · cases get; exact calm (pick 1 (by decide))
      · cases get; exact calm fun r => .inl ⟨_, fun _ => rfl, fun _ _ _ => rfl⟩
    subst last
    rw [here] at get ⊢
    cases get
    refine .inl ⟨[], if r.scc then 10 else 3, ?_, ?_, fun start => ?_, fun _ _ => rfl⟩
    · split
      · exact le_refl 10
      · exact Nat.le_add_left 3 7
    · split <;> decide
    · have whole : words ((touch C a.counter a.op (a.data C) ++ pollEnd source).take 10) = 15 := rfl
      have back : words ((touch C a.counter a.op (a.data C) ++ pollEnd source).take 3) = 6 := rfl
      show (Instr.cbranch .scc0 (-9)).effect r (start + words (List.take 10 _)) = _
      rw [whole, branch_step _ _ (by omega)]
      split
      · rw [whole]
      · rw [back]; rfl

theorem copy_calm (c : Copy) : ∀ entry ∈ c.code, 0 < entry.2 ∧ Calm entry.1 := by
  have vector {instr : Instr} (effect : ∀ r : Regs, ∃ dst mask value, ∀ next, instr.effect r next = .regs [.v dst mask value] next) : Calm instr :=
    fun r => by obtain ⟨dst, mask, value, same⟩ := effect r; exact .inl ⟨_, same, fun _ _ _ => rfl⟩
  have exec (value : BitVec 64) : Calm (.smov64 execReg (.lit value)) := fun r => by
    refine .inl ⟨_, fun _ => rfl, fun s _ high => ?_⟩
    have high' : s < 126 := high
    have one : s ≠ 126 := by omega
    have two : s ≠ 127 := by omega
    simp [Regs.setAll, Regs.set, writeS64, execReg, Regs.ssrc64, one, two]
  intro entry mem
  refine ⟨(show ∀ entry ∈ c.code, 0 < entry.2 by simp [Copy.code]) entry mem, ?_⟩
  simp only [Copy.code, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exec _
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · refine calm_issue fun r => ⟨(Instr.load 1 12 (tileAddress c.source)).effect r 0, fun _ => rfl, ?_⟩
    simp only [Instr.effect]
    split
    · exact .inl rfl
    · unfold Location.issue
      split
      · exact .inr ⟨_, _, rfl, nofun⟩
      · exact .inl rfl
  · exact calm_waits fun _ _ => rfl
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · exact vector fun r => ⟨_, _, _, fun _ => rfl⟩
  · refine calm_issue fun r => ⟨(Instr.store 1 12 (tileAddress c.target)).effect r 0, fun _ => rfl, ?_⟩
    simp only [Instr.effect]
    split
    · exact .inl rfl
    · unfold Location.issue
      split
      · exact .inr ⟨_, _, rfl, nofun⟩
      · exact .inl rfl
  · exact calm_waits fun _ _ => rfl
  · exact exec _

/-! ### The ring -/

theorem copy_steady {kept : List Nat} (c : Copy) (apart : ∀ s ∈ kept, 2 < s ∧ s < execReg) : Steady kept c.code :=
  ⟨fun entry mem => (copy_calm c entry mem).1, fun _ entry get r => calm_steady apart get (copy_calm c entry (List.mem_of_getElem? get)).2 r⟩

theorem nest_positive {kept : List Nat} : ∀ {nest : Nest} {facts : List (Nat × Word)}, nest.Proper kept facts → ∀ entry ∈ nest.code, 0 < entry.2
  | .block _, _, proper => proper.positive
  | .seq _ _, _, proper => fun entry mem => (List.mem_append.1 mem).elim (nest_positive proper.1 entry) (nest_positive proper.2 entry)
  | .loop counter source turns body, _, proper => fun entry mem => by
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · simp only [enter, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> exact Nat.one_pos
      · exact nest_positive (proper.2.2.2.2 0) entry mem
    · simp only [again, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> exact Nat.one_pos

theorem inOrder_acts (list : List Act) : (inOrder list).acts = list := by
  induction list with
  | nil => rfl
  | cons a rest ih => rw [inOrder, acts_seq, ih]; rfl

theorem inOrder_fit {list : List Act} (single : ∀ a ∈ list, a.Single C g) : (inOrder list).Fit waves C g := by
  induction list with
  | nil => exact nothing_works
  | cons a rest ih => exact ⟨single a (.head _), ih fun b mem => single b (.tail _ mem)⟩

theorem inOrder_proper {kept : List Nat} (apart : ∀ s ∈ kept, 2 < s ∧ s < execReg) (facts : List (Nat × Word)) (list : List Act) :
    ((inOrder list).nest C).Proper kept facts := by
  induction list with
  | nil => exact ⟨by simp, by simp⟩
  | cons a rest ih => exact ⟨act_steady C a apart, ih⟩

/-- A routine without work of its own uses no bytes but the counters. -/
def Routine.Mute : Routine → Prop
  | .work _ uses => uses = noUse
  | .act _ => True
  | .seq first second => first.Mute ∧ second.Mute
  | .loop _ _ _ body => body.Mute

def Parts.Mute (p : Parts) : Prop := (∀ x ∈ p.1, x.1.2 = noUse) ∧ p.2.2 = noUse

theorem join_mute {a b : Parts} (first : a.Mute) (second : b.Mute) : (a.join b).Mute := by
  obtain ⟨l, t⟩ := a
  obtain ⟨l', t'⟩ := b
  have none {x y : Piece} (hx : x.2 = noUse) (hy : y.2 = noUse) : (x.join y).2 = noUse := by
    funext space byte use
    simp [Piece.join, hx, hy, noUse]
  cases l' with
  | nil => exact ⟨first.1, none first.2 second.2⟩
  | cons x rest =>
    refine ⟨fun y mem => ?_, second.2⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact first.1 y mem
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact none first.2 (second.1 _ (.head _))
      · exact second.1 y (.tail _ mem)

theorem parts_mute {r : Routine} (mute : r.Mute) : r.parts.Mute := by
  induction r with
  | work code uses => exact ⟨by simp [Routine.parts], mute⟩
  | act a => exact ⟨by simp [Routine.parts], rfl⟩
  | seq first second ih ih' => exact join_mute (ih mute.1) (ih' mute.2)
  | loop counter source turns body ih =>
    refine join_mute ⟨by simp, rfl⟩ ?_
    replace ih := ih mute
    clear mute
    induction turns with
    | zero => exact ⟨by simp, rfl⟩
    | succ turns more => exact join_mute (join_mute ih ⟨by simp, rfl⟩) more

theorem inOrder_mute (list : List Act) : (inOrder list).Mute := by
  induction list with
  | nil => rfl
  | cons a rest ih => exact ⟨trivial, ih⟩

theorem ringTurn_again {K : Nat} (positive : 0 < K) (producer : Bool) {n : Nat} (late : K ≤ n) :
    ringTurn K producer (n + 2 * K) = ringTurn K producer n := by
  have slot : (n + 2 * K) % K = n % K := Nat.add_mul_mod_self_right ..
  have round : (n + 2 * K) / K = n / K + 2 := Nat.add_mul_div_right _ _ positive
  have first : 1 ≤ n / K := (Nat.one_le_div_iff positive).2 late
  have parity : (n / K + 2 - 1) % 2 = (n / K - 1) % 2 := by omega
  have parity' : (n / K + 2) % 2 = n / K % 2 := by omega
  simp only [ringTurn, slot, round, parity, parity', late, show K ≤ n + 2 * K by omega]

theorem ring_acts {K : Nat} (positive : 0 < K) (turns : Nat) (producer : Bool) :
    (ringRoutine K turns producer).acts = (List.range (2 * K * (turns + 1))).flatMap (ringTurn K producer) := by
  rw [ringRoutine, acts_seq, inOrder_acts, acts_loop, inOrder_acts]
  induction turns with
  | zero => simp
  | succ turns ih =>
    have shift : ∀ count, (List.range' (2 * K + 2 * K * count) (2 * K)).flatMap (ringTurn K producer) =
        (List.range' (2 * K) (2 * K)).flatMap (ringTurn K producer) := by
      intro count
      induction count with
      | zero => rfl
      | succ count more =>
        rw [← more, List.range'_eq_map_range, List.range'_eq_map_range, List.flatMap_map, List.flatMap_map]
        congr 1
        funext n
        rw [← ringTurn_again positive producer (n := 2 * K + 2 * K * count + n) (by omega)]
        congr 1
        ring
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc, ih,
      show 2 * K * (turns + 1 + 1) = 2 * K * (turns + 1) + 2 * K by ring, List.range_add, List.flatMap_append, ← List.range'_eq_map_range,
      show 2 * K * (turns + 1) = 2 * K + 2 * K * turns by ring, shift]

theorem ring_jobs {ι : Type} [Fintype ι] (K n : Nat) (producer : ι → Bool) (i : ι) :
    (ring ι K n producer).program.model.prog i = (List.range n).flatMap (ringTurn K (producer i)) := by
  have item (s : Nat) : (ring ι K n producer).item 0 s = s := by
    simp [Streams.item, ring, Nat.count_true]
  show ((ring ι K n producer).program.jobs i).map (ring ι K n producer).program.act = _
  simp only [Streams.program]
  have one : (ring ι K n producer).rings = 1 := rfl
  have none : (ring ι K n producer).barriers = 0 := rfl
  have steps : (ring ι K n producer).steps = n := rfl
  simp only [one, steps, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have before : (ring ι K n producer).before i 0 = [] := by simp [Streams.before, ring]
  have after : (ring ι K n producer).after i 0 = [] := by simp [Streams.after, ring]
  rw [before, after, List.nil_append, List.append_nil, List.map_flatMap]
  congr 1
  funext s
  simp only [Streams.body, one, none, List.range_one, List.range_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [Streams.release, Streams.prefetch, Streams.load, Streams.use, Streams.finish, Streams.room, item]
  cases h : producer i <;> by_cases late : K ≤ s <;> simp [ring, h, late, ringTurn, Rings.act]

theorem ring_valid {ι : Type} {K n : Nat} {producer : ι → Bool} (positive : 0 < K) (some_ : ∃ i, producer i = true) (other : ∃ i, producer i = false) :
    (ring ι K n producer).Valid where
  slots _ := positive
  ahead _ _ h := by cases h
  producer _ _ := some_
  consumer _ _ := other.imp fun _ h => by simp [ring, h]
  member _ h := by cases h

theorem launch_lane : ∀ other : Fin 64, (⟨fun index => if index = execReg then 1 else if index = 4 then 0 else 0,
    fun _ => Vector.replicate 64 0, false⟩ : Regs).exec[other] = decide (other = 0) := by decide

theorem ring_loop_expected : RingLoopExpected := by
  intro K positive
  refine ⟨fun _ _ _ _ _ => rfl, fun ι _ producer turns i => by rw [ring_acts positive, ring_jobs], fun waves producer few some_ other room => ?_⟩
  let ours (i : Unit × Fin waves) : Bool := producer i.2
  let S (n : Nat) := ring (Unit × Fin waves) K n ours
  let C : Counters Unit := ⟨3 * Nat.pair 0 K, fun _ => some (), fun o => 4 * o, fun o => (S 0).program.model.need o 0⟩
  have need (n o phase : Nat) : (S n).program.model.need o phase = C.expected o := rfl
  have fits : C.Fits := by
    refine ⟨fun o less => ⟨Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _), max_lt (by decide) (lt_of_le_of_lt (Finset.card_le_univ _) (by simpa using few)), ?_⟩,
      fun o _ o' _ other _ => ?_⟩
    · show 4 * o < 2 ^ 32
      have : o < 3 * Nat.pair 0 K := less
      omega
    · show 4 * o + 4 ≤ 4 * o' ∨ 4 * o' + 4 ≤ 4 * o; omega
  have single (i : Unit × Fin waves) (n : Nat) : ∀ a ∈ ringTurn K (ours i) n, a.Single C i.1 := by
    have slot : n % K < K := Nat.mod_lt _ positive
    have low : Nat.pair 0 (n % K) < Nat.pair 0 K := Nat.pair_lt_pair_right _ slot
    have full : Rings.full 0 (n % K) < C.number := by show 3 * _ < 3 * _; omega
    have empty : Rings.empty 0 (n % K) < C.number := by show 3 * _ + 1 < 3 * _; omega
    have all (a : Act) (known : a.counter < C.number) (one : ∀ o amount, a = .arrive o amount → amount = 1) : a.Single C i.1 :=
      ⟨known, fun h same => by cases same; rfl, one⟩
    intro a mem
    unfold ringTurn at mem
    split at mem
    · rcases List.mem_append.1 mem with mem | mem
      · split at mem
        · rw [List.mem_singleton.1 mem]; exact all _ empty nofun
        · cases mem
      · rw [List.mem_singleton.1 mem]; exact all _ full fun _ _ same => by cases same; rfl
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact all _ full nofun
      · rw [List.mem_singleton.1 mem]; exact all _ empty fun _ _ same => by cases same; rfl
  have apart : ∀ s ∈ [3, 4], 2 < s ∧ s < execReg := by decide
  have proper (i : Unit × Fin waves) (turns : Nat) (small : turns < 2 ^ 32) :
      ((ringRoutine K turns (ours i)).nest C).Proper [3, 4] [(4, BitVec.ofNat 32 turns)] :=
    ⟨inOrder_proper apart _ _, by simp, by simp, by simp, small, fun _ => inOrder_proper apart _ _⟩
  let own (i : Unit × Fin waves) : Code := ((ringRoutine K 0 (ours i)).nest C).code ++ [(.endpgm, 1)]
  obtain ⟨program, pc, laid⟩ := lay_all own fun i entry mem => by
    rcases List.mem_append.1 mem with mem | mem
    · exact nest_positive (proper i 0 (by decide)) entry mem
    · rw [List.mem_singleton.1 mem]; exact Nat.one_pos
  let regs (turns : Word) : Regs := ⟨fun index => if index = execReg then 1 else if index = 4 then turns else 0, fun _ => Vector.replicate 64 0, false⟩
  let start (turns : Word) : Machine Unit waves := { global := fun _ => 0, lds := fun _ _ => 0, wave := fun g i => { regs := regs turns, pc := pc (g, i) } }
  have blank (place : Nat) : (Memory.read (fun _ => 0) place).toNat = 0 := by
    rw [read_bytes _ _ 0 fun k _ => by interval_cases k <;> rfl]; rfl
  refine ⟨C, program, start, fun turns => ?_, fun turns small => ?_⟩
  · have same : regs turns = (regs 0).set (.s 4 turns) := by
      show regs turns = { regs 0 with sgpr := Function.update (regs 0).sgpr 4 turns }
      refine congrArg (fun sgpr => (⟨sgpr, fun _ => Vector.replicate 64 0, false⟩ : Regs)) (funext fun index => ?_)
      by_cases four : index = 4
      · subst four; simp [regs, execReg]
      · rw [Function.update_of_ne four]; simp [regs, four]
    show start turns = _
    simp only [start, same]
  have launch : Launches program C (fun i => ringRoutine K turns (producer i.2)) [3, 4] (fun _ => [(4, BitVec.ofNat 32 turns)])
      (start (BitVec.ofNat 32 turns)) := by
    refine ⟨fits, fun i => ⟨inOrder_fit fun a mem => ?_, by decide, by decide, inOrder_fit fun a mem => ?_⟩, fun i => proper i turns small, fun _ => by simp, laid,
      fun i => ⟨rfl, rfl, ⟨0, ?_⟩, ?_⟩, fun i => ?_, fun o _ => blank _, fun _ _ _ _ _ => Machine.settled_of_stale (fun _ _ _ _ => id) _⟩
    · obtain ⟨n, _, mem⟩ := List.mem_flatMap.1 mem; exact single i n a mem
    · obtain ⟨n, _, mem⟩ := List.mem_flatMap.1 mem; exact single i n a mem
    · have same : (regs (BitVec.ofNat 32 turns)).exec = (regs 0).exec := by simp [regs, Regs.exec, Regs.pair, execReg]
      show ∀ other : Fin 64, (regs (BitVec.ofNat 32 turns)).exec[other] = decide (other = 0)
      rw [same]; exact launch_lane
    · simp [start, regs, execReg]
    · simp [Unroll.Holds, start, regs, execReg]
  have model : (⟨fun i => (ringRoutine K turns (ours i)).acts, fun o _ => C.expected o⟩ : Model (Unit × Fin waves)) =
      (S (2 * K * (turns + 1))).program.model := by
    have prog : (fun i => (ringRoutine K turns (ours i)).acts) = (S (2 * K * (turns + 1))).program.model.prog := by
      funext i; rw [ring_acts positive]; exact (ring_jobs ..).symm
    rw [prog]
    rfl
  have valid : (S (2 * K * (turns + 1))).Valid := ring_valid positive (some_.imp' (fun i => ((), i)) fun _ h => h) (other.imp' (fun i => ((), i)) fun _ h => h)
  obtain ⟨stops, ends, races⟩ := routine_ends_expected Unit waves program C _ _ _ _ _ (Equiv.refl _) (S (2 * K * (turns + 1))).program.plan launch
    (by rw [show routineModel C _ (Equiv.refl _) = _ from model]; exact rings_expected _ _ _ (Streams.ordered valid))
  refine ⟨launch, stops, ends, races fun i j k l space byte a b _ _ _ _ first second clash => ?_⟩
  have atomic {i : Unit × Fin waves} {k : Nat} {use : Use} (h : workUses C (fun i k => ((ringRoutine K turns (ours i)).piece k).2)
      (fun i => (ringRoutine K turns (ours i)).acts) i k space byte use) : use = .atomic := by
    rcases h with h | h
    · have mute : (ringRoutine K turns (ours i)).parts.Mute := parts_mute ⟨inOrder_mute _, inOrder_mute _⟩
      have none : ((ringRoutine K turns (ours i)).piece k).2 = noUse := by
        unfold Routine.piece
        cases get : (ringRoutine K turns (ours i)).parts.1[k]? with
        | none => exact mute.2
        | some x => exact mute.1 x (List.mem_of_getElem? get)
      simp only [none] at h
      exact h.elim
    · exact h.1
  exact absurd ⟨atomic first, atomic second⟩ clash.2

theorem steady_expected : SteadyExpected := fun _ C _ apart => by
  classical exact ⟨fun a => act_steady C a apart, fun c => copy_steady c apart⟩

end AMDGPU.Pipeline
