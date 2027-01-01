import AMDGPU.Reconstruct.PipelineCheck
import AMDGPU.Reconstruct.PipelineMixed
import AMDGPU.Reconstruct.PipelineMixedWorkSpec
import AMDGPU.Reconstruct.PipelineWork

/-! Proofs of the statements in `PipelineMixedWorkSpec`.

A section is the code of `PipelineWork` with `s_barrier` in place of `s_endpgm`. So the proof looks at a program that ends there. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} {program : Program} {C : Counters Group}

/-! ### A section alone -/

/-- The program that ends at `stop` and nowhere else. -/
def ending (program : Program) (stop : Nat) : Program := fun pc =>
  if pc = stop then some (.endpgm, 1) else match program pc with
    | some (.endpgm, _) => none
    | other => other

theorem ending_stop (program : Program) (stop : Nat) : ending program stop stop = some (.endpgm, 1) := ite_eq_left rfl

theorem ending_other {stop pc : Nat} {entry : Instr × Nat} (get : program pc = some entry) (other : pc ≠ stop) (stays : entry.1 ≠ .endpgm) :
    ending program stop pc = some entry := by
  unfold ending
  rw [ite_eq_right other, get]
  obtain ⟨instr, size⟩ := entry
  cases instr <;> first | rfl | exact absurd rfl stays

theorem ending_back {stop pc : Nat} {entry : Instr × Nat} (get : ending program stop pc = some entry) :
    pc = stop ∧ entry = (.endpgm, 1) ∨ pc ≠ stop ∧ program pc = some entry ∧ entry.1 ≠ .endpgm := by
  unfold ending at get
  split at get
  · exact .inl ⟨by assumption, (Option.some.inj get).symm⟩
  · refine .inr ⟨by assumption, ?_⟩
    split at get
    · cases get
    · rename_i none
      refine ⟨get, fun same => ?_⟩
      obtain ⟨instr, size⟩ := entry
      obtain rfl : instr = .endpgm := same
      exact none size get

/-- The program reads the same instruction. -/
theorem issue_same {program' : Program} {w w' : Wave} (same : program' w.pc = program w.pc) (issue : Machine.Issue program w w') : Machine.Issue program' w w' := by
  cases issue with
  | regs running fetch effect => exact .regs running (same.trans fetch) effect
  | memory running fetch effect => exact .memory running (same.trans fetch) effect
  | wait running fetch effect ready => exact .wait running (same.trans fetch) effect ready
  | barrier running fetch effect => exact .barrier running (same.trans fetch) effect
  | exit running fetch effect idle => exact .exit running (same.trans fetch) effect idle

/-- Only `s_endpgm` ends a wave. -/
theorem exit_only {instr : Instr} {r : Regs} {next : Nat} (effect : instr.effect r next = .exit) : instr = .endpgm := by
  cases instr <;> simp only [Instr.effect, Location.issue] at effect <;> (repeat' split at effect) <;> first | rfl | cases effect

def openEntries (C : Counters Group) (work : Nat → List (Instr × Nat)) : Nat → List Act → List Entry
  | k, [] => mark (work k)
  | k, a :: acts => mark (work k) ++ (a.entries C (work (k + 1)).length ++ openEntries C work (k + 1) acts)

theorem entries_open (work : Nat → List (Instr × Nat)) : ∀ (k : Nat) (acts : List Act),
    entries C work k acts = openEntries C work k acts ++ [((.endpgm, 1), (1, 0))]
  | _, [] => rfl
  | k, a :: acts => by rw [entries, openEntries, entries_open work (k + 1) acts]; simp only [List.append_assoc]

theorem code_open (work : Nat → List (Instr × Nat)) : ∀ (k : Nat) (acts : List Act),
    workCode C work k acts = openCode C work k acts ++ [(.endpgm, 1)]
  | _, [] => rfl
  | k, a :: acts => by rw [workCode, openCode, code_open work (k + 1) acts]; simp only [List.append_assoc]

theorem open_entries_code (work : Nat → List (Instr × Nat)) (k : Nat) (acts : List Act) :
    (openEntries C work k acts).map Prod.fst = openCode C work k acts := by
  have := entries_code C work k acts
  rw [entries_open, code_open, List.map_append] at this
  exact List.append_cancel_right this

/-- The code with the numbers of its places. -/
def mixedEntries (C : Counters Group) : Section → List Section → List Entry
  | s, [] => openEntries C s.work 0 s.acts ++ [((.endpgm, 1), (1, 0))]
  | s, next :: rest => openEntries C s.work 0 s.acts ++ ((.barrier, 1), (1, 0)) :: mixedEntries C next rest

theorem mixed_entries_code : ∀ (s : Section) (rest : List Section), (mixedEntries C s rest).map Prod.fst = mixedCode C s rest
  | s, [] => by rw [mixedEntries, mixedCode, List.map_append, open_entries_code]; rfl
  | s, next :: rest => by rw [mixedEntries, mixedCode, List.map_append, open_entries_code, List.map_cons, mixed_entries_code next rest]

theorem act_stays (C : Counters Group) (a : Act) : ∀ entry ∈ a.code C, entry.1 ≠ .endpgm := by
  cases a <;> simp [Act.code, touch, poll, waitAll]

theorem open_stays {work : Nat → List (Instr × Nat)} (stays : ∀ k, ∀ entry ∈ work k, entry.1 ≠ .endpgm) : ∀ (k : Nat) (acts : List Act),
    ∀ entry ∈ openCode C work k acts, entry.1 ≠ .endpgm
  | k, [], entry, mem => stays k entry mem
  | k, a :: acts, entry, mem => by
    rcases List.mem_append.1 mem with mem | mem
    · exact stays k entry mem
    rcases List.mem_append.1 mem with mem | mem
    · exact act_stays C a entry mem
    · exact open_stays stays (k + 1) acts entry mem

theorem open_positive {g : Group} {s : Section} (good : s.Good waves C g) : ∀ entry ∈ openCode C s.work 0 s.acts, 0 < entry.2 := by
  intro entry mem
  refine work_positive C s.work 0 s.acts (fun k small => (good.serial k (by simpa using small)).positive) entry ?_
  rw [code_open]; exact List.mem_append_left _ mem

theorem mixed_positive {g : Group} : ∀ (s : Section) (rest : List Section), (∀ s' ∈ s :: rest, s'.Good waves C g) → ∀ entry ∈ mixedCode C s rest, 0 < entry.2
  | s, [], good, entry, mem => by
    rcases List.mem_append.1 mem with mem | mem
    · exact open_positive (good s (.head _)) entry mem
    · rw [List.mem_singleton.1 mem]; decide
  | s, next :: rest, good, entry, mem => by
    rcases List.mem_append.1 mem with mem | mem
    · exact open_positive (good s (.head _)) entry mem
    rcases List.mem_cons.1 mem with rfl | mem
    · decide
    · exact mixed_positive next rest (fun s' mem => good s' (.tail _ mem)) entry mem

/-- The entries of a section in the program that ends after it. -/
theorem placed_ending {rank : Nat → Nat × Nat} {instr : Instr × Nat} {more : List Entry} {stop : Nat} : ∀ (list : List Entry) (pc : Nat), pc + span list = stop →
    (∀ entry ∈ list, 0 < entry.1.2 ∧ entry.1.1 ≠ .endpgm) → Placed program rank pc (list ++ (instr, (1, 0)) :: more) →
    Placed (ending program stop) rank pc (list ++ [((.endpgm, 1), (1, 0))]) ∧ program stop = some instr ∧ Placed program rank (stop + instr.2) more
  | [], pc, same, _, laid => by
    obtain rfl : pc = stop := by simpa [span] using same
    exact ⟨⟨ending_stop _ _, laid.2.1, trivial⟩, laid.1, laid.2.2⟩
  | entry :: list, pc, same, kind, laid => by
    have here := kind entry (.head _)
    have total : pc + entry.1.2 + span list = stop := by rw [← same, span, span, List.map_cons, List.sum_cons]; omega
    obtain ⟨rest, last⟩ := placed_ending list _ total (fun e mem => kind e (.tail _ mem)) laid.2.2
    exact ⟨⟨ending_other laid.1 (by omega) here.2, laid.2.1, rest⟩, last⟩

/-- Where section `s` ends that begins at `p`. -/
def stopOf (C : Counters Group) (s : Section) (p : Nat) : Nat := p + span (openEntries C s.work 0 s.acts)

theorem section_kind {g : Group} {s : Section} (good : s.Good waves C g) : ∀ entry ∈ openEntries C s.work 0 s.acts, 0 < entry.1.2 ∧ entry.1.1 ≠ .endpgm := by
  intro entry mem
  have inCode : entry.1 ∈ openCode C s.work 0 s.acts := by rw [← open_entries_code]; exact List.mem_map_of_mem mem
  exact ⟨open_positive good _ inCode, open_stays good.stays 0 s.acts _ inCode⟩

/-- What the program has after the section. -/
theorem section_laid {g : Group} {rank : Nat → Nat × Nat} {s : Section} {rest : List Section} {p : Nat} (good : s.Good waves C g)
    (laid : Placed program rank p (mixedEntries C s rest)) :
    Placed (ending program (stopOf C s p)) rank p (entries C s.work 0 s.acts) ∧ match rest with
      | [] => program (stopOf C s p) = some (.endpgm, 1)
      | next :: rest => program (stopOf C s p) = some (.barrier, 1) ∧ Placed program rank (stopOf C s p + 1) (mixedEntries C next rest) := by
  rw [entries_open]
  cases rest with
  | nil =>
    obtain ⟨one, two, -⟩ := placed_ending (more := []) _ p rfl (section_kind good) laid
    exact ⟨one, two⟩
  | cons next rest => exact placed_ending _ p rfl (section_kind good) laid

/-- A wave that runs has an instruction. If that is the end, the section is over. -/
theorem Stage.fetches {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {prog : List Act} {rank : Nat → Nat × Nat}
    {work : Nat → List (Instr × Nat)} {k t : Nat} {w : Wave} (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k))
    (stays : ∀ k, ∀ entry ∈ work k, entry.1 ≠ .endpgm) (running : w.status = .running) (stage : Stage C program rank work inside prog k t w) :
    ∃ entry, program w.pc = some entry ∧ (entry.1 = .endpgm → w.outstanding = [] ∧ prog.length ≤ k ∧ Between t w ∧ t < 2) := by
  cases stage with
  | working within =>
    obtain ⟨n, p, small, most, parity, laid, pc, holds⟩ := within
    exact ⟨_, (work_fetch laid small pc).1, fun same => absurd same (stays k _ (List.getElem_mem small))⟩
  | fresh lane a _ _ act laid base => exact ⟨_, (touch_fetch laid).low.1, fun same => by cases same⟩
  | last _ idle all laid between parity _ => exact ⟨_, laid.1, fun _ => ⟨idle, all, between, parity⟩⟩
  | set lane p n a _ _ which act laid pc base low high data =>
    have fetch := touch_fetch laid
    rcases which with rfl | rfl | rfl
    · exact ⟨_, pc ▸ fetch.high.1, fun same => by cases same⟩
    · exact ⟨_, pc ▸ fetch.data.1, fun same => by cases same⟩
    · exact ⟨_, pc ▸ fetch.atomic.1, fun same => by cases same⟩
  | sent lane p a queue op _ act laid pc => exact ⟨_, pc ▸ (touch_fetch laid).wait.1, fun same => by cases same⟩
  | arrived lane p off before a x _ _ next kind act laid pc alone reads ticket =>
    have fetch := touch_fetch laid
    match off, reads with
    | 8, _ => exact ⟨_, pc ▸ fetch.wait.1, fun same => by cases same⟩
    | 9, _ => exact ⟨_, pc ▸ fetch.read.1, fun same => by cases same⟩
    | 10, _ => exact ⟨_, pc ▸ fetch.compare.1, fun same => by cases same⟩
    | 12, _ => exact ⟨_, pc ▸ (arrive_fetch laid kind).1.1, fun same => by cases same⟩
  | looked lane p off here a x _ _ kind act laid pc base place data reads next =>
    have fetch := touch_fetch laid
    obtain ⟨source, select, compare, branch, rest, operand⟩ := poll_fetch laid kind
    rcases reads with reads | ⟨rfl, reads⟩ | ⟨rfl, reads⟩
    · match off, reads with
      | 8, _ => exact ⟨_, pc ▸ fetch.wait.1, fun same => by cases same⟩
      | 9, _ => exact ⟨_, pc ▸ fetch.read.1, fun same => by cases same⟩
      | 10, _ => exact ⟨_, pc ▸ fetch.compare.1, fun same => by cases same⟩
      | 12, _ => exact ⟨_, pc ▸ select.1, fun same => by cases same⟩
    · exact ⟨_, pc ▸ compare.1, fun same => by cases same⟩
    · exact ⟨_, pc ▸ branch.1, fun same => by cases same⟩
  | ended done => rw [running] at done; cases done

/-! ### The whole program -/

/-- The wave is in a section, which begins at `p` and has `offset` actions of the whole list before it. The parity that the list has is that in
`s0`, once the section has an arrival. -/
structure Ongoing (program : Program) (waves : Nat) (C : Counters Group) (g : Group) (gate : Nat) (rank : Nat → Nat × Nat) (whole : List Act) (total : Nat → Space → Nat → Use → Prop)
    (K T : Nat) (w : Wave) (s : Section) (rest : List Section) (offset p k t : Nat) : Prop where
  good : ∀ s' ∈ s :: rest, s'.Good waves C g
  laid : Placed program rank p (mixedEntries C s rest)
  list : ∀ n, whole[offset + n]? = (mixedActs gate s rest)[n]?
  uses : ∀ n space byte use, mixedUses C s rest n space byte use → total (offset + n) space byte use
  position : K = offset + k
  ticket : T = t ∨ ∀ j < k, ∀ o amount, s.acts[j]? ≠ some (.arrive o amount)
  stage : Stage C (ending program (stopOf C s p)) rank s.work s.inside s.acts k t w
  /-- Only the last section ends the wave. -/
  ends : w.status = .done → rest = []

/-- The wave is at the barrier before section `s`. -/
structure Held (program : Program) (waves : Nat) (C : Counters Group) (g : Group) (gate : Nat) (rank : Nat → Nat × Nat) (whole : List Act) (total : Nat → Space → Nat → Use → Prop)
    (K : Nat) (w : Wave) (s : Section) (rest : List Section) (t : Nat) : Prop where
  good : ∀ s' ∈ s :: rest, s'.Good waves C g
  laid : Placed program rank w.pc (mixedEntries C s rest)
  act : whole[K]? = some (.round gate)
  list : ∀ n, whole[K + 1 + n]? = (mixedActs gate s rest)[n]?
  uses : ∀ n space byte use, mixedUses C s rest n space byte use → total (K + 1 + n) space byte use
  status : w.status = .barrier
  between : Between t { w with status := .running }
  parity : t < 2

inductive Course (program : Program) (waves : Nat) (C : Counters Group) (g : Group) (gate : Nat) (rank : Nat → Nat × Nat) (whole : List Act) (total : Nat → Space → Nat → Use → Prop)
    (K T : Nat) (w : Wave) : Prop where
  | within (s rest offset p k t) (h : Ongoing program waves C g gate rank whole total K T w s rest offset p k t)
  | held (s rest t) (h : Held program waves C g gate rank whole total K w s rest t)

theorem Stage.kinds {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {prog : List Act} {rank : Nat → Nat × Nat}
    {work : Nat → List (Instr × Nat)} {k t : Nat} {w : Wave} (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k))
    (stage : Stage C program rank work inside prog k t w) : w.status ≠ .barrier := by
  cases stage with
  | working within =>
    obtain ⟨n, _, _, most, _, _, _, holds⟩ := within
    rw [(serial k most).running t n w holds]; decide
  | ended done => rw [done]; decide
  | fresh _ _ running | last running | set _ _ _ _ running | sent _ _ _ _ _ running | arrived _ _ _ _ _ _ running | looked _ _ _ _ _ _ running => rw [running]; decide

variable {g : Group} {gate : Nat} {rank : Nat → Nat × Nat} {whole : List Act} {total : Nat → Space → Nat → Use → Prop}

theorem section_sizes (fits : C.Fits) {s : Section} (good : s.Good waves C g) : ∀ a ∈ s.acts, C.expected a.counter < 2 ^ 32 ∧
    C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64 := fun a mem =>
  let small := fits.small _ (good.single a mem).1
  ⟨small.2.1.trans (by decide), small.2.2⟩

/-- A wave at the start of a section. -/
theorem enter_section {s : Section} {rest : List Section} {offset t : Nat} {w : Wave} (good : ∀ s' ∈ s :: rest, s'.Good waves C g)
    (laid : Placed program rank w.pc (mixedEntries C s rest)) (list : ∀ n, whole[offset + n]? = (mixedActs gate s rest)[n]?)
    (uses : ∀ n space byte use, mixedUses C s rest n space byte use → total (offset + n) space byte use) (between : Between t w) (parity : t < 2) (T : Nat) :
    Course program waves C g gate rank whole total offset T w := by
  have mine := good s (.head _)
  have placed := (section_laid mine laid).1
  refine .within s rest offset w.pc 0 t ⟨good, laid, list, uses, rfl, .inr fun j low => absurd low (Nat.not_lt_zero _), ?_, fun done => ?_⟩
  · exact (settle (prog := s.acts) (mine.serial 0 (Nat.zero_le _)) (Nat.zero_le _) between parity placed).1
  · rw [between.running] at done; cases done

theorem mixed_get {s : Section} {rest : List Section} {k : Nat} {a : Act} (h : s.acts[k]? = some a) : (mixedActs gate s rest)[k]? = some a := by
  cases rest with
  | nil => exact h
  | cons next rest => rw [mixedActs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem mixed_uses_here {s : Section} {rest : List Section} {k : Nat} (low : k ≤ s.acts.length) {space : Space} {byte : Nat} {use : Use}
    (h : Used C s.acts s.uses k space byte use) : mixedUses C s rest k space byte use := by
  cases rest <;> (rw [mixedUses, ite_eq_left low]; exact h)

theorem Stage.most {inside : Nat → Nat → Nat → Wave → Prop} {prog : List Act} {work : Nat → List (Instr × Nat)} {k t : Nat} {w : Wave}
    (stage : Stage C program rank work inside prog k t w) (busy : w.outstanding ≠ []) : k ≤ prog.length := by
  cases stage with
  | working within => exact within.choose_spec.choose_spec.2.1
  | sent _ _ _ _ _ _ act => exact (List.getElem?_eq_some_iff.1 act).1.le
  | fresh _ _ _ idle | last _ idle | set _ _ _ _ _ idle | arrived _ _ _ _ _ _ _ idle | looked _ _ _ _ _ _ _ idle | ended _ idle => exact absurd idle busy

/-- An instruction keeps the wave on its course, or is `s_barrier`. -/
theorem Course.issue (fits : C.Fits) {K T : Nat} {w w' : Wave} (course : Course program waves C g gate rank whole total K T w) (issue : Machine.Issue program w w') :
    w'.status ≠ .barrier ∧ Course program waves C g gate rank whole total K T w' ∧ fuel rank w' < fuel rank w ∨
      w'.status = .barrier ∧ whole[K]? = some (.arrive gate 1) ∧ ∀ p, Course program waves C g gate rank whole total (K + 1) p w' := by
  have running : w.status = .running := by cases issue <;> assumption
  cases course with
  | held s rest t h => rw [h.status] at running; cases running
  | within s rest offset p k t h =>
    have mine := h.good s (.head _)
    obtain ⟨-, after⟩ := section_laid mine h.laid
    obtain ⟨entry, fetch, over⟩ := h.stage.fetches mine.serial mine.stays running
    by_cases same : ending program (stopOf C s p) w.pc = program w.pc
    · obtain ⟨stage, less⟩ := h.stage.issue mine.serial (section_sizes fits mine) (issue_same same issue)
      refine .inl ⟨stage.kinds mine.serial, .within s rest offset p k t ⟨h.good, h.laid, h.list, h.uses, h.position, h.ticket, stage, fun done => ?_⟩, less⟩
      -- The wave ends only at the end of the section, where the program has `s_endpgm`.
      have last : entry.1 = .endpgm := by
        rw [fetch] at same
        cases issue with
        | exit _ get effect =>
          rw [← same] at get
          obtain rfl := Option.some.inj get
          exact exit_only effect
        | regs => rw [show Wave.status _ = w.status from rfl, running] at done; cases done
        | memory =>
          rename_i queue op _ _ _
          have calm : (w.enqueue queue op).status = w.status := by cases queue <;> rfl
          exact absurd (calm.symm.trans done) (by rw [running]; decide)
        | wait => rw [running] at done; cases done
        | barrier => cases done
      rcases ending_back fetch with ⟨here, -⟩ | ⟨-, -, other⟩
      · cases rest with
        | nil => rfl
        | cons next rest =>
          rw [here, ending_stop, after.1] at same
          cases same
      · exact absurd last other
    · rcases ending_back fetch with ⟨here, kind⟩ | ⟨-, get, -⟩
      swap
      · exact absurd (fetch.trans get.symm) same
      obtain ⟨idle, all, between, parity⟩ := over (by rw [kind])
      cases rest with
      | nil => exact absurd (by rw [here, ending_stop]; exact after.symm) same
      | cons next rest =>
        obtain ⟨get, laid⟩ := after
        have next_ : w' = { w with pc := w.pc + 1, status := .barrier } := by
          rw [issue_after issue, Pipeline.after, here, get]; rfl
        -- The section has no actions left.
        have most : k = s.acts.length := by
          refine le_antisymm ?_ all
          cases h.stage with
          | working within => exact within.choose_spec.choose_spec.2.1
          | last _ _ _ _ _ _ most => exact most
          | fresh _ _ _ _ act laid' | set _ _ _ _ _ _ _ act laid' => exact absurd (List.getElem?_eq_some_iff.1 act).1 (Nat.not_lt.2 all)
          | sent _ _ _ _ _ _ act => exact absurd (List.getElem?_eq_some_iff.1 act).1 (Nat.not_lt.2 all)
          | arrived _ _ _ before _ _ _ _ next' _ act => have := (List.getElem?_eq_some_iff.1 act).1; omega
          | looked _ _ _ here' _ _ _ _ _ act _ _ _ _ _ _ next' => have := (List.getElem?_eq_some_iff.1 act).1; split at next' <;> omega
          | ended done => rw [running] at done; cases done
        subst most
        have list (n : Nat) : whole[offset + (s.acts.length + n)]? = (Act.arrive gate 1 :: .round gate :: mixedActs gate next rest)[n]? := by
          rw [h.list, mixedActs, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        refine .inr ⟨by rw [next_], by rw [h.position]; exact list 0, fun q => .held next rest t ?_⟩
        subst next_
        refine ⟨fun s' mem => h.good s' (.tail _ mem), ?_, ?_, fun n => ?_, fun n space byte use used => ?_, rfl, ⟨rfl, idle, between.one, between.ticket⟩, parity⟩
        · show Placed program rank (w.pc + 1) _; rw [here]; exact laid
        · rw [h.position]; exact list 1
        · rw [h.position, show offset + s.acts.length + 1 + 1 + n = offset + (s.acts.length + (n + 2)) by omega, list]; rfl
        · rw [h.position, show offset + s.acts.length + 1 + 1 + n = offset + (s.acts.length + 2 + n) by omega]
          refine h.uses _ space byte use ?_
          rw [mixedUses, ite_eq_right (by omega)]
          exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact used⟩

theorem Course.release {K T : Nat} {w : Wave} (course : Course program waves C g gate rank whole total K T w) (waits : w.status = .barrier) :
    whole[K]? = some (.round gate) ∧ Course program waves C g gate rank whole total (K + 1) T { w with status := .running } := by
  cases course with
  | within s rest offset p k t h => exact absurd waits (h.stage.kinds (h.good s (.head _)).serial)
  | held s rest t h => exact ⟨h.act, enter_section (w := { w with status := .running }) h.good h.laid h.list h.uses h.between h.parity T⟩

theorem Course.awake (fits : C.Fits) {K T : Nat} {w : Wave} (course : Course program waves C g gate rank whole total K T w) :
    (w.status = .done ∧ w.outstanding = [] ∧ whole.length ≤ K) ∨ w.status = .barrier ∨
      w.status = .running ∧ (w.outstanding ≠ [] ∨ ∃ w', Machine.Issue program w w') := by
  cases course with
  | held s rest t h => exact .inr (.inl h.status)
  | within s rest offset p k t h =>
    have mine := h.good s (.head _)
    rcases h.stage.awake mine.serial (section_sizes fits mine) with ⟨done, idle, all⟩ | ⟨running, can⟩
    · refine .inl ⟨done, idle, ?_⟩
      have none := h.list k
      rw [h.ends done, mixedActs, List.getElem?_eq_none all] at none
      rw [h.position]; exact List.getElem?_eq_none_iff.1 none
    · refine .inr (.inr ⟨running, can.imp id ?_⟩)
      rintro ⟨w', issue⟩
      obtain ⟨entry, fetch, over⟩ := h.stage.fetches mine.serial mine.stays running
      rcases ending_back fetch with ⟨here, kind⟩ | ⟨-, get, -⟩
      · have after := (section_laid mine h.laid).2
        cases rest with
        | nil => exact ⟨w', issue_same (by rw [here, ending_stop]; exact after) issue⟩
        | cons next rest => exact ⟨_, .barrier running (by rw [here]; exact after.1) rfl⟩
      · exact ⟨w', issue_same (get.trans fetch.symm) issue⟩

theorem Course.used (fits : C.Fits) {K T : Nat} {w : Wave} (course : Course program waves C g gate rank whole total K T w) {op : Pending}
    (member : op ∈ w.outstanding) (space : Space) (byte : Nat) :
    (op.WritesAt space byte → total K space byte (.of op .write)) ∧ (op.ReadsAt space byte → total K space byte (.of op .read)) := by
  cases course with
  | held s rest t h => rw [show w.outstanding = [] from h.between.idle] at member; cases member
  | within s rest offset p k t h =>
    have mine := h.good s (.head _)
    have used := h.stage.used mine.serial (section_sizes fits mine) member space byte
    have low := h.stage.most (List.ne_nil_of_mem member)
    rw [h.position]
    exact ⟨fun writes => h.uses _ _ _ _ (mixed_uses_here low (used.1 writes)), fun reads => h.uses _ _ _ _ (mixed_uses_here low (used.2 reads))⟩

/-- An operation may complete under any program. -/
theorem acts_any {program' : Program} {m m' : Machine Group waves} {agent : Machine.Agent Group waves} {g : Group} {i : Fin waves} (serves : agent.Serves g i)
    (acts : agent.Acts program m m') : agent.Acts program' m m' := by
  cases agent with
  | issue | barrier => cases serves
  | vm | lgkm | flat => exact acts

theorem Course.complete {S : Stages Group waves ι} {i : ι} {K T : Nat} {m m' : Machine Group waves} {agent : Machine.Agent Group waves}
    (fits : S.counters.Fits) (list : S.prog i = whole) (known : ∀ K T w, S.stage i K T w ↔ Course program waves S.counters (S.site i).1 gate rank whole total K T w)
    (same : S.fuel i = fuel rank) (range : S.counters.InRange m) (clean : S.counters.Clean m)
    (course : Course program waves S.counters (S.site i).1 gate rank whole total K T (S.wave m i)) (acts : agent.Acts program m m')
    (serves : agent.Serves (S.site i).1 (S.site i).2) : Turn S i K T m m' ∧ S.counters.Clean m' := by
  cases course with
  | held s rest t h =>
    have := (serves_shorter acts serves).1
    rw [show (m.wave (S.site i).1 (S.site i).2).outstanding = [] from h.between.idle] at this
    exact absurd this (Nat.not_lt_zero _)
  | within s rest offset p k t h =>
    have mine := h.good s (.head _)
    have status : (S.wave m' i).status = (S.wave m i).status := (serves_shorter acts serves).2
    obtain ⟨step, clean'⟩ := Stage.complete (ι := Unit) (site := fun _ => S.site i) (prog := fun _ => s.acts) (rank := fun _ => rank) (work := fun _ => s.work)
      (uses := fun _ => s.uses) (inside := fun _ => s.inside) (i := ()) (fun _ => mine.serial) fits (fun _ => mine.single) range clean h.stage
      (acts_any (program' := ending program (stopOf S.counters s p)) serves acts) serves
    refine ⟨?_, clean'⟩
    have go {k' t' T' : Nat} (stage : Stage S.counters (ending program (stopOf S.counters s p)) rank s.work s.inside s.acts k' t' (S.wave m' i))
        (ticket : T' = t' ∨ ∀ j < k', ∀ o amount, s.acts[j]? ≠ some (.arrive o amount)) : S.stage i (offset + k') T' (S.wave m' i) :=
      (known _ _ _).2 (.within s rest offset p k' t' ⟨h.good, h.laid, h.list, h.uses, rfl, ticket, stage, fun done => h.ends (status.symm.trans done)⟩)
    have act {a : Act} (h' : s.acts[k]? = some a) : S.model.act (i, K) = some a := by
      show (S.prog i)[K]? = _
      rw [list, h.position, h.list]; exact mixed_get h'
    have later {a : Act} (h' : s.acts[k]? = some a) (kind : a.isArrive = false) {T' : Nat} (old : T' = t ∨ ∀ j < k, ∀ o amount, s.acts[j]? ≠ some (.arrive o amount)) :
        T' = t ∨ ∀ j < k + 1, ∀ o amount, s.acts[j]? ≠ some (.arrive o amount) := by
      refine old.imp id fun none j low o amount arrive => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 low with low | rfl
      · exact none j low o amount arrive
      · rw [h'] at arrive; rw [Option.some.inj arrive] at kind; cases kind
    rcases step with ⟨words, stage, less⟩ | ⟨o, amount, known', act', value, words, stage⟩ | ⟨o, q, known', act', words, over, again⟩
    · refine .other words ?_ (by rw [same]; exact less)
      have := go stage h.ticket
      rwa [← h.position] at this
    · refine .arrive o amount known' (act act') value words ?_
      have := go (T' := S.counters.seen m o) stage (.inl rfl)
      rwa [← Nat.add_assoc, ← h.position] at this
    · have kind : ∃ a, s.acts[k]? = some a ∧ a.isArrive = false := by
        rcases act' with act' | ⟨act', -⟩ <;> exact ⟨_, act', rfl⟩
      obtain ⟨a, get, kind⟩ := kind
      refine .read o q known' ?_ words (fun differs => ?_) fun equal => ?_
      · rcases act' with act' | ⟨act', rfl⟩
        · exact .inl (act act')
        · refine .inr ⟨act act', ?_⟩
          rcases h.ticket with ticket | none
          · exact ticket.symm
          · obtain ⟨j, low, o', amount, arrive⟩ := mine.arrived k o act'
            exact absurd arrive (none j low o' amount)
      · have := go (over differs) (later get kind h.ticket)
        rwa [← Nat.add_assoc, ← h.position] at this
      · have := go (again equal) h.ticket
        rwa [← h.position] at this

/-- The list has the counter of the barrier only at the barriers. -/
theorem mixed_arrives {number : Nat} (beyond : number ≤ gate) : ∀ (s : Section) (rest : List Section), (∀ s' ∈ s :: rest, ∀ a ∈ s'.acts, a.counter < number) →
    ∀ k o amount, number ≤ o → (mixedActs gate s rest)[k]? = some (.arrive o amount) → o = gate ∧ amount = 1 ∧ (mixedActs gate s rest)[k + 1]? = some (.round gate)
  | s, [], low, k, o, amount, high, act => absurd (low s (.head _) _ (List.mem_of_getElem? act)) (Nat.not_lt.2 high)
  | s, next :: rest, low, k, o, amount, high, act => by
    rw [mixedActs] at act ⊢
    by_cases small : k < s.acts.length
    · rw [List.getElem?_append_left small] at act
      exact absurd (low s (.head _) _ (List.mem_of_getElem? act)) (Nat.not_lt.2 high)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 small)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at act
      rw [List.getElem?_append_right (by omega), show s.acts.length + n + 1 - s.acts.length = n + 1 by omega]
      match n, act with
      | 0, act => cases act; exact ⟨rfl, rfl, rfl⟩
      | 1, act => cases act
      | n + 2, act => exact mixed_arrives beyond next rest (fun s' mem => low s' (.tail _ mem)) n o amount high act

theorem mixed_count {number : Nat} (beyond : number ≤ gate) : ∀ (s : Section) (rest : List Section), (∀ s' ∈ s :: rest, ∀ a ∈ s'.acts, a.counter < number) →
    (mixedActs gate s rest).count (.arrive gate 1) = rest.length
  | s, [], low => List.count_eq_zero_of_not_mem fun mem => absurd (low s (.head _) _ mem) (Nat.not_lt.2 beyond)
  | s, next :: rest, low => by
    have none : s.acts.count (.arrive gate 1) = 0 := List.count_eq_zero_of_not_mem fun mem => absurd (low s (.head _) _ mem) (Nat.not_lt.2 beyond)
    rw [mixedActs, List.count_append, none, List.count_cons_self, List.count_cons_of_ne (by simp),
      mixed_count beyond next rest fun s' mem => low s' (.tail _ mem), List.length_cons, Nat.zero_add]

theorem sections_expected : SectionsExpected := by
  intro Group _ waves ι program start C gate site first rest h
  have ranks (i : ι) : ∃ rank, Placed program rank (start.wave (site i).1 (site i).2).pc (mixedEntries C (first i) (rest i)) := by
    refine placed_of_lays _ _ ?_ (by rw [mixed_entries_code]; exact h.laid i)
    intro entry member
    have inCode : entry.1 ∈ mixedCode C (first i) (rest i) := by rw [← mixed_entries_code]; exact List.mem_map_of_mem member
    exact mixed_positive _ _ (h.good i) _ inCode
  choose rank placed using ranks
  have low (i : ι) : ∀ s ∈ first i :: rest i, ∀ a ∈ s.acts, a.counter < C.number := fun s mem a inside => ((h.good i s mem).single a inside).1
  let S : Stages Group waves ι := ⟨C, site, fun i => mixedActs (gate (site i).1) (first i) (rest i), fun i => Course program waves C (site i).1 (gate (site i).1) (rank i)
    (mixedActs (gate (site i).1) (first i) (rest i)) (mixedUses C (first i) (rest i)), fun i => fuel (rank i)⟩
  refine ⟨S, rfl, rfl, rfl, ⟨h.apart, fun o less => (h.fits.small o less).1, h.zero, h.clean, fun i => ⟨?_, ?_⟩, h.beyond, h.distinct, h.size, h.whole, ?_, ?_, ?_, ?_, ?_, h.quiet, ?_⟩, ?_⟩
  · exact enter_section (h.good i) (placed i) (fun n => by rw [Nat.zero_add]) (fun n _ _ _ used => by rw [Nat.zero_add]; exact used) (h.between i) (by decide) 0
  · show (start.wave (site i).1 (site i).2).status ≠ _; rw [(h.between i).running]; decide
  · rintro i k g ⟨amount, act⟩
    obtain ⟨same, rfl, round⟩ := mixed_arrives (h.beyond _) _ _ (low i) k _ amount (h.beyond g) act
    exact ⟨h.distinct same, act, by rw [same]; exact round⟩
  · intro i j same
    have one := mixed_count (h.beyond (site i).1) _ _ (low i)
    have two := mixed_count (h.beyond (site j).1) _ _ (low j)
    have same : (site i).1 = (site j).1 := same
    have level := h.level i j same
    show (mixedActs (gate (site i).1) (first i) (rest i)).count _ = (mixedActs (gate (site j).1) (first j) (rest j)).count _
    rw [one, level, ← two]
    simp only [S, same]
  · intro i k t w w' stage issue; exact Course.issue h.fits stage issue
  · intro i k t w stage waits; exact Course.release stage waits
  · intro i k t m m' agent _ range clean stage acts serves
    exact Course.complete (S := S) h.fits rfl (fun _ _ _ => Iff.rfl) rfl range clean stage acts serves
  · intro i k t w stage; exact Course.awake h.fits stage
  · intro i k t w stage op member space byte; exact Course.used h.fits stage member space byte

theorem sections_end_expected : SectionsEndExpected := by
  intro Group _ waves ι _ _ program start C gate site first rest P h M plan
  obtain ⟨⟨_, _, _, stage, _⟩, rfl, rfl, rfl, mixes, used⟩ := sections_expected Group waves ι program start C gate site first rest h
  obtain ⟨stuck, fair⟩ := mixed_ends_expected Group waves ι program start _ gate P mixes plan
  refine ⟨fun m reachable none g i => ?_, fun run E even => ?_, fun apart m reachable => ?_⟩
  · have := stuck m reachable none (site.symm (g, i))
    simpa [Stages.wave] using this
  · obtain ⟨n, all⟩ := fair run E even
    refine ⟨n, fun k later g i => ?_⟩
    have := (all k later (site.symm (g, i))).1
    simpa [Stages.wave] using this
  · rintro ⟨g, i, h', j, other, a, memberA, b, memberB, space, byte, near, conflict⟩
    refine mixed_separate_expected Group waves ι program start _ gate P (fun i => mixedUses _ (first i) (rest i)) mixes plan used
      (fun i j k l space byte a b => apart i j k l space byte a b) m reachable (site.symm (g, i)) (site.symm (h', j))
      (fun equal => other (site.symm.injective equal)) a ?_ b ?_ space byte ?_ conflict
    · simpa [Stages.wave] using memberA
    · simpa [Stages.wave] using memberB
    · intro lds; simpa using near lds

theorem sections_ready_expected : SectionsReadyExpected := by
  intro Group _ _ waves C first rest positive
  let code (i : Group × Fin waves) := mixedCode C (first i) (rest i)
  let all := (Finset.univ : Finset (Group × Fin waves)).toList.flatMap code
  have places (i : Group × Fin waves) : ∃ pc, Lays (layout all) pc (code i) := by
    obtain ⟨before, after, split⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i))
    have parts : all = before.flatMap code ++ (code i ++ after.flatMap code) := by
      show (Finset.univ.toList).flatMap _ = _
      rw [split, List.flatMap_append, List.flatMap_cons]
    refine ⟨_, parts ▸ layout_lays _ _ _ fun entry mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, -, mem⟩ := List.mem_flatMap.mp mem
      exact positive j entry mem
    · exact positive i entry mem
  choose pc laid using places
  let regs : Regs := ⟨fun index => if index = execReg then 1 else 0, fun _ => Vector.replicate 64 0, false⟩
  have blank (place : Nat) : (Memory.read (fun _ => 0) place).toNat = 0 := by
    rw [read_bytes _ _ 0 fun k _ => by interval_cases k <;> rfl]; rfl
  refine ⟨layout all, { global := fun _ => 0, lds := fun _ _ => 0, wave := fun g i => { regs := regs, pc := pc (g, i) } },
    fun i => laid i, fun _ => ⟨rfl, rfl, ⟨0, ?_⟩, rfl⟩, fun o _ => ?_, fun _ _ _ _ _ => Machine.settled_of_stale (fun _ _ _ _ => id) _,
    fun m m' agent _ acts none_ => ?_⟩
  · show ∀ other : Fin 64, regs.exec[other] = decide (other = 0)
    decide
  · unfold Counters.word Counters.memory
    cases C.home o <;> exact blank _
  · have local_ := Machine.locality_expected Group waves _ m m' agent acts
    cases agent with
    | vm h j | lgkm h j _ | flat h j _ => exact absurd rfl (none_ (h, j))
    | issue | barrier =>
      refine ⟨fun o _ => word_same C local_.1 local_.2.1 o, ?_⟩
      obtain ⟨-, -, rfl⟩ := acts
      exact id

/-- Sections without work use only the counters. -/
theorem atomic_only : ∀ (s : Section) (rest : List Section), (∀ s' ∈ s :: rest, ∀ k space byte use, ¬s'.uses k space byte use) →
    ∀ k space byte use, mixedUses C s rest k space byte use → use = .atomic
  | s, [], free, k, space, byte, use, used => by
    rw [mixedUses] at used
    split at used
    · exact (used.resolve_left (free s (.head _) _ _ _ _)).1
    · exact used.elim
  | s, next :: rest, free, k, space, byte, use, used => by
    rw [mixedUses] at used
    split at used
    · exact (used.resolve_left (free s (.head _) _ _ _ _)).1
    · exact atomic_only next rest (fun s' mem => free s' (.tail _ mem)) _ _ _ _ used.2

theorem sections_sample_expected : SectionsSampleExpected := by
  unfold SectionsSampleExpected
  intro C free first rest
  have good (i : Fin 2) : ∀ s ∈ first i :: rest i, s.Good 2 C () := by
    have plain (acts : List Act) (single : ∀ a ∈ acts, a.Single C ()) (none : ∀ k o, acts[k]? ≠ some (.round o)) : (free acts).Good 2 C () :=
      ⟨single, fun k _ => (no_work_expected Unit 2 C () acts).2, fun _ _ mem => absurd mem (by simp [free]), fun k o act => absurd act (none k o)⟩
    intro s mem
    have cases_ : s = first i ∨ s = free [] := by simpa [rest] using mem
    rcases cases_ with rfl | rfl
    · refine plain _ ?_ fun k o => ?_
      · fin_cases i <;> simp [Act.Single, Act.counter, C]
      · fin_cases i <;> (rcases k with _ | k <;> simp)
    · exact plain [] (by simp) (by simp)
  obtain ⟨program, start, laid, between, zero, clean, quiet⟩ := sections_ready_expected Unit 2 C (fun i => first i.2) (fun i => rest i.2)
    fun i => mixed_positive _ _ (good i.2)
  have ready : Sectioned program C (fun _ => 1) (fun i => ((), i)) first rest start := by
    refine ⟨⟨fun o low => ?_, fun o low o' low' other => ?_⟩, fun i j same => congrArg Prod.snd same, fun i j => ⟨j, rfl⟩, fun _ => le_rfl, fun _ _ _ => rfl, fun _ => rfl,
      good, fun _ _ _ => rfl, fun i => laid ((), i), fun i => between ((), i), zero, clean, fun m m' agent reachable acts none => ?_⟩
    · obtain rfl : o = 0 := Nat.lt_one_iff.1 low
      simp [C]
    · exact absurd ((Nat.lt_one_iff.1 low).trans (Nat.lt_one_iff.1 low').symm) other
    · exact quiet m m' agent reachable acts fun i => none i.2
  refine ⟨program, start, ready, by decide, ?_⟩
  let L : Listing := ⟨[[(.arrive 0 1, 0), (.arrive 1 1, 0), (.round 1, 0), (.arrive 1 1, 1), (.round 1, 1)],
    [(.parity 0 0, 0), (.arrive 1 1, 0), (.round 1, 0), (.arrive 1 1, 1), (.round 1, 1)]], [1, 2], [1, 2]⟩
  have plan : L.model.Scheduled L.plan := (listing_expected L).1 (by decide +kernel)
  have same : (⟨fun i => mixedActs 1 (first i) (rest i), fun o _ => C.expected o⟩ : Model (Fin 2)) = L.model := by
    have prog : (fun i => mixedActs 1 (first i) (rest i)) = L.model.prog := by funext i; fin_cases i <;> rfl
    have need : (fun o _ => C.expected o) = L.model.need := by
      funext o _
      match o with
      | 0 | 1 => rfl
      | o + 2 => simp [C, L, Listing.model]
    rw [prog, need]
    rfl
  let site : Fin 2 ≃ Unit × Fin 2 := ⟨fun i => ((), i), Prod.snd, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨stuck, fair, race⟩ := sections_end_expected Unit 2 (Fin 2) program start C (fun _ => 1) site first rest L.plan ready (by rw [same]; exact plan)
  refine ⟨stuck, fair, race fun i j k l space byte a b other near one two clash => ?_⟩
  -- The waves use nothing but the counter, and that by atomic operations.
  have only (i : Fin 2) := atomic_only (C := C) (first i) (rest i) fun s mem k space byte use => by
    have cases_ : s = first i ∨ s = free [] := by simpa [rest] using mem
    rcases cases_ with rfl | rfl <;> exact id
  exact absurd ⟨only i k space byte a one, only j l space byte b two⟩ clash.2

end AMDGPU.Pipeline
