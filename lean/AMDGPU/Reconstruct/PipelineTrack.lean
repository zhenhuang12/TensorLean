import AMDGPU.Reconstruct.LoopNest
import AMDGPU.Reconstruct.OneLane
import AMDGPU.Reconstruct.PipelineCopy

/-! What one wave has done in an execution, from its program counter. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}

/-! ### Copies one after the other -/

def Copy.Target (c : Copy) (space : Space) (byte : Nat) : Prop := space = c.target ∧ c.last ≤ byte ∧ byte < c.last + 256

theorem copies_kept {own : Space → Nat → Prop} : ∀ {list : List Copy} {start : Machine Group waves},
    (∀ c ∈ list, c.Fits ∧ ∀ byte, c.last ≤ byte → byte < c.last + 256 → own c.target byte) →
    Performs program g i own ((copies list).map Prod.fst) start fun m =>
      ∀ space byte, own space byte → (∀ c ∈ list, ¬c.Target space byte) → m.memory g space byte = start.memory g space byte
  | [], start, _ => fun pc stop placed rests _ => by
    cases placed
    exact .stay rests fun _ _ _ _ => rfl
  | c :: list, start, good => by
    rw [copies, List.flatMap_cons, List.map_append]
    have first := good c (.head _)
    refine (copied_expected Group waves program g i own start c first.1 first.2).append fun mid _ done => ?_
    refine (copies_kept fun c' member => good c' (.tail _ member)).weaken fun m _ kept space byte mine away => ?_
    exact (kept space byte mine fun c' member => away c' (.tail _ member)).trans (done.2 space byte mine (away c (.head _)))

/-- A byte of one copy, if no later copy of the list writes its place. -/
theorem copies_arrive {own : Space → Nat → Prop} {before after : List Copy} {c : Copy} {start : Machine Group waves}
    (good : ∀ c' ∈ before ++ c :: after, c'.Fits ∧ ∀ byte, c'.last ≤ byte → byte < c'.last + 256 → own c'.target byte) {x : Nat} (small : x < 256)
    (last : ∀ c' ∈ after, ¬c'.Target c.target (c.last + x)) :
    Performs program g i own ((copies (before ++ c :: after)).map Prod.fst) start fun m => ∃ seen : Machine Group waves,
      start.Reachable program seen ∧ seen.Reachable program m ∧ seen.Visible g .vector c.source (c.first + x) (m.memory g c.target (c.last + x)) := by
  have here := good c (by simp)
  rw [show copies (before ++ c :: after) = copies before ++ (c.code ++ copies after) by simp [copies], List.map_append, List.map_append]
  refine (copies_kept fun c' member => good c' (by simp [member])).append fun m₁ reach₁ _ => ?_
  refine (copied_expected Group waves program g i own m₁ c here.1 here.2).append fun m₂ reach₂ done => ?_
  refine (copies_kept fun c' member => good c' (by simp [member])).weaken fun m₃ reach₃ kept => ?_
  obtain ⟨seen, first, second, value⟩ := done.1 (x / 4) (by omega) (x % 4) (by omega)
  rw [show c.first + 4 * (x / 4) + x % 4 = c.first + x by omega, show c.last + 4 * (x / 4) + x % 4 = c.last + x by omega] at value
  refine ⟨seen, reach₁.trans first, second.trans reach₃, ?_⟩
  rw [kept _ _ (here.2 _ (by omega) (by omega)) last]
  exact value

theorem copies_plain (list : List Copy) : ∀ instr ∈ (copies list).map Prod.fst, instr.Plain := by
  have moves {space : Space} (r : Regs) (next : Nat) :
      (match (Instr.load 1 12 (tileAddress space)).effect r next with | .regs _ next' => next' = next | .memory .. | .wait .. => True | _ => False) ∧
      match (Instr.store 1 12 (tileAddress space)).effect r next with | .regs _ next' => next' = next | .memory .. | .wait .. => True | _ => False := by
    cases space with
    | lds =>
      obtain ⟨location, located, -, queued, -⟩ := lds_place r 10
      simp only [tileAddress, Instr.effect, located, Location.issue, queued, and_self]
    | global =>
      obtain ⟨location, located, -, queued, -⟩ := located_place r 10 _ 0 rfl
      simp only [tileAddress, Instr.effect, located, Location.issue, queued, and_self]
  intro instr member
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨c, -, inside⟩ := List.mem_flatMap.mp inside
  simp only [Copy.code, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with (((((rfl | rfl | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl | rfl) <;>
    first | exact fun _ _ => rfl | exact fun _ _ => trivial | exact fun r next => (moves r next).1 | exact fun r next => (moves r next).2

/-! ### The instructions of an action -/

/-- The instruction neither jumps nor ends the wave nor stops it. -/
def Onward (instr : Instr) : Prop := ∀ (r : Regs) (next : Nat), match instr.effect r next with
  | .regs _ next' => next' = next
  | .barrier | .exit => False
  | _ => True

theorem onward_issue {w w' : Wave} {instr : Instr} {size : Nat} (fetch : program w.pc = some (instr, size)) (onward : Onward instr)
    (issue : Machine.Issue program w w') : w'.status = .running ∧ w'.pc = w.pc + size := by
  have falls := onward w.regs (w.pc + size)
  cases issue with
  | regs running fetch' effect => cases fetch.symm.trans fetch'; rw [effect] at falls; exact ⟨running, falls⟩
  | memory running fetch' effect =>
    cases fetch.symm.trans fetch'
    rename_i queue op
    exact ⟨by cases queue <;> exact running, rfl⟩
  | wait running fetch' effect => cases fetch.symm.trans fetch'; exact ⟨running, rfl⟩
  | barrier _ fetch' effect | exit _ fetch' effect => cases fetch.symm.trans fetch'; rw [effect] at falls; exact falls.elim

theorem exit_issue {w w' : Wave} {size : Nat} (fetch : program w.pc = some (.endpgm, size)) (issue : Machine.Issue program w w') : w' = { w with status := .done } := by
  cases issue with
  | exit => rfl
  | regs _ fetch' effect | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect => cases fetch.symm.trans fetch'; cases effect

/-- No operation begins. -/
def Silent (instr : Instr) : Prop := ∀ (r : Regs) (next : Nat) queue op, instr.effect r next ≠ .memory queue op

theorem silent_issue {w w' : Wave} {instr : Instr} {size : Nat} (fetch : program w.pc = some (instr, size)) (silent : Silent instr)
    (issue : Machine.Issue program w w') : w'.outstanding = w.outstanding := by
  cases issue with
  | memory _ fetch' effect => cases fetch.symm.trans fetch'; exact absurd effect (silent _ _ _ _)
  | _ => rfl

theorem act_issue {C : Counters Group} {a : Act} {p off : Nat} {w w' : Wave} (laid : Lays program p (a.code C))
    (place : off ∈ [0, 2, 4, 6, 8, 9, 10, 12, 13, 14]) (inside : off < size (a.code C)) (pc : w.pc = p + off) (issue : Machine.Issue program w w') :
    w'.status = .running ∧ p ≤ w'.pc ∧ w'.pc ≤ p + size (a.code C) ∧ (8 ≤ off → w'.outstanding = w.outstanding) := by
  have get {n : Nat} {entry : Instr × Nat} (h : (a.code C)[n]? = some entry) (here : (((a.code C).take n).map (·.2)).sum = off) :
      program w.pc = some entry := by rw [pc, ← here]; exact laid.fetch n h
  have go {n : Nat} {entry : Instr × Nat} (h : (a.code C)[n]? = some entry) (here : (((a.code C).take n).map (·.2)).sum = off)
      (onward : Onward entry.1) (silent : 8 ≤ off → Silent entry.1) (fit : off + entry.2 ≤ size (a.code C)) :
      w'.status = .running ∧ p ≤ w'.pc ∧ w'.pc ≤ p + size (a.code C) ∧ (8 ≤ off → w'.outstanding = w.outstanding) := by
    obtain ⟨running, next⟩ := onward_issue (get h here) onward issue
    exact ⟨running, by omega, by omega, fun late => silent_issue (get h here) (silent late) issue⟩
  have waits : Onward waitAll ∧ Silent waitAll := ⟨fun _ _ => trivial, fun _ _ _ _ => nofun⟩
  have atomic (op : AtomicOp) (dst : Option Nat) (address : Address) : Onward (.atomic op dst address 2 0) := fun r next => by
    simp only [Instr.effect]
    cases r.locate address with
    | none => trivial
    | some location => cases h : location.queue <;> simp [Location.issue, h]
  have reads : Onward (.readfirstlane 2 4) ∧ Silent (.readfirstlane 2 4) := by
    constructor
    · intro r next; simp [Instr.effect]
    · intro r next queue op; simp [Instr.effect]
  have whole := act_size (C := C) a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases a <;> exact go (n := 0) rfl rfl (fun _ _ => rfl) (by omega) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 1) rfl rfl (fun _ _ => rfl) (by omega) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 2) rfl rfl (fun _ _ => rfl) (by omega) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 3) rfl rfl (atomic _ _ _) (by omega) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 4) rfl rfl waits.1 (fun _ => waits.2) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 5) rfl rfl reads.1 (fun _ => reads.2) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 6) rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => nofun) (Nat.le_of_ble_eq_true rfl)
  · cases a <;> exact go (n := 7) rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => nofun) (Nat.le_of_ble_eq_true rfl)
  · cases a
    · exact absurd inside (Nat.not_lt_of_le (Nat.le_of_ble_eq_true rfl))
    all_goals exact go (n := 8) rfl rfl (fun _ _ => rfl) (fun _ _ _ _ _ => nofun) (Nat.le_of_ble_eq_true rfl)
  · have branch (fetch : program w.pc = some (.cbranch .scc0 (-9), 1)) (size15 : size (a.code C) = 15) :
        w'.status = .running ∧ p ≤ w'.pc ∧ w'.pc ≤ p + size (a.code C) ∧ (8 ≤ 14 → w'.outstanding = w.outstanding) := by
      rw [size15]
      cases issue with
      | regs running fetch' effect =>
        cases fetch.symm.trans fetch'
        simp only [Instr.effect, Effect.regs.injEq] at effect
        obtain ⟨-, effect⟩ := effect
        refine ⟨running, ?_, ?_, fun _ => rfl⟩ <;> simp only <;> rw [← effect] <;> split <;> omega
      | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect | exit _ fetch' effect =>
        cases fetch.symm.trans fetch'; cases effect
    cases a
    · exact absurd inside (Nat.not_lt_of_le (Nat.le_of_ble_eq_true rfl))
    · exact branch (get (n := 9) rfl rfl) whole
    · exact branch (get (n := 9) rfl rfl) whole

/-! ### The places of the code -/

theorem lays_from {C : Counters Group} {work : Nat → List (Instr × Nat)} {prog : List Act} {first : Nat} (laid : Lays program first (workCode C work 0 prog)) :
    ∀ k ≤ prog.length, Lays program (workAt C work prog first k) (workCode C work k (prog.drop k))
  | 0, _ => by simpa [workAt] using laid
  | k + 1, small => by
    have before := lays_from laid k (Nat.le_of_succ_le small)
    have act : prog[k]? = some prog[k] := List.getElem?_eq_getElem small
    rw [List.drop_eq_getElem_cons small, workCode, List.append_assoc] at before
    rw [workAt_succ act, actAt]
    exact before.tail.tail

theorem lays_work {C : Counters Group} {work : Nat → List (Instr × Nat)} {prog : List Act} {first k : Nat} (laid : Lays program first (workCode C work 0 prog))
    (small : k ≤ prog.length) : ∃ rest, Lays program (workAt C work prog first k) (work k ++ rest) := by
  have := lays_from laid k small
  cases rest : prog.drop k with
  | nil => rw [rest] at this; exact ⟨_, this⟩
  | cons a acts => rw [rest, workCode, List.append_assoc] at this; exact ⟨_, this⟩

theorem lays_act {C : Counters Group} {work : Nat → List (Instr × Nat)} {prog : List Act} {first k : Nat} (laid : Lays program first (workCode C work 0 prog))
    (small : k < prog.length) : Lays program (actAt C work prog first k) (prog[k].code C) := by
  have := lays_from laid k small.le
  rw [List.drop_eq_getElem_cons small, workCode, List.append_assoc] at this
  exact Unroll.lays_head this.tail

theorem lays_end {C : Counters Group} {work : Nat → List (Instr × Nat)} {prog : List Act} {first : Nat} (laid : Lays program first (workCode C work 0 prog)) :
    program (actAt C work prog first prog.length) = some (.endpgm, 1) := by
  have := lays_from laid _ le_rfl
  rw [List.drop_length, workCode] at this
  exact this.tail.1

theorem placed_of_lays_head : ∀ {code rest : List (Instr × Nat)} {pc : Nat}, Lays program pc (code ++ rest) →
    PlacedAt program pc (code.map Prod.fst) (pc + size code)
  | [], _, pc, _ => .nil pc
  | (instr, words) :: code, _, pc, laid => by
    refine .cons laid.1 ?_
    have := placed_of_lays_head laid.2
    rwa [show pc + size ((instr, words) :: code) = pc + words + size code from by simp only [size, List.map_cons, List.sum_cons]; omega]

/-- What a step does to one wave. -/
theorem wave_step {m m' : Machine Group waves} (step : m.Step program m') : m'.wave g i = m.wave g i ∨ Machine.Issue program (m.wave g i) (m'.wave g i) ∨
    ((m.wave g i).outstanding ≠ [] ∧ (m'.wave g i).pc = (m.wave g i).pc ∧ (m'.wave g i).status = (m.wave g i).status) ∨ (m.wave g i).status = .barrier := by
  have done {h j op rest result} (pc : rest.pc = (m.wave h j).pc) (status : rest.status = (m.wave h j).status) (busy : (m.wave h j).outstanding ≠ []) :
      (m.complete h j op rest result).wave g i = m.wave g i ∨ Machine.Issue program (m.wave g i) ((m.complete h j op rest result).wave g i) ∨
      ((m.wave g i).outstanding ≠ [] ∧ ((m.complete h j op rest result).wave g i).pc = (m.wave g i).pc ∧
        ((m.complete h j op rest result).wave g i).status = (m.wave g i).status) ∨ (m.wave g i).status = .barrier := by
    by_cases here : (g, i) = (h, j)
    · cases here
      refine .inr (.inr (.inl ⟨busy, ?_, ?_⟩)) <;> rw [Machine.complete_self]
      · exact pc
      · exact status
    · exact .inl (Machine.complete_other _ _ _ _ here)
  cases step with
  | @issue h j w issue =>
    by_cases here : (g, i) = (h, j)
    · cases here; rw [Machine.setWave_self]; exact .inr (.inl issue)
    · exact .inl (Machine.setWave_other m w here)
  | completeVm h j head => exact done rfl rfl (by simp [Wave.outstanding, head])
  | completeLgkm h j split | completeFlat h j split => exact done rfl rfl (by simp [Wave.outstanding, split])
  | release h =>
    by_cases waits : (m.wave g i).status = .barrier
    · exact .inr (.inr (.inr waits))
    · left
      by_cases here : g = h
      · subst here
        simp [Machine.openBarrier, waits]
      · simp [Machine.openBarrier, Function.update_of_ne here]

theorem wave_trace {run : Nat → Machine Group waves} (steps : Machine.Trace program run) (n : Nat) :
    (run (n + 1)).wave g i = (run n).wave g i ∨ Machine.Issue program ((run n).wave g i) ((run (n + 1)).wave g i) ∨
    (((run n).wave g i).outstanding ≠ [] ∧ ((run (n + 1)).wave g i).pc = ((run n).wave g i).pc ∧
      ((run (n + 1)).wave g i).status = ((run n).wave g i).status) ∨ ((run n).wave g i).status = .barrier :=
  (steps n).elim (fun same => .inl (by rw [same])) wave_step

/-! ### Following one wave -/

/-- `pos n` is the number of actions that the wave has done at step `n`. -/
structure Walk (program : Program) (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (C : Counters Group) (work : Nat → List (Instr × Nat))
    (prog : List Act) (first : Nat) (pos : Nat → Nat) : Prop where
  steps : Machine.Trace program run
  laid : Lays program first (workCode C work 0 prog)
  stands : ∀ n, Stands C work prog first (pos n) ((run n).wave g i)
  begins : pos 0 = 0 ∧ ((run 0).wave g i).pc = first ∧ ((run 0).wave g i).status = .running ∧ ((run 0).wave g i).outstanding = []
  most : ∀ n, pos n ≤ prog.length
  next : ∀ n, pos (n + 1) = pos n ∨ pos (n + 1) = pos n + 1
  /-- An action is done when an operation completes. -/
  moves : ∀ n, pos (n + 1) ≠ pos n → ((run n).wave g i).outstanding ≠ [] ∧ ((run (n + 1)).wave g i).pc = ((run n).wave g i).pc ∧
    ((run (n + 1)).wave g i).status = ((run n).wave g i).status

namespace Walk

variable {run : Nat → Machine Group waves} {C : Counters Group} {work : Nat → List (Instr × Nat)} {prog : List Act} {first : Nat} {pos : Nat → Nat}

theorem mono (T : Walk program run g i C work prog first pos) : Monotone pos := monotone_nat_of_le_succ fun n => by rcases T.next n with h | h <;> omega

theorem act_short (T : Walk program run g i C work prog first pos) {k : Nat} (small : k < prog.length) :
    actAt C work prog first k + 13 ≤ workAt C work prog first (k + 1) := by
  rw [workAt_succ (List.getElem?_eq_getElem small), act_size]; split <;> omega

/-- The step in which the wave does action `k`. -/
theorem crosses (T : Walk program run g i C work prog first pos) {n : Nat} (moved : pos (n + 1) ≠ pos n) :
    pos n < prog.length ∧ ((run n).wave g i).status = .running ∧ ((run n).wave g i).pc = actAt C work prog first (pos n) + 8 := by
  have next : pos (n + 1) = pos n + 1 := (T.next n).resolve_left moved
  have small : pos n < prog.length := by have := T.most (n + 1); omega
  obtain ⟨busy, pc, status⟩ := T.moves n moved
  have after := T.stands (n + 1)
  have short := T.act_short small
  refine ⟨small, ?_⟩
  cases T.stands n with
  | within running _ _ _ sent => exact ⟨running, sent busy⟩
  | behind _ _ _ _ idle => exact absurd idle busy
  | ended _ idle => exact absurd idle busy
  | before running _ low high =>
    rw [next] at after
    cases after with
    | before _ _ low' => rw [pc] at low'; omega
    | within _ _ place => obtain ⟨off, -, place⟩ := place
                          rw [pc, actAt] at place; omega
    | behind j same _ _ _ place => obtain rfl : pos n = j := by omega
                                   obtain ⟨off, member, place⟩ := place
                                   simp at member
                                   rw [pc] at place; omega
    | ended done => rw [status, running] at done; cases done

/-- While action `k` is not done, the wave does not go back into its work. -/
theorem stays (T : Walk program run g i C work prog first pos) {n : Nat} (past : actAt C work prog first (pos n) ≤ ((run n).wave g i).pc)
    (same : pos (n + 1) = pos n) : actAt C work prog first (pos n) ≤ ((run (n + 1)).wave g i).pc := by
  rcases wave_trace (g := g) (i := i) T.steps n with still | issue | ⟨-, pc, -⟩ | waits
  · rw [still]; exact past
  · have running := issue.running
    by_cases small : pos n < prog.length
    · have short := T.act_short small
      have laid := lays_act T.laid small
      have at_ : ∃ off ∈ [0, 2, 4, 6, 8, 9, 10, 12, 13, 14], ((run n).wave g i).pc = actAt C work prog first (pos n) + off := by
        cases T.stands n with
        | before _ _ _ high => exact ⟨0, by simp, by omega⟩
        | within _ _ place => obtain ⟨off, member, place⟩ := place; exact ⟨off, List.mem_cons_of_mem _ member, place⟩
        | behind j same _ _ _ _ high => rw [actAt] at past; omega
        | ended done => rw [running] at done; cases done
      obtain ⟨off, member, place⟩ := at_
      have inside : off < size (prog[pos n].code C) := by
        have := workAt_succ (C := C) (work := work) (first := first) (List.getElem?_eq_getElem small)
        cases T.stands n with
        | before _ _ _ high => rw [act_size]; split <;> omega
        | within _ _ _ high => omega
        | behind j same _ _ _ _ high => rw [actAt] at past; omega
        | ended done => rw [running] at done; cases done
      exact (act_issue laid member inside place issue).2.1
    · have all : pos n = prog.length := le_antisymm (T.most n) (Nat.le_of_not_lt small)
      have here : ((run n).wave g i).pc = actAt C work prog first prog.length := by
        cases T.stands n with
        | before _ _ _ high => rw [all] at past high; omega
        | within _ small' => exact absurd small' small
        | behind j same _ _ _ _ high => rw [actAt] at past; omega
        | ended done => rw [running] at done; cases done
      rw [exit_issue (by rw [here]; exact lays_end T.laid) issue]
      exact past
  · rw [pc]; exact past
  · cases T.stands n with
    | before running | within running | ended running => rw [running] at waits; cases waits
    | behind _ _ running => rw [running] at waits; cases waits

theorem stays_until (T : Walk program run g i C work prog first pos) {n later : Nat} (past : actAt C work prog first (pos n) ≤ ((run n).wave g i).pc)
    (after : n ≤ later) (same : pos later = pos n) : actAt C work prog first (pos n) ≤ ((run later).wave g i).pc := by
  induction later, after using Nat.le_induction with
  | base => exact past
  | succ later after ih =>
    have here : pos later = pos n := by have := T.mono after; have := T.mono (show later ≤ later + 1 by omega); omega
    have := T.stays (here ▸ ih here) (same.trans here.symm)
    rwa [here] at this

/-- When a wave is behind the start of its work, it has stood there with nothing outstanding. -/
theorem enters (T : Walk program run g i C work prog first pos) {n : Nat} (past : workAt C work prog first (pos n) ≤ ((run n).wave g i).pc) :
    ∃ from' ≤ n, pos from' = pos n ∧ Rests g i (workAt C work prog first (pos n)) (run from') := by
  classical
  have known : ∃ from', pos from' = pos n ∧ workAt C work prog first (pos n) ≤ ((run from').wave g i).pc := ⟨n, rfl, past⟩
  obtain ⟨same, here⟩ := Nat.find_spec known
  have least : ∀ j < Nat.find known, ¬(pos j = pos n ∧ workAt C work prog first (pos n) ≤ ((run j).wave g i).pc) := fun j => Nat.find_min known
  refine ⟨Nat.find known, Nat.find_min' known ⟨rfl, past⟩, same, ?_⟩
  generalize Nat.find known = from' at same here least
  cases from' with
  | zero =>
    obtain ⟨zero, pc, running, idle⟩ := T.begins
    refine ⟨running, ?_, idle⟩
    rw [pc, ← same, zero]; simp [workAt]
  | succ j =>
    by_cases moved : pos (j + 1) = pos j
    · have before := least j (Nat.lt_succ_self j)
      have same' : pos j = pos n := moved.symm.trans same
      have low : ((run j).wave g i).pc < workAt C work prog first (pos n) := by
        by_contra high; exact before ⟨same', Nat.le_of_not_lt high⟩
      cases T.stands j with
      | before _ _ low' => rw [same'] at low'; omega
      | within _ _ place => obtain ⟨off, -, place⟩ := place; rw [same', actAt] at place; omega
      | ended done _ all =>
        have top : pos j = prog.length := le_antisymm (T.most j) all
        rcases wave_trace (g := g) (i := i) T.steps j with still | issue | ⟨-, pc, -⟩ | waits
        · rw [still] at here; omega
        · rw [issue.running] at done; cases done
        · rw [pc] at here; omega
        · rw [done] at waits; cases waits
      | behind j' next running small idle place high =>
        rcases wave_trace (g := g) (i := i) T.steps j with still | issue | ⟨-, pc, -⟩ | waits
        · rw [still] at here; omega
        · obtain ⟨off, member, place⟩ := place
          have whole := workAt_succ (C := C) (work := work) (first := first) (List.getElem?_eq_getElem small)
          rw [next] at high
          have late : 8 ≤ off := by simp at member; omega
          obtain ⟨running', -, high', quiet⟩ := act_issue (lays_act T.laid small) (by simp at member ⊢; omega) (by omega) place issue
          refine ⟨running', ?_, (quiet late).trans idle⟩
          rw [← same', next] at here ⊢
          omega
        · rw [pc] at here; omega
        · rw [running] at waits; cases waits
    · obtain ⟨small, running, pc⟩ := T.crosses moved
      obtain ⟨-, pc', -⟩ := T.moves j moved
      have next := (T.next j).resolve_left moved
      have := T.act_short small
      rw [pc', pc, ← same, next] at here
      omega

/-- When the work before action `pos n` is done at step `n`, the wave has stood behind it, and then each byte of the copies was in its place. `own` has what
nobody else writes meanwhile. -/
theorem lands (T : Walk program run g i C work prog first pos) {n : Nat} (past : actAt C work prog first (pos n) < ((run n).wave g i).pc ∨
    ((run n).wave g i).status = .done) (low : workAt C work prog first (pos n) ≤ ((run n).wave g i).pc) {before after : List Copy} {c : Copy} (copies_ : work (pos n) = copies (before ++ c :: after))
    {own : Space → Nat → Prop} (good : ∀ c' ∈ before ++ c :: after, c'.Fits ∧ ∀ byte, c'.last ≤ byte → byte < c'.last + 256 → own c'.target byte)
    {x : Nat} (small : x < 256) (last : ∀ c' ∈ after, ¬c'.Target c.target (c.last + x)) (fresh : ∀ m, Fresh own g (run m))
    (same : ∀ m, pos m = pos n → (run (m + 1)).wave g i = (run m).wave g i → OwnSame own g (run m) (run (m + 1))) :
    ∃ from' m, from' ≤ m ∧ m ≤ n ∧ pos from' = pos n ∧ pos m = pos n ∧ ((run from').wave g i).pc = workAt C work prog first (pos n) ∧ ((run m).wave g i).pc = actAt C work prog first (pos n) ∧
      ∃ seen : Machine Group waves, (run from').Reachable program seen ∧ seen.Reachable program (run m) ∧
        seen.Visible g .vector c.source (c.first + x) ((run m).memory g c.target (c.last + x)) := by
  obtain ⟨from', early, same', rests⟩ := T.enters low
  let run' (k : Nat) := run (min k n)
  have steps : Machine.Trace program run' := fun k => by
    by_cases inside : k < n
    · have one : min (k + 1) n = k + 1 := by omega
      have two : min k n = k := by omega
      simp only [run', one, two]; exact T.steps k
    · left; simp only [run']; congr 1; omega
  have at_ {k : Nat} (inside : k ≤ n) : run' k = run k := by simp only [run', Nat.min_eq_left inside]
  obtain ⟨rest, laid⟩ := lays_work T.laid (T.most n)
  have placed := placed_of_lays_head laid
  rw [copies_] at placed
  have steady : ∀ k, from' ≤ k → (run' (k + 1)).wave g i = (run' k).wave g i → OwnSame own g (run' k) (run' (k + 1)) := fun k late => by
    by_cases inside : k < n
    · rw [at_ inside.le, at_ inside]
      exact same k (le_antisymm (T.mono inside.le) (same' ▸ T.mono late))
    · have : run' (k + 1) = run' k := by simp only [run']; congr 1; omega
      rw [this]; exact fun _ => .refl _
  have performs := copies_arrive (program := program) (g := g) (i := i) (start := run from') good small last
  rw [← at_ early] at performs rests
  have goes := performs.goes (ends := True) (copies_plain _) steps steady placed rests (by rw [at_ early]; exact fresh _)
  rw [at_ early] at rests
  rcases goes.safe n early with ⟨m, late, soon, there, mid, first', second, wave, kept, seen, one, two, value⟩ | ⟨running, pc⟩
  · rw [at_ early] at first' one
    rw [at_ soon] at there second wave kept
    have stop : ((run m).wave g i).pc = actAt C work prog first (pos n) := by rw [there.pc, actAt, copies_]
    have lastPos : pos m = pos n := le_antisymm (T.mono soon) (same' ▸ T.mono late)
    refine ⟨from', m, late, soon, same', lastPos, rests.pc, stop, seen, one, two.trans second, ?_⟩
    rw [(kept _ _ ((good c (by simp)).2 _ (by omega) (by omega))).1]
    exact value
  · rw [at_ le_rfl] at running pc
    rcases past with past | done
    · rw [actAt, copies_] at past; omega
    · rw [running] at done; cases done

end Walk

end AMDGPU.Pipeline
