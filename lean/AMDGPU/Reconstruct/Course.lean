import AMDGPU.Reconstruct.WordCodeSpec
import AMDGPU.Reconstruct.OneLane

/-! Pieces of code in one execution, with what holds while the wave is inside them. `Goes` says where the wave is. `Course` also says that
`during` holds at each step until the goal, so that other waves can be told what the memory of this wave holds at that time. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves}

/-- An address before the end of a piece of code. -/
def Below (program : Program) (pc high : Nat) : Prop := pc ≤ high ∧ (Positive program → pc < high)

theorem Below.mono {pc high high' : Nat} (below : Below program pc high) (more : high ≤ high') : Below program pc high' :=
  ⟨below.1.trans more, fun positive => (below.2 positive).trans_le more⟩

theorem below_end {pc size : Nat} {instr : Instr} (fetch : program pc = some (instr, size)) : Below program pc (pc + size) :=
  ⟨Nat.le_add_right .., fun positive => Nat.lt_add_of_pos_right (positive _ _ fetch)⟩

/-- The wave runs at an address before `high`, and `during` holds, until `goal` holds at some step. In a fair run that step comes if `ends`
holds. -/
structure Course (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (from' high : Nat) (during : Nat → Prop)
    (ends : Prop) (goal : Nat → Prop) : Prop where
  safe : ∀ n, from' ≤ n → (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k) ∨ (((run n).wave g i).status = .running ∧ Below program ((run n).wave g i).pc high) ∧ during n
  fair : Machine.Fair program run → ends → ∃ k, from' ≤ k ∧ goal k

/-- Nobody else writes the bytes of `own` from step `k` on, as long as `live` holds: they stay in every step in which the wave stays. -/
def Alone (live : Nat → Prop) (own : Space → Nat → Prop) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (k : Nat) : Prop :=
  ∀ j, k ≤ j → (run (j + 1)).wave g i = (run j).wave g i → live j → OwnSame own g (run j) (run (j + 1))

theorem Alone.later {k k' : Nat} (alone : Alone live own g i run k) (after : k ≤ k') : Alone live own g i run k' :=
  fun j from_ => alone j (after.trans from_)

theorem OwnSame.self (m : Machine Group waves) : OwnSame own g m m := .refl m

theorem same_memory {m m' : Machine Group waves} (lds : m'.lds = m.lds) (global : m'.global = m.global ∧ ∀ byte, m.Private g byte → m'.Private g byte) :
    OwnSame own g m m' := fun space byte _ => by
  refine ⟨?_, fun _ => global.2 byte⟩
  cases space
  · exact congrFun global.1 byte
  · exact congrFun (congrFun lds g) byte

/-- `live` holds from step `a` until just before step `b`. -/
def Lives (live : Nat → Prop) (a b : Nat) : Prop := ∀ q, a ≤ q → q < b → live q

theorem Lives.part {a b a' b' : Nat} (lives : Lives live a b) (low : a ≤ a') (high : b' ≤ b) : Lives live a' b' :=
  fun q from_ before => lives q (low.trans from_) (before.trans_le high)

/-- The bytes of `own` are at each step from `a` to `b` what they are at step `a`, as long as `live` holds. -/
structure Stay (live : Nat → Prop) (own : Space → Nat → Prop) (g : Group) (run : Nat → Machine Group waves) (a b : Nat) : Prop where
  le : a ≤ b
  all : ∀ j, a ≤ j → j ≤ b → Lives live a j → OwnSame own g (run a) (run j)

theorem Stay.self (a : Nat) : Stay live own g run a a := ⟨le_rfl, fun j after before _ => by
  cases Nat.le_antisymm after before
  exact .self _⟩

theorem Stay.next {a b : Nat} (stay : Stay live own g run a b) (same : live b → OwnSame own g (run b) (run (b + 1))) :
    Stay live own g run a (b + 1) :=
  ⟨by have := stay.le; omega, fun j after before lives => by
    rcases Nat.lt_or_ge b j with last | early
    · cases (by omega : j = b + 1)
      exact (stay.all b stay.le le_rfl fun q low high => lives q low (by omega)).trans (same (lives b stay.le last))
    · exact stay.all j after early lives⟩

theorem Stay.trans {a b c : Nat} (first : Stay live own g run a b) (second : Stay live own g run b c) : Stay live own g run a c :=
  ⟨first.le.trans second.le, fun j after before lives => by
    rcases Nat.lt_or_ge b j with last | early
    · exact (first.all b first.le le_rfl fun q low high => lives q low (by omega)).trans
        (second.all j (by omega) before fun q low high => lives q (by have := first.le; omega) high)
    · exact first.all j after early lives⟩

theorem Stay.fewer {own' : Space → Nat → Prop} {a b : Nat} (stay : Stay live own g run a b) (fewer : ∀ space byte, own' space byte → own space byte) :
    Stay live own' g run a b := ⟨stay.le, fun j after before lives space byte inside => stay.all j after before lives space byte (fewer space byte inside)⟩

theorem Stay.read {space : Space} {place a b : Nat} (stay : Stay live own g run a b) (owns : Owns own space place) {j : Nat} (after : a ≤ j)
    (before : j ≤ b) (lives : Lives live a j) : ((run j).memory g space).read place = ((run a).memory g space).read place :=
  same_read (stay.all j after before lives) owns

theorem Course.goes {from' high : Nat} {during goal : Nat → Prop} {ends : Prop} (course : Course program g i run from' high during ends goal) :
    Goes program g i run from' high ends goal :=
  ⟨fun n later => (course.safe n later).imp_right fun inside => ⟨inside.1.1, inside.1.2.1⟩, course.fair⟩

/-- Up to step `n` the wave is inside, or there is a first step with the goal. -/
theorem Course.first {from' high : Nat} {during goal : Nat → Prop} {ends : Prop} (course : Course program g i run from' high during ends goal) (n : Nat)
    (after : from' ≤ n) :
    let inside (j : Nat) : Prop := (((run j).wave g i).status = .running ∧ Below program ((run j).wave g i).pc high) ∧ during j
    (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k ∧ ∀ j, from' ≤ j → j < k → inside j) ∨ ∀ j, from' ≤ j → j ≤ n → inside j := by
  classical
  intro inside
  by_cases some_ : ∃ k, from' ≤ k ∧ k ≤ n ∧ goal k
  · obtain ⟨low, high', holds⟩ := Nat.find_spec some_
    refine .inl ⟨Nat.find some_, low, high', holds, fun j from_ before => ?_⟩
    exact (course.safe j from_).resolve_left fun ⟨k, low', before', holds'⟩ =>
      Nat.find_min some_ (before'.trans_lt before) ⟨low', by omega, holds'⟩
  · exact .inr fun j from_ before => (course.safe j from_).resolve_left fun ⟨k, low', before', holds'⟩ => some_ ⟨k, low', before'.trans before, holds'⟩

/-- What holds as long as the wave has not been at the end holds until the first time that it is there. -/
theorem Course.strip {k stop : Nat} {during goal : Nat → Prop} {ends : Prop} (positive : Positive program)
    (course : Course program g i run k stop (fun m => Lives (NotYet g i run k stop) k m → during m) ((∀ q, k ≤ q → NotYet g i run k stop q) ∧ ends)
      fun m => Rests g i stop (run m) ∧ (Lives (NotYet g i run k stop) k m → goal m)) :
    Course program g i run k stop during ends fun m => Rests g i stop (run m) ∧ goal m := by
  have lives : ∀ m, (∀ j, k ≤ j → j < m → ((run j).wave g i).pc < stop) → Lives (NotYet g i run k stop) k m := fun m low q from_ before b after upto rests => by
    have := low b (by omega) (by omega)
    have := rests.pc
    omega
  constructor
  · intro n after
    rcases course.first n after with ⟨m, from_, before, holds, inside⟩ | inside
    · exact .inl ⟨m, from_, before, holds.1, holds.2 (lives m fun j low high => (inside j low high).1.2.2 positive)⟩
    · have here := inside n after le_rfl
      exact .inr ⟨here.1, here.2 (lives n fun j low high => (inside j low (by omega)).1.2.2 positive)⟩
  · intro fair done
    obtain ⟨n, after, rests⟩ : ∃ n, k ≤ n ∧ Rests g i stop (run n) := by
      by_cases never : ∀ q, k ≤ q → NotYet g i run k stop q
      · obtain ⟨n, after, holds⟩ := course.fair fair ⟨never, done⟩
        exact ⟨n, after, holds.1⟩
      · unfold NotYet at never
        push Not at never
        obtain ⟨_, _, b, after, _, rests⟩ := never
        exact ⟨b, after.le, rests⟩
    rcases course.first n after with ⟨m, from_, before, holds, inside⟩ | inside
    · exact ⟨m, from_, holds.1, holds.2 (lives m fun j low high => (inside j low high).1.2.2 positive)⟩
    · have := (inside n after le_rfl).1.2.2 positive
      have := rests.pc
      omega

theorem Course.append {from' high high' : Nat} {during goal between : Nat → Prop} {ends : Prop}
    (left : Course program g i run from' high during ends between) (more : high ≤ high')
    (right : ∀ k, from' ≤ k → between k → Course program g i run k high' during ends goal) :
    Course program g i run from' high' during ends goal := by
  refine ⟨fun n later => ?_, fun fair done => ?_⟩
  · rcases left.safe n later with ⟨k, after, before, holds⟩ | ⟨⟨running, low⟩, kept⟩
    · exact ((right k after holds).safe n before).imp_left fun ⟨k', after', before', holds'⟩ => ⟨k', after.trans after', before', holds'⟩
    · exact .inr ⟨⟨running, low.mono more⟩, kept⟩
  · obtain ⟨k, after, holds⟩ := left.fair fair done
    obtain ⟨k', after', holds'⟩ := (right k after holds).fair fair done
    exact ⟨k', after.trans after', holds'⟩

theorem Course.weaken {from' high high' : Nat} {during during' goal goal' : Nat → Prop} {ends ends' : Prop}
    (course : Course program g i run from' high during ends goal) (weaker : ∀ k, from' ≤ k → goal k → goal' k)
    (inside : ∀ k, from' ≤ k → during k → during' k) (more : ends' → ends := by exact id) (most : high ≤ high' := by exact le_rfl) :
    Course program g i run from' high' during' ends' goal' :=
  ⟨fun n later => (course.safe n later).imp (fun ⟨k, after, before, holds⟩ => ⟨k, after, before, weaker k after holds⟩) fun low =>
      ⟨⟨low.1.1, low.1.2.mono most⟩, inside n later low.2⟩,
    fun fair done => let ⟨k, after, holds⟩ := course.fair fair (more done); ⟨k, after, weaker k after holds⟩⟩

/-- A course from what holds at each step: `here` until the goal. -/
theorem Course.advance {from' high : Nat} {here during goal : Nat → Prop} {ends : Prop} (first : here from')
    (next : ∀ n, from' ≤ n → here n → here (n + 1) ∨ goal (n + 1))
    (low : ∀ n, from' ≤ n → here n → (((run n).wave g i).status = .running ∧ Below program ((run n).wave g i).pc high) ∧ during n)
    (fair : Machine.Fair program run → ends → ∃ k, from' ≤ k ∧ goal k) : Course program g i run from' high during ends goal := by
  refine ⟨fun n later => ?_, fair⟩
  suffices place : (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k) ∨ here n from place.imp_right (low n later)
  induction n, later using Nat.le_induction with
  | base => exact .inr first
  | succ n later step =>
    rcases step with ⟨k, after, before, holds⟩ | inside
    · exact .inl ⟨k, after, by omega, holds⟩
    · exact (next n later inside).symm.imp_left fun holds => ⟨n + 1, by omega, le_rfl, holds⟩

/-- The instruction leaves the wave only one way to go on. -/
theorem Course.issue {k pc size : Nat} {instr : Instr} {w w' : Wave} {ends : Prop} (steps : Machine.Trace program run)
    (alone : Alone live own g i run k) (fetch : program pc = some (instr, size)) (here : (run k).wave g i = w) (running : w.status = .running)
    (at_ : w.pc = pc) (idle : w.outstanding = []) (can : Machine.Issue program w w') (only : ∀ next, Machine.Issue program w next → next = w') :
    Course program g i run k (pc + size) (fun n => Stay live own g run k n) ends
      fun n => k < n ∧ (run n).wave g i = w' ∧ Stay live own g run k n := by
  have next : ∀ n, k ≤ n → (run n).wave g i = w ∧ Stay live own g run k n →
      ((run (n + 1)).wave g i = w ∧ Stay live own g run k (n + 1)) ∨
        k < n + 1 ∧ (run (n + 1)).wave g i = w' ∧ Stay live own g run k (n + 1) := by
    rintro n later ⟨same, kept⟩
    rcases wave_trace_memory (g := g) (i := i) steps n (by rw [same]; exact running) with still | ⟨issued, lds, global⟩ | ⟨agent, acts, serves⟩
    · exact .inl ⟨still.trans same, kept.next (alone n later still)⟩
    · rw [same] at issued
      exact .inr ⟨by omega, only _ issued, kept.next fun _ => same_memory lds global⟩
    · exact (idle_wave same idle acts serves).elim
  refine .advance (here := fun n => (run n).wave g i = w ∧ Stay live own g run k n) ⟨here, .self _⟩ next
    (fun n _ same => ⟨⟨by rw [same.1]; exact running, by rw [same.1, at_]; exact below_end fetch⟩, same.2⟩) fun fair _ => ?_
  obtain ⟨n, after, there⟩ := eventually fair (.issue g i) k (fun n => k ≤ n ∧ (run n).wave g i = w ∧ Stay live own g run k n)
    (fun n => k < n ∧ (run n).wave g i = w' ∧ Stay live own g run k n) ⟨le_rfl, here, .self _⟩
    (fun n _ same => (next n same.1 same.2).imp_left fun there => ⟨by have := same.1; omega, there⟩)
    (fun n _ same => ⟨_, w', by rw [same.2.1]; exact can, rfl⟩) fun n _ same acts => by
      rcases next n same.1 same.2 with ⟨still, _⟩ | there
      · obtain ⟨w'', issue, equal⟩ := acts
        rw [same.2.1] at issue
        refine ⟨by have := same.1; omega, ?_, same.2.2.next fun _ => ?_⟩
        · rw [equal, setWave_wave]
          exact only _ issue
        · rw [equal]
          exact issue_same _ _ _ _
      · exact there
  exact ⟨n, by omega, there⟩

/-- Code that writes only registers. -/
theorem Course.line {code : List Instr} {r r' : Regs} {ends : Prop} (line : Run code r r') (steps : Machine.Trace program run) :
    ∀ {k pc stop : Nat}, Alone live own g i run k → PlacedAt program pc code stop → Rests g i pc (run k) → ((run k).wave g i).regs = r →
      Course program g i run k stop (fun n => Stay live own g run k n) ends
        fun n => Rests g i stop (run n) ∧ ((run n).wave g i).regs = r' ∧ Stay live own g run k n := by
  induction line with
  | nil r =>
    intro k pc stop _ placed rests regs
    cases placed
    exact ⟨fun n later => .inl ⟨k, le_rfl, later, rests, regs, .self _⟩, fun _ _ => ⟨k, le_rfl, rests, regs, .self _⟩⟩
  | @cons instr code r r' writes effect _ ih =>
    intro k pc stop alone placed rests regs
    cases placed with
    | @cons _ _ size _ _ fetch rest =>
      have at_ := rests.pc
      have more := rest.rises
      refine Course.append (Course.issue steps alone fetch rfl rests.running rests.pc rests.idle
        (w' := { (run k).wave g i with regs := r.setAll writes, pc := pc + size })
        ?_ fun next issue => ?_) (by omega) fun k' after there => ?_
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
      · obtain ⟨-, same, kept⟩ := there
        refine (ih (alone.later after) rest ⟨?_, ?_, ?_⟩ ?_).weaken (fun n _ there => ⟨there.1, there.2.1, kept.trans there.2.2⟩)
          fun n _ there => kept.trans there
        all_goals rw [same]
        · exact rests.running
        · exact rests.idle

/-- The branch that closes a loop. -/
theorem Course.branch {k branch size : Nat} {offset : Int} {ends : Prop} (steps : Machine.Trace program run)
    (alone : Alone live own g i run k) (fetch : program branch = some (.cbranch .scc1 offset, size)) (rests : Rests g i branch (run k)) :
    Course program g i run k (branch + size) (fun n => Stay live own g run k n) ends fun n => k < n ∧
      Rests g i (if ((run k).wave g i).regs.scc then ((branch + size : Nat) + offset).toNat else branch + size) (run n) ∧
      ((run n).wave g i).regs = ((run k).wave g i).regs ∧ Stay live own g run k n := by
  let w := (run k).wave g i
  have fetch' : program w.pc = some (.cbranch .scc1 offset, size) := by rw [rests.pc]; exact fetch
  have effect : (Instr.cbranch .scc1 offset).effect w.regs (w.pc + size) =
      .regs [] (if w.regs.scc then ((branch + size : Nat) + offset).toNat else branch + size) := by
    rw [rests.pc]
    simp only [Instr.effect, Cond.eval]
    rfl
  refine (Course.issue (w := w) steps alone fetch rfl rests.running rests.pc rests.idle (.regs rests.running fetch' effect) fun next issue => ?_).weaken
    (fun n _ there => ?_) (fun _ _ kept => kept)
  · cases issue with
    | regs _ fetch'' effect' =>
      cases fetch'.symm.trans fetch''
      cases effect.symm.trans effect'
      rfl
    | memory _ fetch'' effect' | wait _ fetch'' effect' | barrier _ fetch'' effect' | exit _ fetch'' effect' =>
      cases fetch'.symm.trans fetch''
      cases effect.symm.trans effect'
  · obtain ⟨later, same, kept⟩ := there
    exact ⟨later, ⟨by rw [same]; exact rests.running, by rw [same], by rw [same]; exact rests.idle⟩, by rw [same]; rfl, kept⟩

/-- The operation took effect at step `t`, and the bytes of `own` stayed in every other step from `k` to `n`. -/
structure Took (live : Nat → Prop) (own : Space → Nat → Prop) (g : Group) (run : Nat → Machine Group waves) (k n t : Nat)
    (lands : Machine Group waves → Machine Group waves → Prop) : Prop where
  after : k < t
  before : t < n
  lands : lands (run t) (run (t + 1))
  first : Stay live own g run k t
  last : Stay live own g run (t + 1) n

/-- One memory operation and the wait for it. -/
theorem Course.memory {k pc stop : Nat} {instr : Instr} {queue : Queue} {op : Pending} {r : Regs} {ends : Prop}
    {lands : Machine Group waves → Machine Group waves → Prop} (steps : Machine.Trace program run) (alone : Alone live own g i run k)
    (placed : PlacedAt program pc [instr, waitAll] stop) (rests : Rests g i pc (run k)) (regs : ((run k).wave g i).regs = r)
    (effect : ∀ next, instr.effect r next = .memory queue op) (calm : op.spills = [])
    (effects : ∀ (t : Nat) (rest : Wave) (result : Completion), k ≤ t → (run t).Allows g op result → rest.regs = r →
      (run t).Step program ((run t).complete g i op rest result) → lands (run t) ((run t).complete g i op rest result)) :
    Course program g i run k stop (fun n => Stay live own g run k n ∨ ∃ t, Took live own g run k n t lands) ends fun n => Rests g i stop (run n) ∧
      ∃ t, Took live own g run k n t lands ∧ ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs := by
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
  refine Course.append ((Course.issue steps alone fetch rfl rests.running at_ rests.idle (w' := w') ?_ fun next issue => ?_).weaken
    (fun _ _ there => there) fun _ _ kept => .inl kept) (by omega) fun k₁ after there => ?_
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
  obtain ⟨later₁, there, kept₁⟩ := there
  -- After the issue the operation is outstanding, or it has taken effect at some step.
  let Waits (n : Nat) : Prop := (run n).wave g i = w' ∧ Stay live own g run k n
  let Done (stop n : Nat) : Prop := Rests g i stop (run n) ∧ ∃ t, Took live own g run k n t lands ∧
    ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs
  have next : ∀ n, k₁ ≤ n → Waits n ∨ Done (pc + size) n →
      (Waits (n + 1) ∨ Done (pc + size) (n + 1)) ∨ Done (pc + size + size') (n + 1) := by
    rintro n later (⟨here, kept⟩ | ⟨resting, t, took, regs₂⟩)
    · rcases wave_trace_memory (g := g) (i := i) steps n (by rw [here]; exact running') with still | ⟨issued, -, -⟩ | ⟨agent, acts, serves⟩
      · exact .inl (.inl ⟨still.trans here, kept.next (alone n (by omega) still)⟩)
      · rw [here] at issued
        have := (waitAll_issue (size := size') fetch' issued).1
        rw [pending] at this
        cases this
      · obtain ⟨before, op', after', rest, result, member, left, regs₁, status, pc', allowed, equal⟩ := serves_takes acts serves
        rw [here] at member regs₁ status pc'
        rw [pending] at member
        have alone' : before = [] ∧ op' = op ∧ after' = [] := by
          cases before with
          | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj member; exact ⟨rfl, rfl, rfl⟩
          | cons head tail => have := congrArg List.length member; simp at this
        obtain ⟨rfl, rfl, rfl⟩ := alone'
        have wave := complete_wave (run n) g i op' rest result
        rw [← equal] at wave
        have idle' : ((run (n + 1)).wave g i).outstanding = [] := by rw [wave]; exact left
        refine .inl (.inr ⟨⟨by rw [wave]; exact status.trans running', by rw [wave]; exact pc', idle'⟩, n, ⟨by omega, by omega, ?_, kept, .self _⟩, rfl⟩)
        rw [equal]
        exact effects n rest result (by omega) allowed (regs₁.trans regs') (equal ▸ serves_step acts serves)
    · rcases wave_trace_memory (g := g) (i := i) steps n resting.running with still | ⟨issued, lds, global⟩ | ⟨agent, acts, serves⟩
      · exact .inl (.inr ⟨⟨by rw [still]; exact resting.running, by rw [still]; exact resting.pc, by rw [still]; exact resting.idle⟩,
          t, ⟨took.after, by have := took.before; omega, took.lands, took.first, took.last.next (alone n (by omega) still)⟩, by rw [still]; exact regs₂⟩)
      · obtain ⟨-, equal⟩ := waitAll_issue (size := size') (by rw [resting.pc]; exact fetch') issued
        exact .inr ⟨⟨by rw [equal]; exact resting.running, by rw [equal, ← resting.pc], by rw [equal]; exact resting.idle⟩,
          t, ⟨took.after, by have := took.before; omega, took.lands, took.first, took.last.next fun _ => same_memory lds global⟩, by rw [equal]; exact regs₂⟩
      · exact (idle_wave rfl resting.idle acts serves).elim
  have course : Course program g i run k₁ (pc + size + size') (fun n => Stay live own g run k n ∨ ∃ t, Took live own g run k n t lands) False
      (Done (pc + size + size')) := by
    refine .advance (here := fun n => Waits n ∨ Done (pc + size) n) (.inl ⟨there, kept₁⟩) next (fun n _ here => ?_) fun _ never => never.elim
    rcases here with ⟨here, kept⟩ | ⟨resting, t, took, -⟩
    · exact ⟨⟨by rw [here]; exact running', by rw [here]; exact below_end fetch'⟩, .inl kept⟩
    · exact ⟨⟨resting.running, by rw [resting.pc]; exact below_end fetch'⟩, .inr ⟨t, took⟩⟩
  have place : ∀ n, k₁ ≤ n → (∃ k', k₁ ≤ k' ∧ k' ≤ n ∧ Done (pc + size + size') k') ∨ Waits n ∨ Done (pc + size) n := by
    intro n later
    induction n, later using Nat.le_induction with
    | base => exact .inr (.inl ⟨there, kept₁⟩)
    | succ n later step =>
      rcases step with ⟨k', after, before, holds⟩ | here
      · exact .inl ⟨k', after, by omega, holds⟩
      · exact (next n later here).symm.imp_left fun holds => ⟨n + 1, by omega, le_rfl, holds⟩
  refine ⟨course.safe, fun fair _ => ?_⟩
  obtain ⟨n, later, resting, -⟩ := (Comes.settle (k := k₁) (keep := fun _ => True) steps fetch' (by rw [there]; exact running')
    (by rw [there]) trivial fun _ _ _ _ _ => trivial).fair fair
  rcases place n later with ⟨k', after, -, holds⟩ | ⟨here, -⟩ | ⟨-, facts⟩
  · exact ⟨k', after, holds⟩
  · have := resting.idle
    rw [here, pending] at this
    cases this
  · exact ⟨n, later, resting, facts⟩

/-- An atomic operation of one lane. -/
theorem Course.atom {k pc stop : Nat} {space : Space} {lane : Fin 64} {place addr data compare : Nat} {op : AtomicOp} {dst : Option Nat}
    {ends : Prop} (steps : Machine.Trace program run) (alone : Alone live own g i run k)
    (placed : PlacedAt program pc [.atomic op dst (wordAddress space addr) data compare, waitAll] stop) (rests : Rests g i pc (run k))
    (one : ∀ other : Fin 64, ((run k).wave g i).regs.exec[other] = decide (other = lane))
    (here : wordPlace space ((run k).wave g i).regs addr lane = place) (clean : Clean run k space place) :
    let lands := Lands g i space place lane op dst (((run k).wave g i).regs.vgpr data)[lane]
      (AtomicOp.compared op ((run k).wave g i).regs compare lane) ((run k).wave g i).regs
    Course program g i run k stop (fun n => Stay live own g run k n ∨ ∃ t, Took live own g run k n t lands) ends fun n => Rests g i stop (run n) ∧
      ∃ t, Took live own g run k n t lands ∧ ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs := by
  obtain ⟨queue, pending, always, calm, lands⟩ := atom_lands Group waves (op := op) (dst := dst) (data := data) (compare := compare) one here
  exact Course.memory steps alone placed rests rfl always calm fun t rest result after allowed same _ =>
    lands (run t) g i rest result allowed same fun global b small => (clean global t after b small).current g

/-- The word is outside of `own`, so these bytes stay all the time. -/
theorem WordStep.same {space : Space} {place : Nat} {word : Word} {before after : Machine Group waves}
    (step : WordStep g space place word before after) (outside : ∀ byte, own space byte → byte < place ∨ place + 4 ≤ byte) :
    OwnSame own g before after := fun space' byte inside => by
  refine ⟨?_, fun _ => step.fresh byte⟩
  by_cases equal : space' = space
  · subst equal
    exact step.place.2 byte (outside byte inside)
  · exact congrFun (step.other space' equal) byte

theorem Course.apart {k pc stop : Nat} {space : Space} {lane : Fin 64} {place addr data compare : Nat} {op : AtomicOp} {dst : Option Nat}
    {ends : Prop} (steps : Machine.Trace program run) (alone : Alone live own g i run k)
    (placed : PlacedAt program pc [.atomic op dst (wordAddress space addr) data compare, waitAll] stop) (rests : Rests g i pc (run k))
    (one : ∀ other : Fin 64, ((run k).wave g i).regs.exec[other] = decide (other = lane))
    (here : wordPlace space ((run k).wave g i).regs addr lane = place) (outside : ∀ byte, own space byte → byte < place ∨ place + 4 ≤ byte)
    (clean : Clean run k space place) : Course program g i run k stop (fun n => Stay live own g run k n) ends fun n => Rests g i stop (run n) ∧
      Stay live own g run k n ∧ ∃ t, k < t ∧ t < n ∧ (run t).Step program (run (t + 1)) ∧ Stay live own g run k t ∧
        Lands g i space place lane op dst (((run k).wave g i).regs.vgpr data)[lane]
          (AtomicOp.compared op ((run k).wave g i).regs compare lane) ((run k).wave g i).regs (run t) (run (t + 1)) ∧
        ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs := by
  let lands (before after : Machine Group waves) : Prop := before.Step program after ∧ Lands g i space place lane op dst
    (((run k).wave g i).regs.vgpr data)[lane] (AtomicOp.compared op ((run k).wave g i).regs compare lane) ((run k).wave g i).regs before after
  have all : ∀ n t, Took live own g run k n t lands → Stay live own g run k n := fun n t took =>
    (took.first.next fun _ => took.lands.2.step.same outside).trans took.last
  obtain ⟨queue, pending, always, calm, effects⟩ := atom_lands Group waves (op := op) (dst := dst) (data := data) (compare := compare) one here
  have course := Course.memory (ends := ends) (lands := lands) steps alone placed rests rfl always calm fun t rest result after allowed same step =>
    ⟨step, effects (run t) g i rest result allowed same fun global b small => (clean global t after b small).current g⟩
  exact course.weaken
    (fun n _ there => let ⟨rests', t, took, regs⟩ := there
      ⟨rests', all n t took, t, took.after, took.before, took.lands.1, took.first, took.lands.2, regs⟩)
    fun n _ there => there.elim id fun ⟨t, took⟩ => all n t took

/-- A loop. Each turn ends the loop, or comes back to the top if it began before the time from which on `late` holds. -/
theorem Course.loop {from' high : Nat} {during state goal late : Nat → Prop}
    (turn : ∀ k, from' ≤ k → state k → Course program g i run k high during True fun n => k < n ∧ (goal n ∨ state n ∧ ¬late k)) (first : state from') :
    Course program g i run from' high during (∃ reached, ∀ k, reached ≤ k → late k) goal := by
  constructor
  · suffices all : ∀ left n k, from' ≤ k → state k → k ≤ n → n - k ≤ left → (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k) ∨
        (((run n).wave g i).status = .running ∧ Below program ((run n).wave g i).pc high) ∧ during n from fun n later => all _ n from' le_rfl first later le_rfl
    intro left
    induction left with
    | zero =>
      intro n k after here before few
      rcases (turn k after here).safe n before with ⟨k', _, before', later, _⟩ | running
      · omega
      · exact .inr running
    | succ left ih =>
      intro n k after here before few
      rcases (turn k after here).safe n before with ⟨k', _, before', later, holds | ⟨again, -⟩⟩ | running
      · exact .inl ⟨k', by omega, before', holds⟩
      · exact ih n k' (by omega) again before' (by omega)
      · exact .inr running
  · exact (Goes.loop (fun k after here => (turn k after here).goes) first).fair

end AMDGPU.Lowering.Rows
