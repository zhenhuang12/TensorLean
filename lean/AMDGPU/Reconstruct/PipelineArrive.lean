import AMDGPU.Reconstruct.HandOff
import AMDGPU.Reconstruct.PipelineTrack

/-! Values that a wave finds and leaves, in executions of waves that synchronize by counters. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows Model

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

/-! ### Places of the code -/

section Places

variable {C : Counters Group} {work : Nat → List (Instr × Nat)} {prog : List Act} {first : Nat}

theorem work_later {j k : Nat} (less : j < k) (most : k ≤ prog.length) : actAt C work prog first j + 13 ≤ workAt C work prog first k := by
  induction k, less using Nat.le_induction with
  | base =>
    have small : j < prog.length := most
    rw [workAt_succ (List.getElem?_eq_getElem small), act_size]; split <;> omega
  | succ k less ih =>
    have small : k < prog.length := most
    have before := ih small.le
    have inside : workAt C work prog first k ≤ actAt C work prog first k := Nat.le_add_right _ _
    rw [workAt_succ (List.getElem?_eq_getElem small)]; omega

/-- The program counter in the work before action `j` tells that `j` actions are done. -/
theorem Stands.in_work {j k : Nat} {w : Wave} (stands : Stands C work prog first k w) (running : w.status = .running) (most : j ≤ prog.length)
    (low : workAt C work prog first j ≤ w.pc) (high : w.pc ≤ actAt C work prog first j) : k = j := by
  have inside (k : Nat) : workAt C work prog first k ≤ actAt C work prog first k := Nat.le_add_right _ _
  cases stands with
  | before _ most' low' high' =>
    rcases Nat.lt_trichotomy k j with less | same | more
    · have := work_later (C := C) (work := work) (first := first) less most; omega
    · exact same
    · have := work_later (C := C) (work := work) (first := first) more most'; omega
  | within _ small place high' =>
    obtain ⟨off, member, place⟩ := place
    have positive : 0 < off := by simp at member; omega
    rcases Nat.lt_trichotomy k j with less | same | more
    · rcases (show k + 1 < j ∨ k + 1 = j by omega) with less' | rfl
      · have := work_later (C := C) (work := work) (first := first) less' most; have := inside (k + 1); omega
      · omega
    · exact same
    · have := work_later (C := C) (work := work) (first := first) more small.le; have := inside k; omega
  | behind i next _ small _ place high' =>
    subst next
    obtain ⟨off, member, place⟩ := place
    have positive : 0 < off := by simp at member; omega
    rcases Nat.lt_trichotomy (i + 1) j with less | same | more
    · have := work_later (C := C) (work := work) (first := first) less most; have := inside (i + 1); omega
    · exact same
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ more) with less' | rfl
      · have := work_later (C := C) (work := work) (first := first) less' small.le; have := inside i; omega
      · omega
  | ended done => rw [running] at done; cases done

/-- An operation that writes while the wave is behind its work is on the counter of its action. -/
theorem Stands.writes {k : Nat} {w : Wave} (stands : Stands C work prog first k w) (past : actAt C work prog first k ≤ w.pc) {op : Pending}
    (member : op ∈ w.outstanding) {space : Space} {byte : Nat} (writes : op.WritesAt space byte) : ∃ a, prog[k]? = some a ∧
      space = (if (C.home a.counter).isSome then .lds else .global) ∧ C.place a.counter ≤ byte ∧ byte < C.place a.counter + 4 := by
  cases stands with
  | before _ _ _ high over => rw [over (le_antisymm high past)] at member; cases member
  | within _ _ _ _ _ counter => exact counter op member space byte writes
  | behind _ _ _ _ idle => rw [idle] at member; cases member
  | ended _ idle => rw [idle] at member; cases member

theorem Stands.running {k : Nat} {w : Wave} (stands : Stands C work prog first k w) (small : k < prog.length) : w.status = .running := by
  cases stands with
  | before running | within running | behind _ _ running => exact running
  | ended _ _ all => omega

end Places

/-! ### Values that stay -/

/-- A byte that no operation writes in these steps. -/
theorem kept_trace {run : Nat → Machine Group waves} (steps : Machine.Trace program run) {g : Group} {space : Space} {byte first last : Nat} (after : first ≤ last)
    (quiet : ∀ n, first ≤ n → n < last → ∀ h w, (space = .lds → h = g) → ∀ op ∈ ((run n).wave h w).outstanding, ¬op.WritesAt space byte) :
    (run last).memory g space byte = (run first).memory g space byte := by
  induction last, after using Nat.le_induction with
  | base => rfl
  | succ last after ih =>
    refine Eq.trans ?_ (ih fun n low high => quiet n low (Nat.lt_succ_of_lt high))
    by_contra changed
    obtain ⟨h, w, shared, -, op, member, writes, -⟩ := changed_trace steps last changed
    exact quiet last after (Nat.lt_succ_self _) h w shared op member writes

/-- A global byte that no operation writes has the value of the launch, and a load of any workgroup finds it. -/
theorem untouched {start m : Machine Group waves} (launched : start.Launched) (reached : start.Reachable program m) {byte : Nat}
    (quiet : ∀ m, start.Reachable program m → ∀ h w, ∀ op ∈ (m.wave h w).outstanding, ¬op.WritesAt .global byte) :
    m.global byte = start.global byte ∧ ∀ g value, m.Visible g .vector .global byte value → value = start.global byte := by
  have all : m.Settled byte ∧ m.global byte = start.global byte ∧ ∀ g value, m.stale .vector g byte value → value = start.global byte := by
    induction reached with
    | start => exact ⟨Machine.settled_of_stale launched.stale _, rfl, fun g value old => (launched.stale _ _ _ _ old).elim⟩
    | @step m m' before step ih =>
      obtain ⟨settled, same, old⟩ := ih
      have none := quiet m before
      refine ⟨settled.step step fun h j op member stores => none h j op member stores.writes, ?_, fun g value stale => ?_⟩
      · refine Eq.trans ?_ same
        by_contra changed
        obtain ⟨g⟩ : Nonempty Group := by cases step <;> exact ⟨‹Group›⟩
        obtain ⟨h, w, -, -, op, member, writes, -⟩ := changed_step (g := g) (space := .global) step changed
        exact none h w op member writes
      · have held {h j op rest result} (stale : (m.complete h j op rest result).stale .vector g byte value) : value = start.global byte := by
          rcases Machine.stale_complete (.inr rfl) stale with stale | held
          · exact old g value stale
          · exact (settled.held held).trans same
        cases step with
        | issue | release => exact old g value stale
        | completeVm | completeLgkm | completeFlat => exact held stale
  refine ⟨all.2.1, fun g value visible => ?_⟩
  rcases visible with now | ⟨-, held | stale⟩ | ⟨h, j, -, op, member, early⟩
  · exact now.trans all.2.1
  · exact (all.1.held held).trans all.2.1
  · exact all.2.2 g value stale
  · exact absurd early.writesAt (quiet m reached h j op member)

/-- The steps from one state to another. -/
theorem reachable_trace {a b : Machine Group waves} (reached : a.Reachable program b) : ∃ (path : Nat → Machine Group waves) (length : Nat),
    path 0 = a ∧ Machine.Trace program path ∧ ∀ n, length ≤ n → path n = b := by
  induction reached with
  | start => exact ⟨fun _ => a, 0, rfl, fun _ => .inl rfl, fun _ _ => rfl⟩
  | @step m m' _ step ih =>
    obtain ⟨path, length, first, steps, last⟩ := ih
    refine ⟨fun n => if n ≤ length then path n else m', length + 1, by simp [first], fun n => ?_, fun n late => ite_eq_right (by omega)⟩
    rcases Nat.lt_trichotomy n length with less | rfl | more
    · simp only [show n + 1 ≤ length by omega, less.le, ite_true]; exact steps n
    · right
      simp only [show ¬n + 1 ≤ n by omega, le_refl, ite_true, ite_false, last n le_rfl]; exact step
    · left; simp only [show ¬n + 1 ≤ length by omega, show ¬n ≤ length by omega, ite_false]

/-- One execution after the other. -/
theorem append_trace {run path : Nat → Machine Group waves} (steps : Machine.Trace program run) (steps' : Machine.Trace program path) {n : Nat} (meet : path 0 = run n) :
    Machine.Trace program fun k => if k ≤ n then run k else path (k - n) := fun k => by
  rcases Nat.lt_trichotomy k n with less | rfl | more
  · simp only [show k + 1 ≤ n by omega, less.le, ite_true]; exact steps k
  · simp only [show ¬k + 1 ≤ k by omega, le_refl, ite_true, ite_false, Nat.add_sub_cancel_left, ← meet]; exact steps' 0
  · simp only [show ¬k + 1 ≤ n by omega, show ¬k ≤ n by omega, ite_false, show k + 1 - n = k - n + 1 by omega]; exact steps' (k - n)

/-- An execution that goes through a state which lies between two states of another one. -/
theorem through {start : Machine Group waves} {run : Nat → Machine Group waves} (E : Execution program start run) {n : Nat} {seen last : Machine Group waves}
    (first : (run n).Reachable program seen) (second : seen.Reachable program last) :
    ∃ run', Execution program start run' ∧ ∃ s t, n ≤ s ∧ s ≤ t ∧ run' n = run n ∧ run' s = seen ∧ run' t = last := by
  obtain ⟨path, length, begins, steps, ends⟩ := reachable_trace first
  obtain ⟨path', length', begins', steps', ends'⟩ := reachable_trace second
  have meet : path' 0 = (fun k => if k ≤ n then run k else path (k - n)) (n + length + 1) := by
    simp only [show ¬n + length + 1 ≤ n by omega, ite_false]
    rw [begins', ends _ (by omega)]
  refine ⟨_, ⟨?_, append_trace (append_trace E.step steps begins) steps' meet⟩, n + length + 1, n + length + 1 + length' + 1, by omega, by omega, ?_, ?_, ?_⟩
  · simp [E.start]
  · simp [show n ≤ n + length + 1 by omega]
  · simp only [le_refl, ite_true, show ¬n + length + 1 ≤ n by omega, ite_false]
    exact ends _ (by omega)
  · simp only [show ¬n + length + 1 + length' + 1 ≤ n + length + 1 by omega, ite_false]
    exact ends' _ (by omega)

/-! ### The count of a wave in an execution -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {start : Machine Group waves} {S : Stages Group waves ι}

/-- The steps in which a wave comes to an action and does it. -/
theorem last_at {pos : Nat → Nat} (zero : pos 0 = 0) (next : ∀ n, pos (n + 1) = pos n ∨ pos (n + 1) = pos n + 1) {k j : Nat} (more : j < pos k) :
    ∃ n < k, pos n = j ∧ pos (n + 1) = j + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases before : j < pos k
    · obtain ⟨n, less, here⟩ := ih before
      exact ⟨n, by omega, here⟩
    · rcases next k with same | same
      · omega
      · exact ⟨k, Nat.lt_succ_self k, by omega, by omega⟩

theorem track (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run) (i : ι) {work : Nat → List (Instr × Nat)}
    (stands : ∀ k t w, S.stage i k t w → Stands S.counters work (S.prog i) (S.wave start i).pc k w) (laid : Lays program (S.wave start i).pc (workCode S.counters work 0 (S.prog i)))
    (between : Between 0 (S.wave start i)) :
    Walk program run (S.site i).1 (S.site i).2 S.counters work (S.prog i) (S.wave start i).pc fun n => (follow obeys E n).1.pos i where
  steps := E.step
  laid := laid
  stands n := stands _ _ _ ((follow obeys E n).2.stage i)
  begins := ⟨rfl, by rw [E.start], by rw [E.start]; exact between.running, by rw [E.start]; exact between.idle⟩
  most n := by
    have reached := follow_reachable obeys E n
    generalize (follow obeys E n).1 = s at reached
    induction reached with
    | start => exact Nat.zero_le _
    | @step s s' j _ step ih =>
      obtain ⟨enabled, rfl⟩ := step
      by_cases here : i = j
      · subst here
        show Function.update s.pos i _ i ≤ _
        rw [Function.update_self]
        exact enabled_inside enabled
      · show Function.update s.pos j _ i ≤ _
        rw [Function.update_of_ne here]; exact ih
  next n := by
    rcases (follow_step obeys E n).1 with same | ⟨j, -, step⟩
    · left; simp only [same]
    · by_cases here : i = j
      · subst here; right; simp only [step]; exact Function.update_self ..
      · left; simp only [step]; exact Function.update_of_ne here ..
  moves n moved := by
    obtain ⟨agent, serves, acts⟩ := (follow_step obeys E n).2.2 i moved
    obtain ⟨before, op, after, rest, result, member, -, -, status, pc, -, same⟩ := serves_takes acts serves
    refine ⟨by rw [member]; simp, ?_, ?_⟩ <;> rw [same, complete_wave]
    · exact pc
    · exact status

end AMDGPU.Pipeline
