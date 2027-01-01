import AMDGPU.Lowering.Instr.CrossGroup
import AMDGPU.Lowering.Instr.Phase
import AMDGPU.Reconstruct.Coherence
import AMDGPU.Reconstruct.HandOffSpec
import AMDGPU.Reconstruct.PipelineRun

/-! Proofs of the statements in `HandOffSpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU

namespace Pipeline

open Model

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

/-- A byte that a step changes is written by an operation that completes in it. -/
theorem changed_step {m m' : Machine Group waves} (step : m.Step program m') {g : Group} {space : Space} {byte : Nat}
    (changed : m'.memory g space byte ≠ m.memory g space byte) : ∃ h i, (space = .lds → h = g) ∧ m'.wave h i ≠ m.wave h i ∧
      ∃ op ∈ (m.wave h i).outstanding, op.WritesAt space byte ∧
        ((space = .global → m.Settled byte) → ¬Leaves Group waves op space byte) := by
  have wrote {h i op rest result} (member : op ∈ (m.wave h i).outstanding) (shorter : rest.outstanding.length < (m.wave h i).outstanding.length)
      (chosen : m.Allows h op result) (same' : m' = m.complete h i op rest result) : ∃ h i, (space = .lds → h = g) ∧ m'.wave h i ≠ m.wave h i ∧
        ∃ op ∈ (m.wave h i).outstanding, op.WritesAt space byte ∧
        ((space = .global → m.Settled byte) → ¬Leaves Group waves op space byte) := by
    subst same'
    have moved : (m.complete h i op rest result).wave h i ≠ m.wave h i := fun same => by
      rw [Machine.complete_self] at same
      exact absurd (congrArg (fun w => w.outstanding.length) same) (Nat.ne_of_lt shorter)
    cases space with
    | global =>
      refine ⟨h, i, nofun, moved, op, member, ?_, fun settled leaves => changed (leaves.2 m h i rest result chosen settled)⟩
      by_contra apart
      exact changed (chosen.kept apart)
    | lds =>
      by_cases group : g = h
      · subst group
        refine ⟨g, i, fun _ => rfl, moved, op, member, ?_, fun settled leaves => changed (leaves.2 m g i rest result chosen settled)⟩
        by_contra apart
        exact changed ((congrFun (Function.update_self ..) byte).trans (Pending.land_apart (chosen.order .lds) (m.lds g) apart))
      · exact absurd (congrFun (Function.update_of_ne group ..) byte) changed
  cases step with
  | issue | release => exact absurd (by cases space <;> rfl) changed
  | completeVm h i head chosen =>
    exact wrote (by simp [Wave.outstanding, head]) (by simp [Wave.outstanding, head]) chosen rfl
  | completeLgkm h i split _ chosen | completeFlat h i split chosen =>
    exact wrote (by simp [Wave.outstanding, split]) (by simp [Wave.outstanding, split]) chosen rfl

/-- LDS has one value for a byte that no operation of the workgroup writes. -/
theorem visible_only {m : Machine Group waves} {g : Group} {byte : Nat}
    (none : ∀ i, ∀ op ∈ (m.wave g i).outstanding, ¬op.WritesAt .lds byte) (cache : Cache) (value : BitVec 8) :
    m.Visible g cache .lds byte value ↔ value = m.lds g byte := by
  constructor
  · rintro (now | ⟨global, -⟩ | ⟨h, i, shared, op, member, early⟩)
    · exact now
    · cases global
    · obtain rfl := shared rfl
      exact absurd early.writesAt (none i op member)
  · exact fun now => .inl now

variable {ι : Type} [Fintype ι] [DecidableEq ι] {start : Machine Group waves} {S : Stages Group waves ι} {P : Model.Plan ι}
  {uses : ι → Nat → Space → Nat → Use → Prop}

theorem of_write (op : Pending) : Use.of op .write ≠ .read := by unfold Use.of; split <;> decide

theorem not_yet {s : State ι} (order : ∀ a b, S.model.Before P a b → s.Performed b → s.Performed a) {i j : ι} {k l : Nat}
    (h : Apart S.model P (i, k) (j, l)) (reached : l ≤ s.pos j) : k < s.pos i := by
  obtain ⟨last, same, before⟩ := h
  exact order _ _ before (show last < s.pos j by dsimp only at same; omega)

/-- No other wave has an operation that writes a byte that wave `i` uses now. -/
theorem others_spare (covers : Covers program start S uses) (planned : Planned S P uses) {m : Machine Group waves} (reachable : start.Reachable program m)
    {s : State ι} (stage : ∀ i, S.stage i (s.pos i) (s.ticket i) (S.wave m i)) (order : ∀ a b, S.model.Before P a b → s.Performed b → s.Performed a) {i : ι}
    {space : Space} {byte : Nat} (used : uses i (s.pos i) space byte .read ∨ uses i (s.pos i) space byte .write) (h : Group) (j : Fin waves)
    (other : (h, j) ≠ S.site i) (shared : space = .lds → h = (S.site i).1) : ∀ op ∈ (m.wave h j).outstanding, ¬op.WritesAt space byte := by
  intro op member writes
  by_cases inside : ∃ i', S.site i' = (h, j)
  · obtain ⟨i', here⟩ := inside
    have wave : S.wave m i' = m.wave h j := by unfold Stages.wave; rw [here]
    have write := (covers.own i' _ _ _ (stage i') op (wave ▸ member) space byte).1 writes
    have ne : i' ≠ i := fun same => other (same ▸ here.symm)
    have away (use : Use) (use_ : uses i (s.pos i) space byte use) (plain : use ≠ .atomic) : False := by
      have := planned i' i _ _ space byte _ _ ne (fun lds => by rw [here]; exact shared lds) write use_ ⟨of_write op, fun both => plain both.2⟩
      rcases this with first | first
      · exact lt_irrefl _ (not_yet order first le_rfl)
      · exact lt_irrefl _ (not_yet order first le_rfl)
    exact used.elim (away _ · (by decide)) (away _ · (by decide))
  · push Not at inside
    exact used.elim (fun use => covers.outside m reachable h j inside op member i _ space byte _ use shared writes)
      fun use => covers.outside m reachable h j inside op member i _ space byte _ use shared writes

theorem owned_expected : OwnedExpected := by
  intro Group _ waves ι _ _ program start S P uses obeys plan covers planned m reachable
  obtain ⟨s, reached, stage, order⟩ := passed_expected Group waves ι program start S P obeys plan m reachable
  refine ⟨s, reached, stage, fun i space byte used => ?_⟩
  have alone := others_spare covers planned reachable stage order used
  refine ⟨fun m' step same => ?_, fun lds quiet => ?_⟩
  · by_contra changed
    obtain ⟨h, j, shared, moved, op, member, writes, -⟩ := changed_step step changed
    refine alone h j (fun here => moved ?_) shared op member writes
    have := same; unfold Stages.wave at this; rwa [← here] at this
  · subst lds
    refine visible_only fun j op member writes => ?_
    by_cases here : ((S.site i).1, j) = S.site i
    · have : j = (S.site i).2 := congrArg Prod.snd here
      subst this
      exact quiet op member writes
    · exact alone _ j here (fun _ => rfl) op member writes

theorem follow_reachable (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run) :
    ∀ n, S.model.Reachable (follow obeys E n).1
  | 0 => .start
  | n + 1 => by
    rcases (follow_step obeys E n).1 with same | ⟨i, step⟩
    · rw [same]; exact follow_reachable obeys E n
    · exact (follow_reachable obeys E n).step i step

theorem follow_grows (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run) (i : ι)
    {n later : Nat} (after : n ≤ later) : (follow obeys E n).1.pos i ≤ (follow obeys E later).1.pos i := by
  induction later, after using Nat.le_induction with
  | base => exact le_rfl
  | succ later after ih =>
    refine ih.trans ?_
    rcases (follow_step obeys E later).1 with same | ⟨i', -, step⟩
    · rw [same]
    · rw [step]
      by_cases here : i = i'
      · subst here; exact (Nat.le_succ _).trans (Function.update_self (β := fun _ : ι => Nat) ..).ge
      · exact (Function.update_of_ne here ..).ge

/-- Between the arrival of `i` and the last read of `j`, an operation that writes the byte is one of those with the property `calm`. -/
theorem between (obeys : Obeys program start S) (plan : S.model.Scheduled P) (covers : Covers program start S uses)
    {run : Nat → Machine Group waves} (E : Execution program start run) {i j : ι} {k l : Nat} {space : Space} {byte : Nat} {use : Use}
    (read : uses j l space byte use) (calm : Pending → Prop)
    (others : ∀ h q use, uses h q space byte use → use ≠ .read → (space = .lds → (S.site h).1 = (S.site j).1) →
      h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart S.model P (j, l) (h, q) ∨
        ∀ t w, S.stage h q t w → ∀ op ∈ w.outstanding, op.WritesAt space byte → calm op)
    {n : Nat} (arrived : k < (follow obeys E n).1.pos i) (before : (follow obeys E n).1.pos j ≤ l) (h : Group) (w : Fin waves)
    (shared : space = .lds → h = (S.site j).1) : ∀ op ∈ ((run n).wave h w).outstanding, op.WritesAt space byte → calm op := by
  intro op member writes
  have order := (ordered_expected _ _ P plan _ (follow_reachable obeys E n)).2.2.2
  by_cases inside : ∃ i', S.site i' = (h, w)
  · obtain ⟨i', here⟩ := inside
    have wave : S.wave (run n) i' = (run n).wave h w := by unfold Stages.wave; rw [here]
    have stage := (follow obeys E n).2.stage i'
    have write := (covers.own i' _ _ _ stage op (wave ▸ member) space byte).1 writes
    rcases others i' _ _ write (of_write op) (fun lds => by rw [here]; exact shared lds) with
      ⟨rfl, early⟩ | first | ⟨rfl, late⟩ | after | leaves
    · omega
    · exact absurd (not_yet order first arrived.le) (lt_irrefl _)
    · omega
    · exact absurd (not_yet order after le_rfl) (by omega)
    · exact leaves _ _ stage op (wave ▸ member) writes
  · push Not at inside
    exact absurd writes (covers.outside _ (E.reachable n) h w inside op member j l space byte _ read shared)

theorem changed_trace {run : Nat → Machine Group waves} (steps : Machine.Trace program run) (n : Nat) {g : Group} {space : Space} {byte : Nat}
    (changed : (run (n + 1)).memory g space byte ≠ (run n).memory g space byte) :
    ∃ h i, (space = .lds → h = g) ∧ (run (n + 1)).wave h i ≠ (run n).wave h i ∧ ∃ op ∈ ((run n).wave h i).outstanding, op.WritesAt space byte ∧
      ((space = .global → (run n).Settled byte) → ¬Leaves Group waves op space byte) :=
  (steps n).elim (fun same => absurd (by rw [same]) changed) fun step => changed_step step changed

theorem settled_trace {run : Nat → Machine Group waves} (steps : Machine.Trace program run) (n : Nat) {byte : Nat} (settled : (run n).Settled byte)
    (none : ∀ h i, ∀ op ∈ ((run n).wave h i).outstanding, ¬op.StoresAt .global byte) : (run (n + 1)).Settled byte :=
  (steps n).elim (fun same => by rw [same]; exact settled) fun step => settled.step step none

theorem remote_expected : RemoteExpected := by
  intro Group _ waves ι _ _ program start S P uses obeys plan covers run E
  refine ⟨fun n => (follow obeys E n).1, follow_run obeys E, fun n => (follow obeys E n).2.stage, ?_⟩
  intro i k j l space byte use shared read apart others
  refine ⟨fun n past => not_yet (ordered_expected _ _ P plan _ (follow_reachable obeys E n)).2.2.2 apart past, ?_⟩
  intro n later arrived after before settled
  induction later, after using Nat.le_induction with
  | base => exact ⟨rfl, settled⟩
  | succ later after ih =>
    have still := (follow_grows obeys E j (Nat.le_succ later)).trans before
    obtain ⟨same, settled⟩ := ih still
    refine ⟨Eq.trans ?_ same, fun global => settled_trace E.step later (settled global) fun h w op member stores => ?_⟩
    · by_contra changed
      obtain ⟨h, w, shared', -, op, member, writes, moves⟩ := changed_trace E.step later changed
      exact moves settled (between obeys plan covers E read _ others (arrived.trans_le (follow_grows obeys E i after)) still h w shared' op member writes)
    · subst global
      exact (between obeys plan covers E read _ others (arrived.trans_le (follow_grows obeys E i after)) still h w nofun op member
        stores.writes).1 rfl stores

/-- Steps without an operation outstanding that writes the byte. -/
theorem undisturbed_trace {run : Nat → Machine Group waves} (steps : Machine.Trace program run) {byte first last : Nat} (after : first ≤ last)
    (quiet : ∀ n, first ≤ n → n < last → ∀ h w, ∀ op ∈ ((run n).wave h w).outstanding, ¬op.WritesAt .global byte) :
    (run first).Undisturbed program byte (run last) := by
  induction last, after using Nat.le_induction with
  | base => exact .start
  | succ last after ih =>
    have before := ih fun n low high => quiet n low (Nat.lt_succ_of_lt high)
    rcases steps last with same | step
    · rw [same]; exact before
    · exact before.trans (Lowering.Rows.undisturbed_of_step step (quiet last after (Nat.lt_succ_self _)))

/-- What `Handing` needs of an execution. `quiet` is what the plan gives. -/
theorem handing {run : Nat → Machine Group waves} (E : Execution program start run) (launched : start.Launched) {i j : Group × Fin waves}
    {first second : Nat → Nat} {k l byte : Nat} (grows : Monotone first) (grows' : Monotone second)
    (past : ∀ n, l ≤ second n → k < first n)
    (quiet : ∀ n, k ≤ first n → second n ≤ l →
      (first n = k → ∀ op ∈ ((run n).wave i.1 i.2).outstanding, ¬op.WritesAt .global byte) →
      ∀ h w, ∀ op ∈ ((run n).wave h w).outstanding, ¬op.WritesAt .global byte) :
    Handing run i j first second k l byte := by
  intro s b here mine waited none issued arrives back later after before
  have calm : ∀ n, s ≤ n → n ≤ later → ∀ h w, ∀ op ∈ ((run n).wave h w).outstanding, ¬op.WritesAt .global byte :=
    fun n low high => quiet n (here ▸ grows low) ((grows' high).trans before) (waited n low)
  have still : ∀ {from' to'}, s ≤ from' → from' ≤ to' → to' ≤ later → (run from').Undisturbed program byte (run to') :=
    fun low span high => undisturbed_trace E.step span fun n low' high' => calm n (low.trans low') (high'.le.trans high)
  have released : ∀ n, b < n → n ≤ later → (run n).Settled byte ∧ (run n).global byte = (run s).global byte := fun n low high => by
    obtain ⟨settled, same, -⟩ := Machine.release_acquire_expected Group waves program (run s) (run n) i.1 byte
      ⟨⟨start, launched, E.reachable s⟩, mine, i.2, run b, none, still le_rfl issued (by omega), run (b + 1), back, still (by omega) low high⟩
    exact ⟨settled, same⟩
  obtain ⟨settled, same⟩ := released later after le_rfl
  refine ⟨settled, same, fun a c waits none' order order' done value => ⟨fun seen => ?_, fun now => .inl (now.trans same.symm)⟩⟩
  have late : b < a := by
    by_contra early
    have := grows (show a ≤ b + 1 by omega)
    have := past a waits
    omega
  obtain ⟨settled', same'⟩ := released a late (by omega)
  rcases Machine.visible_acquired launched (E.reachable a) (settled'.private j.1) none' (still (by omega) order (by omega)) done
    (still (by omega) order' le_rfl) seen with now | ⟨g, w, op, member, early⟩
  · exact now.trans same'
  · exact absurd early.writesAt (calm later (by omega) le_rfl g w op member)

/-- From the last action of `i` before its arrival until the last read of `j`, nobody else is where it writes the byte. -/
theorem only_writer {s : State ι} (order : ∀ a b, S.model.Before P a b → s.Performed b → s.Performed a) {i j i' : ι} {k l byte : Nat} {use : Use}
    (others : ∀ h q use, uses h q .global byte use → use ≠ .read →
      h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart S.model P (j, l) (h, q))
    (arrives : k ≤ s.pos i) (before : s.pos j ≤ l) (write : uses i' (s.pos i') .global byte use) (plain : use ≠ .read) : i' = i ∧ s.pos i = k := by
  rcases others i' _ _ write plain with ⟨rfl, early⟩ | first | ⟨rfl, late⟩ | after
  · exact ⟨rfl, Nat.le_antisymm early arrives⟩
  · exact absurd (not_yet order first arrives) (lt_irrefl _)
  · omega
  · exact absurd (not_yet order after le_rfl) (by omega)

theorem cross_group_expected : CrossGroupExpected := by
  intro Group _ waves ι _ _ program start S P uses launched obeys plan covers run E
  refine ⟨fun n => (follow obeys E n).1, follow_run obeys E, fun n => (follow obeys E n).2.stage, ?_⟩
  intro i k j l byte read apart others
  have order (n : Nat) := (ordered_expected _ _ P plan _ (follow_reachable obeys E n)).2.2.2
  refine handing E launched (fun _ _ => follow_grows obeys E i) (fun _ _ => follow_grows obeys E j) (fun n past => not_yet (order n) apart past) ?_
  intro n arrives before own h w op member writes
  by_cases inside : ∃ i', S.site i' = (h, w)
  · obtain ⟨i', here⟩ := inside
    have wave : S.wave (run n) i' = (run n).wave h w := by unfold Stages.wave; rw [here]
    have write := (covers.own i' _ _ _ ((follow obeys E n).2.stage i') op (wave ▸ member) .global byte).1 writes
    obtain ⟨rfl, last⟩ := only_writer (order n) others arrives before write (of_write op)
    exact own last op (by rw [here]; exact member) writes
  · push Not at inside
    exact absurd writes (covers.outside _ (E.reachable n) h w inside op member j l .global byte _ read nofun)

theorem hand_off (obeys : Obeys program start S) (plan : S.model.Scheduled P) (covers : Covers program start S uses) {run : Nat → Machine Group waves}
    (E : Execution program start run) : ∀ i k j l space byte, (space = .lds → (S.site i).1 = (S.site j).1) → uses j l space byte .read →
      Apart S.model P (i, k) (j, l) →
      (∀ h q use, uses h q space byte use → use ≠ .read → (space = .lds → (S.site h).1 = (S.site j).1) →
        h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart S.model P (j, l) (h, q)) →
      (∀ n, l ≤ (follow obeys E n).1.pos j → k < (follow obeys E n).1.pos i) ∧
      ∀ n later, k < (follow obeys E n).1.pos i → n ≤ later → (follow obeys E later).1.pos j ≤ l →
        (run later).memory (S.site j).1 space byte = (run n).memory (S.site j).1 space byte ∧
        (space = .lds → ∀ cache value, (run later).Visible (S.site j).1 cache .lds byte value ↔ value = (run n).lds (S.site j).1 byte) := by
  intro i k j l space byte shared read apart others
  have calm (calm : Pending → Prop) (h : ι) (q : Nat) (use : Use) (used : uses h q space byte use) (writes : use ≠ .read)
      (shared : space = .lds → (S.site h).1 = (S.site j).1) : h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨
        Apart S.model P (j, l) (h, q) ∨ ∀ t w, S.stage h q t w → ∀ op ∈ w.outstanding, op.WritesAt space byte → calm op := by
    rcases others h q use used writes shared with one | two | three | four
    exacts [.inl one, .inr (.inl two), .inr (.inr (.inl three)), .inr (.inr (.inr (.inl four)))]
  refine ⟨fun n past => not_yet (ordered_expected _ _ P plan _ (follow_reachable obeys E n)).2.2.2 apart past, ?_⟩
  intro n later arrived after before
  have quiet {n' : Nat} (after : n ≤ n') (before : (follow obeys E n').1.pos j ≤ l) (h : Group) (w : Fin waves)
      (shared' : space = .lds → h = (S.site j).1) : ∀ op ∈ ((run n').wave h w).outstanding, ¬op.WritesAt space byte :=
    fun op member writes => between obeys plan covers E read (fun _ => False) (calm _) (arrived.trans_le (follow_grows obeys E i after))
      before h w shared' op member writes
  have same : (run later).memory (S.site j).1 space byte = (run n).memory (S.site j).1 space byte := by
    induction later, after using Nat.le_induction with
    | base => rfl
    | succ later after ih =>
      have still := (follow_grows obeys E j (Nat.le_succ later)).trans before
      refine Eq.trans ?_ (ih still)
      by_contra changed
      obtain ⟨h, w, shared', -, op, member, writes, -⟩ := changed_trace E.step later changed
      exact quiet after still h w shared' op member writes
  refine ⟨same, fun lds cache value => ?_⟩
  subst lds
  have now : (run later).lds (S.site j).1 byte = (run n).lds (S.site j).1 byte := same
  rw [← now]
  exact visible_only (fun w => quiet after before _ w fun _ => rfl) cache value

theorem hand_off_expected : HandOffExpected := fun _ _ _ _ _ _ _ _ _ _ _ obeys plan covers _ E =>
  ⟨fun n => (follow obeys E n).1, follow_run obeys E, fun n => (follow obeys E n).2.stage, hand_off obeys plan covers E⟩

open Lowering.Rows in
/-- Turns that add 0. -/
theorem turns_zero (r : Regs) (addresses : Lanes (Option Nat)) (blank : Nat) (memory : Memory) (order : List (Fin 64))
    (lanes : ∀ lane ∈ order, (r.vgpr blank)[lane] = 0) : order.foldl (atomTurn r .add addresses blank 0) memory = memory := by
  induction order with
  | nil => rfl
  | cons lane order ih =>
    have turn : atomTurn r .add addresses blank 0 memory lane = memory := by
      simp only [atomTurn, lanes lane List.mem_cons_self]
      split
      · rename_i place _
        refine Eq.trans ?_ (write_back memory place)
        congr 1
        exact BitVec.add_zero _
      · rfl
    rw [List.foldl_cons, turn]
    exact ih fun other member => lanes other (List.mem_cons_of_mem _ member)

open Lowering.Rows in
theorem add_zero_expected : AddZeroExpected := by
  intro Group _ waves r address location queue dst blank next located queued zeros
  obtain ⟨op, effect, lands⟩ := atom_row_expected (Group := Group) (waves := waves) r address location queue .add (some dst) blank 0 next located queued
  have inside {order : List (Fin 64)} (perm : order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && (location.address 0)[lane].isSome)) :
      ∀ lane ∈ order, (r.vgpr blank)[lane] = 0 := fun lane member =>
    zeros lane (Bool.and_eq_true_iff.mp (List.mem_filter.mp (perm.mem_iff.mp member)).2).1
  have form : op = (atomicOf r location .add (some dst) blank 0).pending := by
    simp only [Instr.effect, located, Location.issue, queued] at effect
    exact (Effect.memory.inj effect).2.symm
  refine ⟨op, effect, fun space byte => ⟨fun _ stores => ?_, fun m g i rest result allowed settled => ?_⟩,
    fun m g i rest result allowed lane place on at_ current => ?_⟩
  · obtain ⟨entry, member, -⟩ := stores
    rw [form] at member
    cases member
  · obtain ⟨memory, order, finds, -, perm, lands, other, -, -, -⟩ := lands m g i rest result allowed
    by_cases same : space = location.space
    · rw [same, lands, turns_zero r _ blank _ _ (inside perm)]
      have here : op.space = location.space := by rw [form]; rfl
      rcases finds byte with now | ⟨global, -, held⟩
      · rw [now, here]
      · rw [here] at global
        rw [global]
        exact (settled (same.trans global)).held held
    · rw [other space same]
  · obtain ⟨memory, order, finds, -, perm, -, -, -, values, -⟩ := lands m g i rest result allowed
    refine (values dst rfl lane).trans ?_
    rw [ite_eq_left on, at_]
    dsimp only
    rw [turns_zero r _ blank _ _ fun other member => inside perm other ((List.takeWhile_sublist _).subset member)]
    have here : op.space = location.space := by rw [form]; rfl
    refine read_bytes _ _ _ fun k small => ?_
    rw [Memory.wordByte_read _ _ _ small]
    rcases finds (place + k) with now | ⟨global, -, held⟩
    · rw [now, here]
    · rw [here] at global
      rw [global]
      exact current global k small _ held

end Pipeline

end AMDGPU
