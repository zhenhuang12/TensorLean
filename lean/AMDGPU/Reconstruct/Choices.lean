import AMDGPU.Reconstruct.Certified
import AMDGPU.Reconstruct.ChoicesSpec
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.SharedCells

/-! Every execution follows one choice of a family of plans.

`Follows` records an execution whose LDS stores all left what one plan has for the next interval.
The invariant of `Schedule` holds along it. When a mixed store lands in another order than the plan
has, `Choices.adapts` gives a choice with the LDS that results. It agrees with the earlier part of
the execution, so that part follows the new choice as well. -/

namespace AMDGPU

/-- The bytes that a list of stores covers do not depend on the memory before. -/
theorem Memory.put_covered (size : Nat) (list : List (Nat × Word)) (a b : Memory) (byte : Nat)
    (same : a byte = b byte ∨ ∃ entry ∈ list, entry.1 ≤ byte ∧ byte < entry.1 + size) :
    a.put size list byte = b.put size list byte := by
  induction list generalizing a b with
  | nil => exact same.resolve_right (by simp)
  | cons entry list ih =>
    refine ih _ _ ?_
    by_cases inside : entry.1 ≤ byte ∧ byte < entry.1 + size
    · exact .inl (by simp only [inside, and_self, ite_true])
    · simp only [inside, ite_false]
      refine same.imp_right fun ⟨other, member, covers⟩ => ?_
      rcases List.mem_cons.mp member with rfl | member
      · exact absurd covers inside
      · exact ⟨other, member, covers⟩

namespace Plan

variable {Group : Type} [DecidableEq Group] {waves : Nat} {P Q : Plan Group waves}
  {C : Cells Group waves} {program : Program} {access : Access} {start : Machine Group waves}
  {path : Path Group waves}

/-- The LDS bytes stored since the last barrier of their workgroup, after a step. -/
def lands (agent : Machine.Agent Group waves) (m : Machine Group waves)
    (landed : Group → Nat → Prop) (g : Group) (byte : Nat) : Prop :=
  agent ≠ .barrier g ∧
    (landed g byte ∨ ∃ i op, agent.Completes m g i (· = op) ∧ op.StoresAt .lds byte)

/-- An execution of `count` steps in which every LDS store left what the plan has for the next
interval, with the barrier interval of each workgroup and the bytes stored in it. -/
inductive Follows (P : Plan Group waves) (program : Program) (start : Machine Group waves) :
    (Group → Nat) → (Group → Nat → Prop) → Nat → Machine Group waves → Prop where
  | start : Follows P program start (fun _ => 0) (fun _ _ => False) 0 start
  | step {interval landed count m m' agent} (before : Follows P program start interval landed
      count m)
      (acts : agent.Acts program m m') (settles : Settles P interval m m' agent) :
      Follows P program start (agent.opens interval) (lands agent m landed) (count + 1) m'

omit [DecidableEq Group] in
theorem opens_le [DecidableEq Group] (agent : Machine.Agent Group waves) (interval : Group → Nat)
    (g : Group) : interval g ≤ agent.opens interval g := by
  cases agent with
  | barrier h =>
    by_cases same : g = h
    · subst same; simp [Machine.Agent.opens]
    · simp [Machine.Agent.opens, same]
  | _ => exact Nat.le_refl _

theorem opens_other {agent : Machine.Agent Group waves} {g : Group} (other : agent ≠ .barrier g)
    (interval : Group → Nat) : agent.opens interval g = interval g := by
  cases agent with
  | barrier h => exact Function.update_of_ne (fun same => other (by rw [same])) ..
  | _ => rfl

/-- The invariant holds along an execution that follows the plan. -/
theorem Follows.inv [Fintype Group] (V : P.ValidWith C program access start path)
    {interval landed count m} (follows : P.Follows program start interval landed count m) :
    ∃ n, Inv P C path interval n m ∧
      (∀ g byte, landed g byte → C.mixed g (interval g) byte →
        Settled path interval n m g byte) ∧
      count + total path n m ≤ total path (fun _ _ => 0) start := by
  induction follows with
  | start => exact ⟨_, Inv.initial V, fun _ _ never => never.elim, by omega⟩
  | @step interval landed count m m' agent _ acts settles ih =>
    obtain ⟨n, inv, settled, le⟩ := ih
    obtain ⟨n', new, less, -, keeps⟩ := inv.follow V acts settles
    refine ⟨n', new, fun g byte ⟨other, stored⟩ mixed => ?_, by omega⟩
    have same := opens_other other interval
    rw [same] at mixed
    unfold Settled
    rw [same]
    exact keeps g byte mixed other (stored.imp_left fun h => settled g byte h mixed)

/-- An execution also follows a plan that has the same LDS for what has been stored. -/
theorem Follows.transfer {interval landed count m}
    (follows : P.Follows program start interval landed count m)
    (agree : ∀ g s byte, s < interval g ∨ (s = interval g ∧ landed g byte) →
      Q.ldsAt g (s + 1) byte = P.ldsAt g (s + 1) byte) :
    Q.Follows program start interval landed count m := by
  induction follows with
  | start => exact .start
  | @step interval landed count m m' agent _ acts settles ih =>
    refine .step (ih fun g s byte before => ?_) acts fun g i op completes byte stores => ?_
    · have le := opens_le agent interval g
      by_cases opened : agent = .barrier g
      · refine agree g s byte (.inl ?_)
        have : agent.opens interval g = interval g + 1 :=
            by subst opened; simp [Machine.Agent.opens]
        rcases before with less | ⟨rfl, -⟩ <;> omega
      · rcases before with less | ⟨rfl, stored⟩
        · exact agree g s byte (.inl (by omega))
        · exact agree g _ byte (.inr ⟨(opens_other opened interval).symm, opened, .inl stored⟩)
    · have opened : agent ≠ .barrier g := by rintro rfl; exact completes
      rw [settles g i op completes byte stores]
      exact (agree g _ byte (.inr ⟨(opens_other opened interval).symm, opened,
        .inr ⟨i, op, completes, stores⟩⟩)).symm

omit [DecidableEq Group] in
theorem completes_unique {agent : Machine.Agent Group waves} {m : Machine Group waves} {g h : Group}
    {i j : Fin waves} {op op' : Pending} (first : agent.Completes m g i (· = op))
    (second : agent.Completes m h j (· = op')) : h = g ∧ j = i ∧ op' = op := by
  cases agent with
  | issue | barrier => exact first.elim
  | vm | lgkm | flat =>
    obtain ⟨same, a, found, rfl⟩ := first
    obtain ⟨same', b, found', rfl⟩ := second
    cases same
    cases same'
    exact ⟨rfl, rfl, Option.some.inj (found'.symm.trans found)⟩

section Family

variable {Choice : Type} {plan : Choice → Plan Group waves} {cells : Choice → Cells Group waves}
  {paths : Choice → Path Group waves}

/-- Whatever step the machine takes, some choice describes the execution. -/
theorem Choices.step [Fintype Group] (family : Choices plan cells paths program access start) {c}
    {interval landed count m m'}
    (follows : (plan c).Follows program start interval landed count m) (step : m.Step program m') :
    ∃ c' interval' landed',
      (plan c').Follows program start interval' landed' (count + 1) m' := by
  obtain ⟨agent, acts⟩ := (Machine.agent_expected _ _ _ _ _).mp step
  have V := family.valid c
  obtain ⟨n, inv, settled, -⟩ := follows.inv V
  by_cases single : ∀ g i op, agent.Completes m g i (· = op) → ∀ byte, op.StoresAt .lds byte →
      ¬(cells c).mixed g (interval g) byte
  · exact ⟨c, _, _, follows.step acts (inv.settles V acts single)⟩
  simp only [not_forall, not_not] at single
  obtain ⟨g, i, op, completes, byte, stores, mixed⟩ := single
  obtain ⟨member, views, order, arrives, left⟩ := acts.completes completes
  have w := inv.wave g i
  have here := w.interval_eq fun done => by
    have status := w.status
    rw [done] at status
    rw [status.2] at member
    simp at member
  have holds := w.holds V member
  have perm := arrives.trans (.of_eq (holds.arrived _ _))
  have valid := V.pointValid g i _ w.bound
  have recent := valid.recent op ((subset_outstanding w.vm w.lgkm.sub).subset member)
    stores.space
  obtain ⟨k, small, issued, same⟩ := V.recent_issued g i _ w.bound op recent
  have at_interval : ((paths c).point g i k).interval = interval g := same.trans here
  have plain : op.isLate = false := by
    obtain ⟨entry, stored, -⟩ := stores
    cases op with
    | rmw | lanewise | fill => simp [Pending.stores] at stored
    | _ => rfl
  obtain ⟨land, written⟩ := Pending.plain_land plain
  have perm' := perm
  rw [written] at perm'
  obtain ⟨c', before, after⟩ := family.adapts c g i k small op order issued
    ⟨byte, at_interval ▸ mixed, stores⟩ perm'
  rw [at_interval] at before after
  refine ⟨c', _, _, .step (follows.transfer fun h s other known => ?_) acts
    fun h j op' completes' other stores' => ?_⟩
  · by_cases group : h = g
    swap
    · rw [before h (s + 1) (.inl group)]
    subst group
    rcases known with less | ⟨rfl, stored⟩
    · rw [before h (s + 1) (.inr (by omega))]
    rw [after]
    by_cases covers : op.StoresAt .lds other
    swap
    · exact Memory.put_apart _ _ _ _ fun entry inside covered =>
        covers ⟨entry, perm'.subset inside, covered⟩
    by_cases again : (cells c).mixed h (interval h) other
    · -- Another store to the byte would have landed before this one, which is still outstanding.
      exfalso
      obtain ⟨j, interval_eq, store, inside, stores', landed'⟩ := settled h other stored again
      have valid' := V.pointValid h j _ (inv.wave h j).bound
      obtain ⟨k', small', issued', same'⟩ :=
        V.recent_issued h j _ (inv.wave h j).bound store inside
      have owner : (plan c).Owned h j (interval h) .lds other := by
        have move := V.moves h j k' small'
        generalize hy : (paths c).point h j (k' + 1) = y at move issued'
        cases move with
        | @memory _ _ queue new _ _ _ _ holds' =>
          have : new = store := by
            cases queue <;> simpa [push] using issued'
          subst this
          obtain ⟨entry, inside', low, high⟩ := stores'
          have bound : k' + 1 ≤ (paths c).length h j := small'
          have issuedAt : new ∈ ((paths c).point h j (k' + 1)).issued := by
            rw [hy]; cases queue <;> simp [push]
          rcases V.stored bound issuedAt holds' inside' low high with ⟨-, own⟩ | ⟨global, -⟩
          · rwa [same', interval_eq] at own
          · cases global
        | regs | wait | exit => exact absurd issued'.symm (List.cons_ne_self _ _)
        | barrier => simp at issued'
      have own : (plan c).Owned h i (interval h) .lds other := by
        obtain ⟨entry, inside', low, high⟩ := covers
        rcases V.stored w.bound (V.outstanding_issued h i _ w.bound op
          ((subset_outstanding w.vm w.lgkm.sub).subset member)) holds inside' low high with
          ⟨-, own⟩ | ⟨global, -⟩
        · exact own
        · cases global
      cases Option.some.inj (owner.symm.trans own)
      exact List.Pairwise.forall valid.onceRecent inside recent
        (fun same => landed' (same ▸ member)) other (here ▸ again) stores' covers
    · have value := holds.leaves perm ((plan c).ldsAt h (interval h + 1)) again covers
      rwa [land] at value
  · obtain ⟨rfl, rfl, rfl⟩ := completes_unique completes completes'
    rw [left, land, after]
    exact Memory.put_covered _ _ _ _ _ (.inr (by
      obtain ⟨entry, inside, covered⟩ := stores'
      exact ⟨entry, perm'.symm.subset inside, covered⟩))

theorem Choices.steps [Fintype Group] [Nonempty Choice]
    (family : Choices plan cells paths program access start) {count m}
    (steps : Machine.Steps program start count m) :
    ∃ c interval landed, (plan c).Follows program start interval landed count m := by
  induction steps with
  | zero => exact ⟨Classical.arbitrary Choice, _, _, .start⟩
  | succ _ step ih =>
    obtain ⟨c, _, _, follows⟩ := ih
    exact family.step follows step

theorem Choices.reachable [Fintype Group] [Nonempty Choice]
    (family : Choices plan cells paths program access start) {m}
    (reachable : Machine.Reachable program start m) :
    ∃ c interval n, Inv (plan c) (cells c) (paths c) interval n m := by
  obtain ⟨_, steps⟩ := Machine.Steps.of_reachable reachable
  obtain ⟨c, interval, _, follows⟩ := family.steps steps
  obtain ⟨n, inv, -⟩ := follows.inv (family.valid c)
  exact ⟨c, interval, n, inv⟩

theorem Choices.correct [Fintype Group] [Nonempty Choice]
    (family : Choices plan cells paths program access start) {limit : Nat}
    (limited : ∀ c, total (paths c) (fun _ _ => 0) start ≤ limit) :
    start.CorrectWith program access (fun byte => ∃ c, (cells c).cell byte ≠ none)
      (fun final => ∃ c, (plan c).Outcome (cells c) final) limit where
  no_fault m h := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    exact inv.no_fault (family.valid c)
  races m h := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    intro g i h' j different a ha b hb space byte shared conflict
    obtain ⟨global, cell, same⟩ := inv.races (family.valid c) different ha hb shared conflict
    exact ⟨global, ⟨c, cell⟩, same⟩
  progress m h := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    exact inv.progress (family.valid c)
  terminates run steps first each := by
    have counted : ∀ k ≤ steps, Machine.Steps program start k (run k) := by
      intro k
      induction k with
      | zero => intro _; rw [first]; exact .zero
      | succ k ih => exact fun bound => (ih (by omega)).succ (each k (by omega))
    obtain ⟨c, _, _, follows⟩ := family.steps (counted steps (Nat.le_refl _))
    obtain ⟨_, _, _, le⟩ := follows.inv (family.valid c)
    have := limited c
    omega
  result m h finished := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    exact ⟨c, inv.result (family.valid c) finished⟩

/-- A bound on the instructions of a wave bounds the steps of every choice. -/
theorem Choices.limited [Fintype Group] (family : Choices plan cells paths program access start)
    {steps : Nat} (short : ∀ c g i, (paths c).length g i ≤ steps) (c : Choice) :
    total (paths c) (fun _ _ => 0) start ≤ ∑ _g : Group, ∑ _i : Fin waves, (3 * steps + 1) := by
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => ?_
  have := short c g i
  have idle : (start.wave g i).outstanding = [] := by rw [(family.valid c).waves_start]; rfl
  simp only [weight, idle, List.length_nil]
  split <;> omega

end Family

theorem choices_expected : ChoicesExpected :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ short family => ⟨_, family.correct (family.limited short)⟩

theorem single_result_expected : SingleResultExpected := by
  intro Group Choice _ _ _ waves plan cells path program access start steps final short family
    alone same
  refine ⟨_, (correct_with_expected _ _ _ _ _ _ _).mp
    { family.correct (family.limited short) with
      races := fun m r g i h j different a ha b hb space byte shared conflict => ?_
      result := fun m r finished => ?_ }⟩
  · obtain ⟨-, ⟨c, cell⟩, -⟩ := (family.correct (family.limited short)).races m r g i h j different
      a ha b hb space byte shared conflict
    exact absurd (alone c byte) cell
  · obtain ⟨c, outcome⟩ := (family.correct (family.limited short)).result m r finished
    exact funext fun byte => (outcome.1 byte (alone c byte)).trans (congrFun (same c) byte)

theorem one_choice_expected : OneChoiceExpected :=
  fun _ _ _ _ _ _ _ _ single valid =>
    ⟨fun _ => valid, fun _ _ _ _ _ _ _ _ ⟨_, mixed, _⟩ => absurd mixed (single _ _ _)⟩

theorem picks_expected : PicksExpected := by
  intro size entries order perm apart
  let zero : Memory := fun _ => 0
  have each : ∀ address, ∃ value, ∀ entry ∈ entries, entry.1 = address →
      (address, value) ∈ entries ∧ ∀ memory : Memory, ∀ k < size,
        memory.put size order (address + k) = wordByte value k := by
    intro address
    by_cases some : ∃ entry ∈ entries, entry.1 = address
    swap
    · exact ⟨0, fun entry member here => absurd ⟨entry, member, here⟩ some⟩
    obtain ⟨entry, member, rfl⟩ := some
    have cells : ∀ other ∈ order, (other.1 = entry.1 ∧ size = size ∧
        (entry.1, other.2) ∈ entries) ∨
        ∀ k < size, ¬(other.1 ≤ entry.1 + k ∧ entry.1 + k < other.1 + size) := by
      intro other inside
      have inside := perm.subset inside
      by_cases same : other.1 = entry.1
      · exact .inl ⟨same, rfl, same ▸ inside⟩
      · exact .inr fun k small covers =>
          same (apart other inside entry member (by omega) (by omega))
    rcases Memory.put_cell (fun value => (entry.1, value) ∈ entries) size entry.1 size order zero
      cells with ⟨-, free⟩ | ⟨value, stored, holds⟩
    · refine ⟨entry.2, fun _ _ _ => ⟨member, fun memory k small => ?_⟩⟩
      exact absurd ⟨by omega, by omega⟩ (free entry (perm.symm.subset member) k small)
    · refine ⟨value, fun _ _ _ => ⟨stored, fun memory k small => ?_⟩⟩
      rw [← holds k small]
      exact Memory.put_covered _ _ _ _ _
        (.inr ⟨entry, perm.symm.subset member, by omega, by omega⟩)
  choose pick holds using each
  exact ⟨pick, fun entry member => (holds entry.1 entry member rfl).1,
    fun memory entry member => (holds entry.1 entry member rfl).2 memory⟩

theorem choices_certified_expected : ChoicesCertifiedExpected :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inside checked short family =>
    ⟨_, Machine.spaced_expected _ _ _ _ _ _ inside checked,
      family.correct (family.limited short)⟩

theorem outcome_frame_expected : OutcomeFrameExpected := by
  intro Group _ waves program access start shared outcome bound launched correct
  refine ⟨fun m reachable => ⟨Machine.footprint_of_no_fault launched correct.no_fault reachable,
    (Machine.frame_of_no_fault launched correct.no_fault reachable).1,
    (Machine.frame_of_no_fault launched correct.no_fault reachable).2, ?_⟩,
    Machine.finishes_of_bound correct.progress correct.terminates .start⟩
  rintro alone ⟨g, i, h, j, different, a, ha, b, hb, space, byte, inside, conflict⟩
  exact alone byte
    (correct.races m reachable g i h j different a ha b hb space byte inside conflict).2.1

end Plan

end AMDGPU
