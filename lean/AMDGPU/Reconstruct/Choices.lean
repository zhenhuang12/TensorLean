import AMDGPU.Reconstruct.Certified
import AMDGPU.Reconstruct.ChoicesSpec
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.SharedCells
import AMDGPU.Semantics.MachineTransfer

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
interval, and every joint word had it at the barrier, with the barrier interval of each workgroup and the bytes stored in it. -/
inductive Follows (P : Plan Group waves) (joint : Group → Nat → Nat → Option Joint) (program : Program) (start : Machine Group waves) :
    (Group → Nat) → (Group → Nat → Prop) → Nat → Machine Group waves → Prop where
  | start : Follows P joint program start (fun _ => 0) (fun _ _ => False) 0 start
  | step {interval landed count m m' agent} (before : Follows P joint program start interval landed
      count m)
      (acts : agent.Acts program m m') (settles : Settles P joint interval m m' agent) :
      Follows P joint program start (agent.opens interval) (lands agent m landed) (count + 1) m'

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
    {interval landed count m} (follows : P.Follows C.joint program start interval landed count m) :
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
theorem Follows.transfer {joint joint' : Group → Nat → Nat → Option Joint} {interval landed count m}
    (follows : P.Follows joint program start interval landed count m)
    (same : joint' = joint) (agree : ∀ g s byte, s < interval g ∨ (s = interval g ∧ landed g byte ∧ joint g s byte = none) →
      Q.ldsAt g (s + 1) byte = P.ldsAt g (s + 1) byte) :
    Q.Follows joint' program start interval landed count m := by
  subst same
  induction follows with
  | start => exact .start
  | @step interval landed count m m' agent _ acts settles ih =>
    refine .step (ih fun g s byte before => ?_) acts
      ⟨fun g i op completes byte stores sole => ?_, fun g opened byte joined => ?_⟩
    · have le := opens_le agent interval g
      by_cases opened : agent = .barrier g
      · refine agree g s byte (.inl ?_)
        have : agent.opens interval g = interval g + 1 :=
            by subst opened; simp [Machine.Agent.opens]
        rcases before with less | ⟨rfl, -⟩ <;> omega
      · rcases before with less | ⟨rfl, stored⟩
        · exact agree g s byte (.inl (by omega))
        · exact agree g _ byte (.inr ⟨(opens_other opened interval).symm, ⟨opened, .inl stored.1⟩, stored.2⟩)
    · have opened : agent ≠ .barrier g := by rintro rfl; exact completes
      rw [settles.stores g i op completes byte stores sole]
      exact (agree g _ byte (.inr ⟨(opens_other opened interval).symm, ⟨opened,
        .inr ⟨i, op, completes, stores⟩⟩, sole⟩)).symm
    · rw [settles.opens g opened byte joined]
      refine (agree g _ byte (.inl ?_)).symm
      subst opened
      simp [Machine.Agent.opens]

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
    (follows : (plan c).Follows (cells c).joint program start interval landed count m) (step : m.Step program m') :
    ∃ c' interval' landed',
      (plan c').Follows (cells c').joint program start interval' landed' (count + 1) m' := by
  obtain ⟨agent, acts⟩ := (Machine.agent_expected _ _ _ _ _).mp step
  have V := family.valid c
  obtain ⟨n, inv, settled, -⟩ := follows.inv V
  -- When a barrier opens, the joint words of the interval have one of their values.
  by_cases opens : ∃ g, agent = .barrier g ∧ ∃ byte, (cells c).joint g (interval g) byte ≠ none
  · obtain ⟨g, rfl, joint⟩ := opens
    obtain ⟨waits, stopped, -⟩ := id acts
    -- The address of a word determines its cell, so the words that remain are a function of the address.
    let Remains (address : Nat) (value : Word) : Prop :=
      ∃ cell, (cells c).joint g (interval g) address = some cell ∧ (cells c).joined g (interval g) address value ∧
        ∀ k < cell.size, m.lds g (address + k) = wordByte value k
    classical
    obtain ⟨word, chosen⟩ : ∃ word : Nat → Word, ∀ address, (∃ value, Remains address value) →
        Remains address (word address) :=
      ⟨fun address => if found : ∃ value, Remains address value then found.choose else 0, fun address found => by
        simp only [found, dite_true]; exact found.choose_spec⟩
    have holds : ∀ byte cell, (cells c).joint g (interval g) byte = some cell →
        (cells c).joined g (interval g) (cell.word byte) (word (cell.word byte)) ∧
          m.lds g byte = wordByte (word (cell.word byte)) (byte - cell.word byte) := by
      intro byte cell found
      obtain ⟨cell', value, joint, listed, words⟩ :=
        inv.joint_agreed V waits stopped (byte := byte) (by rw [found]; exact Option.some_ne_none _)
      cases Option.some.inj (joint.symm.trans found)
      obtain ⟨width, low, high, -⟩ := V.joint_within g (interval g) byte cell found
      have bounds := Joint.word_bounds width low high
      have start := (words 0 (by omega)).1
      rw [Nat.add_zero] at start
      obtain ⟨cell', joint', listed', words'⟩ :=
        chosen (cell.word byte) ⟨value, cell, start, listed, fun k small => (words k small).2⟩
      cases Option.some.inj (joint'.symm.trans start)
      refine ⟨listed', ?_⟩
      rw [← words' (byte - cell.word byte) (by omega), Nat.add_sub_cancel' bounds.1]
    obtain ⟨⟨first, waiting⟩, -⟩ := id acts
    obtain ⟨c', before, other, after⟩ := family.joins c g (interval g) word
      (inv.barrier_interval V waiting) joint fun byte cell found => (holds byte cell found).1
    refine ⟨c', _, _, .step (follows.transfer (family.joint_same c c') fun h s byte known => ?_) acts
      ⟨fun _ _ _ never => never.elim, fun h same byte joined => ?_⟩⟩
    · by_cases group : h = g
      swap
      · rw [before h (s + 1) (.inl group)]
      subst group
      rcases known with less | ⟨rfl, -, sole⟩
      · rw [before h (s + 1) (.inr (by omega))]
      · exact other byte sole
    · cases same
      rw [family.joint_same c c'] at joined
      obtain ⟨cell, found⟩ := Option.ne_none_iff_exists'.mp joined
      rw [after byte cell found]
      exact (holds byte cell found).2
  replace opens : ∀ g, agent = .barrier g → ∀ byte, (cells c).joint g (interval g) byte ≠ none →
      m.lds g byte = (plan c).ldsAt g (interval g + 1) byte :=
    fun g same byte joint => absurd ⟨g, same, byte, joint⟩ opens
  by_cases single : ∀ g i op, agent.Completes m g i (· = op) → ∀ byte, op.StoresAt .lds byte →
      ¬(cells c).mixed g (interval g) byte
  · exact ⟨c, _, _, follows.step acts (inv.settles V acts single opens)⟩
  simp only [not_forall, not_not] at single
  obtain ⟨g, i, op, completes, byte, stores, mixed⟩ := single
  obtain ⟨member, result, allowed, left⟩ := acts.completes completes
  have w := inv.wave g i
  have here := w.interval_eq fun done => by
    have status := w.status
    rw [done] at status
    rw [status.2] at member
    simp at member
  have holds := w.holds V member
  have perm := inv.lands V member allowed .lds
  have valid := V.pointValid g i _ w.bound
  have recent := valid.recent op ((subset_outstanding w.vm w.lgkm.sub).subset member)
    stores.usesLds
  obtain ⟨k, small, issued, same⟩ := V.recent_issued g i _ w.bound op recent byte
    (here ▸ mixed) stores
  have at_interval : ((paths c).point g i k).interval = interval g := same.trans here
  obtain ⟨land, written⟩ := Pending.put_land stores.not_atomic
  have perm' := perm
  rw [arrival, written] at perm'
  obtain ⟨c', before, after⟩ := family.adapts c g i k small op (result.order .lds) issued
    ⟨byte, at_interval ▸ mixed, stores⟩ perm'
  rw [at_interval] at before after
  refine ⟨c', _, _, .step (follows.transfer (family.joint_same c c') fun h s other known => ?_) acts
    ⟨fun h j op' completes' other stores' _ => ?_, fun h opened => by subst opened; exact completes.elim⟩⟩
  · by_cases group : h = g
    swap
    · rw [before h (s + 1) (.inl group)]
    subst group
    rcases known with less | ⟨rfl, stored, sole⟩
    · rw [before h (s + 1) (.inr (by omega))]
    rw [after]
    by_cases covers : op.StoresAt .lds other
    swap
    · exact Memory.put_apart _ _ _ _ fun entry inside covered =>
        covers ((Pending.storesAt_puts _).mpr ⟨entry, perm'.subset inside, covered⟩)
    by_cases again : (cells c).mixed h (interval h) other
    · -- Another store to the byte would have landed before this one, which is still outstanding.
      exfalso
      obtain ⟨j, interval_eq, store, inside, stores', landed'⟩ := settled h other stored again
      have valid' := V.pointValid h j _ (inv.wave h j).bound
      have owner : (plan c).Owned h j (interval h) .lds other := by
        obtain ⟨entry, inside', low, high⟩ :=
          (Pending.storesAt_puts (plan c).globalEnd).mp stores'
        have own := (valid'.recentOps store inside).stores .lds entry inside'
        rw [interval_eq] at own
        have own : (plan c).Owned h j (interval h) .lds (entry.1 + (other - entry.1)) := by
          rcases own with own | ⟨global, -⟩ | ⟨-, mixes⟩ | ⟨-, -, joins⟩
          · exact (own _ (by omega)).1
          · cases global
          · exact (mixes _ (by omega)).1
          · exact absurd sole (joins.joint low high)
        rwa [Nat.add_sub_cancel' low] at own
      have own : (plan c).Owned h i (interval h) .lds other := by
        obtain ⟨entry, inside', low, high⟩ :=
          (Pending.storesAt_puts (plan c).globalEnd).mp covers
        rcases V.stored w.bound (V.outstanding_issued h i _ w.bound op
          ((subset_outstanding w.vm w.lgkm.sub).subset member)) holds inside' low high with
          ⟨-, own⟩ | ⟨global, -⟩ | ⟨-, -, joins⟩
        · exact own
        · cases global
        · exact absurd sole (joins.joint low high)
      cases Option.some.inj (owner.symm.trans own)
      exact List.Pairwise.forall valid.onceRecent inside recent
        (fun same => landed' (same ▸ member)) other (.inl (here ▸ again)) stores' covers
    · have value := holds.leaves perm ((plan c).ldsAt h (interval h + 1)) again sole covers
      rwa [land] at value
  · obtain ⟨rfl, rfl, rfl⟩ := completes_unique completes completes'
    rw [left, land, after]
    exact Memory.put_covered _ _ _ _ _ (.inr (by
      obtain ⟨entry, inside, covered⟩ :=
        (Pending.storesAt_puts (plan c).globalEnd).mp stores'
      exact ⟨entry, perm'.symm.subset inside, covered⟩))

theorem Choices.steps [Fintype Group] [Nonempty Choice]
    (family : Choices plan cells paths program access start) {count m}
    (steps : Machine.Steps program start count m) :
    ∃ c interval landed, (plan c).Follows (cells c).joint program start interval landed count m := by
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
      (fun final => ∃ c, (plan c).Outcome (cells c) final) limit
      (fun g byte number => ∃ c interval cell, (cells c).joint g interval byte = some cell ∧ cell.number = number) where
  no_fault m h := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    exact inv.no_fault (family.valid c)
  races m h := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    intro g i h' j different a ha b hb space byte shared conflict
    exact (inv.races (family.valid c) different ha hb shared conflict).imp
      (fun ⟨global, cell, same⟩ => ⟨global, ⟨c, cell⟩, same⟩)
      fun ⟨lds, cell, joint, same⟩ => ⟨lds, cell.number, ⟨c, _, cell, joint, rfl⟩, same⟩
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
  leaves m h finished memory left := by
    obtain ⟨c, _, _, inv⟩ := family.reachable h
    exact ⟨c, inv.leaves (family.valid c) finished left⟩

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
    alone sole same
  refine ⟨_, (correct_with_expected _ _ _ _ _ _ _).mp
    { family.correct (family.limited short) with
      races := fun m r g i h j different a ha b hb space byte shared conflict => ?_
      result := fun m r finished => ?_
      leaves := fun m r finished memory left => ?_ }⟩
  · rcases (family.correct (family.limited short)).races m r g i h j different
      a ha b hb space byte shared conflict with ⟨-, ⟨c, cell⟩, -⟩ | ⟨-, _, ⟨c, _, _, joint, -⟩, -⟩
    · exact absurd (alone c byte) cell
    · exact absurd (joint.symm.trans (sole c _ _ byte)) (Option.some_ne_none _)
  · obtain ⟨c, outcome⟩ := (family.correct (family.limited short)).result m r finished
    exact funext fun byte => (outcome.1 byte (alone c byte)).trans (congrFun (same c) byte)
  · obtain ⟨c, outcome⟩ := (family.correct (family.limited short)).leaves m r finished memory left
    exact funext fun byte => (outcome.1 byte (alone c byte)).trans (congrFun (same c) byte)

theorem one_choice_expected : OneChoiceExpected :=
  fun _ _ _ _ _ _ _ _ single sole valid =>
    ⟨fun _ => valid, fun _ _ _ _ _ _ _ _ ⟨_, mixed, _⟩ => absurd mixed (single _ _ _), fun _ _ => rfl,
      fun _ _ _ _ _ ⟨_, joint⟩ => absurd (sole _ _ _) joint⟩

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
  intro Group _ waves program access start shared outcome bound joined launched correct
  refine ⟨fun m reachable => ⟨Machine.footprint_of_no_fault launched correct.no_fault reachable,
    (Machine.frame_of_no_fault launched correct.no_fault reachable).1,
    (Machine.frame_of_no_fault launched correct.no_fault reachable).2, ?_⟩,
    Machine.finishes_of_bound correct.progress correct.terminates .start⟩
  rintro alone sole ⟨g, i, h, j, different, a, ha, b, hb, space, byte, inside, conflict⟩
  exact (correct.races m reachable g i h j different a ha b hb space byte inside conflict).elim
    (alone byte ·.2.1) fun ⟨_, number, listed, _⟩ => sole g byte number listed

end Plan

end AMDGPU
