import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.HandOffSpec
import AMDGPU.Reconstruct.PipelineRun

/-! Proofs of the statements in `HandOffSpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU

/-- An operation may only show a value early where it writes. -/
theorem Pending.Early.writesAt {op : Pending} {space : Space} {byte : Nat} {value : BitVec 8} (early : op.Early space byte value) :
    op.WritesAt space byte := by
  rcases early with ⟨entry, stored, k, small, rfl, -⟩ | ⟨-, writes⟩
  · refine ⟨entry, ?_, Nat.le_add_right _ _, by omega⟩
    cases op <;> first | exact stored | simp [Pending.stores] at stored
  · exact writes

namespace Pipeline

open Model

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

/-- A byte that a step changes is written by an operation that completes in it. -/
theorem changed_step {m m' : Machine Group waves} (step : m.Step program m') {g : Group} {space : Space} {byte : Nat}
    (changed : m'.memory g space byte ≠ m.memory g space byte) : ∃ h i, (space = .lds → h = g) ∧ m'.wave h i ≠ m.wave h i ∧
      ∃ op ∈ (m.wave h i).outstanding, op.WritesAt space byte := by
  have wrote {h i op rest result} (member : op ∈ (m.wave h i).outstanding) (shorter : rest.outstanding.length < (m.wave h i).outstanding.length)
      (chosen : m.Allows h op result) (same' : m' = m.complete h i op rest result) : ∃ h i, (space = .lds → h = g) ∧ m'.wave h i ≠ m.wave h i ∧
        ∃ op ∈ (m.wave h i).outstanding, op.WritesAt space byte := by
    subst same'
    have moved : (m.complete h i op rest result).wave h i ≠ m.wave h i := fun same => by
      rw [Machine.complete_self] at same
      exact absurd (congrArg (fun w => w.outstanding.length) same) (Nat.ne_of_lt shorter)
    cases space with
    | global =>
      refine ⟨h, i, nofun, moved, op, member, ?_⟩
      by_contra apart
      exact changed (Pending.land_apart (chosen.order .global) m.global apart)
    | lds =>
      by_cases group : g = h
      · subst group
        refine ⟨g, i, fun _ => rfl, moved, op, member, ?_⟩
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

theorem owned_expected : OwnedExpected := by
  intro Group _ waves ι _ _ program start S P uses obeys plan covers planned m reachable
  obtain ⟨s, reached, stage, order⟩ := passed_expected Group waves ι program start S P obeys plan m reachable
  refine ⟨s, reached, stage, fun i space byte used => ?_⟩
  -- No other wave has an operation that writes the byte.
  have alone (h : Group) (j : Fin waves) (other : (h, j) ≠ S.site i) (shared : space = .lds → h = (S.site i).1) :
      ∀ op ∈ (m.wave h j).outstanding, ¬op.WritesAt space byte := by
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
  refine ⟨fun m' step same => ?_, fun lds quiet => ?_⟩
  · by_contra changed
    obtain ⟨h, j, shared, moved, op, member, writes⟩ := changed_step step changed
    refine alone h j (fun here => moved ?_) shared op member writes
    have := same; unfold Stages.wave at this; rwa [← here] at this
  · subst lds
    refine visible_only fun j op member writes => ?_
    by_cases here : ((S.site i).1, j) = S.site i
    · have : j = (S.site i).2 := congrArg Prod.snd here
      subst this
      exact quiet op member writes
    · exact alone _ j here (fun _ => rfl) op member writes

theorem hand_off_expected : HandOffExpected := by
  intro Group _ waves ι _ _ program start S P uses obeys plan covers run E
  refine ⟨fun n => (follow obeys E n).1, follow_run obeys E, fun n => (follow obeys E n).2.stage, ?_⟩
  intro i k j l space byte shared read apart others
  have reached (n : Nat) : S.model.Reachable (follow obeys E n).1 := by
    induction n with
    | zero => exact .start
    | succ n ih =>
      rcases (follow_step obeys E n).1 with same | ⟨i, step⟩
      · rw [same]; exact ih
      · exact ih.step i step
  have order (n : Nat) := (ordered_expected _ _ P plan _ (reached n)).2.2.2
  have grows (i : ι) {n later : Nat} (after : n ≤ later) : (follow obeys E n).1.pos i ≤ (follow obeys E later).1.pos i := by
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
  -- Nothing writes the byte between the arrival and the last read.
  have quiet (n : Nat) (arrived : k < (follow obeys E n).1.pos i) (before : (follow obeys E n).1.pos j ≤ l) (h : Group) (w : Fin waves)
      (shared' : space = .lds → h = (S.site j).1) : ∀ op ∈ ((run n).wave h w).outstanding, ¬op.WritesAt space byte := by
    intro op member writes
    by_cases inside : ∃ i', S.site i' = (h, w)
    · obtain ⟨i', here⟩ := inside
      have wave : S.wave (run n) i' = (run n).wave h w := by unfold Stages.wave; rw [here]
      have write := (covers.own i' _ _ _ ((follow obeys E n).2.stage i') op (wave ▸ member) space byte).1 writes
      rcases others i' _ _ write (of_write op) (fun lds => by rw [here]; exact shared' lds) with
        ⟨rfl, early⟩ | first | ⟨rfl, late⟩ | after
      · omega
      · exact lt_irrefl _ (not_yet (order n) first arrived.le)
      · omega
      · exact absurd (not_yet (order n) after le_rfl) (by omega)
    · push Not at inside
      exact covers.outside _ (E.reachable n) h w inside op member j l space byte _ read shared' writes
  refine ⟨fun n past => not_yet (order n) apart past, fun n later arrived after before => ?_⟩
  have same : (run later).memory (S.site j).1 space byte = (run n).memory (S.site j).1 space byte := by
    clear read
    induction later, after using Nat.le_induction with
    | base => rfl
    | succ later after ih =>
      have still := (grows j (Nat.le_succ later)).trans before
      refine Eq.trans ?_ (ih still)
      by_contra changed
      obtain ⟨h, w, shared', -, op, member, writes⟩ := changed_step (E.step later) changed
      exact quiet later (arrived.trans_le (grows i after)) still h w shared' op member writes
  refine ⟨same, fun lds cache value => ?_⟩
  subst lds
  have now : (run later).lds (S.site j).1 byte = (run n).lds (S.site j).1 byte := same
  rw [← now]
  exact visible_only (fun w => quiet later (arrived.trans_le (grows i after)) before _ w fun _ => rfl) cache value

end Pipeline

end AMDGPU
