import AMDGPU.Reconstruct.BarrierMemorySpec
import AMDGPU.Reconstruct.NumberedRun
import AMDGPU.Reconstruct.Sharing

/-! Proof that the loads of a workgroup find behind a barrier what a warp has written before it. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {run : Nat → Machine Group waves} {g : Group} {i : Fin waves} {byte : Nat}

/-- The L1 cache of the workgroup has no old value of the byte. -/
def NoOld (m : Machine Group waves) (g : Group) (byte : Nat) : Prop := ∀ value, m.stale .vector g byte value → value = m.global byte

/-- The step of an operation that does not write the byte leaves it. -/
theorem Move.leaves {m m' : Machine Group waves} (move : Move program m m') {space : Space}
    (silent : ∀ h j, (space = .lds → h = g) → ∀ op ∈ (m.wave h j).outstanding, ¬op.WritesAt space byte) : m'.memory g space byte = m.memory g space byte := by
  rcases move with ⟨-, global, lds⟩ | ⟨_, _, _, _, -, -, -, -, -, global, lds⟩ | ⟨h, j, op, rest, result, allowed, after, taken, -⟩
  · cases space
    · exact congrFun global byte
    · exact congrFun (congrFun lds g) byte
  · cases space
    · exact congrFun global byte
    · exact congrFun (congrFun lds g) byte
  · subst after
    have member : op ∈ (m.wave h j).outstanding := taken.mem_iff.mpr List.mem_cons_self
    cases space with
    | global => exact allowed.kept (silent h j nofun op member)
    | lds =>
      change (m.complete h j op rest result).lds g byte = m.lds g byte
      rw [complete_lds]
      by_cases same : h = g
      · subst same
        rw [Function.update_self, Pending.land_apart (allowed.order .lds) _ (silent h j (fun _ => rfl) op member)]
      · rw [Function.update_of_ne (Ne.symm same)]

/-- A store of the workgroup is still outstanding, or the L1 cache has no old value. -/
theorem store_drops {m m' : Machine Group waves} (step : m.Step program m') (mine : m.Private g byte)
    (others : ∀ h j, (h, j) ≠ (g, i) → ∀ op ∈ (m.wave h j).outstanding, ¬op.WritesAt .global byte)
    (stores : ∀ op ∈ (m.wave g i).outstanding, op.WritesAt .global byte → op.StoresAt .global byte)
    (before : (∃ op ∈ (m.wave g i).outstanding, op.StoresAt .global byte) ∨ NoOld m g byte) :
    (∃ op ∈ (m'.wave g i).outstanding, op.StoresAt .global byte) ∨ NoOld m' g byte := by
  have landed {h j op rest result} (taken : (m.wave h j).outstanding.Perm (op :: rest.outstanding)) (allowed : m.Allows h op result) :
      (∃ op' ∈ ((m.complete h j op rest result).wave g i).outstanding, op'.StoresAt .global byte) ∨ NoOld (m.complete h j op rest result) g byte := by
    have member : op ∈ (m.wave h j).outstanding := taken.mem_iff.mpr List.mem_cons_self
    by_cases writes : op.WritesAt .global byte
    · have here : (h, j) = (g, i) := by
        by_contra apart
        exact others h j apart op member writes
      cases here
      exact .inr fun value old => (old.2.1 ⟨rfl, stores op member writes⟩).elim
    · rcases before with ⟨op', member', there⟩ | none
      · by_cases here : (h, j) = (g, i)
        · cases here
          left
          rw [(complete_queues m g i op rest result).2]
          rcases List.mem_cons.mp (taken.mem_iff.mp member') with same | still
          · exact (writes (same ▸ there.writes)).elim
          · exact ⟨op', still, there⟩
        · left
          rw [Machine.complete_other _ _ _ _ fun same => here same.symm]
          exact ⟨op', member', there⟩
      · right
        intro value old
        refine Eq.trans ?_ (allowed.kept writes).symm
        exact old.1.elim (none value) (mine.current value)
  cases step with
  | @issue h j w issue =>
    refine before.imp (fun ⟨op, member, there⟩ => ⟨op, ?_, there⟩) fun none => none
    by_cases here : (g, i) = (h, j)
    · cases here
      rw [setWave_wave]
      cases issue with
      | regs | wait | barrier | exit => exact member
      | @memory _ _ queue _ _ _ _ =>
        cases queue <;> simp only [Wave.outstanding, Wave.enqueue, List.mem_append, List.mem_singleton] at member ⊢ <;> tauto
    · rw [Machine.setWave_other m w here]
      exact member
  | release h =>
    refine before.imp (fun ⟨op, member, there⟩ => ⟨op, ?_, there⟩) fun none => none
    by_cases here : g = h
    · subst here
      rw [Machine.openBarrier_self]
      split <;> exact member
    · rw [Machine.openBarrier_other m here]
      exact member
  | @completeVm h j op rest result head allowed =>
    exact landed (by simp only [Wave.outstanding, head, List.cons_append]; exact .refl _) allowed
  | @completeLgkm h j before' op rest result split _ allowed =>
    refine landed ?_ allowed
    simp only [Wave.outstanding, split, List.append_assoc, List.cons_append]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  | @completeFlat h j before' op rest result split allowed =>
    refine landed ?_ allowed
    simp only [Wave.outstanding, split]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle

theorem found_later_expected : FoundLaterExpected Group waves := by
  intro program run g i space byte k from' later steps early after idle W
  have quiet (n : Nat) (low : from' ≤ n) (high : n ≤ later) : ∀ h j, (space = .lds → h = g) → ∀ op ∈ ((run n).wave h j).outstanding, ¬op.WritesAt space byte :=
    fun h j group => W.others n (early.trans low) high h j group (.inr low)
  have same : ∀ n, from' ≤ n → n ≤ later → (run n).memory g space byte = (run from').memory g space byte := fun n low => by
    induction n, low using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n low step => exact fun high => ((move_trace steps n).leaves (quiet n low (by omega))).trans (step (by omega))
  refine ⟨same later after le_rfl, fun value => ⟨fun seen => ?_, fun equal => .inl (equal.trans (same later after le_rfl).symm)⟩⟩
  rw [← same later after le_rfl]
  rcases seen with now | ⟨rfl, seen⟩ | ⟨h, j, group, op, member, shows⟩
  · exact now
  swap
  · exact (quiet later after le_rfl h j group op member shows.writesAt).elim
  obtain ⟨mine, store, stores⟩ := W.global rfl
  have all : ∀ n, k ≤ n → n ≤ later → (run n).Private g byte ∧ ((∃ op ∈ ((run n).wave g i).outstanding, op.StoresAt .global byte) ∨ NoOld (run n) g byte) := by
    intro n low
    induction n, low using Nat.le_induction with
    | base => exact fun _ => ⟨mine, .inl store⟩
    | succ n low step =>
      intro high
      obtain ⟨mine, before⟩ := step (by omega)
      rcases steps n with equal | next
      · rw [equal]; exact ⟨mine, before⟩
      · refine ⟨next.keeps_private mine fun h j apart => W.others n low (by omega) h j nofun (.inl fun same => apart (congrArg Prod.fst same)),
          store_drops next mine (fun h j apart => W.others n low (by omega) h j nofun (.inl apart)) (fun op member writes => ?_) before⟩
        rcases Nat.lt_or_ge n from' with soon | late
        · exact stores n low soon op member writes
        · exact (quiet n late (by omega) g i nofun op member writes).elim
  obtain ⟨mine, none⟩ := all later (early.trans after) le_rfl
  rcases none with ⟨op, member, stores⟩ | none
  · exact (quiet later after le_rfl g i nofun op member stores.writes).elim
  · exact seen.elim (mine.current value) (none value)

/-- Between two steps with different numbers a round ends whose number is that of the first. -/
theorem round_ends {base warps : Nat} {site : Nat → Fin waves} {rounds : Nat → WarpRound} (moves : BarrierMoves program run g base warps site rounds) {t n : Nat}
    (more : (rounds t).number < (rounds n).number) : ∃ u < n, (rounds u).number = (rounds t).number ∧ (rounds u).number < (rounds (u + 1)).number := by
  have step : ∀ k, (rounds k).number ≤ (rounds (k + 1)).number := fun k => by
    rcases moves k with same | ⟨warp, -, -, _, ⟨-, next⟩ | ⟨-, next⟩⟩
    · rw [same]
    · rw [next]; exact settle_number { rounds k with arrived := (rounds k).arrived ++ [warp] }
    · rw [next]; exact settle_number { rounds k with ended := (rounds k).ended ++ [warp] }
  have rises : ∀ a b, a ≤ b → (rounds a).number ≤ (rounds b).number := fun a b before => by
    induction b, before using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (step b)
  have before : t < n := by
    by_contra late
    have := rises n t (by omega)
    omega
  induction n, (before : t + 1 ≤ n) using Nat.le_induction with
  | base => exact ⟨t, by omega, rfl, more⟩
  | succ n after ih =>
    by_cases now : (rounds t).number < (rounds n).number
    · obtain ⟨u, low, rest⟩ := ih now
      exact ⟨u, by omega, rest⟩
    · have := rises t n (by omega)
      exact ⟨n, by omega, by omega, by omega⟩

theorem barrier_hand_off_expected : BarrierHandOffExpected Group waves := by
  intro program run g base warps site rounds R B t n more writer small
  obtain ⟨u, before, number, ended⟩ := round_ends B.moves more
  obtain ⟨s, low, from', there⟩ := B.full u ended writer small
  have idle : from' ≤ s ∧ ((run from').wave g (site writer)).outstanding = [] := by
    rcases there with ⟨⟨_, _, _, _, -, -, rests, -, after, -⟩, -⟩ | ⟨⟨_, _, _, _, -, -, rests, -, after, -⟩, -⟩ <;> exact ⟨after, rests.idle⟩
  refine ⟨from', s, idle.1, by omega, idle.2, there.imp_left fun ⟨visit, same, next⟩ => ⟨visit, same.trans number, next⟩, fun space byte k later early late W => ?_⟩
  exact found_later_expected program run g _ space byte k from' later R.steps early (by omega) idle.2 W

/-! ### A store that is handed over -/

namespace HandedStore

def store : Pending := .store .global [(0, 1)]

def start : Machine Unit 1 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs := { sgpr := fun _ => 0, vgpr := fun _ => Vector.replicate 64 0, scc := false }, pc := 0, vm := [store] }

def next : Machine Unit 1 := start.complete () 0 store { start.wave () 0 with vm := [] } (start.coherent () store)

def execution (n : Nat) : Machine Unit 1 := if n = 0 then start else next

end HandedStore

open HandedStore in
theorem one_writer_expected : OneWriterExpected := by
  have step : start.Step (fun _ => none) next := .completeVm () 0 rfl (start.allows_coherent () store)
  have idle : (next.wave () 0).outstanding = [] := by rw [next, complete_wave]; rfl
  have stored : store.StoresAt .global 0 := ⟨(0, 1), List.mem_singleton.mpr rfl, le_rfl, by decide⟩
  refine ⟨fun _ => none, execution, fun n => ?_, idle, fun later _ => ⟨fun n _ _ h j _ other => ?_, fun _ => ⟨?_, ⟨store, List.mem_singleton.mpr rfl, stored⟩, ?_⟩⟩, ?_⟩
  · cases n with
    | zero => exact .inr step
    | succ n => exact .inl rfl
  · cases Subsingleton.elim j 0
    have : n ≠ 0 := by
      rintro rfl
      exact other.elim (fun apart => apart rfl) (by omega)
    rw [execution, ite_eq_right this, idle]
    nofun
  · exact (Machine.settled_of_stale (m := start) (fun _ _ _ _ old => old) 0).private _
  · intro n _ early op member _
    cases (by omega : n = 0)
    cases List.mem_singleton.mp member
    exact stored
  · change next.global 0 ≠ start.global 0
    decide

end AMDGPU.Lowering.Rows
