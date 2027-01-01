import AMDGPU.Reconstruct.Loads
import AMDGPU.Semantics.MachineRun

/-!
Bytes that an execution does not read have no influence on it. `runApart?` runs a schedule and checks
that every global operation it completes stays apart from a set of bytes. The same schedule then runs
from any memory that differs only there, with the same waves, and leaves the same bytes elsewhere.
-/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The operation an agent is about to complete. -/
def completing (m : Machine Group waves) : Agent Group waves → Option Pending
  | .vm g i => (m.wave g i).vm.head?
  | .lgkm g i position => ((m.wave g i).lgkm.drop position).head?
  | .flat g i position => ((m.wave g i).flat.drop position).head?
  | .issue .. | .barrier .. => none

/-- The operation is no atomic, and its global loads are at addresses for which `apart` holds. -/
def _root_.AMDGPU.Pending.loadsApart (apart : Nat → Bool) (op : Pending) : Bool :=
  !op.isLate && (op.space == .lds || op.reads.all fun entry => apart entry.2)

def runApart? (program : Program) (apart : Nat → Bool) (m : Machine Group waves) :
    List (Agent Group waves) → Option (Machine Group waves)
  | [] => some m
  | agent :: rest => if (m.completing agent).all (·.loadsApart apart) then
      (m.act? program agent).bind (runApart? program apart · rest) else none

/-- The two machines differ at most in global memory at hidden bytes, and in what caches may hold. -/
structure Agree (hidden : Nat → Prop) (m n : Machine Group waves) : Prop where
  wave : n.wave = m.wave
  lds : n.lds = m.lds
  global : ∀ byte, ¬hidden byte → n.global byte = m.global byte

variable {program : Program} {apart : Nat → Bool} {hidden : Nat → Prop}

theorem run?_of_runApart? : ∀ {schedule} {m m' : Machine Group waves},
    m.runApart? program apart schedule = some m' → m.run? program schedule = some m'
  | [], _, _, run => run
  | agent :: rest, m, m', run => by
    simp only [runApart?] at run
    split at run
    · obtain ⟨middle, acts, run⟩ := Option.bind_eq_some_iff.mp run
      exact Option.bind_eq_some_iff.mpr ⟨middle, acts, run?_of_runApart? run⟩
    · cases run

theorem writes_same (list : List (Nat × Word)) (byte : Nat) : ∀ {a b : Memory}, a byte = b byte →
    a.writes list byte = b.writes list byte := by
  induction list with
  | nil => exact id
  | cons entry rest ih => exact fun same => ih (by simp only [Memory.write, same])

theorem put_same (size : Nat) (list : List (Nat × Word)) (byte : Nat) : ∀ {a b : Memory}, a byte = b byte →
    a.put size list byte = b.put size list byte := by
  induction list with
  | nil => exact id
  | cons entry rest ih => exact fun same => ih (by simp only [same])

theorem land_same {op : Pending} (plain : op.isLate = false) (order : List (Nat × Word)) {byte : Nat}
    {a b : Memory} (same : a byte = b byte) : op.land a order byte = op.land b order byte := by
  cases op with
  | rmw | lanewise | fill => cases plain
  | store => exact writes_same _ _ same
  | _ => exact put_same _ _ _ same

theorem Agree.complete {m n : Machine Group waves} (agree : Agree hidden m n)
    (covers : ∀ address, apart address = true → ∀ k < 8, ¬hidden (address + k)) {op : Pending}
    (loads : op.loadsApart apart = true) (g : Group) (i : Fin waves) (rest : Wave) :
    Agree hidden (m.complete g i op rest (m.coherent g op)) (n.complete g i op rest (n.coherent g op)) := by
  simp only [Pending.loadsApart, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true] at loads
  obtain ⟨plain, reads⟩ := loads
  have together : op.Together := by rintro atomic rfl; cases plain
  have views (x : Machine Group waves) : (x.coherent g op).views = fun _ _ => x.memory g op.space := by
    cases op <;> first | rfl | cases plain
  have order (space : Space) : (n.coherent g op).order space = (m.coherent g op).order space := by
    cases op <;> first | rfl | cases plain
  have small : op.size ≤ 8 := by
    cases op <;> simp only [Pending.size, NarrowLoad.size, Atomic.size] <;> (try split) <;> omega
  have regs : rest.regs.setAll (op.loaded (n.coherent g op).views) =
      rest.regs.setAll (op.loaded (m.coherent g op).views) := by
    rw [views, views, Pending.loaded_congr op _ (fun _ => n.memory g op.space) together
      (fun _ _ _ _ _ _ => rfl), Pending.loaded_congr op _ (fun _ => n.memory g op.space) together]
    intro entry member k bound _ _
    rcases reads with shared | reads
    · rw [shared]; exact congrFun (congrFun agree.lds g).symm _
    · cases space : op.space with
      | lds => exact congrFun (congrFun agree.lds g).symm _
      | global => exact (agree.global _ (covers _ (reads entry member) k (by omega))).symm
  refine ⟨?_, ?_, fun byte shown => ?_⟩
  · simp only [Machine.complete, setWave, regs, agree.wave]
  · simp only [Machine.complete, setWave, order, agree.lds]
  · simp only [Machine.complete, setWave, order, Machine.found, Pending.isAtomic_late plain, Bool.cond_false]
    exact land_same plain _ (agree.global byte shown)

theorem Agree.act {m n m' : Machine Group waves} (agree : Agree hidden m n)
    (covers : ∀ address, apart address = true → ∀ k < 8, ¬hidden (address + k)) {agent : Agent Group waves}
    (loads : (m.completing agent).all (·.loadsApart apart) = true)
    (acts : m.act? program agent = some m') : ∃ n', n.act? program agent = some n' ∧ Agree hidden m' n' := by
  cases agent with
  | issue g i =>
    simp only [act?, Option.map_eq_some_iff] at acts ⊢
    obtain ⟨w, issued, rfl⟩ := acts
    refine ⟨_, ⟨w, agree.wave ▸ issued, rfl⟩, ?_, agree.lds, agree.global⟩
    simp only [setWave, agree.wave]
  | barrier g =>
    simp only [act?, agree.wave] at acts ⊢
    split at acts
    · cases acts
      rename_i opens
      exact ⟨n.openBarrier g, by rw [ite_eq_left opens], by simp only [openBarrier, agree.wave],
        agree.lds, agree.global⟩
    · cases acts
  | vm g i =>
    simp only [act?, completing, agree.wave] at acts loads ⊢
    cases queue : (m.wave g i).vm with
    | nil => simp [queue] at acts
    | cons op rest =>
      simp only [queue, List.head?_cons, Option.all_some, Option.some.injEq] at acts loads ⊢
      exact ⟨_, rfl, acts ▸ agree.complete covers loads g i _⟩
  | lgkm g i position =>
    simp only [act?, completing, agree.wave] at acts loads ⊢
    cases queue : (m.wave g i).lgkm.drop position with
    | nil => simp [queue] at acts
    | cons op rest =>
      simp only [queue, List.head?_cons, Option.all_some] at acts loads ⊢
      split at acts
      · rename_i first
        simp only [Option.some.injEq] at acts
        exact ⟨_, by rw [ite_eq_left first], acts ▸ agree.complete covers loads g i _⟩
      · cases acts
  | flat g i position =>
    simp only [act?, completing, agree.wave] at acts loads ⊢
    cases queue : (m.wave g i).flat.drop position with
    | nil => simp [queue] at acts
    | cons op rest =>
      simp only [queue, List.head?_cons, Option.all_some, Option.some.injEq] at acts loads ⊢
      exact ⟨_, rfl, acts ▸ agree.complete covers loads g i _⟩

theorem Agree.run (covers : ∀ address, apart address = true → ∀ k < 8, ¬hidden (address + k)) :
    ∀ {schedule} {m n m' : Machine Group waves}, Agree hidden m n →
      m.runApart? program apart schedule = some m' →
      ∃ n', n.run? program schedule = some n' ∧ Agree hidden m' n'
  | [], _, n, _, agree, run => ⟨n, rfl, Option.some.inj run ▸ agree⟩
  | agent :: rest, m, n, m', agree, run => by
    simp only [runApart?] at run
    split at run
    · rename_i loads
      obtain ⟨middle, acts, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨other, acts, agree⟩ := agree.act covers loads acts
      obtain ⟨n', run, agree⟩ := Agree.run covers agree run
      exact ⟨n', Option.bind_eq_some_iff.mpr ⟨other, acts, run⟩, agree⟩
    · cases run

end AMDGPU.Machine
