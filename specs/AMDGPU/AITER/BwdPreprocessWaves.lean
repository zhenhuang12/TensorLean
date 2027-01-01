import AMDGPU.Reconstruct.Loads
import AMDGPU.Semantics.MachineRun

/-!
An execution of a workgroup up to and past one barrier, evaluated wave by wave. The waves take turns.
The memory that a wave finds is a term that runs the waves before it. An evaluation of one wave only
unfolds this term where control flow or an address depends on memory, so the waves are separate and small
evaluations in the kernel.

`check` is a condition on the operations that complete. If it keeps global loads apart from some bytes,
two launches whose memories differ only there run alike.
-/

namespace AMDGPU.Machine

/-- Words written to the two spaces, in order. -/
structure Written where
  global : List (Nat × Word) := []
  lds : List (Nat × Word) := []

def Written.append (a b : Written) : Written := ⟨a.global ++ b.global, a.lds ++ b.lds⟩

/-- What one wave does. -/
inductive Act where
  | issue
  | vm
  | lgkm (position : Nat)

/-- The operation writes nothing, or it is a store of whole words. -/
def _root_.AMDGPU.Pending.simple : Pending → Bool
  | .store .. => true
  | op => !op.isLate && (op.written .global).isEmpty && (op.written .lds).isEmpty

/-- The memory is chosen before the registers are written, so that the registers after a global load do not mention
LDS. The kernel computes with numbers only in terms without free variables. -/
def finish (check : Pending → Bool) (global lds : Memory) (op : Pending) (rest : Wave) :
    Option (Wave × Written) :=
  if op.simple && check op then
    let after (memory : Memory) : Option (Wave × Written) :=
      some ({ rest with regs := rest.regs.setAll (op.loaded fun _ _ => memory) }, ⟨op.written .global, op.written .lds⟩)
    match op.space with | .global => after global | .lds => after lds
  else none

theorem finish_eq (check : Pending → Bool) (global lds : Memory) (op : Pending) (rest : Wave) :
    finish check global lds op rest = if op.simple && check op then
      some ({ rest with regs := rest.regs.setAll (op.loaded fun _ _ =>
          match op.space with | .global => global | .lds => lds) },
        ⟨op.written .global, op.written .lds⟩)
    else none := by
  unfold finish
  cases op.space <;> rfl

def waveAct? (program : Program) (check : Pending → Bool) (global lds : Memory) (w : Wave) :
    Act → Option (Wave × Written)
  | .issue => (issue? program w).map (·, {})
  | .vm =>
    match w.vm with
    | op :: rest => finish check global lds op { w with vm := rest }
    | [] => none
  | .lgkm position =>
    match w.lgkm.drop position with
    | op :: after =>
      if op.cache = .scalar ∨ ∀ old ∈ w.lgkm.take position, old.cache = .scalar then
        finish check global lds op { w with lgkm := w.lgkm.take position ++ after }
      else none
    | [] => none

/-- The memory after some writes. Without a write it is the same term, which keeps evaluation short. -/
def written? {α : Type} (memory : Memory) (list : List (Nat × Word)) (next : Memory → α) : α :=
  match list with
  | [] => next memory
  | entry :: rest => next (memory.writes (entry :: rest))

theorem written?_eq {α : Type} (memory : Memory) (list : List (Nat × Word)) (next : Memory → α) :
    written? memory list next = next (memory.writes list) := by
  cases list <;> rfl

def waveRun? (program : Program) (check : Pending → Bool) (global lds : Memory) (w : Wave) :
    List Act → Option (Wave × Written)
  | [] => some (w, {})
  | act :: rest =>
    match waveAct? program check global lds w act with
    | none => none
    | some (w, first) =>
      match written? global first.global fun global => written? lds first.lds fun lds =>
          waveRun? program check global lds w rest with
      | none => none
      | some (w, second) => some (w, first.append second)

def unchecked : Pending → Bool := fun _ => true

section Crosses

variable {waves : Nat} (program : Program) (first second : Fin waves → List Act)
  (global lds : Memory) (w : Fin waves → Wave)

/-- LDS after the waves below a number have reached the barrier. -/
def ldsAt : Nat → Memory
  | 0 => lds
  | count + 1 => if inside : count < waves then
      match waveRun? program unchecked global (ldsAt count) (w ⟨count, inside⟩) (first ⟨count, inside⟩) with
      | none => ldsAt count
      | some (_, writes) => (ldsAt count).writes writes.lds
    else ldsAt count

/-- A wave past the barrier. -/
def released (i : Fin waves) : Wave :=
  match waveRun? program unchecked global (ldsAt program first global lds w i) (w i) (first i) with
  | none => w i
  | some (w, _) => { w with status := .running }

/-- Global memory and LDS after the waves below a number have had their second turn. -/
def memoryAt : Nat → Memory × Memory
  | 0 => (global, ldsAt program first global lds w waves)
  | count + 1 => if inside : count < waves then
      match waveRun? program unchecked (memoryAt count).1 (memoryAt count).2
          (released program first global lds w ⟨count, inside⟩) (second ⟨count, inside⟩) with
      | none => memoryAt count
      | some (_, writes) => ((memoryAt count).1.writes writes.global, (memoryAt count).2.writes writes.lds)
    else memoryAt count

/-- Wave `i` runs up to the barrier, without a write to global memory, and from there to a state with the
property. If `quiet` holds, it does not write to global memory then either. -/
def crosses (check : Pending → Bool) (quiet : Bool) (holds : Wave → Bool) (i : Fin waves) : Bool :=
  match waveRun? program check global (ldsAt program first global lds w i) (w i) (first i) with
  | none => false
  | some (v, writes) => writes.global.isEmpty && v.status == .barrier &&
    match waveRun? program check (memoryAt program first second global lds w i).1
        (memoryAt program first second global lds w i).2 { v with status := .running } (second i) with
    | none => false
    | some (v, writes) => (!quiet || writes.global.isEmpty) && holds v

end Crosses

/-! ### The machine takes these steps -/

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {check : Pending → Bool}

/-- Only wave `i` of workgroup `g` and memory change. -/
structure Moved (m m' : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) (writes : Written) :
    Prop where
  wave : m'.wave = Function.update m.wave g (Function.update (m.wave g) i w)
  global : m'.global = m.global.writes writes.global
  lds : m'.lds g = (m.lds g).writes writes.lds
  others : ∀ h, h ≠ g → m'.lds h = m.lds h

theorem writes_append (memory : Memory) (a b : List (Nat × Word)) :
    memory.writes (a ++ b) = (memory.writes a).writes b := List.foldl_append

theorem finish_moves {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest w : Wave}
    {writes : Written} (done : finish check m.global (m.lds g) op rest = some (w, writes)) :
    Moved m (m.complete g i op rest (m.coherent g op)) g i w writes := by
  rw [finish_eq] at done
  split at done
  · rename_i both
    simp only [Bool.and_eq_true] at both
    simp only [Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    have simple := both.1
    have plain : op.isLate = false := by
      cases op <;> first | rfl | simp [Pending.simple, Pending.isLate] at simple
    have views : (m.coherent g op).views = fun _ _ => m.memory g op.space := by
      cases op <;> first | rfl | cases plain
    have order (space : Space) : (m.coherent g op).order space = op.written space := by
      cases op <;> first | rfl | cases plain
    have lands (memory : Memory) (space : Space) :
        op.land memory (op.written space) = memory.writes (op.written space) := by
      cases op with
      | store => rfl
      | rmw | lanewise | fill => cases plain
      | _ =>
        simp only [Pending.simple, Bool.and_eq_true, List.isEmpty_iff] at simple
        cases space <;> simp only [simple.1.2, simple.2] <;> rfl
    have here : m.found g op (m.coherent g op) = m.memory g := by
      have atomic : op.isAtomic = false := by cases op <;> first | rfl | cases plain
      funext space
      cases space <;> simp only [Machine.found, atomic, Bool.cond_false] <;> rfl
    refine ⟨?_, ?_, ?_, fun h other => ?_⟩
    · simp only [Machine.complete, setWave, views, Machine.memory]
      cases op.space <;> rfl
    · simp only [Machine.complete, setWave, order, here, lands]; rfl
    · simp only [Machine.complete, setWave, order, here, lands, Function.update_self]
    · simp only [Machine.complete, setWave, Function.update_of_ne other]
  · cases done

def Act.agent (g : Group) (i : Fin waves) : Act → Agent Group waves
  | .issue => .issue g i
  | .vm => .vm g i
  | .lgkm position => .lgkm g i position

theorem act_moves {m : Machine Group waves} {g : Group} {i : Fin waves} {act : Act} {w : Wave}
    {writes : Written} (done : waveAct? program check m.global (m.lds g) (m.wave g i) act = some (w, writes)) :
    ∃ m', m.act? program (act.agent g i) = some m' ∧ Moved m m' g i w writes := by
  cases act with
  | issue =>
    simp only [waveAct?, Option.map_eq_some_iff, Prod.mk.injEq] at done
    obtain ⟨_, issued, rfl, rfl⟩ := done
    exact ⟨m.setWave g i _, by simp only [Act.agent, act?, issued, Option.map_some], rfl, rfl, rfl, fun _ _ => rfl⟩
  | vm =>
    simp only [waveAct?] at done
    cases queue : (m.wave g i).vm with
    | nil => simp [queue] at done
    | cons op rest =>
      simp only [queue] at done
      exact ⟨_, by simp only [Act.agent, act?, queue], finish_moves done⟩
  | lgkm position =>
    simp only [waveAct?] at done
    cases queue : (m.wave g i).lgkm.drop position with
    | nil => simp [queue] at done
    | cons op after =>
      simp only [queue] at done
      split at done
      · rename_i first
        exact ⟨_, by simp only [Act.agent, act?, queue, ite_eq_left first], finish_moves done⟩
      · cases done

theorem run_moves {g : Group} {i : Fin waves} : ∀ {acts : List Act} {m : Machine Group waves} {w : Wave}
    {writes : Written}, waveRun? program check m.global (m.lds g) (m.wave g i) acts = some (w, writes) →
    ∃ m', m.run? program (acts.map (Act.agent g i)) = some m' ∧ Moved m m' g i w writes
  | [], m, w, writes, done => by
    simp only [waveRun?, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    exact ⟨m, rfl, by simp only [Function.update_eq_self], rfl, rfl, fun _ _ => rfl⟩
  | act :: rest, m, w, writes, done => by
    simp only [waveRun?, written?_eq] at done
    split at done
    · cases done
    rename_i v first acted
    split at done
    · cases done
    rename_i w' second ran
    simp only [Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨n, acts, moved⟩ := act_moves acted
    have here : n.wave g i = v := by simp only [moved.wave, Function.update_self]
    rw [← moved.global, ← moved.lds, ← here] at ran
    obtain ⟨m', runs, moved'⟩ := run_moves ran
    refine ⟨m', by simp only [List.map_cons, run?, acts, Option.bind_some, runs], ?_, ?_, ?_, fun h other => ?_⟩
    · rw [moved'.wave, moved.wave]
      simp only [Function.update_self, Function.update_idem]
    · rw [moved'.global, moved.global, Written.append, writes_append]
    · rw [moved'.lds, moved.lds, Written.append, writes_append]
    · rw [moved'.others h other, moved.others h other]

theorem run_append (program : Program) : ∀ (first second : List (Agent Group waves)) (m : Machine Group waves),
    m.run? program (first ++ second) = (m.run? program first).bind (run? program · second)
  | [], _, _ => rfl
  | agent :: rest, second, m => by
    simp only [List.cons_append, run?]
    cases m.act? program agent with
    | none => rfl
    | some m => exact run_append program rest second m

/-! ### Hidden bytes -/

variable {hidden : Nat → Prop} {global other lds : Memory}

/-- Global loads that pass the check do not see the hidden bytes. -/
def Hides (check : Pending → Bool) (hidden : Nat → Prop) : Prop :=
  ∀ op, check op = true → op.space = .global → ∀ entry ∈ op.reads, ∀ k < 8, ¬hidden (entry.2 + k)

theorem writes_same (list : List (Nat × Word)) (byte : Nat) : ∀ {a b : Memory}, a byte = b byte →
    a.writes list byte = b.writes list byte := by
  induction list with
  | nil => exact id
  | cons entry rest ih => exact fun same => ih (by simp only [Memory.write, same])

theorem finish_same (same : ∀ byte, ¬hidden byte → other byte = global byte)
    (covers : Hides check hidden) (op : Pending) (rest : Wave)
    {result : Wave × Written} (done : finish check global lds op rest = some result) :
    finish check other lds op rest = some result := by
  rw [finish_eq] at done ⊢
  split at done
  · rename_i both
    rw [ite_eq_left both, ← done]
    rw [Bool.and_eq_true] at both
    obtain ⟨simple, passes⟩ := both
    have plain : op.isLate = false := by
      cases op <;> first | rfl | simp [Pending.simple, Pending.isLate] at simple
    have together : op.Together := by rintro atomic rfl; cases plain
    have small : op.size ≤ 8 := by
      cases op <;> simp only [Pending.size, NarrowLoad.size, Atomic.size] <;> (try split) <;> omega
    cases space : op.space with
    | lds => rfl
    | global =>
      have loads := Pending.loaded_congr op (fun _ _ => other) (fun _ => global) together
        (fun entry member k bound _ _ => same _ (covers op passes space entry member k (by omega)))
      have again := Pending.loaded_congr op (fun _ _ => global) (fun _ => global) together
        (fun _ _ _ _ _ _ => rfl)
      simp only [loads, again]
  · cases done

theorem waveAct_same (same : ∀ byte, ¬hidden byte → other byte = global byte)
    (covers : Hides check hidden) {w : Wave} {act : Act}
    {result : Wave × Written} (done : waveAct? program check global lds w act = some result) :
    waveAct? program check other lds w act = some result := by
  cases act with
  | issue => exact done
  | vm =>
    simp only [waveAct?] at done ⊢
    split at done
    · exact finish_same same covers _ _ done
    · cases done
  | lgkm position =>
    simp only [waveAct?] at done ⊢
    split at done
    · split at done
      · rename_i first
        rw [ite_eq_left first]
        exact finish_same same covers _ _ done
      · cases done
    · cases done

theorem waveRun_same (covers : Hides check hidden) :
    ∀ {acts : List Act} {global other lds : Memory} {w : Wave} {result : Wave × Written},
      (∀ byte, ¬hidden byte → other byte = global byte) →
      waveRun? program check global lds w acts = some result →
      waveRun? program check other lds w acts = some result
  | [], _, _, _, _, _, _, done => done
  | act :: rest, global, other, lds, w, result, same, done => by
    simp only [waveRun?, written?_eq] at done ⊢
    split at done
    · cases done
    rename_i v first acted
    rw [waveAct_same same covers acted]
    split at done
    · cases done
    rename_i ran
    rw [waveRun_same covers (fun byte shown => writes_same _ byte (same byte shown)) ran]
    exact done

/-! ### Splitting a check -/

theorem finish_mono {a b : Pending → Bool} (weaker : ∀ op, a op = true → b op = true) {op : Pending} {rest : Wave}
    {result : Wave × Written} (done : finish a global lds op rest = some result) :
    finish b global lds op rest = some result := by
  rw [finish_eq] at done ⊢
  split at done
  · rename_i both
    rw [Bool.and_eq_true] at both
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨both.1, weaker op both.2⟩)]
    exact done
  · cases done

theorem waveAct_mono {a b : Pending → Bool} (weaker : ∀ op, a op = true → b op = true) {w : Wave} {act : Act}
    {result : Wave × Written} (done : waveAct? program a global lds w act = some result) :
    waveAct? program b global lds w act = some result := by
  cases act with
  | issue => exact done
  | vm =>
    simp only [waveAct?] at done ⊢
    split at done
    · exact finish_mono weaker done
    · cases done
  | lgkm position =>
    simp only [waveAct?] at done ⊢
    split at done
    · split at done
      · rename_i first
        rw [ite_eq_left first]
        exact finish_mono weaker done
      · cases done
    · cases done

theorem waveRun_mono {a b : Pending → Bool} (weaker : ∀ op, a op = true → b op = true) :
    ∀ {acts : List Act} {global lds : Memory} {w : Wave} {result : Wave × Written},
      waveRun? program a global lds w acts = some result → waveRun? program b global lds w acts = some result
  | [], _, _, _, _, done => done
  | act :: rest, global, lds, w, result, done => by
    simp only [waveRun?, written?_eq] at done ⊢
    split at done
    · cases done
    rename_i acted
    rw [waveAct_mono weaker acted]
    split at done
    · cases done
    rename_i ran
    rw [waveRun_mono weaker ran]
    exact done

theorem waveRun_both {a b : Pending → Bool} :
    ∀ {acts : List Act} {global lds : Memory} {w : Wave} {result other : Wave × Written},
      waveRun? program a global lds w acts = some result → waveRun? program b global lds w acts = some other →
      waveRun? program (fun op => a op && b op) global lds w acts = some result
  | [], _, _, _, _, _, done, _ => done
  | act :: rest, global, lds, w, result, other, done, again => by
    simp only [waveRun?, written?_eq] at done again ⊢
    split at done
    · cases done
    rename_i v writes acted
    split at again
    · cases again
    rename_i v' writes' acted'
    have both : waveAct? program (fun op => a op && b op) global lds w act = some (v, writes) := by
      have finished {op : Pending} {rest : Wave} (one : finish a global lds op rest = some (v, writes))
          (two : finish b global lds op rest = some (v', writes')) :
          finish (fun op => a op && b op) global lds op rest = some (v, writes) := by
        rw [finish_eq] at one two ⊢
        split at one
        · rename_i first
          split at two
          · rename_i second
            rw [Bool.and_eq_true] at first second
            rw [ite_eq_left (by simp only [first.1, first.2, second.2, Bool.and_self])]
            exact one
          · cases two
        · cases one
      cases act with
      | issue => exact acted
      | vm =>
        cases queue : w.vm with
        | nil => simp only [waveAct?, queue, reduceCtorEq] at acted
        | cons op rest =>
          simp only [waveAct?, queue] at acted acted' ⊢
          exact finished acted acted'
      | lgkm position =>
        cases queue : w.lgkm.drop position with
        | nil => simp only [waveAct?, queue, reduceCtorEq] at acted
        | cons op after =>
          simp only [waveAct?, queue] at acted acted' ⊢
          split at acted
          · rename_i first
            rw [ite_eq_left first] at acted' ⊢
            exact finished acted acted'
          · cases acted
    have same : some (v, writes) = some (v', writes') :=
      (waveAct_mono (b := unchecked) (fun _ _ => rfl) acted).symm.trans
        (waveAct_mono (b := unchecked) (fun _ _ => rfl) acted')
    cases same
    rw [both]
    split at done
    · cases done
    rename_i ran
    split at again
    · cases again
    rename_i ran'
    rw [waveRun_both ran ran']
    exact done

theorem crosses_both {a b : Pending → Bool} {first second : Fin waves → List Act} {w : Fin waves → Wave}
    {quiet : Bool} {holds : Wave → Bool} {i : Fin waves}
    (one : crosses program first second global lds w a quiet holds i = true)
    (two : crosses program first second global lds w b quiet holds i = true) :
    crosses program first second global lds w (fun op => a op && b op) quiet holds i = true := by
  unfold crosses at one two ⊢
  split at one
  · cases one
  rename_i v writes ran
  split at two
  · cases two
  rename_i v' writes' ran'
  have same : some (v, writes) = some (v', writes') :=
    (waveRun_mono (b := unchecked) (fun _ _ => rfl) ran).symm.trans (waveRun_mono (b := unchecked) (fun _ _ => rfl) ran')
  cases same
  rw [waveRun_both ran ran']
  simp only [Bool.and_eq_true] at one two ⊢
  refine ⟨one.1, ?_⟩
  obtain ⟨-, one⟩ := one
  obtain ⟨-, two⟩ := two
  split at one
  · cases one
  rename_i ran
  split at two
  · cases two
  rename_i ran'
  rw [waveRun_both ran ran']
  exact one

/-! ### Two launches at once -/

/-- The machines differ at most in global memory, at hidden bytes. -/
structure Alike (hidden : Nat → Prop) (m n : Machine Group waves) : Prop where
  wave : n.wave = m.wave
  lds : n.lds = m.lds
  global : ∀ byte, ¬hidden byte → n.global byte = m.global byte

theorem Alike.moves {m n m' n' : Machine Group waves} {g : Group} {i : Fin waves} {w : Wave} {writes : Written}
    (alike : Alike hidden m n) (one : Moved m m' g i w writes) (two : Moved n n' g i w writes) :
    Alike hidden m' n' where
  wave := by rw [one.wave, two.wave, alike.wave]
  lds := funext fun h => by
    by_cases here : h = g
    · subst here; rw [one.lds, two.lds, alike.lds]
    · rw [one.others h here, two.others h here, alike.lds]
  global := fun byte shown => by
    rw [one.global, two.global]; exact writes_same _ byte (alike.global byte shown)

/-- The waves below `count` have had their turn, and memory is as in `at_`. -/
structure TurnsTaken (start m : Machine Group waves) (g : Group) (holds : Fin waves → Wave → Prop)
    (at_ : Nat → Memory × Memory) (count : Nat) : Prop where
  done : ∀ i, i.val < count → holds i (m.wave g i)
  waiting : ∀ i, count ≤ i.val → m.wave g i = start.wave g i
  others : ∀ h, h ≠ g → m.wave h = start.wave h ∧ m.lds h = start.lds h
  global : m.global = (at_ count).1
  lds : m.lds g = (at_ count).2

/-- One turn of each wave. -/
theorem turns_run (covers : Hides check hidden)
    {start other : Machine Group waves} {g : Group} (alike : Alike hidden start other)
    (acts : Fin waves → List Act) {holds : Fin waves → Wave → Prop} {at_ : Nat → Memory × Memory}
    (globalIs : start.global = (at_ 0).1) (ldsIs : start.lds g = (at_ 0).2)
    (each : ∀ i : Fin waves, ∃ w writes,
      waveRun? program check (at_ i).1 (at_ i).2 (start.wave g i) (acts i) = some (w, writes) ∧
        at_ (i + 1) = ((at_ i).1.writes writes.global, (at_ i).2.writes writes.lds) ∧ holds i w) :
    ∀ count ≤ waves, ∃ schedule m n, start.run? program schedule = some m ∧
      other.run? program schedule = some n ∧ Alike hidden m n ∧ TurnsTaken start m g holds at_ count
  | 0, _ => ⟨[], start, other, rfl, rfl, alike, fun _ low => absurd low (Nat.not_lt_zero _), fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩, globalIs, ldsIs⟩
  | count + 1, inside => by
    obtain ⟨schedule, m, n, runs, runs', alike', taken⟩ :=
      turns_run covers alike acts globalIs ldsIs each count (by omega)
    let i : Fin waves := ⟨count, inside⟩
    obtain ⟨w, writes, ran, next, good⟩ := each i
    rw [← taken.waiting i (Nat.le_refl _), ← taken.global, ← taken.lds] at ran
    have ran' := waveRun_same covers alike'.global ran
    rw [← alike'.wave, ← alike'.lds] at ran'
    obtain ⟨m', more, moved⟩ := run_moves ran
    obtain ⟨n', more', moved'⟩ := run_moves ran'
    refine ⟨schedule ++ (acts i).map (Act.agent g i), m', n', ?_, ?_, alike'.moves moved moved', ?_, ?_, ?_, ?_, ?_⟩
    · rw [run_append, runs, Option.bind_some, more]
    · rw [run_append, runs', Option.bind_some, more']
    · intro j low
      rw [moved.wave, Function.update_self]
      by_cases here : j = i
      · subst here; rwa [Function.update_self]
      · rw [Function.update_of_ne here]
        exact taken.done j (by
          have : j.val ≠ count := fun same => here (Fin.ext same)
          omega)
    · intro j high
      have here : j ≠ i := fun same => by
        have := congrArg Fin.val same
        change j.val = count at this; omega
      rw [moved.wave, Function.update_self, Function.update_of_ne here]
      exact taken.waiting j (by omega)
    · intro h away
      rw [moved.wave, Function.update_of_ne away, moved.others h away]
      exact taken.others h away
    · rw [moved.global, taken.global]; exact (congrArg Prod.fst next).symm
    · rw [moved.lds, taken.lds]; exact (congrArg Prod.snd next).symm

/-- From the evaluations of the waves to states of the machine, for two launches at once. -/
theorem crosses_run (covers : Hides check hidden)
    {start other : Machine Group waves} {g : Group} (alike : Alike hidden start other) {quiet : Bool}
    (first second : Fin waves → List Act) {holds : Fin waves → Wave → Bool} (positive : 0 < waves)
    (each : ∀ i : Fin waves, crosses program first second start.global (start.lds g) (start.wave g) check quiet
      (holds i) i = true) :
    ∃ schedule m n, start.run? program schedule = some m ∧ other.run? program schedule = some n ∧
      Alike hidden m n ∧ (∀ i, holds i (m.wave g i) = true) ∧
      (∀ h, h ≠ g → m.wave h = start.wave h ∧ m.lds h = start.lds h) ∧
      (quiet = true → m.global = start.global) := by
  let lds := ldsAt program first start.global (start.lds g) (start.wave g)
  let after := memoryAt program first second start.global (start.lds g) (start.wave g)
  let past := released program first start.global (start.lds g) (start.wave g)
  have parts (i : Fin waves) : ∃ v writes,
      waveRun? program check start.global (lds i) (start.wave g i) (first i) = some (v, writes) ∧
      writes.global = [] ∧ v.status = .barrier ∧ past i = { v with status := .running } ∧
      ∃ u writes, waveRun? program check (after i).1 (after i).2 (past i) (second i) = some (u, writes) ∧
        (quiet = true → writes.global = []) ∧ holds i u = true := by
    have here := each i
    unfold crosses at here
    split at here
    · cases here
    rename_i v writes ran
    have past_eq : past i = { v with status := .running } := by simp only [past, released, waveRun_mono (b := unchecked) (fun _ _ => rfl) ran]
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at here
    obtain ⟨⟨silent, waits⟩, here⟩ := here
    split at here
    · cases here
    rename_i u writes' ran'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at here
    exact ⟨v, writes, ran, silent, waits, past_eq, u, writes', by rw [past_eq]; exact ran',
      fun calm => here.1.resolve_left (by simp [calm]), here.2⟩
  obtain ⟨before, m, n, runs, runs', alike', taken⟩ := turns_run (program := program) covers alike first
    (holds := fun i v => v.status = .barrier ∧ past i = { v with status := .running })
    (at_ := fun k => (start.global, lds k)) rfl rfl
    (fun i => by
      obtain ⟨v, writes, ran, silent, waits, past_eq, -⟩ := parts i
      refine ⟨v, writes, ran, ?_, waits, past_eq⟩
      have ran' : waveRun? program unchecked start.global (ldsAt program first start.global (start.lds g)
        (start.wave g) i) (start.wave g i) (first i) = some (v, writes) :=
          waveRun_mono (fun _ _ => rfl) ran
      dsimp only
      rw [silent]
      refine Prod.ext rfl ?_
      simp only [lds, ldsAt, i.isLt, dite_true, Fin.eta, ran'])
    waves (Nat.le_refl _)
  have opens : (∃ i, (m.wave g i).status = .barrier) ∧ ∀ i, (m.wave g i).status ≠ .running :=
    ⟨⟨⟨0, positive⟩, (taken.done _ positive).1⟩, fun i => by rw [(taken.done i i.isLt).1]; decide⟩
  have opens' : (∃ i, (n.wave g i).status = .barrier) ∧ ∀ i, (n.wave g i).status ≠ .running := by
    rw [alike'.wave]; exact opens
  have waves_past (i : Fin waves) : (m.openBarrier g).wave g i = past i := by
    rw [(taken.done i i.isLt).2]
    simp only [openBarrier, Function.update_self, (taken.done i i.isLt).1, if_true]
  obtain ⟨rest, m', n', more, more', alike'', taken'⟩ := turns_run (program := program) covers
    (start := m.openBarrier g) (other := n.openBarrier g) (g := g)
    ⟨by simp only [openBarrier, alike'.wave], alike'.lds, alike'.global⟩ second
    (holds := fun i u => holds i u = true) (at_ := after) taken.global taken.lds
    (fun i => by
      obtain ⟨_, _, -, -, -, -, u, writes, ran, -, good⟩ := parts i
      refine ⟨u, writes, by rw [waves_past]; exact ran, ?_, good⟩
      have ran' : waveRun? program unchecked (memoryAt program first second start.global (start.lds g)
        (start.wave g) i).1 (memoryAt program first second start.global (start.lds g) (start.wave g) i).2
        (released program first start.global (start.lds g) (start.wave g) i) (second i) =
          some (u, writes) := waveRun_mono (fun _ _ => rfl) ran
      simp only [after, memoryAt, i.isLt, dite_true, Fin.eta, ran'])
    waves (Nat.le_refl _)
  have silent (calm : quiet = true) : ∀ count ≤ waves, (after count).1 = start.global := by
    intro count
    induction count with
    | zero => exact fun _ => rfl
    | succ count ih =>
      intro inside
      obtain ⟨_, _, -, -, -, -, u, writes, ran, none, -⟩ := parts ⟨count, inside⟩
      have ran' : waveRun? program unchecked (memoryAt program first second start.global (start.lds g)
        (start.wave g) count).1 (memoryAt program first second start.global (start.lds g) (start.wave g) count).2
        (released program first start.global (start.lds g) (start.wave g) ⟨count, inside⟩)
          (second ⟨count, inside⟩) = some (u, writes) := waveRun_mono (fun _ _ => rfl) ran
      have less : count < waves := inside
      simp only [after, memoryAt, less, dite_true, ran', none calm]
      exact ih (by omega)
  refine ⟨before ++ .barrier g :: rest, m', n', ?_, ?_, alike'', fun i => taken'.done i i.isLt,
    fun h away => ?_, fun calm => taken'.global.trans (silent calm waves (Nat.le_refl _))⟩
  · rw [run_append, runs, Option.bind_some]
    simp only [run?, act?, ite_eq_left opens, Option.bind_some, more]
  · rw [run_append, runs', Option.bind_some]
    simp only [run?, act?, ite_eq_left opens', Option.bind_some, more']
  · have := taken.others h away
    rw [(taken'.others h away).1, (taken'.others h away).2]
    simpa only [openBarrier, Function.update_of_ne away] using this

end AMDGPU.Machine
