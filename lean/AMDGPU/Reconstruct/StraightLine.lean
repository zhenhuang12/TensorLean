import AMDGPU.Reconstruct.Plan

/-!
Plans for programs without data-dependent control flow. The list of executed instructions is
known before the launch, so program counters, barrier intervals and register hazards are checked
once by evaluation. What remains for each memory instruction is that its operation is valid.
-/

namespace AMDGPU

namespace Instr

/-- Vector registers a load writes when it completes. -/
def loadedV : Instr → List VReg
  | .bufferLoad count dst .. => (List.range count).map (dst + ·)
  | .dsRead32 dst .. => (List.range 1).map (dst + ·)
  | _ => []

/-- Scalar registers a load writes when it completes. -/
def loadedS : Instr → List SReg
  | .sload count dst .. => (List.range count).map (dst + ·)
  | _ => []

/-- The instructions this method evaluates. A program with any other one is rejected. -/
def straight : Instr → Bool
  | .nop .. | .branch .. | .endpgm | .barrier | .waitcnt .. | .smov .. | .smov64 .. | .sop2 ..
  | .sand64 .. | .scselect64 .. | .scmpEqU32 .. | .sload .. | .readfirstlane .. | .vop1 ..
  | .vop2 .. | .vop3 .. | .vcmpGtI32 .. | .vcndmask .. | .movDpp .. | .pk2 .. | .pkFma ..
  | .bufferLoad .. | .bufferStore .. | .dsWrite64 .. | .dsRead32 .. | .fop2 .. | .addDpp ..
  | .dsWrite .. => true
  | _ => false

def isMemory : Instr → Bool
  | .sload .. | .bufferLoad .. | .bufferStore .. | .dsWrite64 .. | .dsRead32 .. | .dsWrite .. => true
  | _ => false

end Instr

namespace StraightLine

/-- An instruction and its size in words. -/
abbrev Step := Instr × Nat

section Static

/-- The part of a `Point` that does not depend on register values. An outstanding operation is
represented by the vector and scalar registers it will write. -/
structure Position where
  pc : Nat
  interval : Nat := 0
  finished : Bool := false
  vm : List (List VReg × List SReg) := []
  lgkm : List (List VReg × List SReg) := []
  deriving DecidableEq

def keptOf {α : Type} (limit : Option Nat) (ops : List α) : List α :=
  match limit with
  | none => ops
  | some count => ops.drop (ops.length - count)

namespace Position

/-- No outstanding load writes a register the instruction uses. -/
def clear (s : Position) (instr : Instr) : Bool :=
  (s.vm ++ s.lgkm).all fun op =>
    !(op.1.any (instr.vregs.contains ·) || op.2.any (instr.sregs.contains ·))

/-- The position after an instruction that `program` holds at `s.pc`. -/
def step (program : Program) (s : Position) (step : Step) : Option Position :=
  let next := s.pc + step.2
  if s.finished = false ∧ program s.pc = some step ∧ s.clear step.1 = true ∧
      step.1.straight = true then
    match step.1 with
    | .branch offset => some { s with pc := (next + offset).toNat }
    | .bufferLoad .. | .bufferStore .. =>
      some { s with pc := next, vm := s.vm ++ [(step.1.loadedV, step.1.loadedS)] }
    | .sload .. | .dsWrite64 .. | .dsRead32 .. | .dsWrite .. =>
      some { s with pc := next, lgkm := s.lgkm ++ [(step.1.loadedV, step.1.loadedS)] }
    | .waitcnt vm lgkm =>
      some { s with pc := next, vm := keptOf vm s.vm, lgkm := if lgkm then [] else s.lgkm }
    | .barrier =>
      if s.vm.isEmpty && s.lgkm.isEmpty then
        some { s with pc := next, interval := s.interval + 1 }
      else none
    | .endpgm => some { s with vm := [], lgkm := [], finished := true }
    | _ => some { s with pc := next }
  else none

def run (program : Program) : Position → List Step → Option Position
  | s, [] => some s
  | s, first :: rest => (s.step program first).bind fun s' => run program s' rest

theorem run_append {program : Program} (a b : List Step) (s : Position) :
    s.run program (a ++ b) = (s.run program a).bind fun s' => s'.run program b := by
  induction a generalizing s with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append, run]
    cases s.step program first with
    | none => rfl
    | some s' => exact ih s'

end Position

end Static

variable {Group : Type} {waves : Nat} (P : Plan Group waves) (g : Group)

/-- One instruction in program order, with a load completing at once. -/
def advance (x : Point) (step : Step) : Point :=
  let next := x.pc + step.2
  match step.1.effect x.regs next with
  | .regs writes pc => { x with regs := x.regs.setAll writes, pc := pc }
  | .memory .vm op => { x with
      regs := x.regs.setAll (op.regWrites (P.view g x.interval)), pc := next
      vm := x.vm ++ [op], issued := op :: x.issued, recent := op :: x.recent }
  | .memory .lgkm op => { x with
      regs := x.regs.setAll (op.regWrites (P.view g x.interval)), pc := next
      lgkm := x.lgkm ++ [op], issued := op :: x.issued, recent := op :: x.recent }
  | .memory .flat op => { x with
      regs := x.regs.setAll (op.regWrites (P.view g x.interval)), pc := next
      lgkm := x.lgkm ++ [op], flat := op :: x.flat, issued := op :: x.issued
      recent := op :: x.recent }
  | .wait vm lgkm => { x with
      pc := next, vm := Plan.kept vm x.vm, lgkm := Plan.keptLgkm lgkm x.lgkm }
  | .barrier => { x with pc := next, interval := x.interval + 1, recent := [] }
  | .exit => { x with vm := [], lgkm := [], finished := true }
  | .fault => x

/-- The point after the first `n` steps. -/
def pointAt (steps : List Step) (x : Point) (n : Nat) : Point :=
  (steps.take n).foldl (advance P g) x

theorem pointAt_zero (steps : List Step) (x : Point) : pointAt P g steps x 0 = x := rfl

theorem pointAt_succ {steps : List Step} {x : Point} {n : Nat} {step : Step}
    (at_n : steps[n]? = some step) :
    pointAt P g steps x (n + 1) = advance P g (pointAt P g steps x n) step := by
  simp [pointAt, List.take_add_one, at_n]

theorem pointAt_append (a b : List Step) (x : Point) (n : Nat) :
    pointAt P g (a ++ b) x (a.length + n) = pointAt P g b (pointAt P g a x a.length) n := by
  rw [pointAt, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), List.foldl_append,
    Nat.add_sub_cancel_left, pointAt, pointAt, List.take_length]

theorem pointAt_append_left (a b : List Step) (x : Point) {n : Nat} (le : n ≤ a.length) :
    pointAt P g (a ++ b) x n = pointAt P g a x n := by
  simp [pointAt, List.take_append, Nat.sub_eq_zero_of_le le]

def summary (op : Pending) : List VReg × List SReg := (op.vregs, op.sregs)

def position (x : Point) : Position where
  pc := x.pc
  interval := x.interval
  finished := x.finished
  vm := x.vm.map summary
  lgkm := x.lgkm.map summary

variable {P g}

theorem keptOf_map (limit : Option Nat) (ops : List Pending) :
    (Plan.kept limit ops).map summary = keptOf limit (ops.map summary) := by
  cases limit <;> simp [Plan.kept, keptOf, List.map_drop]

theorem keptAtMost_zero (ops : List Pending) : keptAtMost 0 ops = [] := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [keptAtMost, ih]

/-- The memory operation of a step, if it issues one, is valid, and it does not fault. -/
def MemoryValid (P : Plan Group waves) (access : Access) (g : Group) (i : Fin waves) (x : Point)
    (step : Step) : Prop :=
  step.1.isMemory = true → ∃ queue op,
    step.1.effect x.regs (x.pc + step.2) = .memory queue op ∧ P.OpValid access g i x.interval op

theorem clear_sound {x : Point} {instr : Instr} (h : (position x).clear instr = true) :
    ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false := by
  intro op member
  simp only [Position.clear, position, List.all_eq_true, ← List.map_append] at h
  simpa [Pending.hazard, summary] using h _ (List.mem_map_of_mem member)

theorem step_sound {program : Program} {access : Access} {i : Fin waves} {x : Point} {step : Step}
    {s : Position} (h : (position x).step program step = some s)
    (memory : MemoryValid P access g i x step) :
    P.Next program access g i x (advance P g x step) ∧ position (advance P g x step) = s := by
  obtain ⟨instr, size⟩ := step
  unfold Position.step at h
  split at h
  case isFalse => cases h
  rename_i static
  obtain ⟨active, fetch, clear, straight⟩ := static
  have clear := clear_sound clear
  replace active : x.finished = false := active
  replace fetch : program x.pc = some (instr, size) := fetch
  cases instr with
  | barrier =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i idle
    have idle : x.vm = [] ∧ x.lgkm = [] := by simpa [position] using idle
    cases h
    exact ⟨.barrier active fetch rfl idle.2 (by simp [idle.1]), rfl⟩
  | endpgm => cases h; exact ⟨.exit active fetch clear rfl, rfl⟩
  | waitcnt vm lgkm =>
    cases h
    refine ⟨.wait active fetch clear rfl, ?_⟩
    simp only [advance, Instr.effect, position, keptOf_map]
    cases lgkm <;> simp [Plan.keptLgkm, keptAtMost_zero]
  | sload | dsWrite64 | dsRead32 =>
    cases h
    obtain ⟨queue, op, effect, valid⟩ := memory rfl
    have found := effect
    simp only [Instr.effect, Effect.memory.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    refine ⟨?_, ?_⟩
    · have := Plan.Next.lgkm active fetch clear effect valid
      simpa only [advance, effect] using this
    · simp [advance, Instr.effect, position, summary, Pending.vregs, Pending.sregs,
        Instr.loadedV, Instr.loadedS]
  | bufferLoad | bufferStore =>
    cases h
    obtain ⟨queue, op, effect, valid⟩ := memory rfl
    have found := effect
    simp only [Instr.effect] at found
    split at found
    · cases found
    simp only [Effect.memory.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    refine ⟨?_, ?_⟩
    · have := Plan.Next.vm active fetch clear effect valid
      simpa only [advance, effect] using this
    · simp [advance, effect, position, summary, Pending.vregs, Pending.sregs,
        Instr.loadedV, Instr.loadedS]
  | dsWrite =>
    cases h
    obtain ⟨queue, op, effect, valid⟩ := memory rfl
    have found := effect
    simp only [Instr.effect] at found
    split at found
    case isFalse => cases found
    simp only [Effect.memory.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    refine ⟨?_, ?_⟩
    · have := Plan.Next.lgkm active fetch clear effect valid
      simpa only [advance, effect] using this
    · simp [advance, effect, position, summary, Pending.vregs, Pending.sregs,
        Instr.loadedV, Instr.loadedS]
  | nop | branch | smov | smov64 | sop2 | sand64 | scselect64 | scmpEqU32 | readfirstlane | vop1
  | vop2 | vop3 | vcmpGtI32 | vcndmask | movDpp | pk2 | pkFma | fop2
  | addDpp =>
    cases h
    exact ⟨.regs active fetch clear rfl, rfl⟩
  | _ => cases straight

/-- A checked list of steps gives a `Next` step at every index, and ends where the check says. -/
theorem run_sound {program : Program} {access : Access} {i : Fin waves} {steps : List Step}
    {x : Point} {s : Position} (h : (position x).run program steps = some s)
    (memory : ∀ n step, steps[n]? = some step →
      MemoryValid P access g i (pointAt P g steps x n) step) :
    (∀ n < steps.length,
      P.Next program access g i (pointAt P g steps x n) (pointAt P g steps x (n + 1))) ∧
    position (pointAt P g steps x steps.length) = s := by
  induction steps generalizing x with
  | nil => exact ⟨fun _ lt => absurd lt (Nat.not_lt_zero _), Option.some.inj h⟩
  | cons first rest ih =>
    simp only [Position.run] at h
    obtain ⟨s', one, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next, same⟩ := step_sound one (memory 0 first rfl)
    rw [← same] at more
    obtain ⟨nexts, final⟩ := ih more fun n step found => memory (n + 1) step (by simpa using found)
    refine ⟨fun n lt => ?_, final⟩
    cases n with
    | zero => exact next
    | succ n => exact nexts n (by simpa using lt)

/-- Position after `n` steps, from the static check alone. -/
theorem position_at {program : Program} {access : Access} {i : Fin waves} {steps : List Step}
    {x : Point} {s : Position} (h : (position x).run program steps = some s)
    (memory : ∀ n step, steps[n]? = some step →
      MemoryValid P access g i (pointAt P g steps x n) step) (n : Nat) :
    (position x).run program (steps.take n) = some (position (pointAt P g steps x n)) := by
  have split := h
  rw [← List.take_append_drop n steps, Position.run_append] at split
  obtain ⟨s', left, -⟩ := Option.bind_eq_some_iff.mp split
  have valid : ∀ k step, (steps.take n)[k]? = some step →
      MemoryValid P access g i (pointAt P g (steps.take n) x k) step := by
    intro k step found
    have lt : k < n := by
      by_contra ge
      simp [ge] at found
    have := memory k step (by simpa [List.getElem?_take, lt] using found)
    simpa [pointAt, List.take_take, Nat.min_eq_left lt.le] using this
  rw [left, ← (run_sound left valid).2, pointAt, List.take_length]
  rfl

/-- An issued operation stays recorded. -/
theorem issued_mono {x : Point} {step : Step} {op : Pending} (h : op ∈ x.issued) :
    op ∈ (advance P g x step).issued := by
  unfold advance
  dsimp only
  split <;> simp [h]

theorem mem_issued {steps : List Step} {x : Point} {m n : Nat} {step : Step} {queue op}
    (at_m : steps[m]? = some step) (lt : m < n)
    (effect : step.1.effect (pointAt P g steps x m).regs ((pointAt P g steps x m).pc + step.2) =
      .memory queue op) : op ∈ (pointAt P g steps x n).issued := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
    · cases found : steps[n]? with
      | none =>
        have : pointAt P g steps x (n + 1) = pointAt P g steps x n := by
          simp [pointAt, List.take_add_one, found]
        rw [this]; exact ih less
      | some other => rw [pointAt_succ P g found]; exact issued_mono (ih less)
    · rw [pointAt_succ P g at_m]
      unfold advance
      cases queue <;> simp [effect]

theorem barrier_of_effect {instr : Instr} {r : Regs} {next : Nat}
    (effect : instr.effect r next = .barrier) : instr = .barrier := by
  cases instr <;> first
    | rfl
    | (simp only [Instr.effect, reduceCtorEq] at effect; done)
    | ((simp only [Instr.effect, Location.issue] at effect; repeat' split at effect) <;> cases effect)

theorem recent_mono {x : Point} {step : Step} {op : Pending} (h : op ∈ x.recent)
    (same : step.1 ≠ .barrier) : op ∈ (advance P g x step).recent := by
  unfold advance
  dsimp only
  split <;> first
    | exact h
    | exact List.mem_cons_of_mem _ h
    | (rename_i effect; exact absurd (barrier_of_effect effect) same)

/-- An operation stays in the current interval until a barrier. -/
theorem mem_recent {steps : List Step} {x : Point} {m n : Nat} {step : Step} {queue op}
    (at_m : steps[m]? = some step) (lt : m < n)
    (quiet : ((steps.take n).drop m).all (fun step => decide (step.1 ≠ .barrier)) = true)
    (effect : step.1.effect (pointAt P g steps x m).regs ((pointAt P g steps x m).pc + step.2) =
      .memory queue op) : op ∈ (pointAt P g steps x n).recent := by
  replace quiet : ∀ k, m ≤ k → k < n → ∀ step, steps[k]? = some step → step.1 ≠ .barrier := by
    intro k low high step found
    have := List.all_eq_true.mp quiet step (List.mem_iff_getElem?.mpr ⟨k - m, by
      simp [List.getElem?_drop, Nat.add_sub_cancel' low, high, found]⟩)
    simpa using this
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
    · have ih := ih less fun k low high => quiet k low (by omega)
      cases found : steps[n]? with
      | none =>
        have : pointAt P g steps x (n + 1) = pointAt P g steps x n := by
          simp [pointAt, List.take_add_one, found]
        rw [this]; exact ih
      | some other =>
        rw [pointAt_succ P g found]
        exact recent_mono ih (quiet n (by omega) (by omega) other found)
    · rw [pointAt_succ P g at_m]
      unfold advance
      cases queue <;> simp [effect]

end StraightLine

end AMDGPU
