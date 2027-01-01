import AMDGPU.Reconstruct.AtomicLanes
import AMDGPU.Reconstruct.Coherence
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Plan
import AMDGPU.Semantics.MachineBehaviour

/-!
Every interleaving of a valid plan is free of faults, races and deadlocks, ends after boundedly
many steps, and leaves the planned memory. Loads may return any visible value: a byte that a wave
may read either is stored by nobody, or was stored by the wave itself and has its final value.
-/

namespace AMDGPU

/-- Stores that all have the target's value for a byte leave it unchanged or on target. -/
theorem Memory.put_agree (target : Memory) (size : Nat) (list : List (Nat × Word))
    (memory : Memory) (byte : Nat) (agree : ∀ entry ∈ list, ∀ k < size, entry.1 + k = byte →
      target byte = wordByte entry.2 k) :
    (memory.put size list byte = memory byte ∨ memory.put size list byte = target byte) ∧
    (memory byte = target byte → memory.put size list byte = target byte) ∧
    ((∃ entry ∈ list, entry.1 ≤ byte ∧ byte < entry.1 + size) →
      memory.put size list byte = target byte) := by
  induction list generalizing memory with
  | nil => exact ⟨.inl rfl, id, by simp⟩
  | cons entry list ih =>
    let first : Memory := fun byte =>
      if entry.1 ≤ byte ∧ byte < entry.1 + size then wordByte entry.2 (byte - entry.1)
      else memory byte
    have single : first byte =
        if entry.1 ≤ byte ∧ byte < entry.1 + size then target byte else memory byte := by
      simp only [first]
      split
      · rename_i inside
        exact (agree entry (by simp) (byte - entry.1) (by omega) (by omega)).symm
      · rfl
    obtain ⟨either, kept, covered⟩ :=
      ih first (fun e he => agree e (by simp [he]))
    have unfold_put : memory.put size (entry :: list) = first.put size list := rfl
    rw [unfold_put]
    rw [single] at either kept
    by_cases inside : entry.1 ≤ byte ∧ byte < entry.1 + size
    · rw [ite_eq_left inside] at kept
      exact ⟨.inr (kept rfl), fun _ => kept rfl, fun _ => kept rfl⟩
    · rw [ite_eq_right inside] at either kept
      refine ⟨either, kept, ?_⟩
      rintro ⟨e, he, hb⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hb inside
      · exact covered ⟨e, he, hb⟩

/-- Stores that write a cell completely or not at all leave it alone, or with one of their values.
-/
theorem Memory.put_cell (allowed : Word → Prop) (size address width : Nat) (list : List
    (Nat × Word))
    (memory : Memory) (cells : ∀ entry ∈ list, (entry.1 = address ∧ size = width ∧ allowed
        entry.2) ∨
      ∀ k < width, ¬(entry.1 ≤ address + k ∧ address + k < entry.1 + size)) :
    ((∀ k < width, memory.put size list (address + k) = memory (address + k)) ∧
        ∀ entry ∈ list, ∀ k < width, ¬(entry.1 ≤ address + k ∧ address + k < entry.1 + size)) ∨
      ∃ value, allowed value ∧
        ∀ k < width, memory.put size list (address + k) = wordByte value k := by
  induction list generalizing memory with
  | nil => exact .inl ⟨fun _ _ => rfl, by simp⟩
  | cons entry list ih =>
    have unfold_put : memory.put size (entry :: list) = Memory.put (fun byte =>
      if entry.1 ≤ byte ∧ byte < entry.1 + size then wordByte entry.2 (byte - entry.1)
      else memory byte) size list := rfl
    rw [unfold_put]
    rcases ih _ fun e he => cells e (by simp [he]) with ⟨same, free⟩ | written
    · rcases cells entry (by simp) with ⟨here, rfl, value⟩ | apart
      · refine .inr ⟨entry.2, value, fun k small => ?_⟩
        rw [same k small, ite_eq_left (by omega)]
        congr 1; omega
      · refine .inl ⟨fun k small => ?_, fun e he => ?_⟩
        · rw [same k small, ite_eq_right (apart k small)]
        · rcases List.mem_cons.mp he with rfl | he
          · exact apart
          · exact free e he
    · exact .inr written

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {C : Cells Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

/-- The shared cell of a byte holds a value of one of its writers, and so does each word of a joint LDS cell. -/
def _root_.AMDGPU.Cells.Rests (C : Cells Group waves) (g : Group) (interval : Nat) (memory : Memory) :
    Space → Nat → Prop
  | .global => C.Settled memory
  | .lds => C.Agreed g interval memory

/-- A byte that at most one wave writes in a barrier interval, by plain stores. -/
def Sole (P : Plan Group waves) (C : Cells Group waves) (g : Group) (interval : Nat) : Space → Nat → Prop
  | .global, byte => P.Single C .global byte
  | .lds, byte => C.joint g interval byte = none

/-- The stores have landed. No cache of the wave's workgroup has an older value, except of shared
cells. -/
def Landed (single settled : Nat → Prop) (now target : Memory) (old : Nat → BitVec 8 → Prop)
    (size : Nat) (entries : List (Nat × Word)) : Prop :=
  ∀ entry ∈ entries, ∀ byte, entry.1 ≤ byte → byte < entry.1 + size →
    (single byte ∧ now byte = target byte ∧ ∀ value, old byte value → value = target byte) ∨
      settled byte

/-- What an operation lands with when it loads planned values. -/
def arrival (P : Plan Group waves) (op : Pending) (space : Space) : List (Nat × Word) :=
  op.arrived (fun _ _ => P.globalEnd) space

/-- An outstanding operation stays inside the launch's memory and stores planned values to bytes its
wave owns, or a listed value to a shared cell or a joint word. -/
structure Holds (P : Plan Group waves) (C : Cells Group waves) (access : Access) (g : Group)
    (i : Fin waves) (interval : Nat) (op : Pending) : Prop where
  allowed : op.Allowed access
  stores : ∀ space, ∀ entry ∈ op.puts P.globalEnd space, (∀ k < op.size,
    P.Owned g i interval space (entry.1 + k) ∧
    P.target g interval space (entry.1 + k) = wordByte entry.2 k) ∨
    (space = .global ∧ C.Takes (g, i) op.size entry) ∨
    (space = .lds ∧ P.Mixes C g i interval op.size entry) ∨
    space = .lds ∧ op.isLate = false ∧ C.Joins g interval op entry
  updates : op.isAtomic = true → (op.atomic ≠ none ∧ ∀ space, ∀ entry ∈ op.written space,
    space = .global ∧ P.globalSum entry.1 = op.atomic) ∨
    ∃ atomic, op = .lanewise atomic ∧ P.Alone C g i atomic
  filled : op.isLate = true → ∀ byte, op.StoresAt .lds byte → C.filled g interval byte

theorem Holds.of_plain {g i interval op} (plain : op.isLate = false) (allowed : op.Allowed access)
    (stores : ∀ space, ∀ entry ∈ op.stores space, (∀ k < op.size,
      P.Owned g i interval space (entry.1 + k) ∧
      P.target g interval space (entry.1 + k) = wordByte entry.2 k) ∨
      (space = .global ∧ C.Takes (g, i) op.size entry) ∨
      (space = .lds ∧ P.Mixes C g i interval op.size entry) ∨
      space = .lds ∧ C.Joins g interval op entry) : P.Holds C access g i interval op where
  allowed := allowed
  stores space entry member := (stores space entry (Pending.puts_plain plain ▸ member)).imp_right
    (·.imp_right (·.imp_right fun ⟨lds, joins⟩ => ⟨lds, plain, joins⟩))
  updates atomic := by rw [Pending.isAtomic_late plain] at atomic; cases atomic
  filled late := by rw [plain] at late; cases late

/-- Two operations do not both store to a mixed byte, or to one that a load into LDS writes. -/
def Once (C : Cells Group waves) (g : Group) (interval : Nat) (a b : Pending) : Prop :=
  ∀ byte, (C.mixed g interval byte ∨ a.isLate = true ∨ b.isLate = true) →
    a.StoresAt .lds byte → ¬b.StoresAt .lds byte

theorem Once.symm {g : Group} {interval : Nat} {a b : Pending} (once : Once C g interval a b) :
    Once C g interval b a := fun byte mixed hb ha => once byte (mixed.imp_right Or.symm) ha hb

/-- `Once` on the bytes that the plan lists. -/
def Fresh (C : Cells Group waves) (g : Group) (interval : Nat) (a b : Pending) : Prop :=
  ∀ byte, C.Guarded g interval byte → a.StoresAt .lds byte → ¬b.StoresAt .lds byte

theorem Holds.once {g i interval a b} (first : P.Holds C access g i interval a)
    (second : P.Holds C access g i interval b) (fresh : Fresh C g interval a b) :
    Once C g interval a b := fun byte kind stores stores' => by
  refine fresh byte ?_ stores stores'
  rcases kind with mixed | late | late
  · exact .inl mixed
  · exact .inr (first.filled late byte stores)
  · exact .inr (second.filled late byte stores')

instance {g : Group} {interval : Nat} : Std.Symm (Once C g interval) := ⟨fun _ _ => Once.symm⟩

/-- Two operations do not both update a cell lane by lane. -/
def Turns (C : Cells Group waves) (a b : Pending) : Prop :=
  C.turns → ∀ byte, C.solo byte ≠ none → a.WritesAt .global byte → ¬b.WritesAt .global byte

theorem Turns.symm {a b : Pending} (turns : Turns C a b) : Turns C b a :=
  fun allows byte solo second first => turns allows byte solo first second

/-- Outstanding operations of a point are valid, and only vector memory operations, which complete in order,
write common registers. -/
structure PointValid (P : Plan Group waves) (C : Cells Group waves) (access : Access) (g : Group)
    (i : Fin waves) (x : Point) : Prop where
  apart : ∀ a ∈ x.vm, ∀ b ∈ x.lgkm, a.Disjoint b
  disjoint : x.lgkm.Pairwise Pending.Disjoint
  ops : ∀ op ∈ x.vm ++ x.lgkm, P.Holds C access g i x.interval op
  once : (x.vm ++ x.lgkm).Pairwise (Once C g x.interval)
  onceRecent : x.recent.Pairwise (Once C g x.interval)
  /-- An outstanding LDS operation was issued since the last barrier or carried across it. -/
  recent : ∀ op ∈ x.vm ++ x.lgkm, op.usesLds = true → op ∈ x.recent
  recentOps : ∀ op ∈ x.recent, P.Holds C access g i x.interval op
  turns : (x.vm ++ x.lgkm).Pairwise (Turns C)
  listed : ∀ op ∈ x.vm ++ x.lgkm, op ∈ x.issued

theorem _root_.AMDGPU.Point.mem_carried {x : Point} {op : Pending} :
    op ∈ x.carried ↔ op ∈ x.vm ++ x.lgkm ∧ op.usesLds = true := by
  simp only [Point.carried, List.mem_filter]

/-- An operation that uses LDS puts nothing into global memory. -/
theorem _root_.AMDGPU.Pending.puts_nil {op : Pending} {space : Space} (global : Memory)
    (other : op.usesLds = decide (space = .global)) : op.puts global space = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun entry member => ?_
  have size := op.size_pos
  have stores := (Pending.storesAt_puts global).mpr ⟨entry, member, Nat.le_refl _, by omega⟩
  cases space with
  | global =>
    cases op with
    | fill => cases member
    | _ =>
      simp only [Pending.usesLds, stores.space] at other
      cases other
  | lds =>
    rw [stores.usesLds] at other
    cases other

/-- A carried operation is valid in the next interval. -/
theorem Holds.carry {g i interval op ops} (valid : P.Holds C access g i interval op)
    (carries : P.Carries C g i interval ops op) (lds : op.usesLds = true) :
    P.Holds C access g i (interval + 1) op where
  allowed := valid.allowed
  stores := by
    rintro (_ | _) entry member
    · rw [Pending.puts_nil _ (by simp [lds])] at member
      simp at member
    · exact .inl fun k small => ⟨(carries.stores entry member k small).1,
        (carries.stores entry member k small).2⟩
  updates := valid.updates
  filled := carries.filled

/-- Nothing is handed over without shared cells. -/
theorem Carries.with {g i interval op ops} (carries : P.Carries .none g i interval ops op) :
    P.Carries C g i interval ops op where
  stores := carries.stores
  reads entry member lds k small := (carries.reads entry member lds k small).imp_right (·.2.1.elim)
  filled late byte stores := (carries.filled late byte stores).elim

theorem disjoint_of_clear {instr : Instr} {r next queue op} {old : Pending}
    (effect : instr.effect r next = .memory queue op) (clear : old.hazard instr = false) :
    old.Disjoint op := by
  have h := Pending.hazard_eq_false clear
  have h' := Instr.effect_memory_within effect
  exact ⟨fun i hi hj => h.1 i hi (h'.1 i hj), fun i hi hj => h.2 i hi (h'.2 i hj)⟩

/-- No outstanding operation keeps the instruction from being issued. -/
structure _root_.AMDGPU.Point.Quiet (x : Point) (instr : Instr) : Prop where
  vm : ∀ op ∈ x.vm, op.blocks instr = false
  lgkm : ∀ op ∈ x.lgkm, op.hazard instr = false

/-- Only a vector load may be issued before an operation that writes its destination completes. -/
theorem _root_.AMDGPU.Pending.blocks_cases {old : Pending} {instr : Instr} (free : old.blocks instr = false) :
    old.hazard instr = false ∨ instr.loadKind?.isSome = true ∧ (∀ reg ∈ old.vregs, reg ∉ instr.vreads) ∧
      old.sregs = [] := by
  unfold Pending.blocks at free
  split at free
  · rename_i same
    refine .inr ⟨same.2 ▸ same.1, by simpa only [List.any_eq_false, List.contains_iff_mem] using free, ?_⟩
    cases old <;> first | rfl | cases same.1
  · exact .inl free

theorem _root_.AMDGPU.Pending.blocks_of_clear {old : Pending} {instr : Instr} (clear : old.hazard instr = false) :
    old.blocks instr = false := by
  unfold Pending.blocks
  split
  · have free := (Pending.hazard_eq_false clear).1
    simp only [List.any_eq_false, List.contains_iff_mem]
    exact fun reg writes reads => free reg writes (List.mem_append_right _ reads)
  · exact clear

/-- What an instruction issues that may replace registers of outstanding loads. -/
theorem _root_.AMDGPU.Instr.load_effect {instr : Instr} {r next queue op} (kind : instr.loadKind?.isSome = true)
    (effect : instr.effect r next = .memory queue op) : queue = .vm ∧ op.spills = [] := by
  unfold Instr.loadKind? at kind
  split at kind
  · rename_i count dst slot
    split at kind
    · rename_i fits
      simp only [Instr.effect, Effect.memory.injEq] at effect
      obtain ⟨rfl, rfl⟩ := effect
      refine ⟨rfl, ?_⟩
      simp only [Pending.spills]
      split
      · have : count = 0 := Nat.le_zero.mp (Nat.le_of_add_le_add_left (a := dst) (Nat.le_trans fits ‹_›))
        simp [this]
      · rfl
    · cases kind
  · simp only [Instr.effect] at effect
    split at effect
    · cases effect
    · simp only [Effect.memory.injEq] at effect
      obtain ⟨rfl, rfl⟩ := effect
      exact ⟨rfl, rfl⟩
  all_goals first
    | (simp only [Instr.effect] at effect
       split at effect
       · cases effect
       · rename_i found
         first
         | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found
            cases effect; exact ⟨rfl, rfl⟩)
         | (cases found; cases effect; exact ⟨rfl, rfl⟩))
    | cases kind

theorem _root_.AMDGPU.Point.Quiet.of_clear {x : Point} {instr : Instr}
    (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false) : x.Quiet instr where
  vm op member := Pending.blocks_of_clear (clear op (List.mem_append_left _ member))
  lgkm op member := clear op (List.mem_append_right _ member)

/-- An operation of another queue has no destination in common with an outstanding one. -/
theorem _root_.AMDGPU.Point.Quiet.disjoint {x : Point} {instr : Instr} {r next queue op} (quiet : x.Quiet instr)
    (effect : instr.effect r next = .memory queue op) (other : queue ≠ .vm) :
    ∀ old ∈ x.vm ++ x.lgkm, old.Disjoint op := by
  intro old member
  rcases List.mem_append.mp member with member | member
  · rcases Pending.blocks_cases (quiet.vm old member) with clear | ⟨kind, -⟩
    · exact disjoint_of_clear effect clear
    · exact absurd (Instr.load_effect kind effect).1 other
  · exact disjoint_of_clear effect (quiet.lgkm old member)

/-- What an instruction writes to scratch memory when it is issued, no outstanding operation writes. -/
theorem _root_.AMDGPU.Point.Quiet.spills {x : Point} {instr : Instr} {r next queue op} (quiet : x.Quiet instr)
    (effect : instr.effect r next = .memory queue op) {old : Pending} (member : old ∈ x.vm ++ x.lgkm) {memory}
    {a b : RegWrite} (ha : a ∈ op.spills) (hb : b ∈ old.regWrites memory) : ¬a.Clash b := by
  have within := Instr.effect_memory_spills effect a ha
  rcases List.mem_append.mp member with member | member
  · rcases Pending.blocks_cases (quiet.vm old member) with clear | ⟨kind, -⟩
    · exact Pending.within_not_clash clear within hb
    · rw [(Instr.load_effect kind effect).2] at ha
      cases ha
  · exact Pending.within_not_clash (quiet.lgkm old member) within hb

/-- Global operations stay valid in later barrier intervals. -/
theorem Holds.across {g i interval op} (valid : P.Holds C access g i interval op)
    (global : op.usesLds = false) (later : Nat) : P.Holds C access g i later op where
  allowed := valid.allowed
  stores := by
    rintro (_ | _) entry member
    · rcases valid.stores .global entry member with own | takes | ⟨lds, -⟩ | ⟨lds, -⟩
      · exact .inl own
      · exact .inr (.inl takes)
      · cases lds
      · cases lds
    · rw [Pending.puts_nil _ (by simp [global])] at member
      simp at member
  updates := valid.updates
  filled _ _ stores := by rw [stores.usesLds] at global; cases global

theorem Holds.alone {g i interval atomic} (valid : P.Holds C access g i interval (.lanewise atomic)) :
    P.Alone C g i atomic := by
  rcases valid.updates rfl with ⟨none, -⟩ | ⟨_, same, alone⟩
  · exact absurd rfl none
  · cases same; exact alone

/-- The bytes that an operation updates lane by lane. -/
theorem Alone.touches {g i atomic} (alone : P.Alone C g i atomic) {space : Space} {byte : Nat}
    (writes : (Pending.lanewise atomic).WritesAt space byte) :
    space = .global ∧ ∃ lane address, atomic.address? lane = some address ∧ address ≤ byte ∧
      byte < address + atomic.size := by
  obtain ⟨entry, member, low, high⟩ := writes
  cases space with
  | lds => simp [Pending.written, alone.space] at member
  | global =>
    simp only [Pending.written, alone.space, ite_true, List.mem_filterMap] at member
    obtain ⟨lane, -, member⟩ := member
    obtain ⟨address, found, rfl⟩ := Option.map_eq_some_iff.mp member
    exact ⟨rfl, lane, address, found, low, high⟩

theorem Alone.owner {g i atomic} (alone : P.Alone C g i atomic) {space : Space} {byte : Nat}
    (writes : (Pending.lanewise atomic).WritesAt space byte) : C.solo byte = some (g, i) := by
  obtain ⟨-, lane, address, found, low, high⟩ := alone.touches writes
  have := (alone.solo lane address found (byte - address) (by omega)).1
  rwa [Nat.add_sub_cancel' low] at this

theorem barrier_no_hazard {instr : Instr} {r next} (effect : instr.effect r next = .barrier)
    (op : Pending) : op.hazard instr = false := by
  cases instr
  case barrier => simp [Pending.hazard, Instr.vregs, Instr.sregs, Instr.vwrites, Instr.vreads,
    Instr.swrites, Instr.soperands, Instr.smasks]
  all_goals
    simp only [Instr.effect, Location.issue] at effect
    repeat' split at effect
  all_goals simp only [reduceCtorEq] at effect

/-- A wait on `LGKM_CNT` says nothing about flat operations unless it asks for zero on both
counters. -/
def Heeds (x : Point) (vm lgkm : Option Nat) : Prop :=
  ∀ count, lgkm = some count → (vm = some 0 ∧ count = 0) ∨ ∀ op ∈ x.lgkm, op ∉ x.flat

/-- The memory that decides what an operation returns. An atomic operation sees the memory before it. -/
def returns (P : Plan Group waves) (g : Group) (interval : Nat) (op : Pending) : Space → Memory :=
  bif op.isAtomic then P.view g interval else P.target g interval

/-- `push` for every operation of a plan. -/
def emit (P : Plan Group waves) (g : Group) (x : Point) (queue : Queue) (op : Pending)
    (next : Nat) : Point :=
  { P.push g x queue op next with
    regs := x.regs.setAll (op.writes (P.returns g x.interval op)) }

theorem emit_push {g : Group} {x : Point} {queue : Queue} {op : Pending} {next : Nat}
    (same : op.isAtomic = false ∨ ∀ memory, op.regWrites memory = []) :
    P.emit g x queue op next = P.push g x queue op next := by
  rcases same with plain | silent
  · cases queue <;> simp only [emit, returns, plain, push, Bool.cond_false]
  · cases queue <;> simp only [emit, push, Pending.writes, silent]

/-- The cases of `Next` with one case for all memory operations. -/
inductive Moves (P : Plan Group waves) (C : Cells Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves) (x : Point) : Point → Prop where
  | regs {instr size writes pc} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .regs writes pc) :
      Moves P C program access g i x { x with regs := x.regs.setAll writes, pc := pc }
  | memory {instr size queue op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size)) (quiet : x.Quiet instr)
      (effect : instr.effect x.regs (x.pc + size) = .memory queue op)
      (holds : P.Holds C access g i x.interval op)
      (reads : op.isAtomic = false → ∀ entry ∈ op.reads, ∀ k < op.size,
        P.Readable g i x op entry.1 (entry.2 + k))
      (once : ∀ old ∈ x.recent, Fresh C g x.interval op old)
      (turns : ∀ old ∈ x.issued, Turns C op old) :
      Moves P C program access g i x (P.emit g x queue op (x.pc + size))
  | wait {instr size vm lgkm} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .wait vm lgkm) :
      Moves P C program access g i x { x with
        pc := x.pc + size, vm := kept vm x.vm, lgkm := keptLgkm lgkm x.lgkm }
  | barrier {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (effect : instr.effect x.regs (x.pc + size) = .barrier)
      (carried : ∀ op ∈ x.carried, P.Carries C g i x.interval (x.vm ++ x.lgkm) op)
      (single : ∀ op ∈ x.carried, ∀ byte, op.StoresAt .lds byte →
        ¬C.mixed g x.interval byte ∧ ¬C.mixed g (x.interval + 1) byte) :
      Moves P C program access g i x { x with
        pc := x.pc + size, interval := x.interval + 1, recent := x.carried }
  | exit {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .exit) :
      Moves P C program access g i x { x with vm := [], lgkm := [], finished := true }

theorem Next.moves {g i x y} (next : P.Next program access g i x y)
    (once : ∀ op, y.recent = op :: x.recent → ∀ old ∈ x.recent, Fresh C g x.interval op old)
    (turns : ∀ op, y.issued = op :: x.issued → ∀ old ∈ x.issued, Turns C op old)
    (single : y.interval ≠ x.interval → ∀ op ∈ x.carried, ∀ byte, op.StoresAt .lds byte →
      ¬C.mixed g x.interval byte ∧ ¬C.mixed g (x.interval + 1) byte) :
    P.Moves C program access g i x y := by
  cases next with
  | regs active fetch clear effect => exact .regs active fetch clear effect
  | wait active fetch clear effect => exact .wait active fetch clear effect
  | barrier active fetch effect settled carried =>
    have none : x.carried = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun op member => ?_
      obtain ⟨member, lds⟩ := Point.mem_carried.mp member
      rw [settled, List.append_nil] at member
      rw [carried op member] at lds
      cases lds
    have move := Moves.barrier (P := P) (C := C) (access := access) (g := g) (i := i) active fetch
      effect (by rw [none]; simp) (by rw [none]; simp)
    rwa [none] at move
  | carry active fetch effect carried =>
    exact .barrier active fetch effect (fun op member => (carried op member).with)
      (single (Nat.succ_ne_self _))
  | exit active fetch clear effect => exact .exit active fetch clear effect
  | @readback instr size queue op active fetch clear effect allowed load reads plain counted =>
    rw [← emit_push (.inl (Pending.isAtomic_late plain))]
    refine .memory active fetch (.of_clear clear) effect ⟨allowed, fun space => ?_, fun atomic => ?_,
      fun atomic => ?_⟩ (fun _ => reads)
      (once op (by cases queue <;> rfl)) (turns op (by cases queue <;> rfl))
    · simp [Pending.puts_plain plain, ← (Pending.plain_land plain).2 space, load space]
    · rw [Pending.isAtomic_late plain] at atomic; cases atomic
    · rw [plain] at atomic; cases atomic
  | @update instr size queue kind writes active fetch clear effect allowed sums counted =>
    rw [← emit_push (.inr fun _ => rfl)]
    exact .memory active fetch (.of_clear clear) effect
      ⟨allowed, by simp [Pending.puts, Pending.stores], fun _ => .inl ⟨by simp [Pending.atomic],
          fun space entry member => by
        cases space with
        | global => exact ⟨rfl, sums entry member⟩
        | lds => simp [Pending.written] at member⟩, fun _ byte ⟨_, member, _⟩ => by
          simp [Pending.placed, Pending.stores] at member⟩
      nofun (once _ (by cases queue <;> rfl)) (turns _ (by cases queue <;> rfl))
  | @cacheControl instr size action active fetch clear effect =>
    rw [← emit_push (.inr fun _ => rfl)]
    exact .memory active fetch (.of_clear clear) effect
      ⟨⟨nofun, nofun, nofun⟩, by rintro _ _ ⟨⟩, nofun, by rintro _ _ ⟨_, ⟨⟩, _⟩⟩ nofun (once _ rfl) (turns _ rfl)
  | @replace instr size op active fetch clear apart effect allowed load reads plain =>
    rw [← emit_push (.inl (Pending.isAtomic_late plain))]
    refine .memory active fetch ⟨clear, apart⟩ effect ⟨allowed, fun space => ?_, fun atomic => ?_,
      fun late => ?_⟩ (fun _ => reads) (once _ rfl) (turns _ rfl)
    · simp [Pending.puts_plain plain, ← (Pending.plain_land plain).2 space, load space]
    · rw [Pending.isAtomic_late plain] at atomic; cases atomic
    · rw [plain] at late; cases late
  | vm active fetch clear effect valid | lgkm active fetch clear effect valid =>
    have move := Moves.memory (P := P) (C := C) (access := access) (g := g) (i := i) active fetch
      (.of_clear clear) effect (.of_plain valid.plain valid.allowed fun space entry member =>
        .inl (valid.stores space entry member))
      (fun _ entry member k bound => .inl (valid.reads entry member k bound)) (once _ rfl)
      (turns _ rfl)
    rwa [emit_push (.inl (Pending.isAtomic_late valid.plain)), push, Pending.writes_congr _ _ _ fun entry member k bound =>
      (valid.reads entry member k bound).2] at move

theorem Moves.active {g i x y} (move : P.Moves C program access g i x y) : x.finished = false := by
  cases move <;> assumption

theorem Next.moves_none {g i x y} (next : P.Next program access g i x y) :
    P.Moves .none program access g i x y :=
  next.moves (fun _ _ _ _ _ mixed => (mixed.elim id id).elim) (fun _ _ _ _ allows => allows.elim) fun _ _ _ _ _ => ⟨id, id⟩

theorem Next.active {g i x y} (next : P.Next program access g i x y) : x.finished = false :=
  next.moves_none.active

theorem NextWith.moves {g i x y} (next : P.NextWith C program access g i x y)
    (once : ∀ op, y.recent = op :: x.recent → ∀ old ∈ x.recent, Fresh C g x.interval op old)
    (turns : ∀ op, y.issued = op :: x.issued → ∀ old ∈ x.issued, Turns C op old)
    (single : y.interval ≠ x.interval → ∀ op ∈ x.carried, ∀ byte, op.StoresAt .lds byte →
      ¬C.mixed g x.interval byte ∧ ¬C.mixed g (x.interval + 1) byte) :
    P.Moves C program access g i x y := by
  cases next with
  | plan next => exact next.moves once turns single
  | carry active fetch effect carried =>
    exact .barrier active fetch effect carried (single (Nat.succ_ne_self _))
  | @flatLoad instr size op allows active fetch clear effect allowed load reads plain =>
    rw [← emit_push (.inl (Pending.isAtomic_late plain))]
    refine .memory active fetch (.of_clear clear) effect ⟨allowed, fun space => ?_, fun atomic => ?_,
      fun atomic => ?_⟩ (fun _ => reads)
      (once op rfl) (turns op rfl)
    · simp [Pending.puts_plain plain, ← (Pending.plain_land plain).2 space, load space]
    · rw [Pending.isAtomic_late plain] at atomic; cases atomic
    · rw [plain] at atomic; cases atomic
  | @share instr size queue op active fetch clear effect allowed store stores plain counted =>
    rw [← emit_push (.inl (Pending.isAtomic_late plain))]
    exact .memory active fetch (.of_clear clear) effect
      (.of_plain plain allowed stores) (by simp [store])
      (once op (by cases queue <;> rfl)) (turns op (by cases queue <;> rfl))
  | @atomic instr size queue op active fetch clear effect allowed alone counted =>
    have same : { P.push g x queue (.lanewise op) (x.pc + size) with
        regs := x.regs.setAll (op.results fun _ => P.globalStart) } =
        P.emit g x queue (.lanewise op) (x.pc + size) := by
      have view : P.view g x.interval op.space = P.globalStart := by rw [alone.space]; rfl
      have results := Atomic.results_apart alone.apart P.globalStart P.globalStart
        (fun _ _ _ _ _ => rfl) (List.nodup_finRange 64)
      cases queue <;>
        simp only [emit, returns, Pending.isAtomic, Bool.cond_true, Pending.writes, Pending.spills, List.nil_append,
          Pending.regWrites, view, results]
    rw [same]
    exact .memory active fetch (.of_clear clear) effect
      ⟨allowed, by simp [Pending.puts, Pending.stores], fun _ => .inr ⟨op, rfl, alone⟩,
        fun _ byte ⟨_, member, _⟩ => by simp [Pending.placed, Pending.stores] at member⟩ nofun
      (once _ (by cases queue <;> rfl)) (turns _ (by cases queue <;> rfl))
  | @fill instr size transfer active fetch clear effect allowed reads stores =>
    rw [← emit_push (.inl rfl)]
    refine .memory active fetch (.of_clear clear) effect ⟨allowed, fun space entry member => .inl ?_,
      (by intro atomic; cases atomic), fun _ byte inside => ?_⟩ (fun _ => reads) (once _ rfl)
      (turns _ rfl)
    · cases space with
      | global => cases member
      | lds => exact fun k small => ⟨(stores entry member k small).1, (stores entry member k small).2.2⟩
    · obtain ⟨entry, member, low, high⟩ := (Pending.storesAt_puts P.globalEnd).mp inside
      have filled := (stores entry member (byte - entry.1) (by
        have : (Pending.fill transfer).size = 4 := rfl
        omega)).2.1
      rwa [Nat.add_sub_cancel' low] at filled

theorem Moves.interval_le {g i x y} (move : P.Moves C program access g i x y) :
    x.interval ≤ y.interval := by
  cases move with
  | memory => simp only [emit, push]; split <;> exact Nat.le_refl _
  | _ => simp

theorem pairwise_push {R : Pending → Pending → Prop} (symm : ∀ a b, R a b → R b a)
    {vm lgkm : List Pending} {op : Pending} (queue : Queue) (pair : (vm ++ lgkm).Pairwise R)
    (apart : ∀ old ∈ vm ++ lgkm, R old op) (g : Group) {x : Point} (hv : x.vm = vm)
    (hl : x.lgkm = lgkm) (next : Nat) :
    ((P.push g x queue op next).vm ++ (P.push g x queue op next).lgkm).Pairwise R := by
  subst hv hl
  have split := List.pairwise_append.mp pair
  cases queue with
  | vm =>
    simp only [push, List.append_assoc]
    refine List.pairwise_append.mpr ⟨split.1, ?_, ?_⟩
    · exact List.pairwise_append.mpr ⟨by simp, split.2.1, fun a ha b hb => by
        rw [List.mem_singleton.mp ha]; exact symm _ _ (apart b (by simp [hb]))⟩
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb | hb
      · rw [List.mem_singleton.mp hb]; exact apart a (by simp [ha])
      · exact split.2.2 a ha b hb
  | lgkm | flat =>
    simp only [push, ← List.append_assoc]
    exact List.pairwise_append.mpr ⟨pair, by simp, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact apart a ha⟩

theorem PointValid.next {g i x y} (valid : PointValid P C access g i x)
    (move : P.Moves C program access g i x y) : PointValid P C access g i y := by
  cases move with
  | regs => exact { valid with }
  | @memory instr size queue op active fetch quiet effect holds reads once turns =>
    have outstanding : ∀ old, old ∈ (P.push g x queue op (x.pc + size)).vm ++
        (P.push g x queue op (x.pc + size)).lgkm → old ∈ x.vm ++ x.lgkm ∨ old = op := by
      intro old h
      cases queue <;> simp only [push, List.mem_append, List.mem_singleton] at h ⊢ <;> tauto
    have interval : (P.push g x queue op (x.pc + size)).interval = x.interval := by
      cases queue <;> rfl
    have recent : (P.push g x queue op (x.pc + size)).recent = op :: x.recent := by
      cases queue <;> rfl
    have issued : (P.push g x queue op (x.pc + size)).issued = op :: x.issued := by
      cases queue <;> rfl
    suffices valid : PointValid P C access g i (P.push g x queue op (x.pc + size)) from
      { valid with }
    refine { apart := ?_, disjoint := ?_, ops := ?_, once := ?_, onceRecent := ?_, recent := ?_
             turns := pairwise_push (fun _ _ h => h.symm) queue valid.turns
               (fun old h => (turns old (valid.listed old h)).symm) g rfl rfl _
             listed := fun old h => by
              rw [issued]
              rcases outstanding old h with h | rfl
              · exact List.mem_cons_of_mem _ (valid.listed old h)
              · exact List.mem_cons_self
             recentOps := by
              rw [interval, recent]
              exact List.forall_mem_cons.mpr ⟨holds, valid.recentOps⟩ }
    · intro a ha b hb
      cases queue with
      | vm =>
        rcases List.mem_append.mp ha with ha | ha
        · exact valid.apart a ha b hb
        · rw [List.mem_singleton.mp ha]
          exact (disjoint_of_clear effect (quiet.lgkm b hb)).symm
      | lgkm | flat =>
        rcases List.mem_append.mp hb with hb | hb
        · exact valid.apart a ha b hb
        · rw [List.mem_singleton.mp hb]
          exact quiet.disjoint effect (by simp) a (List.mem_append_left _ ha)
    · cases queue with
      | vm => exact valid.disjoint
      | lgkm | flat =>
        exact List.pairwise_append.mpr ⟨valid.disjoint, by simp, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]
          exact quiet.disjoint effect (by simp) a (List.mem_append_right _ ha)⟩
    · intro old h
      rw [interval]
      rcases outstanding old h with h | rfl
      · exact valid.ops old h
      · exact holds
    · rw [interval]
      refine pairwise_push (fun _ _ h => h.symm) queue valid.once (fun old h => ?_) g rfl rfl _
      intro byte mixed stores
      have member := valid.recent old h stores.usesLds
      exact (holds.once (valid.recentOps old member) (once old member)).symm byte mixed stores
    · rw [interval, recent]
      exact List.pairwise_cons.mpr ⟨fun old member =>
        holds.once (valid.recentOps old member) (once old member), valid.onceRecent⟩
    · intro old h lds
      rw [recent]
      rcases outstanding old h with h | rfl
      · exact List.mem_cons_of_mem _ (valid.recent old h lds)
      · exact List.mem_cons_self
  | @wait instr size vm lgkm =>
    have sub : (kept vm x.vm).Sublist x.vm := by
      cases vm with
      | none => exact List.Sublist.refl _
      | some count => exact List.drop_sublist _ _
    have sub' : (keptLgkm lgkm x.lgkm).Sublist x.lgkm := by
      cases lgkm with
      | none => exact List.Sublist.refl _
      | some count => exact keptAtMost_sublist _ _
    exact ⟨fun a ha b hb => valid.apart a (sub.subset ha) b (sub'.subset hb), valid.disjoint.sublist sub',
      fun op h => valid.ops op ((sub.append sub').subset h), valid.once.sublist (sub.append sub'),
      valid.onceRecent, fun op h => valid.recent op ((sub.append sub').subset h),
      valid.recentOps, valid.turns.sublist (sub.append sub'),
      fun op h => valid.listed op ((sub.append sub').subset h)⟩
  | barrier active fetch effect carried single =>
    have holds : ∀ op ∈ x.vm ++ x.lgkm, P.Holds C access g i (x.interval + 1) op := fun op h => by
      cases space : op.usesLds with
      | false => exact (valid.ops op h).across space _
      | true => exact (valid.ops op h).carry (carried op (Point.mem_carried.mpr ⟨h, space⟩)) space
    have once : (x.vm ++ x.lgkm).Pairwise (Once C g (x.interval + 1)) := by
      refine List.Pairwise.imp_of_mem (fun ha _ once byte kind stores => ?_) valid.once
      rcases kind with mixed | late
      · exact absurd mixed (single _ (Point.mem_carried.mpr ⟨ha, stores.usesLds⟩) byte stores).2
      · exact once byte (.inr late) stores
    exact ⟨valid.apart, valid.disjoint, holds, once, once.sublist List.filter_sublist,
      fun op h lds => Point.mem_carried.mpr ⟨h, lds⟩,
      fun op h => holds op (Point.mem_carried.mp h).1, valid.turns, valid.listed⟩
  | exit =>
    exact ⟨by simp, by simp, by simp, by simp, valid.onceRecent, by simp, valid.recentOps, by simp, by simp⟩

/-- An atomic operation writes accumulated words, or cells that it updates lane by lane. -/
theorem Holds.atomic_writes {g i interval op} (holds : P.Holds C access g i interval op)
    (atomic : op.isAtomic = true) {space : Space} {byte : Nat} (writes : op.WritesAt space byte) :
    space = .global ∧ (¬P.Plain .global byte ∨ C.solo byte = some (g, i)) := by
  rcases holds.updates atomic with ⟨known, words⟩ | ⟨op, rfl, alone⟩
  swap
  · exact ⟨(alone.touches writes).1, .inr (alone.owner writes)⟩
  obtain ⟨entry, member, low, high⟩ := writes
  obtain ⟨rfl, sum⟩ := words space entry member
  have aligned := (holds.allowed.2.1 entry member).1
  rw [Pending.size_atomic known] at aligned high
  have : byte / 4 * 4 = entry.1 := by omega
  refine ⟨rfl, .inl ?_⟩
  simp only [Plain, this, sum]
  exact known

theorem Holds.not_single {g i interval op} (holds : P.Holds C access g i interval op)
    (atomic : op.isAtomic = true) {space : Space} {byte : Nat} (writes : op.WritesAt space byte) :
    ¬P.Sole C g interval space byte := by
  obtain ⟨rfl, plain | solo⟩ := holds.atomic_writes atomic writes
  · exact fun single => plain single.1
  · exact fun single => Option.some_ne_none _ (solo.symm.trans single.2.2)

namespace ValidWith

variable (V : P.ValidWith C program access start path)
include V

theorem flat_nil (flats : ¬C.flats) (g : Group) (i : Fin waves) (n : Nat)
    (le : n ≤ path.length g i) : (path.point g i n).flat = [] := by
  induction n with
  | zero => rw [V.points_start]
  | succ n ih =>
    have before := ih (by omega)
    have next := V.next g i n le
    generalize path.point g i (n + 1) = y at next
    cases next with
    | plan next =>
      cases next with
      | replace => exact before
      | @readback _ _ queue _ _ _ _ _ _ _ _ _ counted | @update _ _ queue _ _ _ _ _ _ _ _ counted =>
        cases queue with
        | flat => exact absurd rfl counted
        | _ => exact before
      | _ => exact before
    | flatLoad allows => exact absurd allows flats
    | fill => exact before
    | @atomic _ _ queue _ _ _ _ _ _ _ counted =>
      cases queue with
      | flat => exact absurd rfl counted
      | _ => exact before
    | carry => exact before
    | @share _ _ queue _ _ _ _ _ _ _ _ _ counted =>
      cases queue with
      | flat => exact absurd (counted rfl) flats
      | _ => exact before

theorem moves (g : Group) (i : Fin waves) (n : Nat) (less : n < path.length g i) :
    P.Moves C program access g i (path.point g i n) (path.point g i (n + 1)) :=
  (V.next g i n less).moves (fun op issued old member byte guarded stores =>
    guarded.elim (fun mixed => V.mixed_once g i n less op issued byte mixed stores old member)
      fun filled => V.filled_once g i n less op issued byte filled stores old member)
    (fun op issued old member allows byte solo writes =>
      V.solo_once allows g i n less op issued byte solo writes old member)
    (V.mixed_lands g i n less)

theorem heeds (g : Group) (i : Fin waves) (n : Nat) (less : n < path.length g i) {instr : Instr}
    {size : Nat} {vm lgkm : Option Nat} (fetch : program (path.point g i n).pc = some (instr, size))
    (effect : instr.effect (path.point g i n).regs ((path.point g i n).pc + size) =
      .wait vm lgkm) : Heeds (path.point g i n) vm lgkm := by
  intro count limit
  by_cases flats : C.flats
  · exact V.flat_waits flats g i n less instr size vm count fetch (limit ▸ effect)
  · exact .inr fun op _ issued => by
      rw [V.flat_nil flats g i n less.le] at issued
      simp at issued

theorem pointValid (g : Group) (i : Fin waves) (n : Nat) (le : n ≤ path.length g i) :
    PointValid P C access g i (path.point g i n) := by
  induction n with
  | zero => rw [V.points_start]; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih => exact (ih (by omega)).next (V.moves g i n le)

theorem interval_mono (g : Group) (i : Fin waves) {a b : Nat} (le : a ≤ b)
    (bound : b ≤ path.length g i) :
    (path.point g i a).interval ≤ (path.point g i b).interval := by
  induction b, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact (ih (by omega)).trans (V.moves g i b bound).interval_le

/-- Operations stay recorded as issued. -/
theorem issued_suffix (g : Group) (i : Fin waves) {a b : Nat} (le : a ≤ b)
    (bound : b ≤ path.length g i) : (path.point g i a).issued <:+ (path.point g i b).issued := by
  induction b, le using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ b _ ih =>
    refine (ih (by omega)).trans ?_
    have move := V.moves g i b bound
    generalize path.point g i (b + 1) = y at move
    cases move with
    | @memory _ _ queue => cases queue <;> exact List.suffix_cons _ _
    | _ => exact List.suffix_refl _

/-- Every issued operation was valid in some barrier interval. -/
theorem issued_holds (g : Group) (i : Fin waves) (n : Nat) (le : n ≤ path.length g i) :
    ∀ op ∈ (path.point g i n).issued, ∃ interval, P.Holds C access g i interval op := by
  induction n with
  | zero => rw [V.points_start]; simp
  | succ n ih =>
    have before := ih (by omega)
    have move := V.moves g i n le
    generalize path.point g i (n + 1) = y at move
    cases move with
    | @memory _ _ queue op _ _ _ _ holds =>
      intro old member
      have member : old ∈ op :: (path.point g i n).issued := by cases queue <;> exact member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, holds⟩
      · exact before old member
    | _ => exact before

theorem outstanding_issued (g : Group) (i : Fin waves) (n : Nat) (le : n ≤ path.length g i) :
    ∀ op ∈ (path.point g i n).vm ++ (path.point g i n).lgkm, op ∈ (path.point g i n).issued := by
  exact (V.pointValid g i n le).listed

/-- An operation recorded since the last barrier that stores to a mixed byte was issued at a point of
the same interval. -/
theorem recent_issued (g : Group) (i : Fin waves) (n : Nat) (le : n ≤ path.length g i) :
    ∀ op ∈ (path.point g i n).recent, ∀ byte, C.mixed g (path.point g i n).interval byte →
      op.StoresAt .lds byte → ∃ k < path.length g i,
      (path.point g i (k + 1)).recent = op :: (path.point g i k).recent ∧
        (path.point g i k).interval = (path.point g i n).interval := by
  induction n with
  | zero => rw [V.points_start]; simp
  | succ n ih =>
    have before := ih (by omega)
    have move := V.moves g i n le
    generalize hy : path.point g i (n + 1) = y at move
    intro op member byte mixed stores
    cases move with
    | @memory _ _ queue new =>
      have recent : ∀ next, (P.emit g (path.point g i n) queue new next).recent =
          new :: (path.point g i n).recent := by intro; cases queue <;> rfl
      have interval : ∀ next, (P.emit g (path.point g i n) queue new next).interval =
          (path.point g i n).interval := by intro; cases queue <;> rfl
      rw [recent] at member
      rw [interval] at mixed ⊢
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨n, le, by rw [hy, recent], rfl⟩
      · exact before op member byte mixed stores
    | barrier _ _ _ _ single => exact absurd mixed (single op member byte stores).2
    | regs | wait | exit => exact before op member byte mixed stores

/-- Loads on the path stay away from accumulated words, shared cells and joint words. -/
theorem plain {g : Group} {i : Fin waves} {n : Nat} (le : n ≤ path.length g i) {op : Pending}
    (issued : op ∈ (path.point g i n).issued) {space : Space} {byte : Nat}
    (plain : op.isAtomic = false) (reads : op.ReadsAt space byte)
    (unread : space = .lds → op ∈ (path.point g i n).recent) :
    P.Sole C g (path.point g i n).interval space byte := by
  cases space with
  | lds => exact V.joint_unread g i n le op (unread rfl) byte reads
  | global =>
    refine (V.reads_apart g i op ((V.issued_suffix g i le (Nat.le_refl _)).subset issued) byte
      reads).resolve_right ?_
    rw [plain]
    exact Bool.false_ne_true

/-- A byte that a wave owns is not in a joint word. -/
theorem owned_sole {g : Group} {i : Fin waves} {interval byte : Nat} (owned : P.Owned g i interval .lds byte) :
    C.joint g interval byte = none := by
  by_contra joint
  exact Option.some_ne_none _ (owned.symm.trans (V.joint_apart g interval byte joint))

/-- A byte that a wave stores to is its own, or belongs to a shared cell or a joint word. -/
theorem stored {g : Group} {i : Fin waves} {n : Nat} (le : n ≤ path.length g i) {op : Pending}
    {interval : Nat} (issued : op ∈ (path.point g i n).issued)
        (holds : P.Holds C access g i interval op)
    {space : Space} {entry : Nat × Word} (member : entry ∈ op.puts P.globalEnd space) {byte : Nat}
    (low : entry.1 ≤ byte) (high : byte < entry.1 + op.size) :
    (P.Sole C g interval space byte ∧ P.Owned g i interval space byte) ∨
      (space = .global ∧ C.Takes (g, i) op.size entry) ∨
      space = .lds ∧ op.isLate = false ∧ C.Joins g interval op entry := by
  rcases holds.stores space entry member with own | takes | ⟨rfl, mixes⟩ | joins
  rotate_left
  · exact .inr (.inl takes)
  · have owned := (mixes (byte - entry.1) (by omega)).1
    rw [Nat.add_sub_cancel' low] at owned
    exact .inl ⟨V.owned_sole owned, owned⟩
  · exact .inr (.inr joins)
  have owned := (own (byte - entry.1) (by omega)).1
  left
  rw [Nat.add_sub_cancel' low] at owned
  refine ⟨?_, owned⟩
  cases space with
  | lds => exact V.owned_sole owned
  | global =>
    refine ⟨V.stores_apart g i op ((V.issued_suffix g i le (Nat.le_refl _)).subset issued) byte
      ((Pending.storesAt_puts _).mpr ⟨entry, member, low, high⟩), ?_⟩
    constructor <;> by_contra shared
    · exact Option.some_ne_none _ (owned.symm.trans (V.cells_apart byte shared).1)
    · exact Option.some_ne_none _ (owned.symm.trans (V.solo_apart byte shared).1)

omit V in
theorem _root_.AMDGPU.Pending.stores_written {op : Pending} {space : Space} {entry : Nat × Word}
    (stored : entry ∈ op.stores space) : entry ∈ op.written space ∧ (op.size = 1 ∨ op.size = 2 ∨ op.size = 4) := by
  cases op with
  | store => exact ⟨stored, by simp [Pending.size]⟩
  | nstore _ short => exact ⟨stored, by cases short <;> simp [Pending.size]⟩
  | _ => cases stored

/-- A shared cell is an aligned part of one word, and the byte is in it. -/
theorem cell_word {byte address size : Nat} (cell : C.cell byte = some (address, size)) :
    address ≤ byte ∧ byte < address + size ∧ ∀ k < size, (address + k) / 4 = address / 4 := by
  obtain ⟨g, i, op, issued, entry, stored, low, high⟩ := V.cells_covered byte (by rw [cell]; simp)
  obtain ⟨interval, holds⟩ := V.issued_holds g i _ (Nat.le_refl _) op issued
  obtain ⟨entry, stored, low, high⟩ :=
    (Pending.storesAt_puts P.globalEnd).mp (⟨entry, stored, low, high⟩ : op.StoresAt .global byte)
  rcases V.stored (Nat.le_refl _) issued holds stored low high with ⟨single, -⟩ | ⟨-, takes⟩ | ⟨lds, -⟩
  · exact absurd (cell.symm.trans single.2.1) (Option.some_ne_none _)
  · have here := takes.1 (byte - entry.1) (by omega)
    rw [Nat.add_sub_cancel' low, cell] at here
    simp only [Option.some.injEq, Prod.mk.injEq] at here
    obtain ⟨rfl, rfl⟩ := here
    rw [Pending.puts_global] at stored
    obtain ⟨member, small⟩ := Pending.stores_written stored
    have aligned := (holds.allowed.2.1 _ member).1
    refine ⟨low, high, fun k inside => ?_⟩
    rcases small with size | size | size <;> rw [size] at aligned inside <;> omega
  · cases lds

theorem cell_within (byte address size : Nat) (cell : C.cell byte = some (address, size)) :
    ∃ j < size, byte = address + j := by
  obtain ⟨low, high, -⟩ := V.cell_word cell
  exact ⟨byte - address, by omega, by omega⟩

/-- Only an atomic operation of the plan writes to a cell that is updated lane by lane. -/
theorem solo_writer {g : Group} {i : Fin waves} {n : Nat} (le : n ≤ path.length g i) {op : Pending}
    {interval : Nat} (issued : op ∈ (path.point g i n).issued)
    (holds : P.Holds C access g i interval op) {byte : Nat} (writes : op.WritesAt .global byte)
    (solo : C.solo byte ≠ none) : ∃ atomic, op = .lanewise atomic ∧ P.Alone C g i atomic := by
  cases atomic : op.isAtomic with
  | false =>
    exfalso
    obtain ⟨entry, member, low, high⟩ :=
      (Pending.storesAt_puts P.globalEnd).mp (Pending.writes_stores atomic writes)
    rcases V.stored le issued holds member low high with ⟨single, -⟩ | ⟨-, takes⟩ | ⟨lds, -⟩
    rotate_right
    · cases lds
    · exact solo single.2.2
    · have cell := takes.1 (byte - entry.1) (by omega)
      rw [Nat.add_sub_cancel' low, (V.solo_apart byte solo).2.2] at cell
      cases cell
  | true =>
    rcases holds.updates atomic with ⟨known, words⟩ | alone
    · exfalso
      rcases holds.atomic_writes atomic writes with ⟨-, plain | owner⟩
      · exact plain (V.solo_apart byte solo).2.1
      · obtain ⟨entry, member, low, high⟩ := writes
        have sum := (words .global entry member).2
        have aligned := (holds.allowed.2.1 entry member).1
        rw [Pending.size_atomic known] at aligned high
        have plain := (V.solo_apart byte solo).2.1
        have : byte / 4 * 4 = entry.1 := by omega
        simp only [Plain, this, sum] at plain
        exact known plain
    · exact alone

end ValidWith

theorem _root_.AMDGPU.Cells.not_single {g : Group} {interval : Nat} {memory : Memory} {space : Space}
    {byte : Nat} (shared : C.Rests g interval memory space byte) : ¬P.Sole C g interval space byte := by
  cases space with
  | lds =>
    obtain ⟨_, _, joint, -⟩ := shared
    exact fun sole => Option.some_ne_none _ (joint.symm.trans sole)
  | global =>
    obtain ⟨_, _, _, _, cell, -⟩ := shared
    exact fun single => Option.some_ne_none _ (cell.symm.trans single.2.1)

theorem _root_.AMDGPU.Cells.Takes.not_single {wave : Group × Fin waves} {size : Nat}
    {entry : Nat × Word} (takes : C.Takes wave size entry) {byte : Nat} (low : entry.1 ≤ byte)
    (high : byte < entry.1 + size) : ¬P.Single C .global byte := by
  have cell := takes.1 (byte - entry.1) (by omega)
  rw [Nat.add_sub_cancel' low] at cell
  exact fun single => Option.some_ne_none _ (cell.symm.trans single.2.1)

/-- The entries of a store to a joint cell have the size of its words. -/
theorem _root_.AMDGPU.Cells.Joins.size {g : Group} {interval : Nat} {op : Pending} {entry : Nat × Word}
    (joins : C.Joins g interval op entry) (member : entry ∈ op.stores .lds) {cell : Joint}
    (joint : C.joint g interval entry.1 = some cell) :
    op.size = cell.size ∧ cell.width = op.width ∧ cell.word entry.1 = entry.1 := by
  obtain ⟨cell', width, word, joint', -, access⟩ := joins
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨value, access⟩ := access index found
  obtain ⟨size, widths⟩ := Pending.access?_size access
  have positive : 0 < op.size := by
    rw [size]; simp only [List.mem_cons, List.not_mem_nil, or_false] at widths; omega
  have start := joint' 0 positive
  rw [Nat.add_zero, joint] at start
  cases start
  exact ⟨by rw [size, Joint.size, width], width, word⟩

theorem _root_.AMDGPU.Cells.Joins.joint {g : Group} {interval : Nat} {op : Pending} {entry : Nat × Word}
    (joins : C.Joins g interval op entry) {byte : Nat} (low : entry.1 ≤ byte)
    (high : byte < entry.1 + op.size) : C.joint g interval byte ≠ none := by
  obtain ⟨cell, -, -, joint, -⟩ := joins
  have joint := joint (byte - entry.1) (by omega)
  rw [Nat.add_sub_cancel' low] at joint
  rw [joint]
  exact Option.some_ne_none _

open Classical in
/-- What an outstanding load of a wave returns. It is the planned value, except for an LDS byte that
the wave owns and has not stored to since the last barrier. There a load that crossed the barrier
returns the value from before. `recent` lists the operations since the barrier. -/
noncomputable def seen (P : Plan Group waves) (g : Group) (i : Fin waves) (interval : Nat)
    (recent : List Pending) : Space → Memory
  | .global => P.globalEnd
  | .lds => fun byte =>
    if P.Owned g i interval .lds byte ∧ ∀ store ∈ recent, ¬store.StoresAt .lds byte then
      P.ldsAt g interval byte
    else P.ldsAt g (interval + 1) byte

/-- What an outstanding operation of a wave returns depends on this memory. -/
noncomputable def sees (P : Plan Group waves) (g : Group) (i : Fin waves) (interval : Nat)
    (recent : List Pending) (op : Pending) : Space → Memory :=
  bif op.isAtomic then P.view g interval else P.seen g i interval recent

theorem sees_plain {g i interval recent} {op : Pending} (plain : op.isAtomic = false) :
    P.sees g i interval recent op = P.seen g i interval recent := by
  simp only [sees, plain, Bool.cond_false]

theorem sees_atomic {g i interval recent} {op : Pending} (atomic : op.isAtomic = true) :
    P.sees g i interval recent op = P.view g interval := by
  simp only [sees, atomic, Bool.cond_true]

/-- An atomic operation returns the same in every barrier interval. -/
theorem Holds.sees_across {g i interval op later later' recent recent'}
    (holds : P.Holds C access g i interval op) (atomic : op.isAtomic = true) :
    op.regWrites (P.sees g i later recent op) = op.regWrites (P.sees g i later' recent' op) := by
  rw [sees_atomic atomic, sees_atomic atomic]
  rcases holds.updates atomic with ⟨known, -⟩ | ⟨op, rfl, alone⟩
  · cases op with
    | rmw => rfl
    | lanewise => exact absurd rfl known
    | _ => cases atomic
  · exact Pending.regWrites_global (op := .lanewise op) alone.space rfl

/-- A byte has its planned value, whatever the memory system chooses. Nobody stores to it, or the
wave's own store has landed. -/
def Planned (P : Plan Group waves) (g : Group) (i : Fin waves) (interval : Nat)
    (now : Space → Memory) (old : Space → Nat → BitVec 8 → Prop) (recent : List Pending)
    (op : Pending) (space : Space) (byte : Nat) : Prop :=
  (P.Free g interval space byte ∧
    P.target g interval space byte = P.view g interval space byte) ∨
  (op.cache = .vector ∧ P.Owned g i interval space byte ∧
    now space byte = P.target g interval space byte ∧
    (∀ value, old space byte value → value = P.target g interval space byte) ∧
    (space = .lds → ∃ store ∈ recent, store.StoresAt .lds byte))

/-- A load that crossed the barrier reads a byte that its wave has not stored to since. -/
def Waits (P : Plan Group waves) (C : Cells Group waves) (g : Group) (i : Fin waves)
    (interval : Nat) (now : Space → Memory) (recent : List Pending) (byte : Nat) : Prop :=
  P.Owned g i interval .lds byte ∧ C.handed g interval byte ∧ ¬C.mixed g interval byte ∧
    now .lds byte = P.ldsAt g interval byte ∧ ∀ store ∈ recent, ¬store.StoresAt .lds byte

/-- A byte of an outstanding load has one value, whatever the memory system chooses. -/
def Fixed (P : Plan Group waves) (C : Cells Group waves) (g : Group) (i : Fin waves)
    (interval : Nat) (now : Space → Memory) (old : Space → Nat → BitVec 8 → Prop)
    (recent : List Pending) (op : Pending) (space : Space) (byte : Nat) : Prop :=
  P.Sole C g interval space byte ∧ (P.Planned g i interval now old recent op space byte ∨
    space = .lds ∧ P.Waits C g i interval now recent byte)

theorem Planned.seen {g i interval now old recent op space byte}
    (planned : P.Planned g i interval now old recent op space byte) :
    P.seen g i interval recent space byte = P.target g interval space byte := by
  cases space with
  | global => rfl
  | lds =>
    refine ite_eq_right fun ⟨owned, unstored⟩ => ?_
    rcases planned with ⟨free, -⟩ | ⟨-, -, -, -, stored⟩
    · exact Option.some_ne_none _ (owned.symm.trans free)
    · obtain ⟨store, member, stores⟩ := stored rfl
      exact unstored store member stores

theorem Waits.seen {g i interval now recent byte} (waits : P.Waits C g i interval now recent byte) :
    P.seen g i interval recent .lds byte = P.ldsAt g interval byte :=
  ite_eq_left ⟨waits.1, waits.2.2.2.2⟩

theorem Planned.push {g i interval now old recent op space byte}
    (planned : P.Planned g i interval now old recent op space byte) (new : Pending) :
    P.Planned g i interval now old (new :: recent) op space byte :=
  planned.imp_right fun ⟨vector, owned, current, cached, stored⟩ =>
    ⟨vector, owned, current, cached, fun lds =>
      have ⟨store, member, stores⟩ := stored lds
      ⟨store, List.mem_cons_of_mem _ member, stores⟩⟩

/-- Issuing another operation leaves what a load returns, unless it stores to a byte that the load
was handed. -/
theorem Fixed.push {g i interval now old recent op space byte}
    (fixed : P.Fixed C g i interval now old recent op space byte) {new : Pending}
    (apart : space = .lds → C.handed g interval byte → ¬new.StoresAt .lds byte) :
    P.Fixed C g i interval now old (new :: recent) op space byte ∧
      P.seen g i interval (new :: recent) space byte = P.seen g i interval recent space byte := by
  rcases fixed with ⟨single, planned | ⟨rfl, waits⟩⟩
  · exact ⟨⟨single, .inl (planned.push new)⟩, (planned.push new).seen.trans planned.seen.symm⟩
  · have new : P.Waits C g i interval now (new :: recent) byte :=
      ⟨waits.1, waits.2.1, waits.2.2.1, waits.2.2.2.1,
        List.forall_mem_cons.mpr ⟨apart rfl waits.2.1, waits.2.2.2.2⟩⟩
    exact ⟨⟨single, .inr ⟨rfl, new⟩⟩, new.seen.trans waits.seen.symm⟩

/-- A store of the wave to an LDS byte has completed in this barrier interval. -/
def Done (path : Path Group waves) (g : Group) (i : Fin waves) (interval n : Nat) (w : Wave)
    (byte : Nat) : Prop :=
  (path.point g i n).interval = interval ∧
    ∃ store ∈ (path.point g i n).recent, store.StoresAt .lds byte ∧ store ∉ w.outstanding

/-- How the LDS, scalar and flat operations a wave has outstanding relate to the lists of its point.
Without flat operations they keep the order that `Remains` describes. -/
structure Tracks (w : Wave) (x : Point) : Prop where
  sub : (w.lgkm ++ w.flat).Subperm x.lgkm
  kind : ∀ op ∈ w.flat, op ∈ x.flat
  order : (∀ op ∈ x.lgkm, op ∉ x.flat) → Remains w.lgkm x.lgkm

namespace Tracks

variable {w : Wave} {x : Point}

theorem flat_nil (tracks : Tracks w x) (none : ∀ op ∈ x.lgkm, op ∉ x.flat) : w.flat = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun op member =>
    none op (tracks.sub.subset (List.mem_append_right _ member)) (tracks.kind op member)

theorem nil (tracks : Tracks w x) (settled : x.lgkm = []) : w.lgkm = [] ∧ w.flat = [] := by
  have := tracks.sub
  rw [settled, List.subperm_nil] at this
  exact List.append_eq_nil_iff.mp this

theorem of_nil {y : Point} (lgkm : w.lgkm = []) (flat : w.flat = []) : Tracks w y where
  sub := by rw [lgkm, flat]; exact List.nil_subperm
  kind := by rw [flat]; simp
  order := by rw [lgkm]; exact fun _ => .none _

theorem flat (tracks : Tracks w x) (op : Pending) {pc next : Nat} {regs : Regs}
    {issued recent : List Pending} :
    Tracks { w.enqueue .flat op with pc := pc }
      { x with regs := regs, pc := next, lgkm := x.lgkm ++ [op], flat := op :: x.flat
               issued := issued, recent := recent } where
  sub := by
    simp only [Wave.enqueue, ← List.append_assoc]
    exact tracks.sub.append (List.Subperm.refl [op])
  kind := by
    intro old member
    rcases List.mem_append.mp member with member | member
    · exact List.mem_cons_of_mem _ (tracks.kind old member)
    · rw [List.mem_singleton.mp member]; exact List.mem_cons_self
  order none := absurd List.mem_cons_self (none op (by simp))

theorem complete (tracks : Tracks w x) {before op after}
    (split : w.lgkm = before ++ op :: after)
    (first : op.cache = .scalar ∨ ∀ old ∈ before, old.cache = .scalar) :
    Tracks { w with lgkm := before ++ after } x where
  sub := by
    refine .trans (List.Sublist.subperm ?_) tracks.sub
    rw [split]
    exact ((List.Sublist.refl _).append (List.sublist_cons_self _ _)).append (.refl _)
  kind := tracks.kind
  order none := (tracks.order none).complete split first

theorem completeFlat (tracks : Tracks w x) {before op after}
    (split : w.flat = before ++ op :: after) : Tracks { w with flat := before ++ after } x where
  sub := by
    refine .trans (List.Sublist.subperm ?_) tracks.sub
    rw [split]
    exact (List.Sublist.refl _).append ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
  kind old member := tracks.kind old (by
    rw [split]; simp only [List.mem_append, List.mem_cons] at member ⊢; tauto)
  order := tracks.order

theorem wait (tracks : Tracks w x) {vm lgkm : Option Nat} (heeds : Heeds x vm lgkm)
    (waited : w.waited vm lgkm) {pc next : Nat} {left : List Pending} :
    Tracks { w with pc := pc } { x with pc := next, vm := left, lgkm := keptLgkm lgkm x.lgkm } := by
  cases lgkm with
  | none => exact { tracks with }
  | some count =>
    rcases heeds count rfl with ⟨rfl, rfl⟩ | none
    · exact .of_nil (List.length_eq_zero_iff.mp (Nat.le_zero.mp (waited.2.1 0 rfl)))
        (waited.2.2 rfl rfl)
    · have kept := (tracks.order none).wait (waited.2.1 count rfl)
      exact ⟨by rw [tracks.flat_nil none, List.append_nil]; exact kept.sublist.subperm,
        tracks.kind, fun _ => kept⟩

theorem lgkm (tracks : Tracks w x) (op : Pending) {pc next : Nat} {regs : Regs}
    {issued recent : List Pending} :
    Tracks { w.enqueue .lgkm op with pc := pc }
      { x with regs := regs, pc := next, lgkm := x.lgkm ++ [op], issued := issued
               recent := recent } where
  sub := by
    refine .trans (List.Perm.subperm ?_) (tracks.sub.append (List.Subperm.refl [op]))
    simp only [Wave.enqueue, List.append_assoc]
    exact .append_left _ List.perm_append_comm
  kind := tracks.kind
  order none := (tracks.order fun old member => none old (by simp [member])).append op

end Tracks

/-- How a machine's wave relates to point `n` of its path. `now` is the memory its workgroup shares
and `old` holds what its vector cache may still return. The workgroup may be in a later barrier
interval than a wave that has ended. -/
structure WaveInv (P : Plan Group waves) (C : Cells Group waves) (path : Path Group waves)
    (g : Group) (i : Fin waves) (interval n : Nat) (now : Space → Memory)
        (old : Space → Nat → BitVec 8 → Prop) (w : Wave) :
    Prop where
  bound : n ≤ path.length g i
  interval_le : (path.point g i n).interval ≤ interval
  interval_eq : w.status ≠ .done → (path.point g i n).interval = interval
  vm : w.vm <:+ (path.point g i n).vm
  lgkm : Tracks w (path.point g i n)
  regs : w.regs.setAll (w.outstanding.flatMap fun op =>
      op.regWrites (P.sees g i interval (path.point g i n).recent op)) = (path.point g i n).regs
  landed : ∀ space, space = .global ∨ (path.point g i n).interval = interval →
    ∀ op ∈ (path.point g i n).stored space, op ∈ w.outstanding ∨
      Landed (P.Sole C g interval space) (C.Rests g interval (now space) space) (now space) (P.target g interval space)
        (old space) op.size (op.puts P.globalEnd space)
  reads : ∀ op ∈ w.outstanding, op.isAtomic = false → ∀ entry ∈ op.reads, ∀ k < op.size,
    P.Fixed C g i interval now old (path.point g i n).recent op entry.1 (entry.2 + k)
  /-- A load of a guarded byte of the wave comes after its store to the byte has completed, or
  before that store. -/
  own : ∀ op ∈ w.outstanding, op.isAtomic = false → ∀ byte, op.ReadsAt .lds byte → C.Guarded g interval byte →
    P.Owned g i interval .lds byte → Done path g i interval n w byte ∨
      ∀ store ∈ (path.point g i n).recent, ¬store.StoresAt .lds byte
  status : match w.status with
    | .running => w.pc = (path.point g i n).pc ∧ (path.point g i n).finished = false
    | .barrier => n < path.length g i ∧
        (∀ op ∈ (path.point g i n).carried, P.Carries C g i interval
          ((path.point g i n).vm ++ (path.point g i n).lgkm) op) ∧
        path.point g i (n + 1) = { path.point g i n with
          pc := w.pc, interval := interval + 1, recent := (path.point g i n).carried
          finished := false }
    | .done => n = path.length g i ∧ w.outstanding = []

/-- What the vector cache of a workgroup may return besides the current value. -/
def _root_.AMDGPU.Machine.old (m : Machine Group waves) (g : Group) :
    Space → Nat → BitVec 8 → Prop
  | .global => fun byte value => m.Held g byte value ∨ m.stale .vector g byte value
  | .lds => fun _ _ => False

/-- What the L2 caches hold. Of a byte with one writer they hold its value, of a shared cell the whole value of one
writer, and of other bytes nothing that differs from memory. -/
structure Coherent (P : Plan Group waves) (C : Cells Group waves) (m : Machine Group waves) : Prop where
  tidy : ∀ byte, m.Tidy byte
  dirty : ∀ h byte value, m.dirty h byte value →
    (P.Single C .global byte ∧ (∃ i, P.globalOwner byte = some (h, i)) ∧ value = P.globalEnd byte) ∨
    ∃ address size wave own, C.cell byte = some (address, size) ∧ C.writers address wave own ∧
      (∀ k < size, C.cell (address + k) = some (address, size) ∧ m.dirty h (address + k) (wordByte own k)) ∧
      ∀ j < size, ∀ k < size, m.Tied h (address + j) (address + k)
  /-- A write-back misses all of a shared cell or nothing. -/
  late : ∀ h wave address size, (∀ k < size, C.cell (address + k) = some (address, size)) → ∀ j < size,
    (∃ value, m.stale (.late wave) h (address + j) value) → ∀ k < size, ∃ value, m.stale (.late wave) h (address + k) value
  behind : ∀ byte value, P.Single C .global byte → m.behind byte value →
    value = P.globalStart byte ∨ value = P.globalEnd byte

theorem Coherent.of_same {m m' : Machine Group waves} (coherent : Coherent P C m) (global : m'.global = m.global)
    (stale : m'.stale = m.stale) : Coherent P C m' := by
  have dirty : m'.dirty = m.dirty := by unfold Machine.dirty; rw [stale]
  have behind : m'.behind = m.behind := by unfold Machine.behind; rw [stale]
  refine { tidy := fun byte => ?_
           dirty := by unfold Machine.Tied; rw [dirty, stale]; exact coherent.dirty
           late := by rw [stale]; exact coherent.late
           behind := by rw [behind]; exact coherent.behind }
  obtain ⟨one, last, old⟩ := coherent.tidy byte
  exact ⟨by rwa [dirty], by rwa [dirty, global], by rwa [dirty, behind, global]⟩

theorem Coherent.settled {m : Machine Group waves} (coherent : Coherent P C m) {byte : Nat}
    (single : ¬P.Single C .global byte) (cell : C.cell byte = none) : m.Settled byte :=
  (coherent.tidy byte).settled fun h value dirty => by
    rcases coherent.dirty h byte value dirty with ⟨own, -⟩ | ⟨_, _, _, _, shared, -⟩
    · exact single own
    · exact Option.some_ne_none _ (shared.symm.trans cell)

theorem Coherent.held {m : Machine Group waves} (coherent : Coherent P C m) {g : Group} {byte : Nat} {value}
    (single : P.Single C .global byte) (held : m.Held g byte value) :
    value = m.global byte ∨ value = P.globalStart byte ∨ value = P.globalEnd byte := by
  rcases held with now | old | ⟨h, dirty⟩
  · exact .inl now
  · exact .inr (coherent.behind byte value single ⟨g, old⟩)
  · rcases coherent.dirty h byte value dirty with ⟨-, -, own⟩ | ⟨_, _, _, _, shared, -⟩
    · exact .inr (.inr own)
    · exact absurd (shared.symm.trans single.2.1) (Option.some_ne_none _)

/-- A byte outside the shared cells keeps its value when the caches are written back. -/
theorem Coherent.stays {m : Machine Group waves} (coherent : Coherent P C m) {memory : Memory}
    (leaves : m.Leaves memory) {byte : Nat} (cell : C.cell byte = none) : memory byte = m.global byte := by
  obtain ⟨order, -, each⟩ := leaves (byte / 4)
  have here := each (byte % 4) (by omega)
  simp only [show 4 * (byte / 4) + byte % 4 = byte by omega] at here
  have planned : ∀ h value, m.dirty h byte value → value = P.globalEnd byte := fun h value dirty => by
    rcases coherent.dirty h byte value dirty with ⟨-, -, own⟩ | ⟨_, _, _, _, shared, -⟩
    · exact own
    · exact absurd (shared.symm.trans cell) (Option.some_ne_none _)
  rcases here with ⟨_, ⟨h, _⟩, _, -, -, dirty, -⟩ | ⟨-, now | ⟨clean, old⟩⟩
  · obtain ⟨h', last⟩ := (coherent.tidy byte).last h _ dirty
    exact (planned h _ dirty).trans (planned h' _ last).symm
  · exact now
  · exact ((coherent.tidy byte).behind _ old).resolve_right fun ⟨h, own, dirty⟩ => clean h own dirty

/-- A shared cell inside one word keeps a value of one writer. -/
theorem Coherent.rests {m : Machine Group waves} (coherent : Coherent P C m) {memory : Memory}
    (leaves : m.Leaves memory) {byte : Nat} (now : C.Settled m.global byte)
    (fits : ∀ address size, C.cell byte = some (address, size) → ∀ k < size, (address + k) / 4 = address / 4) :
    C.Settled memory byte := by
  obtain ⟨address, size, wave, value, cell, writes, whole⟩ := now
  have fits := fits address size cell
  obtain ⟨order, closed, each⟩ := leaves (address / 4)
  have place : ∀ k < size, 4 * (address / 4) + (address + k) % 4 = address + k := fun k small => by
    have := fits k small; omega
  have each : ∀ k < size, _ := fun k small => by
    have here := each ((address + k) % 4) (by omega)
    simp only [place k small] at here
    exact here
  -- A write-back writes all bytes of the cell or none.
  have whole_entry : ∀ entry ∈ order, ∀ j < size, entry.2 ((address + j) % 4) → ∀ old, m.dirty entry.1 (address + j) old →
      ∃ wave own, C.writers address wave own ∧
        ∀ k < size, entry.2 ((address + k) % 4) ∧ m.dirty entry.1 (address + k) (wordByte own k) := by
    intro entry member j small covers old dirty
    rcases coherent.dirty entry.1 _ old dirty with ⟨single, -⟩ | ⟨address', size', wave, own, same, writes, all, tied⟩
    · exact absurd ((whole j small).1.symm.trans single.2.1) (Option.some_ne_none _)
    · rw [(whole j small).1] at same
      cases same
      refine ⟨wave, own, writes, fun k small' => ⟨closed entry member _ (by omega) _ (by omega) ?_ covers, (all k small').2⟩⟩
      rw [place j small, place k small']
      exact tied j small k small'
  by_cases held : ∃ j < size, ∃ entry ∈ order, entry.2 ((address + j) % 4) ∧ ∃ old, m.dirty entry.1 (address + j) old
  · obtain ⟨j, small, entry, member, covers, old, dirty⟩ := held
    rcases each j small with ⟨before, last, after, rfl, covers, now, quiet⟩ | ⟨none, -⟩
    swap
    · exact (none entry member covers old dirty).elim
    obtain ⟨wave', own, writes', all⟩ := whole_entry last (by simp) j small covers _ now
    refine ⟨address, size, wave', own, cell, writes', fun k small' => ⟨(whole k small').1, ?_⟩⟩
    rcases each k small' with ⟨before', last', after', split, covers', now', quiet'⟩ | ⟨none, -⟩
    swap
    · exact (none last (by simp) (all k small').1 _ (all k small').2).elim
    have same : last' = last := by
      by_contra other
      obtain ⟨_, own', -, all'⟩ := whole_entry last' (by rw [split]; simp) k small' covers' _ now'
      rcases List.append_eq_append_iff.mp split with ⟨extra, rfl, rest⟩ | ⟨extra, rfl, rest⟩
      · cases extra with
        | nil => exact other (List.cons.inj rest).1.symm
        | cons first extra =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj rest
          exact quiet last' (by simp) (all' j small).1 _ (all' j small).2
      · cases extra with
        | nil => exact other (List.cons.inj rest).1
        | cons first extra =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj rest
          exact quiet' last (by simp) (all k small').1 _ (all k small').2
    subst same
    exact (coherent.tidy _).one last'.1 _ _ now' (all k small').2
  · refine ⟨address, size, wave, value, cell, writes, fun k small => ⟨(whole k small).1, ?_⟩⟩
    rw [← (whole k small).2]
    rcases each k small with ⟨before, last, after, rfl, covers, now, -⟩ | ⟨-, now | ⟨clean, old⟩⟩
    · exact (held ⟨k, small, last, by simp, covers, _, now⟩).elim
    · exact now
    · exact ((coherent.tidy _).behind _ old).resolve_right fun ⟨h, own, dirty⟩ => clean h own dirty

/-- What a wave still adds to an accumulated word. -/
def left (path : Path Group waves) (n : Group → Fin waves → Nat) (m : Machine Group waves)
    (word : Nat) (g : Group) (i : Fin waves) : Multiset Word :=
  unlanded word (path.point g i (path.length g i)).issued (path.point g i (n g i)).issued
    (m.wave g i).outstanding

structure SoloInv (P : Plan Group waves) (path : Path Group waves) (byte : Nat) (g : Group)
    (i : Fin waves) (n : Nat) (m : Machine Group waves) : Prop where
  waits : ∀ op ∈ (m.wave g i).outstanding, op.WritesAt .global byte →
    m.global byte = P.globalStart byte
  lands : ∀ op ∈ (path.point g i n).issued, op.WritesAt .global byte →
    op ∈ (m.wave g i).outstanding ∨ m.global byte = P.globalEnd byte
  silent : (∀ op ∈ (path.point g i n).issued, ¬op.WritesAt .global byte) →
    m.global byte = P.globalStart byte

structure Inv [Fintype Group] (P : Plan Group waves) (C : Cells Group waves)
    (path : Path Group waves)
    (interval : Group → Nat) (n : Group → Fin waves → Nat) (m : Machine Group waves) : Prop where
  wave : ∀ g i, WaveInv P C path g i (interval g) (n g i) (m.memory g) (m.old g) (m.wave g i)
  global : ∀ byte, P.Single C .global byte →
    m.global byte = P.globalStart byte ∨ m.global byte = P.globalEnd byte
  /-- A store that crossed the last barrier may not have landed yet. Of a joint word nothing is known
  before the next barrier. -/
  lds : ∀ g byte, C.joint g (interval g) byte = none → (m.lds g byte = P.ldsAt g (interval g) byte ∨
    m.lds g byte = P.ldsAt g (interval g + 1) byte) ∨
    ∃ i, ∃ op ∈ (m.wave g i).outstanding, op.StoresAt .lds byte
  stale : ∀ cache g byte value, cache = .scalar ∨ cache = .vector → P.Single C .global byte → m.stale cache g byte value →
    value = P.globalStart byte ∨ value = P.globalEnd byte
  coherent : Coherent P C m
  /-- A cell that an atomic operation updates lane by lane keeps its launch value until then. -/
  solo : ∀ byte g i, C.solo byte = some (g, i) → SoloInv P path byte g i (n g i) m
  /-- Adding what has not landed gives the planned word. -/
  sum : ∀ word kind, word % 4 = 0 → P.globalSum word = some kind →
    (∑ g, ∑ i, left path n m word g i).foldl kind.eval (m.global.read word) =
      P.globalEnd.read word

theorem Inv.value [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) (g : Group) (space : Space) (byte : Nat)
        (plain : P.Sole C g (interval g) space byte) :
    (m.memory g space byte = P.view g (interval g) space byte ∨
      m.memory g space byte = P.target g (interval g) space byte) ∨
    space = .lds ∧ ∃ i, ∃ op ∈ (m.wave g i).outstanding, op.StoresAt .lds byte :=
  match space with
  | .global => .inl (inv.global byte plain)
  | .lds => (inv.lds g byte plain).imp_right fun out => ⟨rfl, out⟩

/-- Steps a wave can still take. -/
def weight (path : Path Group waves) (g : Group) (i : Fin waves) (n : Nat) (w : Wave) : Nat :=
  3 * (path.length g i - n) + w.outstanding.length + if w.status = .running then 1 else 0

/-- Instructions a wave at point `n` has issued. A wave at a barrier has issued it. -/
def passed (n : Nat) (w : Wave) : Nat := n + if w.status = .barrier then 1 else 0

/-- Bytes keep their planned value, shared cells keep a value of some writer, and caches keep only
values that were in memory. An LDS byte stays as it is until its owner stores to it. -/
def Advances (P : Plan Group waves) (C : Cells Group waves) (g : Group) (interval : Nat)
    (recent : Fin waves → List Pending) (now now' : Space → Memory) (old old' : Space → Nat → BitVec 8 → Prop) : Prop :=
  (∀ space byte, P.Sole C g interval space byte →
    (now space byte = P.target g interval space byte →
      now' space byte = P.target g interval space byte) ∧
    ∀ value, old' space byte value → old space byte value ∨ value = now space byte ∨ value = now' space byte) ∧
  (∀ space byte, C.Rests g interval (now space) space byte → C.Rests g interval (now' space) space byte) ∧
  ∀ i byte, P.Owned g i interval .lds byte → (∀ store ∈ recent i, ¬store.StoresAt .lds byte) →
    now' .lds byte = now .lds byte

theorem Landed.advance {g interval recent now now' old old' space size entries}
    (landed : Landed (P.Sole C g interval space) (C.Rests g interval (now space) space) (now space)
      (P.target g interval space) (old space) size entries)
    (advances : P.Advances C g interval recent now now' old old') :
    Landed (P.Sole C g interval space) (C.Rests g interval (now' space) space) (now' space) (P.target g interval space)
      (old' space) size entries := by
  intro entry member byte low high
  refine (landed entry member byte low high).imp ?_ (advances.2.1 space byte)
  rintro ⟨plain, current, cached⟩
  refine ⟨plain, (advances.1 space byte plain).1 current, fun value h => ?_⟩
  have moved := (advances.1 space byte plain).1 current
  exact ((advances.1 space byte plain).2 value h).elim (cached value) (·.elim (·.trans current) (·.trans moved))

theorem Fixed.advance {g i interval recent now now' old old' op space byte}
    (fixed : P.Fixed C g i interval now old (recent i) op space byte)
    (advances : P.Advances C g interval recent now now' old old') :
    P.Fixed C g i interval now' old' (recent i) op space byte :=
  fixed.imp_right fun either => either.imp
    (·.imp_right fun ⟨vector, owned, current, cached, stored⟩ =>
      ⟨vector, owned, (advances.1 space byte fixed.1).1 current, fun value h =>
        ((advances.1 space byte fixed.1).2 value h).elim (cached value) (·.elim (·.trans current)
          (·.trans ((advances.1 space byte fixed.1).1 current))), stored⟩)
    fun ⟨lds, owned, handed, single, current, unstored⟩ =>
      ⟨lds, owned, handed, single, (advances.2.2 i byte owned unstored).trans current, unstored⟩

theorem WaveInv.advance {g i interval n recent now now' old old'} {w : Wave}
    (inv : WaveInv P C path g i interval n now old w)
    (advances : P.Advances C g interval recent now now' old old')
    (here : recent i = (path.point g i n).recent) :
    WaveInv P C path g i interval n now' old' w :=
  { inv with
    landed := fun space here op h => (inv.landed space here op h).imp_right (·.advance advances)
    reads := fun op h plain entry read k bound => here ▸
      (here ▸ inv.reads op h plain entry read k bound : P.Fixed C g i interval now old (recent i) op
        entry.1 (entry.2 + k)).advance advances }

theorem subset_outstanding {w : Wave} {x : Point} (vm : w.vm <:+ x.vm)
    (lgkm : (w.lgkm ++ w.flat).Subperm x.lgkm) : w.outstanding.Subperm (x.vm ++ x.lgkm) := by
  rw [Wave.outstanding, List.append_assoc]
  exact vm.sublist.subperm.append lgkm

theorem pairwise_subperm {R : Pending → Pending → Prop} (symm : ∀ {a b}, R a b → R b a)
    {left all : List Pending} (sub : left.Subperm all) (pair : all.Pairwise R) : left.Pairwise R :=
  have ⟨_, perm, inside⟩ := sub
  (perm.pairwise_iff symm).mp (pair.sublist inside)

theorem setAll_flatMap_congr {ops : List Pending} {f g : Pending → List RegWrite}
    (same : ∀ op ∈ ops, ∀ r : Regs, r.setAll (f op) = r.setAll (g op)) (r : Regs) :
    r.setAll (ops.flatMap f) = r.setAll (ops.flatMap g) := by
  induction ops generalizing r with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.flatMap_cons, Regs.setAll_append]
    rw [same op List.mem_cons_self, ih fun op member => same op (List.mem_cons_of_mem _ member)]

theorem flatMap_not_clash {ops : List Pending} {memory : Space → Memory}
    {memory' : Pending → Space → Memory} {op : Pending}
    (h : ∀ old ∈ ops, op.Disjoint old) :
    ∀ a ∈ op.regWrites memory, ∀ b ∈ ops.flatMap fun old => old.regWrites (memory' old), ¬a.Clash b := by
  intro a ha b hb
  obtain ⟨old, hold, hb⟩ := List.mem_flatMap.mp hb
  exact (h old hold).not_clash ha hb

/-- The next instruction acts on the wave as on its point. -/
theorem WaveInv.effect_eq {g i interval n now old} {w : Wave}
    (inv : WaveInv P C path g i interval n now old w) (running : w.status = .running)
    {instr : Instr} {size : Nat}
    (quiet : (path.point g i n).Quiet instr) :
    instr.effect w.regs (w.pc + size) =
      instr.effect (path.point g i n).regs ((path.point g i n).pc + size) := by
  have status := inv.status
  rw [running] at status
  rw [← status.1]
  have free : ∀ op ∈ w.outstanding, (∀ reg ∈ op.vregs, reg ∉ instr.vreads) ∧ ∀ reg ∈ op.sregs, reg ∉ instr.sregs := by
    intro op h
    have clear (clear : op.hazard instr = false) :=
      And.imp_left (fun free reg writes reads => free reg writes (List.mem_append_right _ reads) :
        _ → ∀ reg ∈ op.vregs, reg ∉ instr.vreads) (Pending.hazard_eq_false clear)
    rcases List.mem_append.mp ((subset_outstanding inv.vm inv.lgkm.sub).subset h) with h | h
    · rcases Pending.blocks_cases (quiet.vm op h) with free | ⟨-, apart, none⟩
      · exact clear free
      · exact ⟨apart, by simp [none]⟩
    · exact clear (quiet.lgkm op h)
  refine Instr.effect_congr_reads _ _ _ _ (fun r hr => ?_) (fun r hr => ?_) ?_ <;> rw [← inv.regs]
  · refine (Regs.setAll_sgpr _ _ _ fun v hv => ?_).symm
    obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
    exact (free op hop).2 r (Pending.regWrites_dst hv) hr
  · refine (Regs.setAll_vgpr _ _ _ fun m v hv => ?_).symm
    obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
    exact (free op hop).1 r (Pending.regWrites_dst hv) hr
  · refine (Regs.setAll_scc _ _ fun v hv => ?_).symm
    obtain ⟨op, hop, hv⟩ := List.mem_flatMap.mp hv
    exact Pending.regWrites_dst hv

section Steps

variable (V : P.ValidWith C program access start path)
include V

theorem running_lt {g i interval n now old} {w : Wave}
    (inv : WaveInv P C path g i interval n now old w) (running : w.status = .running) :
    n < path.length g i := by
  have status := inv.status
  rw [running] at status
  rcases Nat.lt_or_ge n (path.length g i) with h | h
  · exact h
  · have : n = path.length g i := Nat.le_antisymm inv.bound h
    rw [this, V.finished] at status
    exact absurd status.2 (by simp)

omit V in
/-- What the point allows a load to read is fixed once the machine has caught up with the waits. -/
theorem WaveInv.fixed {g i interval n now old} {w : Wave}
    (inv : WaveInv P C path g i interval n now old w)
    (here : (path.point g i n).interval = interval) {op : Pending} {space : Space} {byte : Nat}
    (plain : P.Sole C g interval space byte) (readable : P.Readable g i (path.point g i n) op space byte) :
    P.Planned g i interval now old (path.point g i n).recent op space byte := by
  rcases readable with free | ⟨vector, owned, store, issued, waited, entry, stored, low, high⟩
  · rw [here] at free; exact .inl free
  · rw [here] at owned
    obtain ⟨entry, stored, low, high⟩ :=
      (Pending.storesAt_puts P.globalEnd).mp ⟨entry, stored, low, high⟩
    rcases inv.landed space (.inr here) store issued with out | landed
    · exact absurd ((subset_outstanding inv.vm inv.lgkm.sub).subset out) waited
    · rcases landed entry stored byte low high with ⟨-, own⟩ | shared
      · refine .inr ⟨vector, owned, own.1, own.2, ?_⟩
        rintro rfl
        exact ⟨store, issued, (Pending.storesAt_puts _).mpr ⟨entry, stored, low, high⟩⟩
      · exact absurd plain (C.not_single shared)

omit V in
/-- Issuing an instruction completes no operation. -/
theorem _root_.AMDGPU.Machine.Issue.keeps {w w' : Wave} (issue : Machine.Issue program w w')
    {op : Pending} (member : op ∈ w.outstanding) : op ∈ w'.outstanding := by
  cases issue with
  | @memory _ _ queue =>
    cases queue <;> simp only [Wave.enqueue, Wave.outstanding, List.mem_append] at member ⊢ <;> tauto
  | _ => exact member

/-- Issuing an instruction adds at most one operation to what is outstanding and to the record. -/
def Issues (C : Cells Group waves) (path : Path Group waves) (g : Group) (i : Fin waves)
    (n n' : Nat) (w w' : Wave) : Prop :=
  ∃ new, (path.point g i n').issued = new ++ (path.point g i n).issued ∧
    (∀ op, op ∈ w'.outstanding ↔ op ∈ w.outstanding ∨ op ∈ new) ∧
    ∀ op ∈ new, ∀ old ∈ (path.point g i n).issued, Turns C op old

/-- Issuing an instruction moves a wave to its next point, or to the barrier it waits at. -/
theorem WaveInv.issue {g i interval n now old} {w w' : Wave}
    (inv : WaveInv P C path g i interval n now old w) (step : Machine.Issue program w w') :
    ∃ n', WaveInv P C path g i interval n' now old w' ∧
      weight path g i n' w' < weight path g i n w ∧ passed n' w' = passed n w + 1 ∧
      Issues C path g i n n' w w' ∧ (∀ word, unlanded word (path.point g i (path.length g i)).issued (path.point g i n').issued
          w'.outstanding =
        unlanded word (path.point g i (path.length g i)).issued (path.point g i n).issued
          w.outstanding) ∧
      ∀ byte, C.Guarded g interval byte → Done path g i interval n w byte →
        Done path g i interval n' w' byte := by
  have running : w.status = .running := step.running
  have lt := running_lt V inv running
  have move := V.moves g i n lt
  have status := inv.status
  rw [running] at status
  obtain ⟨pc_eq, -⟩ := status
  have here := inv.interval_eq (by simp [running])
  have sub := subset_outstanding inv.vm inv.lgkm.sub
  generalize hy : path.point g i (n + 1) = y at move
  -- The machine issues the instruction the path has here, with the same effect.
  have same : ∀ {instr size instr' size'}, program w.pc = some (instr', size') →
      program (path.point g i n).pc = some (instr, size) →
      (path.point g i n).Quiet instr →
      size' = size ∧ instr'.effect w.regs (w.pc + size') =
        instr.effect (path.point g i n).regs ((path.point g i n).pc + size) := by
    intro _ _ _ _ issued fetch quiet
    rw [pc_eq, fetch] at issued
    cases issued
    exact ⟨rfl, inv.effect_eq running quiet⟩
  cases move with
  | @regs instr size writes pc active fetch clear effect =>
    cases step with
    | regs _ f e =>
      obtain ⟨rfl, k⟩ := same f fetch (.of_clear clear)
      cases e.symm.trans (k.trans effect)
      have stay : ∀ {byte}, Done path g i interval n w byte → Done path g i interval (n + 1)
          { w with regs := w.regs.setAll writes, pc := pc } byte := by
        intro byte done; unfold Done; rw [hy]; exact done
      refine ⟨n + 1, ?_, by simp only [weight, Wave.outstanding, running]; omega,
        by simp [passed, running], ⟨[], by rw [hy]; rfl, by simp [Wave.outstanding], by simp⟩,
        fun word => by rw [hy]; rfl, fun _ _ => stay⟩
      refine { bound := lt, interval_le := ?_, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_
               landed := ?_, reads := ?_, status := ?_
               own := fun op h plain byte read mixed owned => by
                rw [hy]; exact (inv.own op h plain byte read mixed owned).imp_left stay
                   } <;>
        simp only [hy, running]
      · exact inv.interval_le
      · exact fun _ => here
      · exact inv.vm
      · exact { inv.lgkm with }
      · rw [← inv.regs]
        refine Regs.setAll_comm _ _ _ fun a ha b hb => ?_
        obtain ⟨op, hop, hb⟩ := List.mem_flatMap.mp hb
        exact Pending.within_not_clash (clear op (sub.subset hop))
          (Instr.effect_regs_within effect a ha) hb
      · exact inv.landed
      · exact inv.reads
      · exact ⟨trivial, active⟩
    | memory _ f e | wait _ f e | barrier _ f e | exit _ f e =>
      cases e.symm.trans ((same f fetch (.of_clear clear)).2.trans effect)
  | @memory instr size queue op active fetch quiet effect holds reads once turns =>
    cases step with
    | memory _ f e =>
      obtain ⟨rfl, k⟩ := same f fetch quiet
      cases e.symm.trans (k.trans effect)
      have outstanding : ∀ old, old ∈ (w.enqueue queue op).outstanding ↔
          old ∈ w.outstanding ∨ old = op := by
        intro old
        cases queue <;> simp only [Wave.enqueue, Wave.outstanding, List.mem_append,
          List.mem_singleton] <;> tauto
      have issued : ∀ next space, (P.emit g (path.point g i n) queue op next).stored space =
          op :: (path.point g i n).stored space := by
        intro next space; cases queue <;> cases space <;> rfl
      have single : op.isAtomic = false → ∀ entry ∈ op.reads, ∀ k < op.size,
          P.Sole C g interval entry.1 (entry.2 + k) := by
        intro plain entry read k bound
        have sole := V.plain lt (op := op) (byte := entry.2 + k) (by rw [hy]; cases queue <;> exact List.mem_cons_self) plain
          ⟨entry, read, rfl, by omega, by omega⟩
          fun _ => by rw [hy]; cases queue <;> exact List.mem_cons_self
        have same : (path.point g i (n + 1)).interval = interval := by
          rw [hy, ← here]; cases queue <;> rfl
        rwa [same] at sole
      have planned : op.isAtomic = false → ∀ entry ∈ op.reads, ∀ k < op.size,
          P.Planned g i interval now old (path.point g i n).recent op entry.1 (entry.2 + k) :=
        fun plain entry read k bound => inv.fixed here (single plain entry read k bound)
          (reads plain entry read k bound)
      -- The outstanding loads return what they returned before.
      have still : ∀ old' ∈ w.outstanding, old'.isAtomic = false → ∀ entry ∈ old'.reads, ∀ k < old'.size,
          P.Fixed C g i interval now old (op :: (path.point g i n).recent) old' entry.1
              (entry.2 + k) ∧
            P.seen g i interval (op :: (path.point g i n).recent) entry.1 (entry.2 + k) =
              P.seen g i interval (path.point g i n).recent entry.1 (entry.2 + k) :=
        fun old' member plain entry read k bound =>
          (inv.reads old' member plain entry read k bound).push fun lds handed stores =>
            V.handed_loads g i n lt op (by rw [hy]; cases queue <;> rfl) _ (here ▸ handed) stores
              old' (sub.subset member) ⟨entry, read, lds, by omega, by omega⟩
      let sees := P.sees g i interval (path.point g i n).recent
      have seen : ((w.enqueue queue op).regs.setAll ((w.enqueue queue op).outstanding.flatMap
          fun op => op.regWrites (sees op))) =
          (path.point g i n).regs.setAll (op.writes (sees op)) := by
        have spilled : (w.regs.setAll op.spills).setAll
            (w.outstanding.flatMap fun op => op.regWrites (sees op)) =
            (w.regs.setAll (w.outstanding.flatMap fun op => op.regWrites (sees op))).setAll
              op.spills :=
          Regs.setAll_comm _ _ _ fun a ha b hb => by
            obtain ⟨old, hold, hb⟩ := List.mem_flatMap.mp hb
            exact quiet.spills effect (sub.subset hold) ha hb
        rw [Pending.writes, Regs.setAll_append, ← inv.regs, ← spilled]
        cases queue with
        | flat =>
          simp only [Wave.enqueue, Wave.outstanding, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Regs.setAll_append]
        | lgkm =>
          have apart : ∀ old ∈ w.flat, op.Disjoint old := fun old h =>
            (quiet.disjoint effect (by simp) old (sub.subset (by simp [Wave.outstanding, h]))).symm
          simp only [Wave.enqueue, Wave.outstanding, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Regs.setAll_append]
          exact Regs.setAll_comm _ _ _ (flatMap_not_clash apart)
        | vm =>
          have apart : ∀ old ∈ w.lgkm ++ w.flat, op.Disjoint old := fun old h =>
            (disjoint_of_clear effect (quiet.lgkm old (inv.lgkm.sub.subset h))).symm
          have swap := Regs.setAll_comm ((w.regs.setAll op.spills).setAll
            (w.vm.flatMap fun op => op.regWrites (sees op))) _ _
            (flatMap_not_clash (memory := sees op) (memory' := sees) apart)
          simpa only [Wave.enqueue, Wave.outstanding, List.append_assoc, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
            Regs.setAll_append] using swap
      have regs : ∀ next, (P.emit g (path.point g i n) queue op next).regs =
          (path.point g i n).regs.setAll (op.writes (P.returns g interval op)) := by
        intro next; rw [← here]; cases queue <;> rfl
      have interval' : ∀ next, (P.emit g (path.point g i n) queue op next).interval = interval := by
        intro next; rw [← here]; cases queue <;> rfl
      have recent' : ∀ next, (P.emit g (path.point g i n) queue op next).recent =
          op :: (path.point g i n).recent := by intro next; cases queue <;> rfl
      -- A mixed byte that has been stored is not stored again.
      have stay : ∀ next byte, C.Guarded g interval byte → Done path g i interval n w byte →
          Done path g i interval (n + 1) { w.enqueue queue op with pc := next } byte := by
        rintro next byte mixed ⟨-, store, member, stores, landed⟩
        refine ⟨by rw [hy]; exact interval' _, store, ?_, stores, fun out => ?_⟩
        · rw [hy, recent']; exact List.mem_cons_of_mem _ member
        · rcases (outstanding store).mp out with out | rfl
          · exact landed out
          · exact once store member byte (here ▸ mixed) stores stores
      refine ⟨n + 1, ?_, by
        cases queue <;> simp [weight, Wave.enqueue, Wave.outstanding, running] <;> omega,
        by cases queue <;> simp [passed, Wave.enqueue, running],
        ⟨[op], by rw [hy]; cases queue <;> rfl,
          fun old => (outstanding old).trans (by rw [List.mem_singleton]),
          fun new member => by rw [List.mem_singleton.mp member]; exact turns⟩, fun word => ?_, stay _⟩
      rotate_left
      · have suffix := V.issued_suffix g i lt (Nat.le_refl _)
        rw [hy] at suffix ⊢
        have here := fun next => issued next .global
        simp only [Point.stored] at here
        rw [here] at suffix ⊢
        refine unlanded_issue suffix ?_
        cases queue with
        | vm => simp only [Wave.enqueue, Wave.outstanding, List.append_assoc]
                exact List.perm_middle
        | lgkm => simp only [Wave.enqueue, Wave.outstanding, ← List.append_assoc]
                  rw [List.append_assoc _ [op]]
                  exact List.perm_middle
        | flat => simp only [Wave.enqueue, Wave.outstanding, ← List.append_assoc]
                  exact List.perm_append_singleton _ _
      refine { bound := lt, interval_le := ?_, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_
               landed := ?_, reads := ?_, own := ?_, status := ?_ } <;>
        try simp only [hy]
      · exact (interval' _).le
      · exact fun _ => interval' _
      · cases queue with
        | vm =>
          obtain ⟨before, h⟩ := inv.vm
          exact ⟨before, by simp only [Wave.enqueue, emit, push, ← h, List.append_assoc]⟩
        | lgkm | flat => exact inv.vm
      · cases queue with
        | vm => exact { inv.lgkm with }
        | lgkm => exact inv.lgkm.lgkm op
        | flat => exact inv.lgkm.flat op
      · rw [regs, recent']
        refine Eq.trans (setAll_flatMap_congr (g := fun op => op.regWrites (sees op))
          (fun old' member r => ?_) _) (seen.trans ?_)
        · cases atomic : old'.isAtomic with
          | true => simp only [sees, sees_atomic atomic]
          | false =>
            simp only [sees, sees_plain atomic]
            refine Pending.regWrites_congr _ _ _ (fun entry read k bound => ?_) r
            rcases (outstanding old').mp member with member | rfl
            · exact (still old' member atomic entry read k bound).2
            · have now := planned atomic entry read k bound
              exact (now.push _).seen.trans now.seen.symm
        · cases atomic : op.isAtomic with
          | true => simp only [sees, sees_atomic atomic, returns, atomic, Bool.cond_true]
          | false =>
            simp only [sees, sees_plain atomic, returns, atomic, Bool.cond_false]
            exact Pending.writes_congr _ _ _
              (fun entry read k bound => (planned atomic entry read k bound).seen) _
      · intro space _ old h
        rw [issued] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inl ((outstanding _).mpr (.inr rfl))
        · exact (inv.landed space (.inr here) old h).imp_left fun h => (outstanding _).mpr (.inl h)
      · intro old' h plain entry read k bound
        rw [recent']
        rcases (outstanding old').mp h with h | rfl
        · exact (still old' h plain entry read k bound).1
        · exact ⟨single plain entry read k bound,
            .inl ((planned plain entry read k bound).push _)⟩
      · intro old h plain byte read mixed owned
        rcases (outstanding old).mp h with h | rfl
        · refine (inv.own old h plain byte read mixed owned).imp (stay _ byte mixed) fun unstored => ?_
          rw [recent']
          refine List.forall_mem_cons.mpr ⟨fun stores => ?_, unstored⟩
          -- The older load was handed the byte, so its wave waits for it before it stores.
          obtain ⟨entry, member, lds, low, high⟩ := read
          have fixed := (inv.reads old h plain entry member (byte - entry.2) (by omega)).2
          rw [Nat.add_sub_cancel' low, lds] at fixed
          rcases fixed with (⟨free, -⟩ | ⟨-, -, -, -, stored⟩) | ⟨-, waits⟩
          · exact Option.some_ne_none _ (owned.symm.trans free)
          · obtain ⟨store, inside, stores'⟩ := stored rfl
            exact unstored store inside stores'
          · exact V.handed_loads g i n lt op (by rw [hy]; exact recent' _) byte
              (here ▸ waits.2.1) stores old (sub.subset h) ⟨entry, member, lds, low, high⟩
        · obtain ⟨entry, member, lds, low, high⟩ := read
          have readable := reads plain entry member (byte - entry.2) (by omega)
          rw [Nat.add_sub_cancel' low, lds] at readable
          rcases readable with ⟨free, -⟩ | ⟨-, -, store, issued', waited, stores⟩
          · rw [here] at free
            exact absurd (owned.symm.trans free) (Option.some_ne_none _)
          · exact .inl (stay _ byte mixed ⟨here, store, issued', stores,
                fun out => waited (sub.subset out)⟩)
      · cases queue <;> simp only [Wave.enqueue, running, emit, push] <;> exact ⟨by rw [pc_eq], active⟩
    | regs _ f e | wait _ f e | barrier _ f e | exit _ f e =>
      cases e.symm.trans ((same f fetch quiet).2.trans effect)
  | @wait instr size vm lgkm active fetch clear effect =>
    cases step with
    | wait _ f e waited =>
      obtain ⟨rfl, k⟩ := same f fetch (.of_clear clear)
      cases e.symm.trans (k.trans effect)
      have stay : ∀ {next byte}, Done path g i interval n w byte →
          Done path g i interval (n + 1) { w with pc := next } byte := by
        intro next byte done; unfold Done; rw [hy]; exact done
      refine ⟨n + 1, ?_, by simp only [weight, Wave.outstanding, running]; omega,
        by simp [passed, running], ⟨[], by rw [hy]; rfl, by simp [Wave.outstanding], by simp⟩,
        fun word => by rw [hy]; rfl, fun _ _ => stay⟩
      refine { bound := lt, interval_le := ?_, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_
               landed := ?_, reads := ?_, status := ?_
               own := fun op h plain byte read mixed owned => by
                rw [hy]; exact (inv.own op h plain byte read mixed owned).imp_left stay
                   } <;>
        simp only [hy, running]
      · exact inv.interval_le
      · exact fun _ => here
      · cases vm with
        | none => exact inv.vm
        | some count =>
          refine List.suffix_of_suffix_length_le inv.vm (List.drop_suffix _ _) ?_
          have := waited.1 count rfl
          have := inv.vm.length_le
          simp only [kept, List.length_drop]
          omega
      · exact { inv.lgkm.wait (pc := 0) (V.heeds g i n lt fetch effect) waited with }
      · exact inv.regs
      · exact inv.landed
      · exact inv.reads
      · exact ⟨by rw [pc_eq], active⟩
    | regs _ f e | memory _ f e | barrier _ f e | exit _ f e =>
      cases e.symm.trans ((same f fetch (.of_clear clear)).2.trans effect)
  | @barrier instr size active fetch effect carried =>
    have clear : ∀ op ∈ (path.point g i n).vm ++ (path.point g i n).lgkm, op.hazard instr = false :=
      fun op _ => barrier_no_hazard effect op
    cases step with
    | barrier _ f e =>
      obtain ⟨rfl, -⟩ := same f fetch (.of_clear clear)
      refine ⟨n, { inv with
          lgkm := { inv.lgkm with }, interval_eq := fun _ => here, status :=
              ⟨lt, here ▸ carried, ?_⟩ }, by
        simp only [weight, Wave.outstanding, running]; simp, by simp [passed, running],
        ⟨[], rfl, by simp [Wave.outstanding], by simp⟩, fun _ => rfl, fun _ _ => id⟩
      rw [hy, ← here, pc_eq]
      simp only [active]
    | regs _ f e | memory _ f e | wait _ f e | exit _ f e =>
      cases e.symm.trans ((same f fetch (.of_clear clear)).2.trans effect)
  | @exit instr size active fetch clear effect =>
    cases step with
    | exit _ f e idle =>
      have last : n + 1 = path.length g i := by
        rcases Nat.lt_or_ge (n + 1) (path.length g i) with h | h
        · have := (V.moves g i (n + 1) h).active
          rw [hy] at this
          simp at this
        · omega
      have empty := List.append_eq_nil_iff.mp idle
      have first := List.append_eq_nil_iff.mp empty.1
      have stay : ∀ {byte}, Done path g i interval n w byte → Done path g i interval (n + 1)
          { w with status := .done } byte := by
        intro byte done; unfold Done; rw [hy]; exact done
      refine ⟨n + 1, ?_, by simp only [weight, Wave.outstanding, running]; simp; omega,
        by simp [passed, running], ⟨[], by rw [hy]; rfl, by simp [Wave.outstanding], by simp⟩,
        fun word => by rw [hy]; rfl, fun _ _ => stay⟩
      refine { bound := lt, interval_le := ?_, interval_eq := ?_, vm := ?_, lgkm := ?_, regs := ?_
               landed := ?_, reads := ?_, status := ?_
               own := fun op h plain byte read mixed owned => by
                rw [hy]; exact (inv.own op h plain byte read mixed owned).imp_left stay
                   } <;>
        simp only [hy]
      · exact inv.interval_le
      · exact fun _ => here
      · rw [first.1]
      · exact .of_nil first.2 empty.2
      · exact inv.regs
      · exact inv.landed
      · exact inv.reads
      · exact ⟨last, idle⟩
    | regs _ f e | memory _ f e | wait _ f e | barrier _ f e =>
      cases e.symm.trans ((same f fetch (.of_clear clear)).2.trans effect)

omit V in
/-- What a valid operation does to an accumulated word it does not store to. -/
theorem Holds.land_read {g i interval op} (holds : P.Holds C access g i interval op) {word : Nat}
    {kind : Rmw} (aligned : word % 4 = 0) (sum : P.globalSum word = some kind)
    (apart : ∀ k < 4, ¬op.StoresAt .global (word + k))
    (turns : ∀ atomic, op = .lanewise atomic → ∀ k < 4, ¬op.WritesAt .global (word + k)) {order : List (Nat × Word)}
    (perm : order.Perm (P.arrival op .global)) (memory : Memory) :
    (op.land memory order).read word = (op.added word).foldl kind.eval (memory.read word) := by
  cases atomic : op.isAtomic with
  | false =>
    obtain ⟨land, written⟩ := Pending.put_land atomic
    rw [arrival, written] at perm
    have none_added : op.added word = 0 := by
      cases op with
      | rmw => cases atomic
      | _ => rfl
    rw [none_added, land]
    exact Memory.read_congr fun k small => Memory.put_apart _ _ _ _ fun entry member inside =>
      apart k small ((Pending.storesAt_puts _).mpr ⟨entry, perm.subset member, inside⟩)
  | true =>
    cases op with
    | rmw space kind' writes =>
      cases space with
      | lds => rw [List.perm_nil.mp perm]; rfl
      | global =>
        have each := fun entry member => (holds.allowed.2.1 entry (perm.subset member)).1
        refine (Memory.updates_read kind' word aligned order memory each).trans ?_
        have same : (Memory.operands word order).Perm (Memory.operands word writes) :=
          perm.filterMap _
        have added : Pending.added word (.rmw .global kind' writes) = Memory.operands word order :=
          (Multiset.coe_eq_coe.mpr same).symm
        rw [added, Multiset.coe_foldl]
        cases found : Memory.operands word order with
        | nil => rfl
        | cons operand rest =>
          have member : operand ∈ Memory.operands word order := by rw [found]; simp
          obtain ⟨entry, inside, pick⟩ := List.mem_filterMap.mp member
          split at pick
          · rename_i here
            have := (((holds.updates atomic).resolve_right nofun).2 .global entry
              (perm.subset inside)).2
            rw [here, sum] at this
            cases this
            rfl
          · cases pick
    | lanewise atomic =>
      exact Memory.read_congr fun k small => Pending.land_apart perm memory (turns _ rfl k small)
    | _ => cases atomic

omit V in
/-- An atomic operation stores nothing in the sense of `StoresAt`. -/
theorem _root_.AMDGPU.Pending.StoresAt.not_atomic {op : Pending} {space : Space} {byte : Nat}
    (stores : op.StoresAt space byte) : op.isAtomic = false := by
  obtain ⟨entry, stored, -⟩ := stores
  cases op with
  | rmw | lanewise => simp [Pending.placed, Pending.stores] at stored
  | _ => rfl

omit V in
/-- An LDS store leaves the planned value of a byte that is neither mixed nor in a joint word. -/
theorem Holds.leaves {g i interval op} (holds : P.Holds C access g i interval op)
    {order : List (Nat × Word)} (perm : order.Perm (P.arrival op .lds)) (memory : Memory)
    {byte : Nat} (single : ¬C.mixed g interval byte) (sole : C.joint g interval byte = none)
    (stores : op.StoresAt .lds byte) :
    op.land memory order byte = P.target g interval .lds byte := by
  obtain ⟨land, written⟩ := Pending.put_land stores.not_atomic
  rw [arrival, written] at perm
  rw [land]
  refine (Memory.put_agree (P.target g interval .lds) op.size order memory byte
    fun entry inside k small here => ?_).2.2 ?_
  · rcases holds.stores .lds entry (perm.subset inside) with own | ⟨global, -⟩ | ⟨-, mixes⟩ |
      ⟨-, -, joins⟩
    · rw [← here]; exact (own k small).2
    · cases global
    · exact absurd (here ▸ (mixes k small).2) single
    · exact absurd sole (joins.joint (by omega) (by omega))
  · obtain ⟨entry, inside, covers⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
    exact ⟨entry, perm.symm.subset inside, covers⟩

omit V in
/-- Stores of a valid operation keep every byte that has its planned value there. -/
theorem Holds.agree {g i interval op} (holds : P.Holds C access g i interval op) {space : Space}
    {order : List (Nat × Word)} (perm : order.Perm (P.arrival op space)) (memory : Memory)
    {byte : Nat} (plain : P.Sole C g interval space byte)
    (settles : space = .lds → op.StoresAt .lds byte →
      op.land memory order byte = P.target g interval .lds byte) :
    (op.land memory order byte = memory byte ∨
      op.land memory order byte = P.target g interval space byte) ∧
    (memory byte = P.target g interval space byte →
      op.land memory order byte = P.target g interval space byte) ∧
    (op.StoresAt space byte → op.land memory order byte = P.target g interval space byte) := by
  cases atomic : op.isAtomic
  rotate_left
  · have same : op.land memory order byte = memory byte :=
      Pending.land_apart perm memory fun writes => holds.not_single atomic writes plain
    rw [same]
    exact ⟨.inl rfl, id, fun stores => by rw [stores.not_atomic] at atomic; cases atomic⟩
  obtain ⟨land, written⟩ := Pending.put_land atomic
  rw [arrival, written] at perm
  cases space with
  | lds =>
    by_cases stores : op.StoresAt .lds byte
    · have landed := settles rfl stores
      exact ⟨.inr landed, fun _ => landed, fun _ => landed⟩
    · have same : op.land memory order byte = memory byte := by
        rw [land]
        exact Memory.put_apart _ _ _ _ fun entry member inside =>
          stores ((Pending.storesAt_puts _).mpr ⟨entry, perm.subset member, inside⟩)
      rw [same]
      exact ⟨.inl rfl, id, fun h => absurd h stores⟩
  | global =>
  rw [land]
  obtain ⟨either, stays, lands⟩ := Memory.put_agree (P.target g interval .global) op.size order
    memory byte fun entry member k bound here => by
      rcases holds.stores .global entry (perm.subset member) with own | ⟨-, takes⟩ | ⟨lds, -⟩ |
        ⟨lds, -⟩
      rotate_right 2
      · cases lds
      · cases lds
      · rw [← here]; exact (own k bound).2
      · exact absurd plain (takes.not_single (by omega) (by omega))
  refine ⟨either, stays, fun stores => ?_⟩
  obtain ⟨entry, member, inside⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
  exact lands ⟨entry, perm.symm.subset member, inside⟩

/-- What a valid operation does to the shared cell of a byte. A cell that holds a value of a writer
keeps one, and a store to the cell leaves one. -/
theorem ValidWith.land_rests {g i n interval op} (le : n ≤ path.length g i)
    (issued : op ∈ (path.point g i n).issued) (holds : P.Holds C access g i interval op)
    {order : List (Nat × Word)} (perm : order.Perm (P.arrival op .global)) (memory : Memory)
    (byte : Nat) :
    (C.Settled memory byte → C.Settled (op.land memory order) byte) ∧
    ((∃ entry ∈ op.puts P.globalEnd .global, entry.1 ≤ byte ∧ byte < entry.1 + op.size ∧
      C.Takes (g, i) op.size entry) → C.Settled (op.land memory order) byte) := by
  cases atomic : op.isAtomic with
  | true =>
    refine ⟨?_, fun ⟨entry, member, _⟩ => ?_⟩
    · rintro ⟨address, size, wave, value, cell, writes, holds'⟩
      refine ⟨address, size, wave, value, cell, writes, fun k small => ⟨(holds' k small).1, ?_⟩⟩
      rw [← (holds' k small).2]
      have cell : C.cell (address + k) ≠ none := by rw [(holds' k small).1]; simp
      refine Pending.land_apart perm memory fun touches => ?_
      obtain ⟨-, plain | solo⟩ := holds.atomic_writes atomic touches
      · exact plain (V.cells_apart _ cell).2
      · exact cell (V.solo_apart _ (by rw [solo]; simp)).2.2
    · rw [(Pending.arrived_atomic atomic (fun _ _ => P.globalEnd) .global).2] at member
      cases member
  | false =>
    obtain ⟨land, written⟩ := Pending.put_land atomic
    rw [arrival, written] at perm
    rw [land]
    -- An entry writes the whole cell or stays away from it.
    have whole : ∀ address size, (∀ k < size, C.cell (address + k) = some (address, size)) →
        ∀ entry ∈ order, (entry.1 = address ∧ op.size = size ∧
          ∃ wave, C.writers address wave entry.2) ∨
          ∀ k < size, ¬(entry.1 ≤ address + k ∧ address + k < entry.1 + op.size) := by
      intro address size cells entry member
      by_cases touches : ∃ k < size, entry.1 ≤ address + k ∧ address + k < entry.1 + op.size
      · obtain ⟨k, small, low, high⟩ := touches
        rcases V.stored le issued holds (perm.subset member) low high with ⟨single, -⟩ | ⟨-, takes⟩ |
          ⟨lds, -⟩
        rotate_right
        · cases lds
        · exact absurd (single.2.1.symm.trans (cells k small)) (by simp)
        · have same := takes.1 (address + k - entry.1) (by omega)
          rw [Nat.add_sub_cancel' low, cells k small] at same
          simp only [Option.some.injEq, Prod.mk.injEq] at same
          exact .inl ⟨same.1.symm, same.2.symm, _, same.1 ▸ takes.2⟩
      · exact .inr fun k small inside => touches ⟨k, small, inside⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨address, size, wave, value, cell, writes, holds'⟩
      rcases Memory.put_cell (fun value => ∃ wave, C.writers address wave value) op.size address
          size
          order memory (whole address size fun k small => (holds' k small).1) with
        ⟨same, -⟩ | ⟨value', ⟨wave', writes'⟩, same⟩
      · exact ⟨address, size, wave, value, cell, writes, fun k small =>
          ⟨(holds' k small).1, (same k small).trans (holds' k small).2⟩⟩
      · exact ⟨address, size, wave', value', cell, writes', fun k small =>
          ⟨(holds' k small).1, same k small⟩⟩
    · rintro ⟨entry, member, low, high, takes⟩
      have cell := takes.1 (byte - entry.1) (by omega)
      rw [Nat.add_sub_cancel' low] at cell
      rcases Memory.put_cell (fun value => ∃ wave, C.writers entry.1 wave value) op.size entry.1
          op.size order memory (whole entry.1 op.size takes.1) with
        ⟨-, free⟩ | ⟨value', ⟨wave', writes'⟩, same⟩
      · exact absurd ⟨by omega, by omega⟩ (free entry (perm.symm.subset member) (byte - entry.1)
          (by omega))
      · exact ⟨entry.1, op.size, wave', value', cell, writes', fun k small =>
          ⟨takes.1 k small, same k small⟩⟩

/-- Every workgroup agrees on the words of an atomic operation of the plan. -/
theorem ValidWith.settles {g i interval op} {m : Machine Group waves} (coherent : Coherent P C m)
    (holds : P.Holds C access g i interval op) (atomic : op.isAtomic = true) {byte : Nat}
    (writes : op.WritesAt .global byte) : m.Settled byte := by
  refine coherent.settled (holds.not_single (space := .global) atomic writes) ?_
  by_contra cell
  obtain ⟨-, plain | solo⟩ := holds.atomic_writes atomic writes
  · exact plain (V.cells_apart byte cell).2
  · exact cell (V.solo_apart byte (by rw [solo]; simp)).2.2

/-- Completing a valid operation keeps what the L2 caches hold in order. -/
theorem ValidWith.coherent_complete [DecidableEq Group] {g i n interval op} {m : Machine Group waves}
    (coherent : Coherent P C m) (le : n ≤ path.length g i) (issued : op ∈ (path.point g i n).issued)
    (holds : P.Holds C access g i interval op) {rest : Wave} {result : Completion} (allowed : m.Allows g op result)
    (perm : (result.order .global).Perm (P.arrival op .global))
    (global : ∀ byte, P.Single C .global byte →
      m.global byte = P.globalStart byte ∨ m.global byte = P.globalEnd byte) :
    Coherent P C (m.complete g i op rest result) := by
  have now : (m.complete g i op rest result).global = op.land m.global (result.order .global) :=
    congrArg (fun memory => op.land memory (result.order .global))
      (congrFun (allowed.found fun atomic _ => V.settles coherent holds atomic) .global)
  have cases_stored : ∀ {byte}, op.StoresAt .global byte →
      (P.Single C .global byte ∧ P.globalOwner byte = some (g, i) ∧
        (m.complete g i op rest result).global byte = P.globalEnd byte) ∨
      ∃ entry ∈ op.puts P.globalEnd .global, entry.1 ≤ byte ∧ byte < entry.1 + op.size ∧ C.Takes (g, i) op.size entry := by
    intro byte stores
    obtain ⟨entry, stored, low, high⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
    rcases V.stored le issued holds stored low high with ⟨single, owned⟩ | ⟨-, takes⟩ | ⟨lds, -⟩
    · refine .inl ⟨single, owned, ?_⟩
      rw [now]
      exact (holds.agree (space := .global) perm m.global single nofun).2.2 stores
    · exact .inr ⟨entry, stored, low, high, takes⟩
    · cases lds
  -- An operation that touches a shared cell stores to all of it.
  have whole : ∀ {address size}, (∀ k < size, C.cell (address + k) = some (address, size)) → ∀ j < size,
      op.WritesAt .global (address + j) → ∀ k < size, op.StoresAt .global (address + k) := by
    intro address size cells j small writes k small'
    have plain : op.isAtomic = false := by
      by_contra atomic
      obtain ⟨-, plain | solo⟩ := holds.atomic_writes (by simpa using atomic) writes
      · exact plain (V.cells_apart _ (by rw [cells j small]; simp)).2
      · have := (V.solo_apart _ (by rw [solo]; simp)).2.2
        rw [cells j small] at this
        cases this
    rcases cases_stored (Pending.writes_stores plain writes) with ⟨single, -⟩ | ⟨entry, stored, low, high, takes⟩
    · exact absurd ((cells j small).symm.trans single.2.1) (Option.some_ne_none _)
    · have same := takes.1 (address + j - entry.1) (by omega)
      rw [Nat.add_sub_cancel' low, cells j small] at same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      exact (Pending.storesAt_puts P.globalEnd).mpr ⟨entry, stored, by omega, by omega⟩
  refine ⟨fun byte => (coherent.tidy byte).complete (fun atomic => V.settles coherent holds atomic)
    allowed.kept, ?_, ?_, ?_⟩
  · rintro h byte value (⟨rfl, stores, rfl⟩ | ⟨dirty, kept⟩)
    · rcases cases_stored stores with ⟨single, owned, lands⟩ | ⟨entry, stored, low, high, takes⟩
      · exact .inl ⟨single, ⟨i, owned⟩, lands⟩
      · obtain ⟨address, size, wave, own, cell, writes, all⟩ :=
          (V.land_rests le issued holds perm m.global byte).2 ⟨entry, stored, low, high, takes⟩
        have here := takes.1 (byte - entry.1) (by omega)
        rw [Nat.add_sub_cancel' low, cell] at here
        simp only [Option.some.injEq, Prod.mk.injEq] at here
        have covers : ∀ k < size, op.StoresAt .global (address + k) := fun k small =>
          (Pending.storesAt_puts P.globalEnd).mpr ⟨entry, stored, by omega, by omega⟩
        refine .inr ⟨address, size, wave, own, cell, writes, fun k small => ⟨(all k small).1, .inl ⟨rfl, covers k small,
          (all k small).2.symm.trans (congrFun now _).symm⟩⟩, fun j small k small' =>
            ⟨_, .inl ⟨rfl, covers j small, rfl⟩, .inl ⟨rfl, covers k small', rfl⟩, ?_⟩⟩
        rw [Pending.puts_global] at stored
        obtain ⟨member, sizes⟩ := Pending.stores_written stored
        have aligned := (holds.allowed.2.1 _ member).1
        obtain ⟨rfl, rfl⟩ := here
        rcases sizes with wide | wide | wide <;> rw [wide] at aligned small small' ⊢ <;> simp <;> omega
    · rcases coherent.dirty h byte value dirty with own | ⟨address, size, wave, own, cell, writes, all, tied⟩
      · exact .inl own
      · have inside : ∃ j < size, byte = address + j := V.cell_within byte address size cell
        refine .inr ⟨address, size, wave, own, cell, writes, fun k small => ⟨(all k small).1, .inr ⟨(all k small).2, ?_⟩⟩,
          fun j small k small' => ?_⟩
        swap
        · obtain ⟨width, first, second, block⟩ := tied j small k small'
          have apart : ∀ j < size, ¬(h = g ∧ op.StoresAt .global (address + j)) := by
            rintro j small ⟨rfl, stores⟩
            obtain ⟨j', small', rfl⟩ := inside
            exact kept ⟨rfl, .inl (whole (fun k small => (all k small).1) j small stores.writes j' small').writes⟩
          exact ⟨width, .inr ⟨first, apart j small⟩, .inr ⟨second, apart k small'⟩, block⟩
        rintro ⟨rfl, touched⟩
        -- The byte itself is `address + j`, or the cell has no byte `k`.
        obtain ⟨j, small', rfl⟩ := inside
        refine kept ⟨rfl, touched.imp (fun writes =>
          (whole (fun k small => (all k small).1) k small writes j small').writes) ?_⟩
        rintro ⟨action, -, alone, early⟩
        refine ⟨action, ⟨value, dirty⟩, fun h' value' dirty' => ?_, fun value' missed => ?_⟩
        swap
        · obtain ⟨value', missed⟩ := coherent.late _ _ address size (fun k small => (all k small).1) j small' ⟨value', missed⟩ k small
          exact early value' missed
        rcases coherent.dirty h' _ value' dirty' with ⟨single, -⟩ | ⟨address', size', _, own', cell', -, all', -⟩
        · exact absurd (cell.symm.trans single.2.1) (Option.some_ne_none _)
        · rw [cell] at cell'
          cases cell'
          exact alone h' _ (all' k small).2
  · rintro h wave address size cells j small ⟨value, missed, other, awaits⟩ k small'
    have other' : h = g → op.StoresAt .global (address + k) → wave ≠ i ∨ op ∈ (m.wave g i).flat :=
      fun same stores => other same (whole cells k small' stores.writes j small)
    rcases missed with old | ⟨same, stores⟩
    · obtain ⟨value', old⟩ := coherent.late h wave address size cells j small ⟨value, old⟩ k small'
      exact ⟨value', .inl old, other', awaits⟩
    · exact ⟨value, .inr ⟨same, whole cells j small stores.writes k small'⟩, other', awaits⟩
  · rintro byte value single ⟨_, ⟨-, -, old | now | dirty⟩ | ⟨-, dirty⟩ | ⟨-, -, old⟩⟩
    · exact coherent.behind byte value single ⟨_, old⟩
    · exact now ▸ global byte single
    · rcases coherent.dirty _ byte value dirty with ⟨-, -, own⟩ | ⟨_, _, _, _, cell, -⟩
      · exact .inr own
      · exact absurd (cell.symm.trans single.2.1) (Option.some_ne_none _)
    · rcases coherent.dirty _ byte value dirty with ⟨-, -, own⟩ | ⟨_, _, _, _, cell, -⟩
      · exact .inr own
      · exact absurd (cell.symm.trans single.2.1) (Option.some_ne_none _)
    · exact coherent.behind byte value single ⟨_, old⟩

/-- What a valid operation does to the joint word of a byte. A word that holds a listed value keeps
one, and a store to the word leaves one. -/
theorem ValidWith.land_agreed {g i n interval op} (le : n ≤ path.length g i)
    (issued : op ∈ (path.point g i n).issued) (holds : P.Holds C access g i interval op)
    {order : List (Nat × Word)} (perm : order.Perm (P.arrival op .lds)) (memory : Memory) (byte : Nat) :
    (C.Agreed g interval memory byte → C.Agreed g interval (op.land memory order) byte) ∧
    ((∃ entry ∈ op.puts P.globalEnd .lds, entry.1 ≤ byte ∧ byte < entry.1 + op.size ∧
      C.Joins g interval op entry) → C.Agreed g interval (op.land memory order) byte) := by
  cases atomic : op.isAtomic with
  | true =>
    refine ⟨?_, fun ⟨entry, member, _⟩ => ?_⟩
    · rintro ⟨cell, value, joint, listed, holds'⟩
      refine ⟨cell, value, joint, listed, fun k small => ⟨(holds' k small).1, ?_⟩⟩
      rw [← (holds' k small).2]
      exact Pending.land_apart perm memory fun touches => by cases (holds.atomic_writes atomic touches).1
    · rw [(Pending.arrived_atomic atomic (fun _ _ => P.globalEnd) .lds).2] at member
      cases member
  | false =>
    obtain ⟨land, written⟩ := Pending.put_land atomic
    rw [arrival, written] at perm
    rw [land]
    -- An entry writes the whole word or stays away from it.
    have whole : ∀ (cell : Joint) address, cell.word address = address →
        (∀ k < cell.size, C.joint g interval (address + k) = some cell) →
        ∀ entry ∈ order, (entry.1 = address ∧ op.size = cell.size ∧ C.joined g interval address entry.2) ∨
          ∀ k < cell.size, ¬(entry.1 ≤ address + k ∧ address + k < entry.1 + op.size) := by
      intro cell address word joint entry member
      by_cases touches : ∃ k < cell.size, entry.1 ≤ address + k ∧ address + k < entry.1 + op.size
      · obtain ⟨k, small, low, high⟩ := touches
        rcases V.stored le issued holds (perm.subset member) low high with ⟨sole, -⟩ | ⟨global, -⟩ |
          ⟨-, plain, joins⟩
        · exact absurd ((joint k small).symm.trans sole) (Option.some_ne_none _)
        · cases global
        · obtain ⟨cell', -, -, here, listed, -⟩ := id joins
          have same := here (address + k - entry.1) (by omega)
          rw [Nat.add_sub_cancel' low, joint k small] at same
          cases same
          have start := here 0 (by omega)
          rw [Nat.add_zero] at start
          obtain ⟨size, -, word'⟩ := joins.size (Pending.puts_plain plain ▸ perm.subset member) start
          have eq := Joint.word_unique word' word low (size ▸ high) (Nat.le_add_right _ _) (by omega)
          exact .inl ⟨eq, size, eq ▸ listed⟩
      · exact .inr fun k small inside => touches ⟨k, small, inside⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨cell, value, joint, listed, holds'⟩
      rcases Memory.put_cell (C.joined g interval (cell.word byte)) op.size (cell.word byte) cell.size order
          memory (whole cell _ (cell.word_word byte) fun k small => (holds' k small).1) with
        ⟨same, -⟩ | ⟨value', listed', same⟩
      · exact ⟨cell, value, joint, listed, fun k small =>
          ⟨(holds' k small).1, (same k small).trans (holds' k small).2⟩⟩
      · exact ⟨cell, value', joint, listed', fun k small => ⟨(holds' k small).1, same k small⟩⟩
    · rintro ⟨entry, member, low, high, joins⟩
      have plain : op.isLate = false := by
        obtain ⟨cell, -, -, here, -⟩ := id joins
        rcases V.stored le issued holds member low high with ⟨sole, -⟩ | ⟨global, -⟩ | ⟨-, plain, -⟩
        · exact absurd sole (joins.joint low high)
        · cases global
        · exact plain
      obtain ⟨cell, -, -, here, -⟩ := id joins
      have start := here 0 (by omega)
      rw [Nat.add_zero] at start
      obtain ⟨size, -, word⟩ := joins.size (Pending.puts_plain plain ▸ member) start
      have inside := V.joint_within g interval entry.1 cell start
      have base : cell.word byte = entry.1 := Joint.word_same word low (size ▸ high) inside.2.1
      rcases Memory.put_cell (C.joined g interval entry.1) op.size entry.1 cell.size order memory
          (whole cell entry.1 word (size ▸ here)) with ⟨-, free⟩ | ⟨value', listed', same⟩
      · exact absurd ⟨by omega, by omega⟩ (free entry (perm.symm.subset member) (byte - entry.1)
          (by omega))
      · have joint := here (byte - entry.1) (by omega)
        rw [Nat.add_sub_cancel' low] at joint
        exact ⟨cell, value', joint, base ▸ listed', fun k small =>
          base ▸ ⟨here k (size ▸ small), same k small⟩⟩

/-- An outstanding operation of a wave is valid in the workgroup's interval. -/
theorem WaveInv.holds {g i interval n now old} {w : Wave}
    (inv : WaveInv P C path g i interval n now old w) {op : Pending} (member : op ∈ w.outstanding) :
    P.Holds C access g i interval op := by
  have alive : w.status ≠ .done := fun done => by
    have status := inv.status
    rw [done] at status
    rw [status.2] at member
    simp at member
  have := (V.pointValid g i _ inv.bound).ops op
    ((subset_outstanding inv.vm inv.lgkm.sub).subset member)
  rwa [inv.interval_eq alive] at this

/-- Completing an outstanding operation keeps a wave at its point. -/
theorem WaveInv.complete {g i interval n recent now now' old old'} {w : Wave}
    {views : Nat → Fin 64 → Memory} (inv : WaveInv P C path g i interval n now old w)
    {op : Pending} {rest : Wave} {before after : List Pending}
    (ops : w.outstanding = before ++ op :: after) (rest_ops : rest.outstanding = before ++ after)
    (vm : rest.vm <:+ w.vm) (lgkm : ∀ x, Tracks w x → Tracks rest x)
    (order : before = [] ∨ ∃ others, before = w.vm ++ others)
    (loads : ∀ r : Regs, r.setAll (op.loaded views) =
      r.setAll (op.regWrites (P.sees g i interval (path.point g i n).recent op)))
    (advances : P.Advances C g interval recent now now' old old')
    (issued : recent i = (path.point g i n).recent)
    (lands : ∀ space, Landed (P.Sole C g interval space) (C.Rests g interval (now' space) space) (now' space)
      (P.target g interval space) (old' space) op.size (op.puts P.globalEnd space))
    (regs : rest.regs = w.regs) (pc : rest.pc = w.pc) (status : rest.status = w.status) :
    WaveInv P C path g i interval n now' old'
        { rest with regs := rest.regs.setAll (op.loaded views) } ∧
      weight path g i n { rest with regs := rest.regs.setAll (op.loaded views) } <
        weight path g i n w := by
  have valid := V.pointValid g i n inv.bound
  -- Vector memory operations complete in order, and the others write other registers.
  have apart : ∀ old ∈ before, op.Disjoint old := by
    rcases order with rfl | ⟨others, rfl⟩
    · simp
    · have queues : w.lgkm ++ w.flat = others ++ op :: after := by
        simpa only [Wave.outstanding, List.append_assoc, List.append_cancel_left_eq] using ops
      have sub := inv.lgkm.sub
      rw [queues] at sub
      intro old h
      rcases List.mem_append.mp h with h | h
      · exact (valid.apart old (inv.vm.subset h) op (sub.subset (by simp))).symm
      · exact ((List.pairwise_append.mp (pairwise_subperm (fun h => h.symm) sub valid.disjoint)).2.2
          old h op (by simp)).symm
  have split : ∀ o, o ∈ w.outstanding → o = op ∨ o ∈ rest.outstanding := by
    intro o h
    rw [ops] at h
    rw [rest_ops]
    simp only [List.mem_append, List.mem_cons] at h ⊢
    tauto
  have fewer : ∀ o ∈ rest.outstanding, o ∈ w.outstanding := by
    intro o h
    rw [rest_ops] at h
    rw [ops]
    simp only [List.mem_append, List.mem_cons] at h ⊢
    tauto
  constructor
  · refine { bound := inv.bound, interval_le := inv.interval_le, interval_eq := ?_
             vm := vm.trans inv.vm, lgkm := { lgkm _ inv.lgkm with }, regs := ?_, landed := ?_
             reads := ?_, own := ?_, status := ?_ }
    · simp only [status]; exact inv.interval_eq
    · rw [← inv.regs, regs, loads]
      have : Wave.outstanding { rest with
          regs := w.regs.setAll (op.regWrites
            (P.sees g i interval (path.point g i n).recent op)) } = before ++ after := rest_ops
      rw [this, ops]
      simp only [List.flatMap_append, List.flatMap_cons, Regs.setAll_append]
      rw [Regs.setAll_comm _ _ _ (flatMap_not_clash apart)]
    · intro space here o issued
      rcases inv.landed space here o issued with h | h
      · rcases split o h with rfl | h
        · exact .inr (lands space)
        · exact .inl h
      · exact .inr (h.advance advances)
    · exact fun o h => (inv.advance advances issued).reads o (fewer o h)
    · intro o h plain byte read mixed owned
      exact (inv.own o (fewer o h) plain byte read mixed owned).imp_left
        fun ⟨here, store, recent, stores, landed⟩ =>
          ⟨here, store, recent, stores, fun out => landed (fewer store out)⟩
    · have before := inv.status
      simp only [status, pc]
      cases hs : w.status with
      | running => simp only [hs] at before ⊢; exact before
      | barrier =>
        simp only [hs] at before ⊢
        exact before
      | done =>
        simp only [hs] at before
        have empty := before.2
        rw [ops] at empty
        simp at empty
  · have fewer : w.outstanding.length = rest.outstanding.length + 1 := by
      rw [ops, rest_ops, List.length_append, List.length_append, List.length_cons]; rfl
    unfold weight
    rw [fewer, status]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.lt_succ_self _) _) _

theorem Inv.initial [Fintype Group] : Inv P C path (fun _ => 0) (fun _ _ => 0) start := by
  refine ⟨fun g i => ?_, fun byte _ => .inl (congrFun V.global_start byte).symm,
    fun g byte _ => .inl (.inl (congrFun (V.lds_start g) byte).symm), fun cache g byte value _ _ h =>
      absurd h (V.stale_start cache g byte value), ⟨fun byte => (Machine.settled_of_stale V.stale_start byte).tidy,
      fun h byte value dirty => ((Machine.settled_of_stale V.stale_start byte).1 h value dirty).elim,
      fun h wave address size _ j _ ⟨value, old⟩ => (V.stale_start _ h _ value old).elim,
      fun byte value _ old => .inl (((Machine.settled_of_stale V.stale_start byte).2 value old).trans (congrFun V.global_start byte).symm)⟩,
    fun byte g i _ => ?_,
    fun word kind aligned sum => ?_⟩
  rotate_left
  · have empty : (path.point g i 0).issued = [] := by rw [V.points_start]
    exact ⟨fun op h => by rw [V.waves_start] at h; simp [Point.launch, Wave.outstanding] at h,
      by rw [empty]; simp, fun _ => (congrFun V.global_start byte).symm⟩
  · have parts : ∀ g i, left path (fun _ _ => 0) start word g i =
        contributions word (path.point g i (path.length g i)).issued := by
      intro g i
      rw [left, V.points_start, V.waves_start]
      exact unlanded_start word _
    simp only [parts, V.sums word kind aligned sum, V.global_start]
  · have interval : (path.point g i 0).interval = 0 := by rw [V.points_start]
    rw [V.waves_start]
    refine { bound := Nat.zero_le _, interval_le := interval.le, interval_eq := fun _ => interval
             vm := List.nil_suffix, lgkm := .of_nil rfl rfl, regs := rfl, landed := ?_
             reads := fun _ h => (by simp [Point.launch, Wave.outstanding] at h)
             own := fun _ h => (by simp [Point.launch, Wave.outstanding] at h), status := ?_ }
    · rw [V.points_start]
      intro space _ op h
      cases space <;> simp [Point.stored] at h
    · cases ended : (path.point g i 0).finished with
      | false => simp [Point.launch, ended]
      | true =>
        have : path.length g i = 0 := by
          by_contra some
          have := (V.moves g i 0 (by omega)).active
          rw [ended] at this
          cases this
        simp [Point.launch, ended, this, Wave.outstanding]

/-- A waiting wave still has a barrier to pass. -/
theorem Inv.barrier_interval [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) {g i} (waiting : (m.wave g i).status = .barrier) :
    interval g < path.barriers g := by
  have status := (inv.wave g i).status
  rw [waiting] at status
  have mono := V.interval_mono g i status.1 (Nat.le_refl _)
  have := V.barriers g i
  rw [status.2.2] at mono
  simp only at mono
  omega

variable [DecidableEq Group]

omit V in
/-- The operation that an agent completes, and what it leaves in LDS. -/
theorem _root_.AMDGPU.Machine.Agent.Acts.completes {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (acts : agent.Acts program m m') {g : Group}
    {i : Fin waves} {op : Pending} (completes : agent.Completes m g i (· = op)) :
    op ∈ (m.wave g i).outstanding ∧ ∃ result, m.Allows g op result ∧
      m'.lds g = op.land (m.lds g) (result.order .lds) := by
  cases agent with
  | issue | barrier => exact completes.elim
  | vm h j =>
    obtain ⟨same, found, first, rfl⟩ := completes
    cases same
    obtain ⟨op, rest, result, head, allowed, rfl⟩ := acts
    rw [head] at first
    cases first
    exact ⟨by simp [Wave.outstanding, head], _, allowed, Function.update_self ..⟩
  | lgkm h j position =>
    obtain ⟨same, found, first, rfl⟩ := completes
    cases same
    obtain ⟨before, op, after, result, rfl, split, -, allowed, rfl⟩ := acts
    rw [split] at first
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at first
    cases first
    exact ⟨by simp [Wave.outstanding, split], _, allowed, Function.update_self ..⟩
  | flat h j position =>
    obtain ⟨same, found, first, rfl⟩ := completes
    cases same
    obtain ⟨before, op, after, result, rfl, split, allowed, rfl⟩ := acts
    rw [split] at first
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at first
    cases first
    exact ⟨by simp [Wave.outstanding, split], _, allowed, Function.update_self ..⟩

omit V in
/-- Replacing one wave, whose memory and caches may have advanced. -/
theorem Inv.replace [Fintype Group] {interval n} {m m' : Machine Group waves}
    (inv : Inv P C path interval n m)
    (g : Group) (i : Fin waves) {w : Wave} {n' : Nat}
    (wave : m'.wave = Function.update m.wave g (Function.update (m.wave g) i w))
    (new : WaveInv P C path g i (interval g) n' (m'.memory g) (m'.old g) w)
    (advances : ∀ h, P.Advances C h (interval h) (fun j => (path.point h j (n h j)).recent)
      (m.memory h) (m'.memory h) (m.old h) (m'.old h))
    (keeps : ∀ op ∈ (m.wave g i).outstanding, op ∈ w.outstanding ∨
      ∀ byte, op.StoresAt .lds byte → C.joint g (interval g) byte = none →
        m'.lds g byte = P.ldsAt g (interval g + 1) byte)
    (value : ∀ h space byte, P.Sole C h (interval h) space byte → m'.memory h space byte = m.memory h space
        byte ∨
      m'.memory h space byte = P.target h (interval h) space byte)
    (stale : ∀ cache h byte value, cache = .scalar ∨ cache = .vector → m'.stale cache h byte value →
      m.stale cache h byte value ∨ m.Held h byte value)
    (coherent : Coherent P C m')
    (solo : ∀ byte h j, C.solo byte = some (h, j) → SoloInv P path byte h j
      (Function.update n g (Function.update (n g) i n') h j) m')
    (sum : ∀ word kind, word % 4 = 0 → P.globalSum word = some kind →
      (∑ h, ∑ j, left path (Function.update n g (Function.update (n g) i n')) m' word h j).foldl
        kind.eval (m'.global.read word) = P.globalEnd.read word) :
    Inv P C path interval (Function.update n g (Function.update (n g) i n')) m' := by
  have global : ∀ byte, P.Single C .global byte →
      m'.global byte = P.globalStart byte ∨ m'.global byte = P.globalEnd byte := fun byte plain =>
    (value g .global byte plain).elim (fun same => (show m'.global byte = m.global byte from
      same) ▸ inv.global byte plain) .inr
  have lds : ∀ h byte, C.joint h (interval h) byte = none → (m'.lds h byte = P.ldsAt h (interval h) byte ∨
      m'.lds h byte = P.ldsAt h (interval h + 1) byte) ∨
      ∃ j, ∃ op ∈ (m'.wave h j).outstanding, op.StoresAt .lds byte := by
    intro h byte sole
    rcases value h .lds byte sole with same | planned
    swap
    · exact .inl (.inr planned)
    have same : m'.lds h byte = m.lds h byte := same
    rcases inv.lds h byte sole with known | ⟨j, op, member, stores⟩
    · exact .inl (same ▸ known)
    by_cases here : (h, j) = (g, i)
    · cases here
      rcases keeps op member with member | landed
      · exact .inr ⟨i, op, by rw [wave]; simpa only [Function.update_self] using member, stores⟩
      · exact .inl (.inr (landed byte stores sole))
    · refine .inr ⟨j, op, ?_, stores⟩
      have other : m'.wave h j = m.wave h j := by
        rw [wave]
        by_cases group : h = g
        · subst group
          rw [Function.update_self, Function.update_of_ne fun index => here (by rw [index])]
        · rw [Function.update_of_ne group]
      rwa [other]
  refine ⟨fun h j => ?_, global, lds,
    fun cache h byte v loads plain old => ?_, coherent, solo, sum⟩
  · rw [wave]
    by_cases group : h = g
    · subst group
      by_cases index : j = i
      · subst index; simpa only [Function.update_self] using new
      · simp only [Function.update_self, Function.update_of_ne index]
        exact (inv.wave h j).advance (advances h) rfl
    · simp only [Function.update_of_ne group]
      exact (inv.wave h j).advance (advances h) rfl
  · rcases stale cache h byte v loads old with old | held
    · exact inv.stale cache h byte v loads plain old
    · exact (inv.coherent.held plain held).elim (· ▸ inv.global byte plain) id

/-- Steps the machine can still take. -/
def total [Fintype Group] (path : Path Group waves) (n : Group → Fin waves → Nat)
    (m : Machine Group waves) : Nat := ∑ g, ∑ i, weight path g i (n g i) (m.wave g i)

omit V in
theorem total_setWave_lt [Fintype Group] {n} {m m' : Machine Group waves} (g : Group)
    (i : Fin waves) {w : Wave} {n' : Nat}
    (wave : m'.wave = Function.update m.wave g (Function.update (m.wave g) i w))
    (less : weight path g i n' w < weight path g i (n g i) (m.wave g i)) :
    total path (Function.update n g (Function.update (n g) i n')) m' < total path n m := by
  refine Finset.sum_lt_sum (fun h _ => ?_) ⟨g, Finset.mem_univ _, ?_⟩ <;> rw [wave]
  · by_cases hh : h = g
    · subst hh
      simp only [Function.update_self]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using less.le
      · simp only [Function.update_of_ne hj]; exact Nat.le_refl _
    · simp only [Function.update_of_ne hh]; exact Nat.le_refl _
  · simp only [Function.update_self]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using less.le
      · simp only [Function.update_of_ne hj]; exact Nat.le_refl _
    · simpa only [Function.update_self] using less

omit [DecidableEq Group] in
/-- An outstanding LDS store counts as issued in the barrier interval, and its wave owns the byte
unless it belongs to a joint word. -/
theorem Inv.lds_store [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) {g : Group} {i : Fin waves} {op : Pending}
    (out : op ∈ (m.wave g i).outstanding) {byte : Nat} (sole : C.joint g (interval g) byte = none)
    (stores : op.StoresAt .lds byte) :
    op ∈ (path.point g i (n g i)).recent ∧ P.Owned g i (interval g) .lds byte := by
  have w := inv.wave g i
  have member := (subset_outstanding w.vm w.lgkm.sub).subset out
  refine ⟨(V.pointValid g i _ w.bound).recent op member stores.usesLds, ?_⟩
  obtain ⟨entry, stored, low, high⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
  rcases V.stored w.bound (V.outstanding_issued g i _ w.bound op member) (w.holds V out) stored low
    high with ⟨-, owned⟩ | ⟨global, -⟩ | ⟨-, -, joins⟩
  · exact owned
  · cases global
  · exact absurd sole (joins.joint low high)

omit [DecidableEq Group] in
/-- Every value a load may return on the bytes it reads is the one that the plan has for it. -/
theorem Inv.loads [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m)
    {g : Group} {i : Fin waves} {op : Pending} (member : op ∈ (m.wave g i).outstanding)
    (plain : op.isAtomic = false) {result : Completion} (allowed : m.Allows g op result) :
    ∀ entry ∈ op.reads, ∀ k < op.size, ∀ word lane, result.views word lane (entry.2 + k) =
      P.seen g i (interval g) (path.point g i (n g i)).recent entry.1 (entry.2 + k) := by
  rintro ⟨space, address⟩ read k bound word lane
  have fixed := (inv.wave g i).reads op member plain _ read k bound
  have own := (inv.wave g i).own op member plain
  have together : op.Together := by rintro atomic rfl; cases plain
  clear plain
  obtain rfl := Pending.reads_space read
  obtain ⟨plain, planned | ⟨lds, waits⟩⟩ := fixed
  rotate_left
  · -- Nobody has a store to the byte outstanding, so the load returns what memory holds.
    replace lds : op.space = .lds := lds
    simp only [lds]
    rw [waits.seen]
    rcases allowed.views together word lane
        (address + k) with now | ⟨global, -⟩ | ⟨h, j, shared, issued, out, found⟩
    · rw [now, lds]; exact waits.2.2.2.1
    · rw [lds] at global; cases global
    · exfalso
      obtain rfl := shared lds
      rw [lds] at found
      have writes : issued.StoresAt .lds (address + k) := by
        rcases found with ⟨entry, stored, offset, small, place, -⟩ | ⟨late, writes⟩
        · exact Pending.storesAt_stores ⟨entry, stored, by omega, by omega⟩
        · rcases Pending.late_writes late writes with stores | atomic
          · exact stores
          · cases (((inv.wave h j).holds V out).atomic_writes atomic writes).1
      rw [lds] at plain
      obtain ⟨here, owned⟩ := inv.lds_store V out plain writes
      obtain rfl : j = i := Option.some.inj (owned.symm.trans waits.1)
      exact waits.2.2.2.2 issued here writes
  rw [planned.seen]
  have fixed := planned
  have early : ∀ {h j issued value}, (op.space = .lds → h = g) →
      issued ∈ (m.wave h j).outstanding → issued.Early op.space (address + k) value →
      value = P.target g (interval g) op.space (address + k) := by
    rintro h j issued value shared out early
    -- A guarded byte that the load reads was stored before, and nothing else stores to it.
    have settled : op.space = .lds → C.Guarded h (interval h) (address + k) →
        (C.mixed h (interval h) (address + k) ∨ issued.isLate = true) →
        ¬issued.StoresAt .lds (address + k) := by
      intro lds guarded kind here
      obtain rfl := shared lds
      have sole := plain
      rw [lds] at sole
      have owner := (inv.lds_store V out sole here).2
      rw [lds] at fixed
      rcases fixed with ⟨free, -⟩ | ⟨-, own', -, -, stored⟩
      · exact Option.some_ne_none _ (owner.symm.trans free)
      · obtain rfl : j = i := Option.some.inj (owner.symm.trans own')
        rcases own (address + k)
          ⟨(op.space, address), read, lds, by simp, by simp; omega⟩ guarded own' with
          ⟨-, store, recent, stores, landed⟩ | unstored
        · have valid := V.pointValid h j _ (inv.wave h j).bound
          have also := (inv.lds_store V out sole here).1
          have interval := (inv.wave h j).interval_eq fun done => by
            have status := (inv.wave h j).status
            rw [done] at status
            rw [status.2] at out
            simp at out
          exact List.Pairwise.forall valid.onceRecent recent also
            (fun same => landed (same ▸ out)) _ (interval ▸ kind.imp_right .inr) stores here
        · obtain ⟨store, inside, stores⟩ := stored rfl
          exact unstored store inside stores
    rcases early with ⟨entry, stored, offset, small, place, rfl⟩ | ⟨late, writes⟩
    rotate_left
    · exfalso
      rcases Pending.late_writes late writes with stores | atomic
      · cases space : op.space with
        | global =>
          rw [space] at stores
          cases issued with
          | fill | cacheControl => obtain ⟨_, never, _⟩ := stores; cases never
          | rmw | lanewise => cases stores.not_atomic
          | _ => cases late
        | lds =>
          rw [space] at stores
          exact settled space (.inr (((inv.wave h j).holds V out).filled late _ stores)) (.inr late)
            stores
      · have kind := (((inv.wave h j).holds V out).atomic_writes atomic writes).1
        rw [kind] at writes plain
        exact ((inv.wave h j).holds V out).not_single atomic writes plain
    have stored := Pending.puts_stores (global := P.globalEnd) stored
    have holds : P.target h (interval h) op.space (entry.1 + offset) =
        wordByte entry.2 offset := by
      rcases ((inv.wave h j).holds V out).stores _ entry stored with own | ⟨global, takes⟩ |
        ⟨lds, mixes⟩ | ⟨lds, -, joins⟩
      · exact (own offset small).2
      · rw [global, place] at plain
        exact absurd plain (takes.not_single (by omega) (by omega))
      · exfalso
        have mixed := (mixes offset small).2
        rw [← place] at mixed
        exact settled lds (.inl mixed) (.inl mixed)
          ((Pending.storesAt_puts _).mpr ⟨entry, lds ▸ stored, by omega, by omega⟩)
      · rw [lds, place] at plain
        obtain rfl := shared lds
        exact absurd plain (joins.joint (by omega) (by omega))
    rw [place, ← holds]
    generalize op.space = space at *
    cases space with
    | global => rfl
    | lds => cases shared rfl; rfl
  rcases allowed.views together word lane
      (address + k) with now | ⟨global, held | cached⟩ |
    ⟨h, j, shared, issued, out, found⟩
  · rw [now]
    rcases fixed with ⟨free, same⟩ | ⟨-, -, current, -⟩
    · rcases inv.value g _ _ plain with known | ⟨lds, j, store, out, stores⟩
      · exact known.elim (·.trans same.symm) id
      · rw [lds] at free
        rw [lds] at plain
        exact absurd ((inv.lds_store V out plain stores).2.symm.trans free) (Option.some_ne_none _)
    · exact current
  · rcases fixed with ⟨-, same⟩ | ⟨vector, -, -, old, -⟩
    · rw [global] at same plain ⊢
      rcases inv.coherent.held plain held with now | now | now
      · exact now.trans ((inv.global _ plain).elim (·.trans same.symm) id)
      · exact now.trans same.symm
      · exact now
    · rw [global] at old ⊢
      exact old _ (.inl held)
  · rcases fixed with ⟨-, same⟩ | ⟨vector, -, -, old, -⟩
    · rw [global] at same plain ⊢
      exact (inv.stale _ _ _ _ (by cases op <;> simp [Pending.cache]) plain cached).elim (·.trans same.symm) id
    · refine old _ ?_
      rw [vector] at cached
      rw [global]
      exact .inr cached
  · exact early shared out found

omit [DecidableEq Group] in
/-- A completing operation lands with planned values. -/
theorem Inv.lands [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) {g : Group} {i : Fin waves} {op : Pending}
    (member : op ∈ (m.wave g i).outstanding) {result : Completion} (allowed : m.Allows g op result)
    (space : Space) : (result.order space).Perm (P.arrival op space) := by
  refine (allowed.order space).trans (.of_eq ?_)
  cases op with
  | fill transfer =>
    refine Pending.arrived_congr _ _ _ (fun entry read k small word lane => ?_) space
    rw [inv.loads V member rfl allowed entry read k small, Pending.reads_space read]
    rfl
  | _ => rfl

/-- Completing an operation keeps the invariant. -/
theorem Inv.complete [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m)
    {g : Group} {i : Fin waves} {op : Pending} {rest : Wave} {before after : List Pending}
    {result : Completion} (ops : (m.wave g i).outstanding = before ++ op :: after)
    (rest_ops : rest.outstanding = before ++ after)
    (order : before = [] ∨ ∃ others, before = (m.wave g i).vm ++ others) (vm : rest.vm <:+ (m.wave g i).vm)
    (lgkm : ∀ x, Tracks (m.wave g i) x → Tracks rest x)
    (allowed : m.Allows g op result)
    (regs : rest.regs = (m.wave g i).regs) (pc : rest.pc = (m.wave g i).pc)
    (status : rest.status = (m.wave g i).status)
    (settles : ∀ byte, op.StoresAt .lds byte → C.joint g (interval g) byte = none →
      (m.complete g i op rest result).lds g byte = P.ldsAt g (interval g + 1) byte) :
    ∃ n', Inv P C path interval (Function.update n g (Function.update (n g) i n'))
        (m.complete g i op rest result) ∧
      weight path g i n' ((m.complete g i op rest result).wave g i) <
        weight path g i (n g i) (m.wave g i) ∧ n' = n g i := by
  have member : op ∈ (m.wave g i).outstanding := by rw [ops]; simp
  have holds := (inv.wave g i).holds V member
  have issued : op ∈ (path.point g i (n g i)).issued :=
    V.outstanding_issued g i _ (inv.wave g i).bound op
      ((subset_outstanding (inv.wave g i).vm (inv.wave g i).lgkm.sub).subset member)
  have found : m.found g op result = m.memory g :=
    allowed.found fun atomic _ => V.settles inv.coherent holds atomic
  have here : ∀ space, (m.complete g i op rest result).memory g space =
      op.land (m.memory g space) (result.order space) := by
    rintro (_ | _)
    · exact congrArg (fun memory => op.land memory (result.order .global)) (congrFun found .global)
    · exact Function.update_self ..
  have settled : ∀ space byte, P.Sole C g (interval g) space byte → space = .lds → op.StoresAt .lds byte →
      op.land (m.memory g space) (result.order space) byte = P.target g (interval g) .lds byte := by
    rintro _ byte sole rfl stores
    rw [← here]
    exact settles byte stores sole
  have stale : ∀ cache h byte value, cache = .scalar ∨ cache = .vector → (m.complete g i op rest result).stale cache h byte value →
      m.stale cache h byte value ∨ m.Held h byte value := fun _ _ _ _ loads old => Machine.stale_complete loads old
  have cached : ∀ h space byte value, (m.complete g i op rest result).old h space byte value →
      m.old h space byte value ∨ value = m.memory h space byte ∨
        value = (m.complete g i op rest result).memory h space byte := by
    rintro h (_ | _) byte value old
    · rcases old with held | old
      · exact (Machine.held_complete held).imp .inl .inr
      · exact .inl old.1.symm
    · exact absurd old id
  have agree : ∀ h space byte, P.Sole C h (interval h) space byte →
      ((m.complete g i op rest result).memory h space byte = m.memory h space byte ∨
        (m.complete g i op rest result).memory h space byte =
          P.target h (interval h) space byte) ∧
      (m.memory h space byte = P.target h (interval h) space byte →
        (m.complete g i op rest result).memory h space byte =
          P.target h (interval h) space byte) := by
    intro h space byte plain
    by_cases group : h = g
    · subst group
      have own := holds.agree (inv.lands V member allowed space) (m.memory h space) plain
        (settled space byte plain)
      rw [here]; exact ⟨own.1, own.2.1⟩
    · cases space with
      | global =>
        have own := holds.agree (inv.lands V member allowed .global) (m.memory g .global) plain nofun
        rw [← here] at own
        exact ⟨own.1, own.2.1⟩
      | lds =>
        have same : (m.complete g i op rest result).memory h .lds = m.memory h .lds :=
          Function.update_of_ne group ..
        rw [same]; exact ⟨.inl rfl, id⟩
  have advances : ∀ h, P.Advances C h (interval h) (fun j => (path.point h j (n h j)).recent)
      (m.memory h) ((m.complete g i op rest result).memory h) (m.old h)
      ((m.complete g i op rest result).old h) := by
    refine fun h => ⟨fun space byte plain => ⟨(agree h space byte plain).2, cached h space byte⟩, ?_,
      fun j byte owned none => ?_⟩
    · rintro (_ | _) byte rests
      · have kept := (V.land_rests (inv.wave g i).bound issued holds
            (inv.lands V member allowed .global) m.global byte).1 rests
        rwa [show m.global = m.memory g .global from rfl, ← here] at kept
      · by_cases group : h = g
        · subst group
          rw [here]
          exact (V.land_agreed (inv.wave h i).bound issued holds
            (inv.lands V member allowed .lds) (m.lds h) byte).1 rests
        · have same : (m.complete g i op rest result).memory h .lds = m.memory h .lds :=
            Function.update_of_ne group ..
          rw [same]; exact rests
    · by_cases group : h = g
      swap
      · exact congrFun (Function.update_of_ne group ..) byte
      subst group
      rw [here]
      -- A store to the byte would be its owner's.
      have silent : ¬op.StoresAt .lds byte := fun stores => by
        obtain ⟨inside, owner⟩ := inv.lds_store V member (V.owned_sole owned) stores
        obtain rfl : i = j := Option.some.inj (owner.symm.trans owned)
        exact none op inside stores
      cases atomic : op.isAtomic with
      | true =>
        exact Pending.land_apart (inv.lands V member allowed .lds) _ fun writes => by
          cases (holds.atomic_writes atomic writes).1
      | false =>
      obtain ⟨land, written⟩ := Pending.put_land atomic
      have perm := inv.lands V member allowed .lds
      rw [arrival, written] at perm
      rw [land]
      exact Memory.put_apart _ _ _ _ fun entry inside covers =>
        silent ((Pending.storesAt_puts _).mpr ⟨entry, perm.subset inside, covers⟩)
  have lands : ∀ space, Landed (P.Sole C g (interval g) space)
      (C.Rests g (interval g) ((m.complete g i op rest result).memory g space) space)
      ((m.complete g i op rest result).memory g space) (P.target g (interval g) space)
      ((m.complete g i op rest result).old g space) op.size (op.puts P.globalEnd space) := by
    intro space entry stored byte low high
    have writes : op.StoresAt space byte :=
      (Pending.storesAt_puts _).mpr ⟨entry, stored, low, high⟩
    rcases V.stored (inv.wave g i).bound issued holds stored low high with ⟨plain, -⟩ |
      ⟨rfl, takes⟩ | ⟨rfl, -, joins⟩
    · refine .inl ⟨plain, ?_, fun value old => ?_⟩
      · rw [here]
        exact (holds.agree (inv.lands V member allowed space) (m.memory g space) plain
          (settled space byte plain)).2.2 writes
      · cases space with
        | global =>
          have now := (holds.agree (inv.lands V member allowed .global) (m.memory g .global) plain nofun).2.2 writes
          rw [← here] at now
          rcases old with (same | (⟨-, other, -⟩ | ⟨cleans, -⟩ | ⟨silent, -⟩) | ⟨h, dirty⟩) | cached
          · exact same.trans now
          · exact absurd rfl other
          · have action := cleans.1
            subst action
            obtain ⟨_, member, _⟩ := writes
            cases member
          · exact absurd writes.writes silent
          · rcases dirty with ⟨-, -, same⟩ | ⟨dirty, -⟩
            · exact same.trans now
            · rcases inv.coherent.dirty h byte value dirty with ⟨-, -, own⟩ | ⟨_, _, _, _, cell, -⟩
              · exact own
              · exact absurd (cell.symm.trans plain.2.1) (Option.some_ne_none _)
          · exact absurd ⟨rfl, writes⟩ cached.2.1
        | lds => exact old.elim
    · rw [here]
      exact .inr ((V.land_rests (inv.wave g i).bound issued holds (inv.lands V member allowed .global)
        m.global byte).2 ⟨entry, stored, low, high, takes⟩)
    · rw [here]
      exact .inr ((V.land_agreed (inv.wave g i).bound issued holds (inv.lands V member allowed .lds)
        (m.lds g) byte).2 ⟨entry, stored, low, high, joins⟩)
  have waits : ∀ atomic, op = .lanewise atomic → ∀ lane address,
      atomic.address? lane = some address → ∀ k < atomic.size,
        m.global (address + k) = P.globalStart (address + k) := by
    rintro atomic rfl lane address found k small
    have alone := holds.alone
    refine (inv.solo _ g i (alone.solo lane address found k small).1).waits _ member
      ⟨(address, BitVec.ofNat 32 lane), ?_, Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
    simp only [Pending.written, alone.space, ite_true, List.mem_filterMap]
    exact ⟨lane, List.mem_finRange _, by simp [found]⟩
  have loads : ∀ r : Regs, r.setAll (op.loaded result.views) = r.setAll
      (op.regWrites (P.sees g i (interval g) (path.point g i (n g i)).recent op)) := by
    intro r
    cases atomic : op.isAtomic with
    | false =>
      rw [sees_plain atomic]
      exact Pending.loaded_congr op _ _ (by rintro _ rfl; cases atomic)
        (inv.loads V member atomic allowed) r
    | true =>
      rw [sees_atomic atomic]
      cases op with
      | rmw => rfl
      | lanewise op =>
        have alone := holds.alone
        obtain ⟨memory, lanes, finds, perm, -, returned⟩ :=
          (Machine.lanewise_expected Group waves m g op).1 result allowed
        obtain rfl := finds.eq fun _ writes => (V.settles inv.coherent holds rfl writes).current g
        have view : P.view g (interval g) op.space = P.globalStart := by rw [alone.space]; rfl
        have now : m.memory g (Pending.lanewise op).space = m.global := by
          rw [show (Pending.lanewise op).space = .global from alone.space]; rfl
        have nodup : lanes.Nodup := perm.nodup_iff.mpr ((List.nodup_finRange 64).filter _)
        rw [returned, now, Atomic.results_apart alone.apart P.globalStart _ (waits op rfl) nodup]
        simp only [Pending.regWrites, view]
        rw [Atomic.results_apart alone.apart P.globalStart _ (fun _ _ _ _ _ => rfl)
          (List.nodup_finRange 64)]
      | _ => cases atomic
  obtain ⟨new, less⟩ := (inv.wave g i).complete V ops rest_ops vm lgkm order loads (advances g) rfl lands regs pc status
  refine ⟨n g i, inv.replace g i rfl new advances (fun old out => ?_) (fun h space byte plain =>
      (agree h space byte plain).1)
    stale (V.coherent_complete inv.coherent (inv.wave g i).bound issued holds allowed
      (inv.lands V member allowed .global) inv.global)
    (fun byte h j owner => ?_) fun word kind aligned sum => ?_, ?_, rfl⟩
  · rw [ops] at out
    rw [show Wave.outstanding { rest with regs := rest.regs.setAll (op.loaded result.views) } =
      before ++ after from rest_ops]
    simp only [List.mem_append, List.mem_cons] at out ⊢
    rcases out with out | rfl | out
    · exact .inl (.inl out)
    · exact .inr settles
    · exact .inl (.inr out)
  · rw [Function.update_eq_self, Function.update_eq_self]
    have cell := inv.solo byte h j owner
    by_cases touches : op.WritesAt .global byte
    swap
    · -- The byte keeps its value.
      have same : (m.complete g i op rest result).global byte = m.global byte := allowed.kept touches
      have left : ∀ old ∈ (m.wave h j).outstanding, old.WritesAt .global byte →
          old ∈ ((m.complete g i op rest result).wave h j).outstanding := by
        intro old out writes
        by_cases here : (h, j) = (g, i)
        · cases here
          rw [Machine.complete_self]
          show old ∈ rest.outstanding
          rw [ops] at out
          rw [rest_ops]
          simp only [List.mem_append, List.mem_cons] at out ⊢
          rcases out with out | rfl | out
          · exact .inl out
          · exact absurd writes touches
          · exact .inr out
        · rwa [Machine.complete_other _ _ _ _ here]
      have fewer : ∀ old ∈ ((m.complete g i op rest result).wave h j).outstanding,
          old ∈ (m.wave h j).outstanding := by
        intro old out
        by_cases here : (h, j) = (g, i)
        · cases here
          rw [Machine.complete_self] at out
          have out : old ∈ rest.outstanding := out
          rw [rest_ops] at out
          rw [ops]
          simp only [List.mem_append, List.mem_cons] at out ⊢
          tauto
        · rwa [Machine.complete_other _ _ _ _ here] at out
      exact ⟨fun o out writes => same.trans (cell.waits o (fewer o out) writes),
        fun o issued writes => (cell.lands o issued writes).imp (fun out => left o out writes) same.trans,
        fun silent => same.trans (cell.silent silent)⟩
    -- The operation is the one that updates the cell.
    have atomic : ∃ atomic, op = .lanewise atomic ∧ P.Alone C g i atomic :=
      V.solo_writer (inv.wave g i).bound issued holds touches (by rw [owner]; exact Option.some_ne_none _)
    obtain ⟨atomic, rfl, alone⟩ := atomic
    cases (alone.owner touches).symm.trans owner
    have done : (m.complete g i (.lanewise atomic) rest result).global byte = P.globalEnd byte := by
      obtain ⟨-, lane, address, found, low, high⟩ := alone.touches touches
      obtain ⟨memory, lanes, finds, perm, landed, -⟩ :=
        (Machine.lanewise_expected Group waves m g atomic).1 result allowed
      obtain rfl := finds.eq fun _ writes => (V.settles inv.coherent holds rfl writes).current g
      have now : m.memory g (Pending.lanewise atomic).space = m.global := by
        rw [show (Pending.lanewise atomic).space = .global from alone.space]; rfl
      rw [now, alone.space] at landed
      have own := Atomic.run_apart alone.apart P.globalStart lanes m.global
        (perm.nodup_iff.mpr ((List.nodup_finRange 64).filter _))
        (fun lane _ => waits atomic rfl lane) lane address found (byte - address) (by omega)
      rw [ite_eq_left (perm.mem_iff.mpr (Atomic.mem_lanes found)),
        ← (alone.solo lane address found (byte - address) (by omega)).2,
        Nat.add_sub_cancel' low] at own
      exact (congrFun landed byte).trans own
    refine ⟨fun o out writes => ?_, fun _ _ _ => .inr done, fun silent => ?_⟩
    · -- Another outstanding operation would update the cell a second time.
      exfalso
      rw [Machine.complete_self] at out
      have out : o ∈ rest.outstanding := out
      have pair := pairwise_subperm (fun turns => Turns.symm turns)
        (subset_outstanding (inv.wave g i).vm (inv.wave g i).lgkm.sub)
        (V.pointValid g i _ (inv.wave g i).bound).turns
      rw [ops] at pair
      rw [rest_ops] at out
      have solo : C.solo byte ≠ none := by rw [owner]; exact Option.some_ne_none _
      rcases List.mem_append.mp out with out | out
      · exact (List.pairwise_append.mp pair).2.2 o out _ List.mem_cons_self alone.allows byte solo
          writes touches
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp pair).2.1).1 o out alone.allows byte
          solo touches writes
    · exact absurd touches (silent _ issued)
  · have apart : ∀ k < 4, ¬op.StoresAt .global (word + k) := by
      intro k small stores
      have plain := V.stores_apart g i op
        ((V.issued_suffix g i (inv.wave g i).bound (Nat.le_refl _)).subset issued) _ stores
      have : (word + k) / 4 * 4 = word := by omega
      simp only [Plain, this, sum] at plain
      cases plain
    have parts := sum_waves_change (left path n m word)
      (left path n (m.complete g i op rest result) word) g i (op.added word)
      (by simp only [left, ops, unlanded_complete, Machine.complete_self]
          rw [← rest_ops]; rfl)
      fun h j other => by simp only [left, Machine.complete_other _ _ _ _ other]
    simp only [Function.update_eq_self]
    rw [← inv.sum word kind aligned sum, parts, Multiset.foldl_add]
    congr 1
    rw [show (m.complete g i op rest result).global = op.land m.global (result.order .global) from here .global]
    refine holds.land_read aligned sum apart (fun atomic same k small touches => ?_) (inv.lands V member allowed .global) m.global
    subst same
    have plain := (V.solo_apart _ (by
      rw [holds.alone.owner touches]; exact Option.some_ne_none _)).2.1
    have : (word + k) / 4 * 4 = word := by omega
    simp only [Plain, this, sum] at plain
    cases plain
  · rw [Machine.complete_self]
    exact less

omit V in
theorem passed_setWave {n : Group → Fin waves → Nat} {m m' : Machine Group waves} (g : Group)
    (i : Fin waves) {w : Wave} {n' : Nat}
    (wave : m'.wave = Function.update m.wave g (Function.update (m.wave g) i w)) (h : Group)
    (j : Fin waves) :
    passed (Function.update n g (Function.update (n g) i n') h j) (m'.wave h j) =
      if (h, j) = (g, i) then passed n' w else passed (n h j) (m.wave h j) := by
  rw [wave]
  by_cases group : h = g
  · subst group
    by_cases index : j = i
    · subst index; simp
    · simp [index]
  · simp [group]

/-- What a step does to the barrier interval of a workgroup. -/
def _root_.AMDGPU.Machine.Agent.opens (agent : Machine.Agent Group waves)
    (interval : Group → Nat) : Group → Nat :=
  match agent with
  | .barrier g => Function.update interval g (interval g + 1)
  | _ => interval

/-- An LDS store that completes leaves what the plan has for the next interval. The words of `joint`
have it when the barrier opens. -/
structure Settles (P : Plan Group waves) (joint : Group → Nat → Nat → Option Joint)
    (interval : Group → Nat) (m m' : Machine Group waves) (agent : Machine.Agent Group waves) : Prop where
  stores : ∀ g i op, agent.Completes m g i (· = op) → ∀ byte, op.StoresAt .lds byte →
    joint g (interval g) byte = none → m'.lds g byte = P.ldsAt g (interval g + 1) byte
  opens : ∀ g, agent = .barrier g → ∀ byte, joint g (interval g) byte ≠ none →
    m.lds g byte = P.ldsAt g (interval g + 1) byte

/-- Some wave of the workgroup has stored to an LDS byte in this barrier interval. -/
def Settled (path : Path Group waves) (interval : Group → Nat) (n : Group → Fin waves → Nat)
    (m : Machine Group waves) (g : Group) (byte : Nat) : Prop :=
  ∃ i, Done path g i (interval g) (n g i) (m.wave g i) byte

omit [DecidableEq Group] in
/-- When a barrier opens, each wave of the workgroup is at the point where it leaves the interval. -/
theorem Inv.last_point [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) {g : Group} (waits : ∃ i, (m.wave g i).status = .barrier)
    (stopped : ∀ i, (m.wave g i).status ≠ .running) {i : Fin waves} {k : Nat}
    (bound : k ≤ path.length g i) (before : (path.point g i k).interval = interval g)
    (after : k < path.length g i → (path.point g i (k + 1)).interval = interval g + 1) : k = n g i := by
  have status := (inv.wave g i).status
  cases waiting : (m.wave g i).status with
  | running => exact absurd waiting (stopped i)
  | barrier =>
    rw [waiting] at status
    obtain ⟨small, -, next⟩ := status
    have eq := (inv.wave g i).interval_eq (by simp [waiting])
    have next : (path.point g i (n g i + 1)).interval = interval g + 1 := by rw [next]
    rcases Nat.lt_trichotomy k (n g i) with h | h | h
    · have := V.interval_mono g i (a := k + 1) h (inv.wave g i).bound
      have := after (by omega)
      omega
    · exact h
    · have := V.interval_mono g i (a := n g i + 1) h bound
      omega
  | done =>
    rw [waiting] at status
    have last := status.1
    by_contra other
    have := V.interval_mono g i (a := k + 1) (b := path.length g i) (by omega) (by omega)
    have := after (by omega)
    have := (inv.wave g i).interval_le
    rw [last] at this
    omega

omit [DecidableEq Group] in
/-- When a barrier opens, every joint word of the interval holds one of its listed values. -/
theorem Inv.joint_agreed [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) {g : Group} (waits : ∃ i, (m.wave g i).status = .barrier)
    (stopped : ∀ i, (m.wave g i).status ≠ .running) {byte : Nat}
    (joint : C.joint g (interval g) byte ≠ none) : C.Agreed g (interval g) (m.lds g) byte := by
  obtain ⟨first, waiting⟩ := waits
  obtain ⟨i, k, bound, before, after, op, member, stores⟩ :=
    V.joint_covered g (interval g) (inv.barrier_interval V waiting) byte joint
  have here := inv.last_point V ⟨first, waiting⟩ stopped bound before after
  subst here
  have w := inv.wave g i
  rcases w.landed .lds (.inr before) op member with out | landed
  · exfalso
    have status := w.status
    cases kind : (m.wave g i).status with
    | running => exact stopped i kind
    | barrier =>
      rw [kind] at status
      refine joint (before ▸ V.joint_lands g i _ status.1 ?_ op
        (Point.mem_carried.mpr ⟨(subset_outstanding w.vm w.lgkm.sub).subset out, stores.usesLds⟩) byte stores)
      rw [status.2.2, before]
      exact Nat.succ_ne_self _
    | done =>
      rw [kind] at status
      rw [status.2] at out
      simp at out
  · obtain ⟨entry, stored, low, high⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
    exact (landed entry stored byte low high).resolve_left fun own => joint own.1

/-- A step of the machine keeps the invariant, and only issuing passes an instruction. A mixed byte
counts as stored from the completion of its store to the next barrier. -/
theorem Inv.follow [Fintype Group] {interval n} {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (inv : Inv P C path interval n m)
    (acts : agent.Acts program m m') (settles : Settles P C.joint interval m m' agent) :
    ∃ n', Inv P C path (agent.opens interval) n' m' ∧ total path n' m' < total path n m ∧
      (∀ h j, (agent = .issue h j →
          passed (n' h j) (m'.wave h j) = passed (n h j) (m.wave h j) + 1) ∧
        (agent ≠ .issue h j → passed (n' h j) (m'.wave h j) = passed (n h j) (m.wave h j))) ∧
      ∀ h byte, C.mixed h (interval h) byte → agent ≠ .barrier h →
        (Settled path interval n m h byte ∨
          ∃ i op, agent.Completes m h i (· = op) ∧ op.StoresAt .lds byte) →
        Settled path interval n' m' h byte := by
  have completed : ∀ {g i op rest result n'}, rest.status = (m.wave g i).status →
      op ∈ (m.wave g i).outstanding → (∀ old ∈ rest.outstanding, old ∈ (m.wave g i).outstanding) →
      (∀ old ∈ rest.outstanding, Once C g (interval g) op old) →
      Inv P C path interval (Function.update n g (Function.update (n g) i n'))
        (m.complete g i op rest result) →
      weight path g i n' ((m.complete g i op rest result).wave g i) <
        weight path g i (n g i) (m.wave g i) ∧ n' = n g i →
      ∃ n', Inv P C path interval n' (m.complete g i op rest result) ∧
        total path n' (m.complete g i op rest result) < total path n m ∧
        (∀ h j, passed (n' h j) ((m.complete g i op rest result).wave h j) =
          passed (n h j) (m.wave h j)) ∧
        ∀ h byte, C.mixed h (interval h) byte →
          Settled path interval n m h byte ∨ h = g ∧ op.StoresAt .lds byte →
          Settled path interval n' (m.complete g i op rest result) h byte := by
    rintro g i op rest result _ status member fewer once new ⟨less, rfl⟩
    have less' := less
    rw [Machine.complete_self] at less'
    refine ⟨_, new, total_setWave_lt g i rfl less', fun h j => ?_, fun h byte mixed settled => ?_⟩
    · rw [passed_setWave g i rfl]
      split
      · rename_i same; cases same; simp only [passed, status]
      · rfl
    · simp only [Function.update_eq_self]
      rcases settled with ⟨j, here, store, recent, stores, landed⟩ | ⟨rfl, stores⟩
      · refine ⟨j, here, store, recent, stores, fun out => landed ?_⟩
        by_cases same : (h, j) = (g, i)
        · cases same
          rw [Machine.complete_self] at out
          exact fewer store out
        · rwa [Machine.complete_other _ _ _ _ same] at out
      · have w := inv.wave h i
        refine ⟨i, w.interval_eq fun done => ?_, op,
          (V.pointValid h i _ w.bound).recent op
            ((subset_outstanding w.vm w.lgkm.sub).subset member) stores.usesLds, stores,
          fun out => ?_⟩
        · have status := w.status
          rw [done] at status
          rw [status.2] at member
          simp at member
        · rw [Machine.complete_self] at out
          exact once op out byte (.inl mixed) stores stores
  have pair : ∀ g i, (m.wave g i).outstanding.Pairwise (Once C g (interval g)) := by
    intro g i
    have w := inv.wave g i
    by_cases idle : (m.wave g i).outstanding = []
    · rw [idle]; exact .nil
    · have here := w.interval_eq fun done => by
        have status := w.status
        rw [done] at status
        exact idle status.2
      rw [← here]
      exact pairwise_subperm (fun once => Once.symm once) (subset_outstanding w.vm w.lgkm.sub)
        (V.pointValid g i _ w.bound).once
  cases agent with
  | issue g i =>
    obtain ⟨w, issue, rfl⟩ := acts
    obtain ⟨n', new, less, count, issues, same, stay⟩ := (inv.wave g i).issue V issue
    have parts : ∀ word h j, left path (Function.update n g (Function.update (n g) i n'))
        (m.setWave g i w) word h j = left path n m word h j := by
      intro word h j
      by_cases here : (h, j) = (g, i)
      · cases here
        simp only [left, Machine.setWave_self, Function.update_self]
        exact same word
      · have point : Function.update n g (Function.update (n g) i n') h j = n h j := by
          by_cases group : h = g
          · subst group
            rw [Function.update_self, Function.update_of_ne fun index => here (by rw [index])]
          · rw [Function.update_of_ne group]
        simp only [left, Machine.setWave_other _ _ here, point]
    refine ⟨_, inv.replace g i rfl new (fun _ => ⟨fun _ _ _ => ⟨id, fun _ => .inl⟩,
        fun _ _ => id, fun _ _ _ _ => rfl⟩) (fun op member => .inl (issue.keeps member))
      (fun _ _ _ _ => .inl rfl) (fun _ _ _ _ _ => .inl) (inv.coherent.of_same rfl rfl) (fun byte h j owner => ?_)
      (fun word kind aligned sum => by
        simp only [parts]; exact inv.sum word kind aligned sum),
        total_setWave_lt g i rfl less, fun h j => ?_, fun h byte mixed _ settled => ?_⟩
    · have old := inv.solo byte h j owner
      by_cases here : (h, j) = (g, i)
      swap
      · have point : Function.update n g (Function.update (n g) i n') h j = n h j := by
          by_cases group : h = g
          · subst group
            rw [Function.update_self, Function.update_of_ne fun index => here (by rw [index])]
          · rw [Function.update_of_ne group]
        rw [point]
        exact ⟨by rw [Machine.setWave_other _ _ here]; exact old.waits,
          by rw [Machine.setWave_other _ _ here]; exact old.lands, old.silent⟩
      cases here
      rw [Function.update_self, Function.update_self]
      obtain ⟨added, issued, outstanding, once⟩ := issues
      refine ⟨fun o out writes => ?_, fun o member writes => ?_, fun silent => ?_⟩
      · rw [Machine.setWave_self] at out
        rcases (outstanding o).mp out with here | fresh
        · replace out := here
          exact old.waits o out writes
        · have solo : C.solo byte ≠ none := by rw [owner]; exact Option.some_ne_none _
          obtain ⟨_, _, alone⟩ := V.solo_writer new.bound (by rw [issued]; simp [fresh])
            (new.holds V out) writes solo
          exact old.silent fun other member => once o fresh other member alone.allows byte solo writes
      · rw [issued] at member
        rw [Machine.setWave_self]
        rcases List.mem_append.mp member with fresh | member
        · exact .inl ((outstanding o).mpr (.inr fresh))
        · exact (old.lands o member writes).imp_left fun out => (outstanding o).mpr (.inl out)
      · exact old.silent fun o member => silent o (by rw [issued]; exact List.mem_append_right _ member)
    · rw [passed_setWave g i rfl]
      constructor
      · rintro ⟨⟩
        rw [ite_eq_left rfl, count]
      · intro other
        rw [ite_eq_right fun same => other (by cases same; rfl)]
    · obtain ⟨j, done⟩ := settled.resolve_right fun ⟨_, _, never, _⟩ => never
      refine ⟨j, ?_⟩
      by_cases here : (h, j) = (g, i)
      · cases here
        rw [Machine.setWave_self, Function.update_self, Function.update_self]
        exact stay byte (.inl mixed) done
      · have point : Function.update n g (Function.update (n g) i n') h j = n h j := by
          by_cases group : h = g
          · subst group
            rw [Function.update_self, Function.update_of_ne fun index => here (by rw [index])]
          · rw [Function.update_of_ne group]
        rw [Machine.setWave_other _ _ here, point]
        exact done
  | vm g i =>
    obtain ⟨op, rest, result, head, allowed, rfl⟩ := acts
    obtain ⟨n', new, less⟩ := inv.complete V (g := g) (i := i) (op := op)
      (rest := { m.wave g i with vm := rest }) (before := [])
      (after := rest ++ (m.wave g i).lgkm ++ (m.wave g i).flat)
      (by simp [Wave.outstanding, head]) (by simp [Wave.outstanding]) (.inl rfl)
      (by rw [head]; exact List.suffix_cons _ _) (fun _ tracks =>
          { tracks with }) allowed rfl rfl rfl
      (settles.stores g i op ⟨rfl, op, by rw [head]; rfl, rfl⟩)
    have pair := pair g i
    simp only [Wave.outstanding, head, List.cons_append, List.pairwise_cons] at pair
    obtain ⟨n', new, less, count, keeps⟩ :=
      completed (rest := { m.wave g i with vm := rest }) rfl (by simp [Wave.outstanding, head])
        (fun old h => by
          simp only [Wave.outstanding, head, List.cons_append] at h ⊢
          exact List.mem_cons_of_mem _ h) pair.1 new less
    refine ⟨n', new, less, fun h j => ⟨fun same => (by cases same), fun _ => count h j⟩,
      fun h byte mixed _ settled => keeps h byte mixed (settled.imp_right ?_)⟩
    rintro ⟨j, op', ⟨same, found, first, rfl⟩, stores⟩
    cases same
    rw [head] at first
    cases first
    exact ⟨rfl, stores⟩
  | lgkm g i position =>
    obtain ⟨before, op, after, result, rfl, split, first, allowed, rfl⟩ := acts
    have here : (m.wave g i).lgkm[before.length]? = some op := by rw [split]; simp
    obtain ⟨n', new, less⟩ := inv.complete V (g := g) (i := i) (op := op)
      (rest := { m.wave g i with lgkm := before ++ after })
      (before := (m.wave g i).vm ++ before) (after := after ++ (m.wave g i).flat)
      (by simp [Wave.outstanding, split]) (by simp [Wave.outstanding]) (.inr ⟨_, rfl⟩) (List.suffix_refl _)
      (fun _ tracks => tracks.complete split first) allowed
      rfl rfl rfl (settles.stores g i op ⟨rfl, op, here, rfl⟩)
    have pair := pair g i
    have moved : (m.wave g i).outstanding.Perm
        (op :: Wave.outstanding { m.wave g i with lgkm := before ++ after }) := by
      simp only [Wave.outstanding, split, List.append_assoc, List.cons_append]
      simp only [← List.append_assoc (m.wave g i).vm]
      exact List.perm_middle
    have pair := List.pairwise_cons.mp ((moved.pairwise_iff fun once => Once.symm once).mp pair)
    obtain ⟨n', new, less, count, keeps⟩ :=
      completed (rest := { m.wave g i with lgkm := before ++ after }) rfl
        (moved.symm.subset List.mem_cons_self)
        (fun old h => moved.symm.subset (List.mem_cons_of_mem _ h)) pair.1 new less
    refine ⟨n', new, less, fun h j => ⟨fun same => (by cases same), fun _ => count h j⟩,
      fun h byte mixed _ settled => keeps h byte mixed (settled.imp_right ?_)⟩
    rintro ⟨j, op', ⟨same, found, first, rfl⟩, stores⟩
    cases same
    cases here.symm.trans first
    exact ⟨rfl, stores⟩
  | flat g i position =>
    obtain ⟨before, op, after, result, rfl, split, allowed, rfl⟩ := acts
    have here : (m.wave g i).flat[before.length]? = some op := by rw [split]; simp
    obtain ⟨n', new, less⟩ := inv.complete V (g := g) (i := i) (op := op)
      (rest := { m.wave g i with flat := before ++ after })
      (before := (m.wave g i).vm ++ (m.wave g i).lgkm ++ before) (after := after)
      (by simp [Wave.outstanding, split]) (by simp [Wave.outstanding]) (.inr ⟨_, List.append_assoc ..⟩)
      (List.suffix_refl _) (fun _ tracks => tracks.completeFlat split) allowed
      rfl rfl rfl (settles.stores g i op ⟨rfl, op, here, rfl⟩)
    have pair := pair g i
    have moved : (m.wave g i).outstanding.Perm
        (op :: Wave.outstanding { m.wave g i with flat := before ++ after }) := by
      simp only [Wave.outstanding, split, ← List.append_assoc]
      exact List.perm_middle
    have pair := List.pairwise_cons.mp ((moved.pairwise_iff fun once => Once.symm once).mp pair)
    obtain ⟨n', new, less, count, keeps⟩ :=
      completed (rest := { m.wave g i with flat := before ++ after }) rfl
        (moved.symm.subset List.mem_cons_self)
        (fun old h => moved.symm.subset (List.mem_cons_of_mem _ h)) pair.1 new less
    refine ⟨n', new, less, fun h j => ⟨fun same => (by cases same), fun _ => count h j⟩,
      fun h byte mixed _ settled => keeps h byte mixed (settled.imp_right ?_)⟩
    rintro ⟨j, op', ⟨same, found, first, rfl⟩, stores⟩
    cases same
    cases here.symm.trans first
    exact ⟨rfl, stores⟩
  | barrier g =>
    obtain ⟨waiting, stopped, rfl⟩ := acts
    obtain ⟨first, waits⟩ := id waiting
    have at_barrier : ∀ i, (m.wave g i).status = .barrier →
        n g i < path.length g i ∧
        (∀ op ∈ (path.point g i (n g i)).carried, P.Carries C g i (interval g)
          ((path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm) op) ∧
        path.point g i (n g i + 1) = { path.point g i (n g i) with
          pc := (m.wave g i).pc, interval := interval g + 1
          recent := (path.point g i (n g i)).carried, finished := false } := fun i waiting => by
      have := (inv.wave g i).status
      rwa [waiting] at this
    have ended : ∀ i, (m.wave g i).status ≠ .barrier → (m.wave g i).status = .done ∧
        n g i = path.length g i ∧ (m.wave g i).outstanding = [] := fun i other => by
      have status := (inv.wave g i).status
      cases h : (m.wave g i).status with
      | running => exact absurd h (stopped i)
      | barrier => exact absurd h other
      | done => rw [h] at status; exact ⟨rfl, status⟩
    -- An LDS operation that is still outstanding crosses the barrier.
    have crosses : ∀ i, ∀ op ∈ (m.wave g i).outstanding, op.usesLds = true →
        op ∈ (path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm ∧
          P.Carries C g i (interval g)
            ((path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm) op := by
      intro i op member lds
      have waiting : (m.wave g i).status = .barrier := by
        by_contra other
        rw [(ended i other).2.2] at member
        simp at member
      have w := inv.wave g i
      have member := (subset_outstanding w.vm w.lgkm.sub).subset member
      exact ⟨member, (at_barrier i waiting).2.1 op (Point.mem_carried.mpr ⟨member, lds⟩)⟩
    -- Every LDS byte that changes in this interval has landed or has its store outstanding.
    have landed : ∀ byte, m.lds g byte = P.ldsAt g (interval g + 1) byte ∨
        ∃ i, ∃ op ∈ (m.wave g i).outstanding, op.StoresAt .lds byte := by
      intro byte
      by_cases sole : C.joint g (interval g) byte = none
      swap
      · exact .inl (settles.opens g rfl byte sole)
      rcases V.lds_covered g (interval g) (inv.barrier_interval V waits) byte with
        same | ⟨i, k, bound, before, after, op, member, stores⟩
      · exact (inv.lds g byte sole).imp_left (·.elim (·.trans same.symm) id)
      · have here := inv.last_point V waiting stopped bound before after
        subst here
        rcases (inv.wave g i).landed .lds (.inr before) op member with h | h
        · exact .inr ⟨i, op, h, stores⟩
        · obtain ⟨entry, stored, low, high⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
          exact .inl ((h entry stored byte low high).resolve_right fun agreed =>
            C.not_single (space := .lds) (P := P) agreed sole).2.1
    -- A store that is outstanding belongs to one wave before and after the barrier.
    have owner : ∀ {i op byte}, op ∈ (m.wave g i).outstanding → op.StoresAt .lds byte →
        P.Owned g i (interval g + 1) .lds byte := by
      rintro i op byte member stores
      obtain ⟨entry, stored, low, high⟩ := (Pending.storesAt_puts P.globalEnd).mp stores
      have := ((crosses i op member stores.usesLds).2.stores
        entry stored (byte - entry.1) (by omega)).1
      rwa [Nat.add_sub_cancel' low] at this
    refine ⟨Function.update n g fun i =>
      if (m.wave g i).status = .barrier then n g i + 1 else n g i,
      ⟨fun h i => ?_, inv.global, fun h byte => ?_, inv.stale, (inv.coherent.of_same rfl rfl), fun byte h j owner => ?_,
        fun word kind aligned sum => ?_⟩, ?_,
      fun h j =>
      ⟨fun same => (by cases same), fun _ => ?_⟩, fun h byte _ other settled => ?_⟩
    rotate_right
    · have group : h ≠ g := fun same => other (by rw [same])
      obtain ⟨j, done⟩ := settled.resolve_right fun ⟨_, _, never, _⟩ => never
      refine ⟨j, ?_⟩
      rw [Machine.openBarrier_other _ group, Function.update_of_ne group]
      exact done
    all_goals try dsimp only [Machine.Agent.opens]
    · by_cases group : h = g
      · subst group
        rw [Machine.openBarrier_self]
        simp only [Function.update_self]
        have w := inv.wave h i
        by_cases waiting : (m.wave h i).status = .barrier
        · simp only [waiting, ↓reduceIte]
          obtain ⟨small, carries, next⟩ := at_barrier i waiting
          have valid := V.pointValid h i _ w.bound
          have sub := subset_outstanding w.vm w.lgkm.sub
          have here := w.interval_eq (by simp [waiting])
          -- A load that crosses the barrier returns the same value before and after.
          have crossed : ∀ op ∈ (m.wave h i).outstanding, op.isAtomic = false → ∀ entry ∈ op.reads, ∀ k < op.size,
              P.Fixed C h i (interval h + 1) (m.memory h) (m.old h) (path.point h i (n h i)).carried
                  op entry.1 (entry.2 + k) ∧
                P.seen h i (interval h + 1) (path.point h i (n h i)).carried entry.1
                    (entry.2 + k) =
                  P.seen h i (interval h) (path.point h i (n h i)).recent entry.1
                    (entry.2 + k) := by
            rintro op member plain ⟨space, address⟩ read k bound
            obtain ⟨single, fixed⟩ := w.reads op member plain _ read k bound
            obtain rfl := Pending.reads_space read
            cases lds : op.space with
            | global =>
              simp only [lds] at single fixed ⊢
              rcases fixed with planned | ⟨never, -⟩
              · refine ⟨⟨single, .inl (planned.imp_right ?_)⟩, rfl⟩
                exact fun ⟨vector, owned, current, cached, _⟩ =>
                  ⟨vector, owned, current, cached, fun lds => by cases lds⟩
              · cases never
            | lds =>
              simp only [lds] at single fixed ⊢
              obtain ⟨-, carry⟩ := crosses i op member (Pending.usesLds_space lds)
              -- The wave has one value for the byte at the end of the interval.
              have before : P.seen h i (interval h) (path.point h i (n h i)).recent .lds
                  (address + k) = P.ldsAt h (interval h + 1) (address + k) := by
                rcases fixed with planned | ⟨-, waits⟩
                · exact planned.seen
                · rw [waits.seen, ← waits.2.2.2.1]
                  rcases landed (address + k) with landed | ⟨j, store, out, stores⟩
                  · exact landed
                  · obtain ⟨inside, owned⟩ := inv.lds_store V out single stores
                    obtain rfl : j = i := Option.some.inj (owned.symm.trans waits.1)
                    exact absurd stores (waits.2.2.2.2 store inside)
              have sole : C.joint h (interval h + 1) (address + k) = none := by
                have inside : op ∈ (path.point h i (n h i + 1)).recent := by
                  rw [next]
                  exact Point.mem_carried.mpr ⟨sub.subset member, Pending.usesLds_space lds⟩
                have := V.joint_unread h i _ small op inside (address + k)
                  ⟨(op.space, address), read, lds, by simp, by simp; omega⟩
                rwa [next] at this
              rw [before]
              rcases carry.reads _ read lds k bound with ⟨free, same⟩ | ⟨owned, handed, single', silent⟩
              · have planned : P.Planned h i (interval h + 1) (m.memory h) (m.old h)
                    (path.point h i (n h i)).carried op .lds (address + k) := .inl ⟨free, same⟩
                exact ⟨⟨sole, .inl planned⟩, planned.seen.trans same⟩
              · have waits : P.Waits C h i (interval h + 1) (m.memory h)
                    (path.point h i (n h i)).carried (address + k) := by
                  refine ⟨owned, handed, single', ?_, fun store inside =>
                    silent store (Point.mem_carried.mp inside).1⟩
                  rcases landed (address + k) with landed | ⟨j, store, out, stores⟩
                  · exact landed
                  · obtain rfl : j = i := Option.some.inj ((owner out stores).symm.trans owned)
                    exact absurd stores (silent store (sub.subset out))
                exact ⟨⟨sole, .inr ⟨rfl, waits⟩⟩, waits.seen⟩
          refine { bound := small, interval_le := ?_, interval_eq := ?_, vm := ?_, lgkm := ?_
                   regs := ?_, landed := ?_, reads := ?_, own := fun op member _ byte read mixed owned =>
                     ?_
                   status := ?_ } <;> try simp only [next]
          · exact Nat.le_refl _
          · exact fun _ => trivial
          · exact w.vm
          · exact { w.lgkm with }
          · refine (setAll_flatMap_congr (fun op member r => ?_) _).trans w.regs
            cases atomic : op.isAtomic with
            | false =>
              simp only [sees_plain atomic]
              exact Pending.regWrites_congr _ _ _
                (fun entry read k bound => (crossed op member atomic entry read k bound).2) r
            | true => rw [(w.holds V member).sees_across atomic]
          · intro space _ op member
            cases space with
            | global => exact w.landed .global (.inl rfl) op member
            | lds =>
              obtain ⟨inside, lds⟩ := Point.mem_carried.mp member
              refine (w.landed .lds (.inr here) op (valid.recent op inside lds)).imp_right ?_
              intro landed entry stored byte low high
              have stores : op.StoresAt .lds byte :=
                (Pending.storesAt_puts _).mpr ⟨entry, stored, low, high⟩
              have sole : C.joint h (interval h) byte = none := here ▸ V.joint_lands h i _ small
                (by rw [next, here]; exact Nat.succ_ne_self _) op member byte stores
              obtain ⟨-, now, -⟩ := (landed entry stored byte low high).resolve_right fun agreed =>
                C.not_single (space := .lds) (P := P) agreed sole
              have keeps := (carries op member).stores entry stored (byte - entry.1) (by omega)
              rw [Nat.add_sub_cancel' low] at keeps
              refine .inl ⟨V.owned_sole keeps.1, ?_, fun _ never => never.elim⟩
              rcases (valid.ops op inside).stores .lds entry stored with own | ⟨global, -⟩ |
                ⟨-, mixes⟩ | ⟨-, -, joins⟩
              · have own := (own (byte - entry.1) (by omega)).2
                rw [Nat.add_sub_cancel' low, here] at own
                exact now.trans (own.trans keeps.2.symm)
              · cases global
              · have mixed := (mixes (byte - entry.1) (by omega)).2
                rw [Nat.add_sub_cancel' low, here] at mixed
                have apart := V.mixed_lands h i _ small
                  (by rw [next, here]; exact Nat.succ_ne_self _)
                exact absurd mixed (here ▸ (apart op member byte stores).1)
              · rw [here] at joins
                exact absurd sole (joins.joint low high)
          · exact fun op member plain entry read k bound =>
              (crossed op member plain entry read k bound).1
          · obtain ⟨entry, inside, lds, low, high⟩ := read
            obtain ⟨-, carry⟩ := crosses i op member
              (Pending.usesLds_space ((Pending.reads_space inside).symm.trans lds))
            have reads := carry.reads entry inside lds (byte - entry.2) (by omega)
            rw [Nat.add_sub_cancel' low] at reads
            rcases reads with ⟨free, -⟩ | ⟨-, -, -, silent⟩
            · exact absurd (owned.symm.trans free) (Option.some_ne_none _)
            · exact .inr fun store inside => silent store (Point.mem_carried.mp inside).1
          · simp
        · obtain ⟨done, last, idle⟩ := ended i waiting
          rw [ite_eq_right waiting, ite_eq_right waiting]
          have none_out : ∀ {α : Type} (f : Pending → List α),
              (m.wave h i).outstanding.flatMap f = [] := by intro _ f; rw [idle]; rfl
          refine { w with
            interval_le := Nat.le_succ_of_le w.interval_le
            interval_eq := fun alive => absurd done alive
            regs := ?_, landed := ?_, reads := ?_
            own := fun op member => by rw [idle] at member; simp at member
            status := ?_ }
          · have := w.regs
            rwa [none_out] at this ⊢
          · intro space here op member
            cases space with
            | global => exact w.landed .global (.inl rfl) op member
            | lds =>
              have := w.interval_le
              rcases here with other | here
              · cases other
              · omega
          · intro op member
            rw [idle] at member
            simp at member
          · rw [done]; exact ⟨last, idle⟩
      · rw [Machine.openBarrier_other _ group]
        simp only [Function.update_of_ne group]
        exact inv.wave h i
    · intro sole
      by_cases group : h = g
      · subst group
        simp only [Function.update_self]
        refine (landed byte).imp .inl fun ⟨i, op, member, stores⟩ => ⟨i, op, ?_, stores⟩
        rw [Machine.openBarrier_self]
        split <;> exact member
      · simp only [Function.update_of_ne group] at sole
        simp only [Function.update_of_ne group, Machine.openBarrier_other _ group]
        exact inv.lds h byte sole
    · have old := inv.solo byte h j owner
      by_cases group : h = g
      swap
      · rw [Function.update_of_ne group]
        refine ⟨?_, ?_, old.silent⟩ <;> rw [Machine.openBarrier_other _ group]
        · exact old.waits
        · exact old.lands
      subst group
      have out : ((m.openBarrier h).wave h j).outstanding = (m.wave h j).outstanding := by
        rw [Machine.openBarrier_self]; split <;> rfl
      have issued : (path.point h j (if (m.wave h j).status = .barrier then n h j + 1
          else n h j)).issued = (path.point h j (n h j)).issued := by
        split
        · rename_i waiting; rw [(at_barrier j waiting).2.2]
        · rfl
      rw [Function.update_self]
      exact ⟨by rw [out]; exact old.waits, by rw [out, issued]; exact old.lands,
        by rw [issued]; exact old.silent⟩
    · refine Eq.trans ?_ (inv.sum word kind aligned sum)
      congr 1
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases group : h = g
      · subst group
        simp only [left, Machine.openBarrier_self, Function.update_self]
        split
        · rename_i waiting
          rw [(at_barrier j waiting).2.2]
          rfl
        · rfl
      · simp only [left, Machine.openBarrier_other _ group, Function.update_of_ne group]
    · have weights : ∀ i, weight path g i (if (m.wave g i).status = .barrier then n g i + 1 else
            n g i) ((m.openBarrier g).wave g i) ≤ weight path g i (n g i) (m.wave g i) ∧
          ((m.wave g i).status = .barrier →
            weight path g i (if (m.wave g i).status = .barrier then n g i + 1 else n g i)
              ((m.openBarrier g).wave g i) < weight path g i (n g i) (m.wave g i)) := by
        intro i
        rw [Machine.openBarrier_self]
        by_cases waiting : (m.wave g i).status = .barrier
        · have := (at_barrier i waiting).1
          simp only [waiting, ↓reduceIte, weight, Wave.outstanding]
          simp
          omega
        · simp [waiting]
      refine Finset.sum_lt_sum (fun h _ => ?_) ⟨g, Finset.mem_univ _, ?_⟩
      · by_cases group : h = g
        · subst group
          simp only [Function.update_self]
          exact Finset.sum_le_sum fun i _ => (weights i).1
        · simp only [Function.update_of_ne group, Machine.openBarrier_other _ group]
          exact Nat.le_refl _
      · simp only [Function.update_self]
        exact Finset.sum_lt_sum (fun i _ => (weights i).1)
          ⟨first, Finset.mem_univ _, (weights first).2 waits⟩
    · by_cases group : h = g
      · subst group
        rw [Machine.openBarrier_self]
        by_cases waiting : (m.wave h j).status = .barrier <;> simp [passed, waiting]
      · rw [Machine.openBarrier_other _ group]
        simp [group]

/-- Without mixed bytes every LDS store leaves the planned value outside of joint words. -/
theorem Inv.settles [Fintype Group] {interval n} {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (inv : Inv P C path interval n m)
    (acts : agent.Acts program m m')
    (single : ∀ g i op, agent.Completes m g i (· = op) → ∀ byte, op.StoresAt .lds byte →
      ¬C.mixed g (interval g) byte)
    (opens : ∀ g, agent = .barrier g → ∀ byte, C.joint g (interval g) byte ≠ none →
      m.lds g byte = P.ldsAt g (interval g + 1) byte) : Settles P C.joint interval m m' agent := by
  refine ⟨fun g i op completes byte stores sole => ?_, opens⟩
  obtain ⟨member, result, allowed, lands⟩ := acts.completes completes
  have holds := (inv.wave g i).holds V member
  rw [lands]
  exact holds.leaves (inv.lands V member allowed .lds) _ (single g i op completes byte stores) sole stores

variable (single : ∀ g interval byte, ¬C.mixed g interval byte)
  (sole : ∀ g interval byte, C.joint g interval byte = none)
include single sole

/-- A step of the machine keeps the invariant, and only issuing passes an instruction. -/
theorem Inv.act [Fintype Group] {interval n} {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (inv : Inv P C path interval n m)
    (acts : agent.Acts program m m') :
    ∃ interval' n', Inv P C path interval' n' m' ∧ total path n' m' < total path n m ∧
      ∀ h j, (agent = .issue h j →
          passed (n' h j) (m'.wave h j) = passed (n h j) (m.wave h j) + 1) ∧
        (agent ≠ .issue h j → passed (n' h j) (m'.wave h j) = passed (n h j) (m.wave h j)) := by
  obtain ⟨n', new, less, count, -⟩ :=
    inv.follow V acts (inv.settles V acts (fun _ _ _ _ _ _ => single _ _ _)
      fun _ _ _ joint => (joint (sole _ _ _)).elim)
  exact ⟨_, n', new, less, count⟩

theorem Inv.step [Fintype Group] {interval n} {m m' : Machine Group waves}
    (inv : Inv P C path interval n m) (step : m.Step program m') :
    ∃ interval' n', Inv P C path interval' n' m' ∧ total path n' m' < total path n m := by
  obtain ⟨agent, acts⟩ := (Machine.agent_expected _ _ _ _ _).mp step
  obtain ⟨interval', n', inv, less, -⟩ := inv.act V single sole acts
  exact ⟨interval', n', inv, less⟩

theorem Inv.reachable [Fintype Group] {m : Machine Group waves}
    (reachable : Machine.Reachable program start m) : ∃ interval n, Inv P C path interval n m := by
  induction reachable with
  | start => exact ⟨_, _, Inv.initial V⟩
  | step _ step ih =>
    obtain ⟨_, _, inv⟩ := ih
    obtain ⟨_, _, inv, -⟩ := inv.step V single sole step
    exact ⟨_, _, inv⟩

end Steps

end Plan

end AMDGPU
