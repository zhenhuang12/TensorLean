import AMDGPU.Lowering.Instr.AsyncCopy
import AMDGPU.Reconstruct.PipelineCopySpec
import AMDGPU.Reconstruct.PipelineWork

/-! Proofs of the statements in `PipelineCopySpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### Work that waits for each operation at once -/

/-- What an operation may do while the registers satisfy `holds`. -/
structure Harmless (waves : Nat) (C : Counters Group) (g : Group) (uses : Space → Nat → Use → Prop) (holds : Regs → Prop) (op : Pending) :
    Prop where
  spared : C.Spared g op
  uses : ∀ space byte, (op.WritesAt space byte → uses space byte (.of op .write)) ∧ (op.ReadsAt space byte → uses space byte (.of op .read))
  lands : ∀ (m : Machine Group waves) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result → holds rest.regs →
    holds ((m.complete g i op rest result).wave g i).regs

/-- One instruction, from `before` to `after`. A memory operation has its wait right behind it. -/
inductive Advances (waves : Nat) (C : Counters Group) (g : Group) (uses : Space → Nat → Use → Prop) (code : List (Instr × Nat)) (n : Nat)
    (instr : Instr) (before after : Regs → Prop) : Prop
  | regs (step : ∀ r, before r → ∃ writes, (∀ next, instr.effect r next = .regs writes next) ∧ after (r.setAll writes))
  | wait (here : instr = waitAll) (step : ∀ r, before r → after r)
  | memory {size : Nat} (next : code[n + 1]? = some (waitAll, size)) (step : ∀ r, before r → after r ∧ ∃ queue op,
      (∀ next, instr.effect r next = .memory queue op) ∧ op.spills = [] ∧ Harmless waves C g uses after op)

/-- The wave before instruction `n`, in the work that `holds` describes. -/
structure Inside (waves : Nat) (C : Counters Group) (g : Group) (uses : Space → Nat → Use → Prop) (code : List (Instr × Nat))
    (holds : Nat → Nat → Regs → Prop) (t n : Nat) (w : Wave) : Prop where
  running : w.status = .running
  state : holds t n w.regs
  idle : w.outstanding = [] ∨ ∃ size op, code[n]? = some (waitAll, size) ∧ w.outstanding = [op] ∧ Harmless waves C g uses (holds t n) op

theorem serial_of_steps {C : Counters Group} {g : Group} {uses : Space → Nat → Use → Prop} {code : List (Instr × Nat)}
    {holds : Nat → Nat → Regs → Prop} (positive : ∀ entry ∈ code, 0 < entry.2)
    (enter : ∀ t r, (∃ lane : Fin 64, ∀ other : Fin 64, r.exec[other] = decide (other = lane)) → r.sgpr 0 = BitVec.ofNat 32 t → holds t 0 r)
    (leave : ∀ t r, holds t code.length r →
      (∃ lane : Fin 64, ∀ other : Fin 64, r.exec[other] = decide (other = lane)) ∧ r.sgpr 0 = BitVec.ofNat 32 t)
    (step : ∀ t n entry, code[n]? = some entry → Advances waves C g uses code n entry.1 (holds t n) (holds t (n + 1))) :
    Serial waves C g code uses (Inside waves C g uses code holds) where
  positive := positive
  enter t w between := ⟨between.running, enter t _ between.one between.ticket, .inl between.idle⟩
  leave t w inside := by
    have none : code[code.length]? = none := List.getElem?_eq_none_iff.mpr le_rfl
    obtain ⟨one, ticket⟩ := leave t _ inside.state
    refine ⟨inside.running, ?_, one, ticket⟩
    rcases inside.idle with idle | ⟨_, _, get, -⟩
    · exact idle
    · rw [none] at get; cases get
  running t n w inside := inside.running
  issue t n w w' program entry inside get fetch issue := by
    have isWait : w.outstanding ≠ [] → entry.1 = waitAll := fun busy => by
      rcases inside.idle with idle | ⟨size, op, get', -⟩
      · exact absurd idle busy
      · rw [Option.some.inj (get.symm.trans get')]
    cases step t n entry get with
    | regs moves =>
      obtain ⟨writes, effect, after⟩ := moves _ inside.state
      have idle : w.outstanding = [] := by
        by_contra busy
        have := effect 0
        rw [isWait busy] at this; cases this
      have next := Machine.Issue.regs inside.running fetch (effect _)
      rw [issue_after issue, ← issue_after next]
      exact ⟨⟨inside.running, after, .inl idle⟩, rfl, by exact Nat.le_succ _⟩
    | wait here moves =>
      obtain ⟨idle, rfl⟩ := waitAll_issue (program := program) (size := entry.2) (by rw [fetch, ← here]) issue
      exact ⟨⟨inside.running, moves _ inside.state, .inl idle⟩, rfl, Nat.le_succ _⟩
    | @memory size behind moves =>
      obtain ⟨after, queue, op, effect, calm, harmless⟩ := moves _ inside.state
      have idle : w.outstanding = [] := by
        by_contra busy
        have := effect 0
        rw [isWait busy] at this; cases this
      have next := Machine.Issue.memory inside.running fetch (effect _)
      rw [issue_after issue, ← issue_after next]
      have regs : ({ w.enqueue queue op with pc := w.pc + entry.2 } : Wave).regs = w.regs := Wave.enqueue_regs calm
      have some_ : ({ w.enqueue queue op with pc := w.pc + entry.2 } : Wave).outstanding = [op] := by
        obtain ⟨⟨vm, lgkm⟩, flat⟩ : (w.vm = [] ∧ w.lgkm = []) ∧ w.flat = [] := by simpa [Wave.outstanding, and_assoc] using idle
        cases queue <;> simp [Wave.outstanding, Wave.enqueue, vm, lgkm, flat]
      refine ⟨⟨by cases queue <;> exact inside.running, regs ▸ after, .inr ⟨size, op, behind, some_, harmless⟩⟩, rfl, ?_⟩
      rw [some_]; exact Nat.succ_le_succ (Nat.zero_le _)
  awake t n w program entry inside get fetch := by
    by_cases idle : w.outstanding = []
    · right
      cases step t n entry get with
      | regs moves =>
        obtain ⟨writes, effect, -⟩ := moves _ inside.state
        exact ⟨_, .regs inside.running fetch (effect _)⟩
      | wait here => exact ⟨_, waitAll_passes inside.running (size := entry.2) (by rw [fetch, ← here]) idle⟩
      | memory _ moves =>
        obtain ⟨-, queue, op, effect, -⟩ := moves _ inside.state
        exact ⟨_, .memory inside.running fetch (effect _)⟩
    · exact .inl idle
  complete t n m i before op after rest result inside member left regs status allowed := by
    rcases inside.idle with idle | ⟨size, op', get, one, harmless⟩
    · rw [idle] at member; simp at member
    · rw [one] at member
      obtain ⟨rfl, rfl, rfl⟩ : before = [] ∧ after = [] ∧ op = op' := by
        cases before with
        | nil => cases member; exact ⟨rfl, rfl, rfl⟩
        | cons _ before => cases before <;> cases member
      refine ⟨by rw [complete_wave]; exact status.trans inside.running, harmless.lands m i rest result allowed (regs ▸ inside.state), .inl ?_⟩
      rw [complete_wave]; exact left
  spared t n w inside op member := by
    rcases inside.idle with idle | ⟨_, _, _, one, harmless⟩
    · rw [idle] at member; cases member
    · rw [one, List.mem_singleton] at member; exact member ▸ harmless.spared
  uses t n w inside op member := by
    rcases inside.idle with idle | ⟨_, _, _, one, harmless⟩
    · rw [idle] at member; cases member
    · rw [one, List.mem_singleton] at member; exact member ▸ harmless.uses

/-! ### One copy -/

def All (r : Regs) : Prop := ∀ lane : Fin 64, r.exec[lane] = true

/-- `v8` has the offset of each lane. -/
def Offsets (r : Regs) : Prop := ∀ lane : Fin 64, (r.vgpr 8)[lane] = BitVec.ofNat 32 (4 * lane)

def AimLow (place : Nat) (r : Regs) : Prop := ∀ lane : Fin 64, (r.vgpr 10)[lane] = BitVec.ofNat 32 (place + 4 * lane)

structure Aimed (place : Nat) (r : Regs) : Prop where
  low : AimLow place r
  high : ∀ lane : Fin 64, (r.vgpr 11)[lane] = BitVec.ofNat 32 (place / 2 ^ 32)

/-- The registers before instruction `n` of a copy. -/
def copyState (c : Copy) (t n : Nat) (r : Regs) : Prop :=
  r.sgpr 0 = BitVec.ofNat 32 t ∧ match n with
  | 0 | 13 => ∃ lane : Fin 64, ∀ other : Fin 64, r.exec[other] = decide (other = lane)
  | 1 | 12 => All r
  | 2 => All r ∧ ∀ lane : Fin 64, (r.vgpr 8)[lane] = Ops.mbcntU32B32 false lane (-1) 0
  | 3 => All r ∧ ∀ lane : Fin 64, (r.vgpr 8)[lane] = BitVec.ofNat 32 lane
  | 4 | 8 => All r ∧ Offsets r
  | 5 => All r ∧ Offsets r ∧ AimLow c.first r
  | 6 | 7 => All r ∧ Offsets r ∧ Aimed c.first r
  | 9 => All r ∧ Offsets r ∧ AimLow c.last r
  | 10 | 11 => All r ∧ Aimed c.last r
  | _ => False

/-- What an instruction that writes one VGPR does when all lanes are active. -/
theorem vector_all {instr : Instr} {r : Regs} {dst : Nat} {value : Fin 64 → Word} (all : All r)
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn value)] next) :
    ∃ writes, (∀ next, instr.effect r next = .regs writes next) ∧ (∀ lane : Fin 64, ((r.setAll writes).vgpr dst)[lane] = value lane) ∧
      All (r.setAll writes) ∧ Keeps r (r.setAll writes) [dst] [] := by
  refine ⟨_, effect, fun lane => ?_, fun lane => all lane, fun index outside => ?_, fun _ _ => rfl⟩
  · have on : r.exec[(lane : Nat)] = true := all lane
    simp [Regs.setAll, Regs.set, mergeLanes, on]
  · simp only [List.mem_singleton] at outside
    simp [Regs.setAll, Regs.set, outside]

theorem Offsets.keeps {r r' : Regs} {vregs sregs : List Nat} (h : Offsets r) (keeps : Keeps r r' vregs sregs) (away : 8 ∉ vregs) :
    Offsets r' := fun lane => (congrArg (·[lane]) (keeps.1 8 away)).trans (h lane)

theorem shift_lanes : ∀ lane : Fin 64, VOp2.lshlrev.eval 2 (BitVec.ofNat 32 lane) = BitVec.ofNat 32 (4 * lane) := by decide

/-- The two instructions that set an address. -/
theorem aim_low {r : Regs} (all : All r) (offsets : Offsets r) (place : Nat) :
    ∃ writes, (∀ next, (Instr.vop2 .addU32 10 (.scalar (.lit (BitVec.ofNat 32 place))) (.vgpr 8)).effect r next = .regs writes next) ∧
      All (r.setAll writes) ∧ Offsets (r.setAll writes) ∧ AimLow place (r.setAll writes) ∧ Keeps r (r.setAll writes) [10] [] := by
  obtain ⟨writes, effect, value, all', keeps⟩ := vector_all all
    (instr := .vop2 .addU32 10 (.scalar (.lit (BitVec.ofNat 32 place))) (.vgpr 8)) fun _ => rfl
  refine ⟨writes, effect, all', offsets.keeps keeps (by simp), fun lane => (value lane).trans ?_, keeps⟩
  show BitVec.ofNat 32 place + (r.vgpr 8)[lane] = _
  rw [offsets lane, BitVec.ofNat_add]

theorem aim_high {r : Regs} (all : All r) (place : Nat) :
    ∃ writes, (∀ next, (Instr.vop1 .mov 11 (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32))))).effect r next = .regs writes next) ∧
      All (r.setAll writes) ∧ (∀ lane : Fin 64, ((r.setAll writes).vgpr 11)[lane] = BitVec.ofNat 32 (place / 2 ^ 32)) ∧
      Keeps r (r.setAll writes) [11] [] := by
  obtain ⟨writes, effect, value, all', keeps⟩ := vector_all all
    (instr := .vop1 .mov 11 (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32))))) fun _ => rfl
  exact ⟨writes, effect, all', value, keeps⟩

/-- The addresses of the lanes. -/
theorem Aimed.located {r : Regs} {place : Nat} (aimed : Aimed place r) {space : Space} (reached : Copy.Reached space place) :
    ∃ location queue, r.locate (tileAddress space) = some location ∧ location.queue = some queue ∧ location.space = space ∧
      ∀ lane : Fin 64, (location.address 0)[lane] = some (place + 4 * lane) := by
  obtain ⟨room, low⟩ := reached
  cases space with
  | lds =>
    obtain ⟨location, located, space, queue, address⟩ := lds_place r 10
    refine ⟨location, _, located, queue, space, fun lane => ?_⟩
    rw [address, aimed.low lane, BitVec.toNat_ofNat]
    simp only [ite_true] at low
    congr 1
    omega
  | global =>
    obtain ⟨location, located, space, queue, -⟩ := located_place r 10 _ 0 rfl
    refine ⟨location, _, located, queue, space, fun lane => ?_⟩
    obtain ⟨location', located', -, -, address⟩ := located_place r 10 (place + 4 * lane) lane (by
      rw [show 10 + 1 = 11 from rfl, aimed.high, aimed.low, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
      simp only [reduceCtorEq, ite_false] at low
      omega)
    rwa [Option.some.inj (located.symm.trans located')]

/-- A store or load of the tile touches its bytes only. -/
theorem tile_load {waves : Nat} {r : Regs} {place : Nat} {space : Space} (all : All r) (aimed : Aimed place r)
    (reached : Copy.Reached space place) :
    ∃ queue op, (∀ next, (Instr.load 1 12 (tileAddress space)).effect r next = .memory queue op) ∧ op.spills = [] ∧ op.isAtomic = false ∧
      (∀ space' byte, ¬op.WritesAt space' byte) ∧
      (∀ space' byte, op.ReadsAt space' byte → space' = space ∧ place ≤ byte ∧ byte < place + 256) ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
        Keeps rest.regs ((m.complete g i op rest result).wave g i).regs [12] [] ∧
          ∀ lane : Fin 64, ∀ k < 4, m.Visible g .vector space (place + 4 * lane + k)
            (wordByte (((m.complete g i op rest result).wave g i).regs.vgpr 12)[lane] k) := by
  obtain ⟨location, queue, located, queued, here, address⟩ := aimed.located reached
  obtain ⟨op, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r (tileAddress space) location queue 1 12 0 located queued
  have form : Pending.vload location.space 12 r.exec ((List.range 1).map fun k => location.address (4 * k)) = op := by
    simp only [Instr.effect, located, Location.issue, queued] at effect
    injection effect
  have effect' : ∀ next, (Instr.load 1 12 (tileAddress space)).effect r next = .memory queue op := by
    intro next
    rw [← effect]; simp only [Instr.effect]
  refine ⟨queue, op, effect', by rw [← form]; rfl, by rw [← form]; rfl, fun space' byte => ?_, fun space' byte => ?_, fun m g i rest result allowed => ?_⟩
  · rw [← form]; rintro ⟨entry, member, -⟩; cases member
  · rw [← form]
    rintro ⟨entry, member, same, low, high⟩
    simp only [Pending.reads, List.range_one, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_filterMap, List.mem_finRange, true_and, Nat.mul_zero] at member
    obtain ⟨lane, member⟩ := member
    rw [all lane, ite_eq_left rfl, address lane] at member
    cases member
    have := lane.isLt
    change byte < place + 4 * lane + 4 at high
    exact ⟨same.symm.trans here, by simp only at low; omega, by omega⟩
  · obtain ⟨words, keeps, -⟩ := lands m g i rest result allowed
    refine ⟨keeps, fun lane k small => ?_⟩
    have on : ∀ lane : Fin 64, r.exec[lane] = true := all
    simp only [Nat.lt_one_iff, forall_eq, Nat.mul_zero, Nat.add_zero, address, on, ite_true, here] at words
    exact (words lane).1 k small

theorem tile_store {waves : Nat} {r : Regs} {place : Nat} {space : Space} (aimed : Aimed place r) (reached : Copy.Reached space place) :
    ∃ queue op, (∀ next, (Instr.store 1 12 (tileAddress space)).effect r next = .memory queue op) ∧ op.spills = [] ∧ op.isAtomic = false ∧
      (∀ space' byte, ¬op.ReadsAt space' byte) ∧
      (∀ space' byte, op.WritesAt space' byte → space' = space ∧ place ≤ byte ∧ byte < place + 256) ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        ((m.complete g i op rest result).wave g i).regs = rest.regs := by
  obtain ⟨location, queue, located, queued, here, address⟩ := aimed.located reached
  refine ⟨queue, _, fun next => by simp only [Instr.effect, located, Location.issue, queued]; rfl, rfl, rfl, fun space' byte => ?_,
    fun space' byte => ?_, fun m g i rest result => ?_⟩
  · rintro ⟨entry, member, -⟩; cases member
  · rintro ⟨entry, member, low, high⟩
    simp only [Pending.written, Pending.stores] at member
    split_ifs at member with same
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at member
      obtain ⟨lane, member⟩ := member
      split_ifs at member with on
      · obtain ⟨k, member, found⟩ := List.mem_filterMap.mp member
        obtain rfl : k = 0 := by simpa using member
        rw [Nat.mul_zero, address lane] at found
        cases found
        have := lane.isLt
        change byte < place + 4 * lane + 4 at high
        exact ⟨same.symm.trans here, by simp only at low; omega, by omega⟩
      · cases member
    · cases member
  · rw [complete_wave]; rfl

theorem exec_all (r : Regs) : All (r.setAll (writeS64 execReg (-1))) := by
  intro lane
  rw [exec_get]
  have : (r.setAll (writeS64 execReg (-1))).pair execReg = -1 := by
    simp [Regs.pair, writeS64, Regs.setAll, Regs.set]
  rw [this]; revert lane; decide

theorem exec_one (r : Regs) (other : Fin 64) : (r.setAll (writeS64 execReg 1)).exec[other] = decide (other = 0) := by
  rw [exec_get]
  have : (r.setAll (writeS64 execReg 1)).pair execReg = 1 := by
    simp [Regs.pair, writeS64, Regs.setAll, Regs.set]
  rw [this]; revert other; decide

theorem copy_serial (C : Counters Group) (g : Group) (c : Copy) (fits : c.Fits) (clear : c.Clear C g) :
    Serial waves C g c.code c.uses (Inside waves C g c.uses c.code (copyState c)) := by
  refine serial_of_steps (by simp [Copy.code]) (fun t r one ticket => ⟨ticket, one⟩) (fun t r holds => ⟨holds.2, holds.1⟩) fun t n entry get => ?_
  have length : c.code.length = 13 := rfl
  have small : n < 13 := length ▸ (List.getElem?_eq_some_iff.mp get).1
  interval_cases n <;> cases get
  · exact .regs fun r h => ⟨_, fun _ => rfl, h.1, exec_all r⟩
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, value, all, keeps⟩ := vector_all h.2 (instr := .mbcnt false 8 (.scalar (.lit (-1))) (.scalar (.lit 0))) fun _ => rfl
    exact ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all, value⟩
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, value, all, keeps⟩ := vector_all h.2.1 (instr := .mbcnt true 8 (.scalar (.lit (-1))) (.vgpr 8)) fun _ => rfl
    refine ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all, fun lane => (value lane).trans ?_⟩
    change Ops.mbcntU32B32 true lane (-1) (r.vgpr 8)[lane] = _
    rw [h.2.2 lane]; exact count_below lane
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, value, all, keeps⟩ := vector_all h.2.1 (instr := .vop2 .lshlrev 8 (.scalar (.lit 2)) (.vgpr 8)) fun _ => rfl
    refine ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all, fun lane => (value lane).trans ?_⟩
    change VOp2.lshlrev.eval 2 (r.vgpr 8)[lane] = _
    rw [h.2.2 lane]; exact shift_lanes lane
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, all, offsets, low, keeps⟩ := aim_low h.2.1 h.2.2 c.first
    exact ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all, offsets, low⟩
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, all, high, keeps⟩ := aim_high h.2.1 c.first
    exact ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all, h.2.2.1.keeps keeps (by simp),
      fun lane => (congrArg (·[lane]) (keeps.1 10 (by simp))).trans (h.2.2.2 lane), high⟩
  · refine .memory (size := 1) rfl fun r h => ⟨h, ?_⟩
    obtain ⟨queue, op, effect, calm, plain, writes, reads, lands⟩ := tile_load (Group := Group) (waves := waves) h.2.1 h.2.2.2 fits.1
    refine ⟨queue, op, effect, calm, ⟨fun o _ _ k _ => writes _ _, fun space byte => ⟨fun w => absurd w (writes _ _), fun r => ?_⟩,
      fun m i rest result allowed holds => ?_⟩⟩
    · rw [Use.of, plain]; exact .inl ⟨rfl, reads _ _ r⟩
    · have keeps := (lands m g i rest result allowed).1
      exact ⟨(keeps.2 0 (by simp)).trans holds.1, fun lane => by rw [exec_keeps keeps (by simp)]; exact holds.2.1 lane,
        holds.2.2.1.keeps keeps (by simp), fun lane => (congrArg (·[lane]) (keeps.1 10 (by simp))).trans (holds.2.2.2.low lane),
        fun lane => (congrArg (·[lane]) (keeps.1 11 (by simp))).trans (holds.2.2.2.high lane)⟩
  · exact .wait rfl fun r h => ⟨h.1, h.2.1, h.2.2.1⟩
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, all, offsets, low, keeps⟩ := aim_low h.2.1 h.2.2 c.last
    exact ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all, offsets, low⟩
  · refine .regs fun r h => ?_
    obtain ⟨writes, effect, all, high, keeps⟩ := aim_high h.2.1 c.last
    exact ⟨writes, effect, (keeps.2 0 (by simp)).trans h.1, all,
      fun lane => (congrArg (·[lane]) (keeps.1 10 (by simp))).trans (h.2.2.2 lane), high⟩
  · refine .memory (size := 1) rfl fun r h => ⟨h, ?_⟩
    obtain ⟨queue, op, effect, calm, plain, reads, writes, lands⟩ := tile_store (Group := Group) (waves := waves) h.2.2 fits.2
    refine ⟨queue, op, effect, calm, ⟨fun o known near k less touched => ?_, fun space byte => ⟨fun w => ?_, fun r => absurd r (reads _ _)⟩,
      fun m i rest result _ holds => by rw [lands]; exact holds⟩⟩
    · obtain ⟨same, low, high⟩ := writes _ _ touched
      have := clear o known near same.symm
      omega
    · rw [Use.of, plain]; exact .inr ⟨rfl, writes _ _ w⟩
  · exact .wait rfl fun r h => ⟨h.1, h.2.1⟩
  · exact .regs fun r h => ⟨_, fun _ => rfl, h.1, 0, exec_one r⟩

theorem copies_expected : CopiesExpected := by
  intro Group _ waves C g list all
  induction list with
  | nil =>
    have none := (no_work_expected Group waves C g []).2
    exact ⟨_, { none with uses := fun t n w holds op member => by rw [holds.idle] at member; cases member }⟩
  | cons c list ih =>
    obtain ⟨inside, serial⟩ := ih fun c' member => all c' (.tail _ member)
    obtain ⟨both, joined⟩ := join_expected Group waves C g _ _ _ _ _ _ (copy_serial C g c (all c (.head _)).1 (all c (.head _)).2) serial
    refine ⟨both, { joined with uses := fun t n w holds op member space byte => ?_ }⟩
    have up {use : Use} : c.uses space byte use ∨ copiesUse list space byte use → copiesUse (c :: list) space byte use := by
      rintro (here | ⟨c', member, here⟩)
      · exact ⟨c, .head _, here⟩
      · exact ⟨c', .tail _ member, here⟩
    exact ⟨fun h => up ((joined.uses t n w holds op member space byte).1 h), fun h => up ((joined.uses t n w holds op member space byte).2 h)⟩

/-! ### The words that arrive -/

/-- The instructions before the load. -/
def startCode (place : Nat) : List Instr :=
  [.smov64 execReg (.lit (-1)), .mbcnt false 8 (.scalar (.lit (-1))) (.scalar (.lit 0)),
    .mbcnt true 8 (.scalar (.lit (-1))) (.vgpr 8), .vop2 .lshlrev 8 (.scalar (.lit 2)) (.vgpr 8),
    .vop2 .addU32 10 (.scalar (.lit (BitVec.ofNat 32 place))) (.vgpr 8),
    .vop1 .mov 11 (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32))))]

/-- The instructions between the load and the store. -/
def turnCode (place : Nat) : List Instr :=
  [.vop2 .addU32 10 (.scalar (.lit (BitVec.ofNat 32 place))) (.vgpr 8), .vop1 .mov 11 (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32))))]

theorem code_split (c : Copy) : c.code.map Prod.fst = startCode c.first ++ ([.load 1 12 (tileAddress c.source), waitAll] ++
    (turnCode c.last ++ ([.store 1 12 (tileAddress c.target), waitAll] ++ [.smov64 execReg (.lit 1)]))) := by
  simp only [Copy.code, startCode, turnCode, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

theorem copy_start (r : Regs) (place : Nat) : ∃ r', Run (startCode place) r r' ∧ All r' ∧ Offsets r' ∧ Aimed place r' := by
  obtain ⟨w₁, effect₁, value₁, all₁, -⟩ := vector_all (exec_all r) (instr := .mbcnt false 8 (.scalar (.lit (-1))) (.scalar (.lit 0))) fun _ => rfl
  obtain ⟨w₂, effect₂, value₂, all₂, -⟩ := vector_all all₁ (instr := .mbcnt true 8 (.scalar (.lit (-1))) (.vgpr 8)) fun _ => rfl
  obtain ⟨w₃, effect₃, value₃, all₃, -⟩ := vector_all all₂ (instr := .vop2 .lshlrev 8 (.scalar (.lit 2)) (.vgpr 8)) fun _ => rfl
  have offsets : Offsets _ := fun lane => (value₃ lane).trans (by
    change VOp2.lshlrev.eval 2 (Regs.vgpr _ 8)[lane] = _
    rw [show (Regs.vgpr _ 8)[lane] = BitVec.ofNat 32 lane from (value₂ lane).trans (by
      change Ops.mbcntU32B32 true lane (-1) (Regs.vgpr _ 8)[lane] = _
      rw [value₁ lane]; exact count_below lane)]
    exact shift_lanes lane)
  obtain ⟨w₄, effect₄, all₄, offsets₄, low, -⟩ := aim_low all₃ offsets place
  obtain ⟨w₅, effect₅, all₅, high, keeps⟩ := aim_high all₄ place
  exact ⟨_, .cons (fun _ => rfl) (.cons effect₁ (.cons effect₂ (.cons effect₃ (.cons effect₄ (.cons effect₅ (.nil _)))))), all₅,
    offsets₄.keeps keeps (by simp), fun lane => (congrArg (·[lane]) (keeps.1 10 (by simp))).trans (low lane), high⟩

theorem copy_turn {r : Regs} (all : All r) (offsets : Offsets r) (place : Nat) :
    ∃ r', Run (turnCode place) r r' ∧ All r' ∧ Aimed place r' ∧ r'.vgpr 12 = r.vgpr 12 := by
  obtain ⟨w₃, effect₃, all₃, offsets₃, low₃, keeps₃⟩ := aim_low all offsets place
  obtain ⟨w₄, effect₄, all₄, high₄, keeps₄⟩ := aim_high all₃ place
  exact ⟨_, .cons effect₃ (.cons effect₄ (.nil _)), all₄,
    ⟨fun lane => (congrArg (·[lane]) (keeps₄.1 10 (by simp))).trans (low₃ lane), high₄⟩, (keeps₄.1 12 (by simp)).trans (keeps₃.1 12 (by simp))⟩

attribute [irreducible] startCode turnCode

theorem complete_kept {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave} {result : Completion} (allowed : m.Allows g op result)
    {space : Space} {byte : Nat} (apart : ¬op.WritesAt space byte) : (m.complete g i op rest result).memory g space byte = m.memory g space byte := by
  cases space with
  | global => exact allowed.kept apart
  | lds => exact (congrFun (Function.update_self ..) byte).trans (Pending.land_apart (allowed.order .lds) (m.lds g) apart)

/-- The store of the tile. -/
theorem tile_stored {program : Program} {g : Group} {i : Fin waves} {own : Space → Nat → Prop} {m : Machine Group waves} {place : Nat}
    {space : Space} (all : All (m.wave g i).regs) (aimed : Aimed place (m.wave g i).regs) (reached : Copy.Reached space place)
    (owned : ∀ byte, place ≤ byte → byte < place + 256 → own space byte) :
    Performs program g i own [.store 1 12 (tileAddress space), waitAll] m fun m' => (∀ lane : Fin 64, ∀ k < 4,
      m'.memory g space (place + 4 * lane + k) = wordByte ((m.wave g i).regs.vgpr 12)[lane] k) ∧
      ∀ space' byte, own space' byte → ¬(space' = space ∧ place ≤ byte ∧ byte < place + 256) → m'.memory g space' byte = m.memory g space' byte := by
  obtain ⟨location', queue', located', queued', here', address'⟩ := aimed.located reached
  obtain ⟨stores, effect₅, lands₅⟩ := store_words_expected (Group := Group) (waves := waves) (m.wave g i).regs (tileAddress space) location' queue' 1 12 0
    located' queued' (by
      intro a b _ _ other
      obtain ⟨a, x⟩ := a
      obtain ⟨b, y⟩ := b
      obtain rfl : x = 0 := Subsingleton.elim _ _
      obtain rfl : y = 0 := Subsingleton.elim _ _
      have differ : (a : Nat) ≠ b := fun same => other (by rw [Fin.ext same])
      simp only [Fin.isValue, Fin.val_zero, Nat.mul_zero, address', Option.getD_some]
      omega)
  have effect₅' : ∀ next, (Instr.store 1 12 (tileAddress space)).effect (m.wave g i).regs next = .memory queue' stores := by
    intro next
    rw [← effect₅]; simp only [Instr.effect]
  have calm' : stores.spills = [] := by
    simp only [Instr.effect, located', Location.issue, queued'] at effect₅
    injection effect₅ with _ same
    rw [← same]; rfl
  refine (Performs.memory (queue := queue') (op := stores) effect₅' calm').weaken fun m₄ _ stored => ?_
  obtain ⟨at₂, rest₂, result₂, done₂⟩ := stored
  refine ⟨fun lane k small => ?_, fun space' byte mine away => ?_⟩
  swap
  · obtain ⟨_, op, effect, -, -, -, writes, -⟩ := tile_store (Group := Group) (waves := waves) aimed reached
    obtain rfl : op = stores := by
      have := (effect 0).symm.trans (effect₅' 0)
      injection this
    rw [(done₂.same' _ _ mine).1, complete_kept done₂.allowed fun touched => away (writes _ _ touched)]
    exact (done₂.same _ _ mine).1
  obtain ⟨⟨written, -⟩, -⟩ := lands₅ at₂ g i rest₂ result₂ done₂.allowed
  have value := written (lane, 0) ⟨all lane, by simp [address']⟩ k small
  simp only [Fin.isValue, Fin.val_zero, Nat.mul_zero, address', Option.getD_some, Nat.add_zero, here'] at value
  have := lane.isLt
  rw [(done₂.same' _ _ (owned _ (by omega) (by omega))).1, value]

theorem copied_expected : CopiedExpected := by
  intro Group _ waves program g i own start c fits owned
  obtain ⟨r₁, run₁, all₁, offsets₁, aimed₁⟩ := copy_start (start.wave g i).regs c.first
  rw [code_split]
  refine (Performs.run run₁).append fun m₁ _ after₁ => ?_
  rw [← after₁.regs] at all₁ offsets₁ aimed₁
  obtain ⟨queue, loads, effect, calm, -, silent, -, lands⟩ := tile_load (Group := Group) (waves := waves) all₁ aimed₁ fits.1
  refine (Performs.memory (queue := queue) (op := loads) effect calm).append fun m₂ reach₂ loaded => ?_
  obtain ⟨at₁, rest₁, result₁, done₁⟩ := loaded
  obtain ⟨keeps, words⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
  rw [done₁.regs] at keeps
  rw [← done₁.kept] at keeps words
  have all₂ : All (m₂.wave g i).regs := fun lane => by rw [exec_keeps keeps (by simp)]; exact all₁ lane
  obtain ⟨r₃, run₃, all₃, aimed₃, data⟩ := copy_turn all₂ (offsets₁.keeps keeps (by simp)) c.last
  refine (Performs.run run₃).append fun m₃ reach₃ after₃ => ?_
  rw [← after₃.regs] at all₃ aimed₃ data
  refine (tile_stored all₃ aimed₃ fits.2 owned).append fun m₄ reach₄ stored => ?_
  refine (Performs.run (run_single fun _ => rfl)).weaken fun m₅ reach₅ after₅ => ?_
  refine ⟨fun lane less k small => ?_, fun space byte mine away => ?_⟩
  swap
  · rw [(after₅.same _ _ mine).1, stored.2 _ _ mine away, (after₃.same _ _ mine).1, (done₁.same' _ _ mine).1, complete_kept done₁.allowed (silent _ _),
      (done₁.same _ _ mine).1, (after₁.same _ _ mine).1]
  refine ⟨at₁, after₁.reached.trans done₁.before,
    (Machine.Reachable.start.step done₁.lands).trans (done₁.after.trans (reach₃.trans (reach₄.trans reach₅))), ?_⟩
  have value := stored.1 ⟨lane, less⟩ k small
  rw [data] at value
  rw [(after₅.same _ _ (owned (c.last + 4 * lane + k) (by omega) (by omega))).1, value]
  exact words ⟨lane, less⟩ k small

end AMDGPU.Pipeline
