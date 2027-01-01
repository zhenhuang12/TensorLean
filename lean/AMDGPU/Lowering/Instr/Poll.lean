import AMDGPU.Lowering.Instr.Groups
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Lowering.Instr.Phase
import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.SharedPollSpec
import AMDGPU.Lowering.Instr.Sync

/-! Proofs for arrivals at a counter and for waiting on it. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### One lane -/

theorem only_lane : ∀ lane : Fin 64, ((List.finRange 64).filter fun other => decide (other = lane)) = [lane] := by
  decide +kernel

/-- The first active lane where only one is active. -/
theorem read_only (r : Regs) (dst src next : Nat) (lane : Fin 64)
    (one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)) :
    (Instr.readfirstlane dst src).effect r next = .regs [.s dst (r.vgpr src)[lane]] next := by
  have on : r.exec[lane] = true := by rw [one, decide_eq_true rfl]
  have first := find_first (List.finRange 64) (fun lane => r.exec[lane]) ⟨lane, List.mem_finRange lane, on⟩
  have same : ((List.finRange 64).find? fun lane => r.exec[lane]).getD 0 = lane := by
    generalize ((List.finRange 64).find? fun lane => r.exec[lane]).getD 0 = found at first
    rw [one] at first
    exact of_decide_eq_true first
  simp only [Instr.effect, same]

/-- The only turn of an atomic operation of one active lane. -/
theorem one_turn (r : Regs) (lane : Fin 64) (address : Lanes (Option Nat)) (place : Nat)
    (one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)) (here : address[lane] = some place)
    (order : List (Fin 64))
    (perm : order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && address[lane].isSome)) :
    order = [lane] := by
  have single : ((List.finRange 64).filter fun lane => r.exec[lane] && address[lane].isSome) = [lane] := by
    have same : (fun other : Fin 64 => r.exec[other] && address[other].isSome) = fun other => decide (other = lane) := by
      funext other
      rw [one]
      by_cases equal : other = lane
      · rw [equal, here, Option.isSome_some, Bool.and_true]
      · rw [decide_eq_false equal, Bool.false_and]
    rw [same]
    exact only_lane lane
  rw [single] at perm
  exact List.perm_singleton.mp perm

theorem located_place (r : Regs) (addr place : Nat) (lane : Fin 64)
    (word : ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).toNat = place) :
    ∃ location, r.locate (.global addr 0) = some location ∧ location.space = .global ∧ location.queue = some .vm ∧
      (location.address 0)[lane] = some place := by
  obtain ⟨location, located, space, queue, address⟩ := (locate_expected r addr 0 0 0 0 lane).2.1
  refine ⟨location, located, space, queue, address.trans ?_⟩
  have := ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).isLt
  rw [word] at this ⊢
  congr 1
  omega

theorem word_place (space : Space) (r : Regs) (addr : Nat) : ∃ location queue, r.locate (wordAddress space addr) = some location ∧
    location.space = space ∧ location.queue = some queue ∧
    ∀ lane : Fin 64, (location.address 0)[lane] = some (wordPlace space r addr lane) := by
  cases space with
  | lds =>
    obtain ⟨location, found, space, queue, address⟩ := lds_place r addr
    exact ⟨location, _, found, space, queue, address⟩
  | global =>
    obtain ⟨location, found, space, queue, -⟩ := located_place r addr _ 0 rfl
    refine ⟨location, _, found, space, queue, fun lane => ?_⟩
    obtain ⟨other, found', -, -, address⟩ := located_place r addr _ lane rfl
    rw [Option.some.inj (found.symm.trans found')]
    exact address

omit [DecidableEq Group] in
/-- An atomic operation of one lane writes one word. -/
theorem current_word {r : Regs} {lane : Fin 64} {location : Location} {place : Nat} {pending : Pending} {m : Machine Group waves}
    (single : ∀ other : Fin 64, r.exec[other] = decide (other = lane)) (address : (location.address 0)[lane] = some place)
    (writes : ∀ space byte, pending.WritesAt space byte → space = location.space ∧ ∃ lane : Fin 64, r.exec[lane] = true ∧
      ∃ place, (location.address 0)[lane] = some place ∧ place ≤ byte ∧ byte < place + 4)
    {g : Group} (current : ∀ byte, place ≤ byte → byte < place + 4 → m.Current g byte) :
    ∀ byte, pending.WritesAt .global byte → m.Current g byte := by
  intro byte write
  obtain ⟨-, other, on, place', found, low, high⟩ := writes _ _ write
  rw [single, decide_eq_true_eq] at on
  rw [on, address] at found
  cases found
  exact current byte low high

theorem arrive_expected : ArriveExpected Group waves := by
  intro r one addr place next lane single value word
  obtain ⟨location, located, space, queue, address⟩ := located_place r addr place lane word
  obtain ⟨op, effect, writes, lands⟩ := atom_row_settled (Group := Group) (waves := waves) r (.global addr 0) location .vm
    .add none one 0 next located queue
  refine ⟨op, effect, fun m g i rest result allowed current => ?_⟩
  obtain ⟨order, perm, memory, other, groups, -, keeps⟩ := lands m g i rest result allowed
    (current_word single address writes current)
  rw [one_turn r lane _ place single address order perm, space] at memory
  have written : (m.complete g i op rest result).global =
      m.global.write place (m.global.read place + 1) := by
    refine memory.trans ?_
    simp only [List.foldl_cons, List.foldl_nil, atomTurn, address, value]
    rfl
  refine ⟨?_, fun byte away => ?_, ?_, ?_⟩
  · have back : (m.global.write place (m.global.read place + 1)).read place = m.global.read place + 1 :=
      read_bytes _ _ _ fun k small => by
        rw [Memory.write, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    rw [counter, written, back, BitVec.toNat_add]
    rfl
  · rw [written, Memory.write, ite_eq_right (by omega)]
  · funext h
    by_cases same : h = g
    · have := other .lds (by rw [space]; decide)
      rw [same]
      exact this
    · exact groups h same
  · have both := keeps
    simp only [Option.toList_none] at both
    have wave := complete_wave m g i op rest result
    have plain : op.loaded result.views = [] := by
      have pending : op = .rmw .global .add ((List.finRange 64).filterMap fun lane =>
          ((atomicOf r location .add none one 0).address? lane).map (·, (r.vgpr one)[lane])) := by
        have same := effect
        simp only [Instr.effect, located, Location.issue, queue, Effect.memory.injEq, true_and] at same
        rw [← same]
        simp only [Atomic.pending, AtomicOp.rmw?, space]
        rfl
      rw [pending]
      rfl
    rw [wave, plain]
    rfl

/-! ### Steps of one wave -/

/-- An agent that can step for as long as the wave stays in a place takes it out of there. -/
theorem eventually {program : Program} {run : Nat → Machine Group waves} (fair : Machine.Fair program run)
    (agent : Machine.Agent Group waves) (k : Nat) (here next : Nat → Prop) (start : here k)
    (stay : ∀ n, k ≤ n → here n → here (n + 1) ∨ next (n + 1))
    (enabled : ∀ n, k ≤ n → here n → ∃ m', agent.Acts program (run n) m')
    (acts : ∀ n, k ≤ n → here n → agent.Acts program (run n) (run (n + 1)) → next (n + 1)) :
    ∃ n, k < n ∧ next n := by
  by_contra never
  have remains : ∀ n, k ≤ n → here n := by
    intro n later
    induction n, later using Nat.le_induction with
    | base => exact start
    | succ n later step =>
      exact (stay n later step).resolve_right fun reached => never ⟨n + 1, by omega, reached⟩
  obtain ⟨n, later, act⟩ := fair agent k fun n later => enabled n later (remains n later)
  exact never ⟨n + 1, by omega, acts n later (remains n later) act⟩

/-! ### The loop -/

/-- The fixed data of a wait: the program counters of the turn, its registers, and the registers before. -/
structure PollData where
  program : Program
  top : Nat
  size₀ : Nat
  size₁ : Nat
  size₂ : Nat
  size₃ : Nat
  size₄ : Nat
  size : Nat
  offset : Int
  blank : Nat
  value : Nat
  addr : Nat
  s : Nat
  space : Space
  place : Nat
  bound : SSrc
  test : SCmp
  edge : SSrc
  lane : Fin 64
  first : Regs
  fetch₀ : program top = some (.atomic .add (some value) (wordAddress space addr) blank 0, size₀)
  fetch₁ : program (top + size₀) = some (waitAll, size₁)
  fetch₂ : program (top + size₀ + size₁) = some (.readfirstlane s value, size₂)
  fetch₃ : program (top + size₀ + size₁ + size₂) = some (.sop2 .subU32 s (.reg s) bound, size₃)
  fetch₄ : program (top + size₀ + size₁ + size₂ + size₃) = some (.scmp test (.reg s) edge, size₄)
  fetch₅ : program (top + size₀ + size₁ + size₂ + size₃ + size₄) = some (.cbranch .scc1 offset, size)
  back : ((top + size₀ + size₁ + size₂ + size₃ + size₄ + size : Nat) + offset).toNat = top
  regs : PollRegs blank value addr s bound
  free : edge ≠ .reg s
  one : ∀ other : Fin 64, first.exec[other] = decide (other = lane)
  isZero : (first.vgpr blank)[lane] = 0
  isPlace : wordPlace space first addr lane = place

namespace PollData

variable (d : PollData)

/-- The number to wait for. -/
def limit : Word := d.first.ssrc d.bound

/-- The test of the loop for a counter that was read. -/
def low (word : Word) : Bool := d.test.eval (word - d.limit) (d.first.ssrc d.edge)

/-- A completion puts the counter in the register `value`. -/
def Reads (Group : Type) [DecidableEq Group] (waves : Nat) (op : Pending) : Prop :=
  ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
    (d.space = .global → ∀ byte, d.place ≤ byte → byte < d.place + 4 → m.Settled byte) →
    (((m.complete g i op rest result).wave g i).regs.vgpr d.value)[d.lane] = (m.memory g d.space).read d.place ∧
      Keeps rest.regs ((m.complete g i op rest result).wave g i).regs [d.value] []

/-- The outstanding operations of the wave, which are all in the queue of the memory. -/
def Queue (w : Wave) (ops : List Pending) : Prop :=
  match d.space with
  | .global => w.vm = ops ∧ w.lgkm = [] ∧ w.flat = []
  | .lds => w.vm = [] ∧ w.lgkm = ops ∧ w.flat = []

theorem Queue.unique {d : PollData} {w : Wave} {a b : List Pending} (first : d.Queue w a) (second : d.Queue w b) : a = b := by
  unfold Queue at first second
  cases space : d.space <;> rw [space] at first second
  · exact first.1.symm.trans second.1
  · exact first.2.1.symm.trans second.2.1

theorem Queue.idle {d : PollData} {w : Wave} (queue : d.Queue w []) : w.vm = [] ∧ w.lgkm = [] ∧ w.flat = [] := by
  unfold Queue at queue
  cases space : d.space <;> rw [space] at queue <;> exact queue

theorem queue_idle {w : Wave} (idle : w.vm = [] ∧ w.lgkm = [] ∧ w.flat = []) : d.Queue w [] := by
  unfold Queue
  cases d.space <;> exact idle

/-- The seven places of a turn. `word` is the counter that was read. -/
inductive Phase (Group : Type) [DecidableEq Group] (waves : Nat) (word : Word) (w : Wave) : Nat → Prop where
  | start (pc : w.pc = d.top) (vm : d.Queue w []) : Phase Group waves word w 0
  | issued {op} (pc : w.pc = d.top + d.size₀) (vm : d.Queue w [op]) (reads : d.Reads Group waves op) :
      Phase Group waves word w 1
  | loaded (pc : w.pc = d.top + d.size₀) (vm : d.Queue w []) (value : (w.regs.vgpr d.value)[d.lane] = word) :
      Phase Group waves word w 2
  | waited (pc : w.pc = d.top + d.size₀ + d.size₁) (vm : d.Queue w [])
      (value : (w.regs.vgpr d.value)[d.lane] = word) : Phase Group waves word w 3
  | moved (pc : w.pc = d.top + d.size₀ + d.size₁ + d.size₂) (vm : d.Queue w []) (value : w.regs.sgpr d.s = word) :
      Phase Group waves word w 4
  | subtracted (pc : w.pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃) (vm : d.Queue w [])
      (value : w.regs.sgpr d.s = word - d.limit) : Phase Group waves word w 5
  | compared (pc : w.pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃ + d.size₄) (vm : d.Queue w [])
      (value : w.regs.scc = d.low word) : Phase Group waves word w 6

/-- What holds in every phase. -/
structure Common (w : Wave) : Prop where
  running : w.status = .running
  keeps : Keeps d.first w.regs [d.value] [d.s]

theorem Common.exec {d : PollData} {w : Wave} (common : d.Common w) : w.regs.exec = d.first.exec := by
  have := d.regs.2.2.2.1
  exact common.keeps.sameExec (by simpa using this)

theorem reads_of (w : Wave) (common : d.Common w) (next : Nat) : ∃ queue op,
    (Instr.atomic .add (some d.value) (wordAddress d.space d.addr) d.blank 0).effect w.regs next = .memory queue op ∧
      (d.Queue w [] → d.Queue (w.enqueue queue op) [op]) ∧ d.Reads Group waves op := by
  obtain ⟨apart, apartAddr, apartHigh, -, -⟩ := d.regs
  have kept : ∀ index : Nat, d.value ≠ index → w.regs.vgpr index = d.first.vgpr index := fun index away =>
    common.keeps.1 index (by simpa using Ne.symm away)
  have word : wordPlace d.space w.regs d.addr d.lane = d.place := by
    rw [← d.isPlace]
    unfold wordPlace
    cases d.space <;> simp only [kept _ apartHigh, kept _ apartAddr]
  have single : ∀ other : Fin 64, w.regs.exec[other] = decide (other = d.lane) := fun other => by
    rw [common.exec]
    exact d.one other
  obtain ⟨location, queue, located, space, queued, address⟩ := word_place d.space w.regs d.addr
  have address := address d.lane
  rw [word] at address
  obtain ⟨op, effect, writes, lands⟩ := atom_row_settled (Group := Group) (waves := waves) w.regs (wordAddress d.space d.addr) location
    queue .add (some d.value) d.blank 0 next located queued
  refine ⟨queue, op, effect, fun idle => ?_, fun m g i rest result allowed settled => ?_⟩
  · unfold Queue at idle ⊢
    cases same : d.space <;> rw [same] at idle located
    · obtain ⟨other, found, -, vm, -⟩ := located_place w.regs d.addr _ d.lane rfl
      cases (located.symm.trans found)
      cases queued.symm.trans vm
      exact ⟨by simp [Wave.enqueue, idle.1], idle.2.1, idle.2.2⟩
    · obtain ⟨other, found, -, lgkm, -⟩ := lds_place w.regs d.addr
      cases (located.symm.trans found)
      cases queued.symm.trans lgkm
      exact ⟨idle.1, by simp [Wave.enqueue, idle.2.1], idle.2.2⟩
  obtain ⟨order, perm, -, -, -, values, keeps⟩ := lands m g i rest result allowed fun byte write =>
    current_word single address writes (fun byte low high => (settled (space.symm.trans (writes _ _ write).1.symm) byte low high).current g) byte write
  refine ⟨?_, keeps⟩
  have on : w.regs.exec[d.lane] = true := by rw [single, decide_eq_true rfl]
  rw [values d.value rfl d.lane, on, ite_eq_left rfl, address,
    one_turn w.regs d.lane _ d.place single address order perm, space]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true, List.takeWhile_cons_of_neg,
    List.foldl_nil]

/-- An issue from each phase but the second leads to the next one, or out of the loop. -/
theorem issue_next {word : Word} {w w' : Wave} {phase : Nat} (common : d.Common w)
    (at_ : d.Phase Group waves word w phase) (issue : Machine.Issue d.program w w') :
    d.Common w' ∧ phase ≠ 1 ∧ ((phase < 6 ∧ d.Phase Group waves word w' (phase + 1)) ∨
      (phase = 6 ∧ if d.low word then d.Phase Group waves word w' 0
        else w'.pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃ + d.size₄ + d.size ∧ d.Queue w' [])) := by
  -- The instruction decides the constructor of the issue.
  have fetched : ∀ {instr size}, d.program w.pc = some (instr, size) →
      (∀ writes pc, instr.effect w.regs (w.pc + size) = .regs writes pc →
        w' = { w with regs := w.regs.setAll writes, pc := pc }) ∧
      (∀ queue op, instr.effect w.regs (w.pc + size) = .memory queue op →
        w' = { w.enqueue queue op with pc := w.pc + size }) ∧
      (∀ vm lgkm, instr.effect w.regs (w.pc + size) = .wait vm lgkm →
        w.waited vm lgkm ∧ w' = { w with pc := w.pc + size }) := by
    intro instr size fetch
    cases issue with
    | regs _ fetch' effect | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      simp_all
  cases at_ with
  | start pc vm =>
    obtain ⟨queue, op, effect, queued, reads⟩ := d.reads_of (Group := Group) (waves := waves) w common (w.pc + d.size₀)
    have := (fetched (pc ▸ d.fetch₀)).2.1 _ _ effect
    subst this
    have regs : ({ w.enqueue queue op with pc := w.pc + d.size₀ } : Wave).regs = w.regs :=
      Wave.enqueue_regs (Instr.atomic_calm effect)
    exact ⟨⟨by cases queue <;> exact common.running, regs ▸ common.keeps⟩, by decide, .inl ⟨by decide,
      .issued (op := op) (by simp only [pc]) (queued vm) reads⟩⟩
  | @issued op pc vm reads =>
    have waited := ((fetched (pc ▸ d.fetch₁)).2.2 _ _ rfl).1
    have first := waited.1 0 rfl
    have second := waited.2.1 0 rfl
    unfold Queue at vm
    cases space : d.space <;> rw [space] at vm
    · rw [vm.1] at first
      simp at first
    · rw [vm.2.1] at second
      simp at second
  | loaded pc vm value =>
    have := ((fetched (pc ▸ d.fetch₁)).2.2 _ _ rfl).2
    subst this
    exact ⟨⟨common.running, common.keeps⟩, by decide, .inl ⟨by decide,
      .waited (by simp only [pc]) vm value⟩⟩
  | waited pc vm value =>
    have := (fetched (pc ▸ d.fetch₂)).1 _ _ (read_only w.regs d.s d.value _ d.lane fun other => by
      rw [common.exec]
      exact d.one other)
    subst this
    refine ⟨⟨common.running, ?_⟩, by decide, .inl ⟨by decide, .moved (by simp only [pc]) vm ?_⟩⟩
    · refine ⟨common.keeps.1, fun index outside => ?_⟩
      rw [setAll_cons, setAll_nil, sgpr_set_s, ite_eq_right (by simpa using outside)]
      exact common.keeps.2 index outside
    · rw [setAll_cons, setAll_nil, sgpr_set_s, ite_eq_left rfl]
      exact value
  | moved pc vm value =>
    have := (fetched (pc ▸ d.fetch₃)).1 _ _ rfl
    subst this
    have kept : w.regs.ssrc d.bound = d.limit := by
      unfold limit
      have apart := d.regs.2.2.2.2
      cases same : d.bound with
      | lit => rfl
      | reg index =>
        rw [same] at apart
        exact common.keeps.2 index (by simpa using apart)
    have wrote : ∀ index : Nat, ((w.regs.setAll [.s d.s (w.regs.ssrc (.reg d.s) - w.regs.ssrc d.bound),
        .scc (SOp2.subU32.carry (w.regs.ssrc (.reg d.s)) (w.regs.ssrc d.bound) w.regs.scc)]).sgpr index) =
          if index = d.s then w.regs.sgpr d.s - w.regs.ssrc d.bound else w.regs.sgpr index := fun index => by
      rw [setAll_cons, setAll_cons, setAll_nil]
      exact sgpr_set_s ..
    refine ⟨⟨common.running, common.keeps.1, fun index outside => ?_⟩, by decide,
      .inl ⟨by decide, .subtracted (by simp only [pc]) vm ?_⟩⟩
    · refine (wrote index).trans ?_
      rw [ite_eq_right (by simpa using outside)]
      exact common.keeps.2 index outside
    · refine (wrote d.s).trans ?_
      rw [ite_eq_left rfl, value, kept]
  | subtracted pc vm value =>
    have := (fetched (pc ▸ d.fetch₄)).1 _ _ rfl
    subst this
    refine ⟨⟨common.running, common.keeps⟩, by decide, .inl ⟨by decide, .compared (by simp only [pc]) vm ?_⟩⟩
    have kept : w.regs.ssrc d.edge = d.first.ssrc d.edge := by
      have apart := d.free
      cases same : d.edge with
      | lit => rfl
      | reg index =>
        rw [same] at apart
        exact common.keeps.2 index (by simpa using apart)
    change d.test.eval (w.regs.sgpr d.s) (w.regs.ssrc d.edge) = _
    rw [value, kept]
    rfl
  | compared pc vm value =>
    have := (fetched (pc ▸ d.fetch₅)).1 _ _ rfl
    subst this
    refine ⟨⟨common.running, common.keeps⟩, by decide, .inr ⟨rfl, ?_⟩⟩
    have flag : Cond.scc1.eval w.regs = d.low word := value
    simp only [flag, pc]
    split_ifs with less
    · exact .start d.back vm
    · exact ⟨rfl, vm⟩

/-- An issue is possible in each phase but the second. -/
theorem can_issue {word : Word} {w : Wave} {phase : Nat} (common : d.Common w)
    (at_ : d.Phase Group waves word w phase) (free : phase ≠ 1) : ∃ w', Machine.Issue d.program w w' := by
  cases at_ with
  | start pc vm =>
    obtain ⟨queue, op, effect, -, -⟩ := d.reads_of (Group := Group) (waves := waves) w common (w.pc + d.size₀)
    exact ⟨_, .memory common.running (pc ▸ d.fetch₀) effect⟩
  | issued => exact absurd rfl free
  | loaded pc vm =>
    refine ⟨_, .wait common.running (pc ▸ d.fetch₁) rfl ⟨?_, ?_, fun _ _ => vm.idle.2.2⟩⟩
    · intro count same
      simp [vm.idle.1]
    · intro count same
      simp [vm.idle.2.1]
  | waited pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₂) (read_only w.regs d.s d.value _ d.lane fun other => by
      rw [common.exec]
      exact d.one other)⟩
  | moved pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₃) rfl⟩
  | subtracted pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₄) rfl⟩
  | compared pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₅) rfl⟩

/-! ### The loop in a run of the machine -/

section Run

variable (run : Nat → Machine Group waves) (done : Nat → Prop) (g : Group) (i : Fin waves)

/-- The wave is in a phase of the loop. A value it holds was the counter at a step from `since` on. -/
def In (since n phase : Nat) : Prop :=
  d.Common ((run n).wave g i) ∧ ∃ word, d.Phase Group waves word ((run n).wave g i) phase ∧
    (2 ≤ phase → ∃ seen, since ≤ seen ∧ seen ≤ n ∧ word = ((run seen).memory g d.space).read d.place)

def Left (since n : Nat) : Prop :=
  d.Common ((run n).wave g i) ∧
    ((run n).wave g i).pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃ + d.size₄ + d.size ∧
    d.Queue ((run n).wave g i) [] ∧ ∃ seen, since ≤ seen ∧ seen ≤ n ∧ done seen

/-- The phase after `phase`, reached at step `n + 1`. -/
def Next (since n phase : Nat) : Prop :=
  (phase < 6 ∧ d.In run g i since (n + 1) (phase + 1)) ∨
    phase = 6 ∧ ((d.In run g i since (n + 1) 0 ∧ ∃ seen, since ≤ seen ∧ ¬done seen) ∨
      d.Left run done g i since (n + 1))

/-- The test of the loop goes back exactly while the wait is not over, for the word at any step from `since` to `last`.
Every workgroup finds the word of the machine. -/
def Counted (since last : Nat) : Prop :=
  ∀ k, since ≤ k → k ≤ last → (d.low (((run k).memory g d.space).read d.place) = true ↔ ¬done k) ∧
    (d.space = .global → ∀ byte, d.place ≤ byte → byte < d.place + 4 → (run k).Settled byte)

variable {run done g i} {d}

theorem after_issue {since n phase : Nat} (counts : d.Counted run done g since n)
    (inside : d.In run g i since n phase)
    (issue : Machine.Issue d.program ((run n).wave g i) ((run (n + 1)).wave g i)) :
    d.Next run done g i since n phase := by
  obtain ⟨common, word, at_, seen⟩ := inside
  obtain ⟨common', free, forward | ⟨last, turn⟩⟩ := d.issue_next common at_ issue
  · refine .inl ⟨forward.1, common', word, forward.2, fun late => ?_⟩
    have : 2 ≤ phase := by omega
    obtain ⟨when_, after, before, same⟩ := seen this
    exact ⟨when_, after, by omega, same⟩
  · obtain ⟨when_, after, before, same⟩ := seen (by omega)
    refine .inr ⟨last, ?_⟩
    have test := (counts when_ after before).1
    rw [← same] at test
    by_cases over : done when_
    · rw [ite_eq_right fun low => test.mp low over] at turn
      exact .inr ⟨common', turn.1, turn.2, when_, after, by omega, over⟩
    · rw [ite_eq_left (test.mpr over)] at turn
      exact .inl ⟨⟨common', _, turn, fun late => absurd late (by decide)⟩, when_, after, over⟩

/-- An operation of the wave completes. -/
def Served (n : Nat) (op : Pending) (rest : Wave) (result : Completion) : Prop :=
  d.Queue ((run n).wave g i) [op] ∧ d.Queue rest [] ∧ rest.regs = ((run n).wave g i).regs ∧ rest.pc = ((run n).wave g i).pc ∧
    rest.status = ((run n).wave g i).status ∧ (run n).Allows g op result ∧ run (n + 1) = (run n).complete g i op rest result

/-- The agent that completes the operation of the loop. -/
def server (d : PollData) (g : Group) (i : Fin waves) : Machine.Agent Group waves :=
  match d.space with
  | .global => .vm g i
  | .lds => .lgkm g i 0

omit [DecidableEq Group] in
theorem server_can [DecidableEq Group] {n : Nat} {op : Pending} (queue : d.Queue ((run n).wave g i) [op]) :
    ∃ m', (server d g i).Acts d.program (run n) m' := by
  unfold Queue at queue
  unfold server
  cases space : d.space <;> rw [space] at queue
  · exact ⟨_, op, [], _, queue.1, Machine.allows_coherent .., rfl⟩
  · exact ⟨_, [], op, [], _, rfl, queue.2.1, .inr (by simp), Machine.allows_coherent .., rfl⟩

theorem server_serves {n : Nat} {op : Pending} (queue : d.Queue ((run n).wave g i) [op])
    (acts : (server d g i).Acts d.program (run n) (run (n + 1))) :
    ∃ rest result, d.Served (run := run) (g := g) (i := i) n op rest result := by
  have whole := queue
  unfold Queue at queue
  unfold server at acts
  cases space : d.space <;> rw [space] at queue acts
  · obtain ⟨op', rest, result, head, allowed, same⟩ := acts
    rw [queue.1] at head
    obtain ⟨rfl, rfl⟩ := List.cons.inj head
    exact ⟨{ (run n).wave g i with vm := [] }, result, whole, by unfold Queue; rw [space]; exact ⟨rfl, queue.2⟩, rfl, rfl, rfl, allowed, same⟩
  · obtain ⟨before, op', after, result, length, member, -, allowed, same⟩ := acts
    rw [List.length_eq_zero_iff.mp length, List.nil_append, queue.2.1] at member
    obtain ⟨rfl, rfl⟩ := List.cons.inj member
    rw [List.length_eq_zero_iff.mp length] at same
    exact ⟨{ (run n).wave g i with lgkm := [] }, result, whole, by unfold Queue; rw [space]; exact ⟨queue.1, rfl, queue.2.2⟩, rfl, rfl, rfl, allowed, same⟩

/-- What a step does to a wave in the loop. -/
theorem queue_step {n : Nat} {ops : List Pending} (queue : d.Queue ((run n).wave g i) ops) (few : ops.length ≤ 1)
    (step : (run n).Step d.program (run (n + 1))) (running : ((run n).wave g i).status = .running) :
    (run (n + 1)).wave g i = (run n).wave g i ∨
      Machine.Issue d.program ((run n).wave g i) ((run (n + 1)).wave g i) ∨
      ∃ op rest result, d.Served (run := run) (g := g) (i := i) n op rest result := by
  have other : ∀ (m : Machine Group waves) (h : Group) (j : Fin waves) (w : Wave), (h, j) ≠ (g, i) →
      (m.setWave h j w).wave g i = m.wave g i := by
    intro m h j w apart
    by_cases group : h = g
    · subst group
      have lanes : i ≠ j := fun same => apart (by rw [same])
      simp [Machine.setWave, lanes]
    · simp [Machine.setWave, Ne.symm group]
  -- The only operation of the wave, whichever step completes it.
  have only : ∀ op, op ∈ ops → ops = [op] := fun op member => by
    match ops, few with
    | [], _ => cases member
    | [single], _ => rw [List.mem_singleton.mp member]
  generalize after : run (n + 1) = m' at step
  cases step with
  | issue h j issue =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [setWave_wave]
      exact .inr (.inl issue)
    · exact .inl (other _ h j _ same)
  | release h waiting arrived =>
    by_cases same : h = g
    · subst same
      exact absurd running (arrived i)
    · left
      simp [Machine.openBarrier, Ne.symm same]
  | @completeVm h j op rest result head allowed =>
    by_cases same : (h, j) = (g, i)
    · cases same
      have acts : (Machine.Agent.vm g i).Acts d.program (run n) (run (n + 1)) := ⟨op, rest, result, head, allowed, after⟩
      right; right
      have whole := queue
      unfold Queue at queue
      cases space : d.space <;> rw [space] at queue
      · have single := only op (by rw [← queue.1, head]; exact List.mem_cons_self)
        rw [single] at whole
        exact ⟨op, server_serves whole (by unfold server; rw [space]; exact acts)⟩
      · rw [queue.1] at head
        cases head
    · exact .inl (other _ h j _ same)
  | @completeLgkm h j before op rest result member first allowed =>
    by_cases same : (h, j) = (g, i)
    · cases same
      right; right
      have whole := queue
      unfold Queue at queue
      cases space : d.space <;> rw [space] at queue
      · rw [queue.2.1] at member
        cases before <;> cases member
      · have single := only op (by rw [← queue.2.1, member]; simp)
        rw [single] at whole
        have empty : before = [] := by
          have length := congrArg List.length member
          rw [queue.2.1, single] at length
          exact List.length_eq_zero_iff.mp (by simp at length; omega)
        exact ⟨op, server_serves whole (by
          unfold server
          rw [space]
          exact ⟨before, op, rest, result, by rw [empty]; rfl, member, first, allowed, after⟩)⟩
    · exact .inl (other _ h j _ same)
  | @completeFlat h j before op rest result member allowed =>
    by_cases same : (h, j) = (g, i)
    · cases same
      have none : ((run n).wave g i).flat = [] := by
        unfold Queue at queue
        cases space : d.space <;> rw [space] at queue <;> exact queue.2.2
      rw [none] at member
      cases before <;> cases member
    · exact .inl (other _ h j _ same)

theorem after_complete {since n phase : Nat} (counts : d.Counted run done g since n) (after : since ≤ n) (inside : d.In run g i since n phase) {op rest result}
    (served : d.Served (run := run) (g := g) (i := i) n op rest result) :
    phase = 1 ∧ d.Next run done g i since n phase := by
  obtain ⟨common, word, at_, -⟩ := inside
  obtain ⟨queue, idle, regs, pc', status, allowed, same⟩ := served
  cases at_ with
  | @issued op' pc vm reads =>
    obtain ⟨rfl, -⟩ := List.cons.inj (vm.unique queue)
    obtain ⟨value, keeps⟩ := reads (run n) g i rest result allowed (counts n after le_rfl).2
    have wave := complete_wave (run n) g i op' rest result
    rw [← same] at value keeps wave
    refine ⟨rfl, .inl ⟨by decide, ⟨?_, ?_⟩, _, .loaded ?_ ?_ value, fun _ => ⟨n, after, by omega, rfl⟩⟩⟩
    · rw [wave]; exact status.trans common.running
    · rw [regs] at keeps
      exact (common.keeps.append keeps).mono (by simp) (by simp)
    · rw [wave]; exact pc'.trans pc
    · rw [wave]; exact idle
  | start pc vm | loaded pc vm | waited pc vm | moved pc vm | subtracted pc vm | compared pc vm =>
    cases vm.unique queue

theorem stay_or_next {since n phase : Nat} (counts : d.Counted run done g since n)
    (after : since ≤ n) (steps : Machine.Trace d.program run)
    (inside : d.In run g i since n phase) : d.In run g i since (n + 1) phase ∨ d.Next run done g i since n phase := by
  obtain ⟨ops, queue, few⟩ : ∃ ops, d.Queue ((run n).wave g i) ops ∧ ops.length ≤ 1 := by
    obtain ⟨-, word, at_, -⟩ := inside
    cases at_ with
    | issued pc vm => exact ⟨_, vm, le_rfl⟩
    | start pc vm | loaded pc vm | waited pc vm | moved pc vm | subtracted pc vm | compared pc vm => exact ⟨_, vm, Nat.zero_le _⟩
  have moves : (run (n + 1)).wave g i = (run n).wave g i ∨ Machine.Issue d.program ((run n).wave g i) ((run (n + 1)).wave g i) ∨
      ∃ op rest result, d.Served (run := run) (g := g) (i := i) n op rest result :=
    (steps n).elim (fun still => .inl (by rw [still])) fun step => queue_step queue few step inside.1.running
  rcases moves with same | issue | ⟨op, rest, result, served⟩
  · left
    obtain ⟨common, word, at_, seen⟩ := inside
    rw [In, same]
    refine ⟨common, word, at_, fun late => ?_⟩
    obtain ⟨when_, from_, before, value⟩ := seen late
    exact ⟨when_, from_, by omega, value⟩
  · exact .inr (after_issue counts inside issue)
  · exact .inr (after_complete counts after inside served).2

/-- Until it has left the loop, the wave is in one of the phases. -/
theorem stays {since : Nat}
    (counts : ∀ n, since ≤ n → (∀ before, since ≤ before → before ≤ n → ¬d.Left run done g i since before) →
      d.Counted run done g since n)
    (steps : Machine.Trace d.program run) (start : d.In run g i since since 0) :
    ∀ n, since ≤ n → (∃ before, since ≤ before ∧ before ≤ n ∧ d.Left run done g i since before) ∨
      ∃ phase, d.In run g i since n phase := by
  intro n later
  induction n, later using Nat.le_induction with
  | base => exact .inr ⟨0, start⟩
  | succ n later step =>
    rcases step with ⟨before, from_, early, left⟩ | ⟨phase, inside⟩
    · exact .inl ⟨before, from_, by omega, left⟩
    by_cases gone : ∃ before, since ≤ before ∧ before ≤ n ∧ d.Left run done g i since before
    · obtain ⟨before, from_, early, left⟩ := gone
      exact .inl ⟨before, from_, by omega, left⟩
    have now := counts n later fun before from_ early left => gone ⟨before, from_, early, left⟩
    rcases stay_or_next now later steps inside with same | next
    · exact .inr ⟨phase, same⟩
    rcases next with forward | ⟨-, again | left⟩
    · exact .inr ⟨_, forward.2⟩
    · exact .inr ⟨0, again.1⟩
    · exact .inl ⟨n + 1, by omega, le_rfl, left⟩

/-- Fairness takes the wave to the next phase. -/
theorem advance {since k phase : Nat} (counts : ∀ last, d.Counted run done g since last)
    (steps : Machine.Trace d.program run) (fair : Machine.Fair d.program run)
    (after : since ≤ k) (inside : d.In run g i since k phase) : ∃ n, k ≤ n ∧ d.Next run done g i since n phase := by
  have result : ∃ n, k < n ∧ ∃ before, n = before + 1 ∧ d.Next run done g i since before phase := by
    by_cases issued : phase = 1
    · refine eventually fair (server d g i) k (fun n => d.In run g i since n phase) _ inside
        (fun n later here => (stay_or_next (counts n) (after.trans later) steps here).imp_right fun next =>
          ⟨n, rfl, next⟩) (fun n later here => ?_) fun n later here act => ?_
      · obtain ⟨-, word, at_, -⟩ := here
        subst issued
        cases at_ with
        | issued pc vm => exact server_can vm
      · obtain ⟨op, queue⟩ : ∃ op, d.Queue ((run n).wave g i) [op] := by
          obtain ⟨-, word, at_, -⟩ := here
          subst issued
          cases at_ with
          | issued pc vm => exact ⟨_, vm⟩
        obtain ⟨rest, result, served⟩ := server_serves queue act
        exact ⟨n, rfl, (after_complete (counts n) (after.trans later) here served).2⟩
    · refine eventually fair (.issue g i) k (fun n => d.In run g i since n phase) _ inside
        (fun n later here => (stay_or_next (counts n) (after.trans later) steps here).imp_right fun next =>
          ⟨n, rfl, next⟩) (fun n later here => ?_) fun n later here act => ?_
      · obtain ⟨common, word, at_, -⟩ := here
        obtain ⟨w', issue⟩ := d.can_issue common at_ issued
        exact ⟨_, w', issue, rfl⟩
      · obtain ⟨w', issue, same⟩ := act
        refine ⟨n, rfl, after_issue (counts n) here ?_⟩
        rw [same, setWave_wave]
        exact issue
  obtain ⟨n, later, before, rfl, next⟩ := result
  exact ⟨before, by omega, next⟩

/-- From any phase the wave gets back to the top of the loop or leaves it. -/
theorem turn {since : Nat} (counts : ∀ last, d.Counted run done g since last)
    (steps : Machine.Trace d.program run) (fair : Machine.Fair d.program run) :
    ∀ left k phase, phase + left = 6 → since ≤ k → d.In run g i since k phase →
      ∃ n, k ≤ n ∧ d.Next run done g i since n 6 := by
  intro left
  induction left with
  | zero =>
    rintro k phase rfl after inside
    exact advance counts steps fair after inside
  | succ left step =>
    intro k phase total after inside
    obtain ⟨n, later, forward | ⟨last, -⟩⟩ := advance counts steps fair after inside
    · obtain ⟨n', later', next⟩ := step (n + 1) (phase + 1) (by omega) (by omega) forward.2
      exact ⟨n', by omega, next⟩
    · omega

theorem phase_small {word : Word} {w : Wave} {phase : Nat} (at_ : d.Phase Group waves word w phase) : phase ≤ 6 := by
  cases at_ <;> decide

theorem leaves {since reached : Nat}
    (counts : ∀ n, since ≤ n → (∀ before, since ≤ before → before ≤ n → ¬d.Left run done g i since before) →
      d.Counted run done g since n)
    (steps : Machine.Trace d.program run) (fair : Machine.Fair d.program run)
    (over : ∀ n, reached ≤ n → done n) (start : d.In run g i since since 0) :
    ∃ n, since ≤ n ∧ d.Left run done g i since n := by
  by_contra never
  have none : ∀ n, since ≤ n → ¬d.Left run done g i since n := fun n after left => never ⟨n, after, left⟩
  have counted : ∀ last, d.Counted run done g since last := fun last => by
    have whole := counts (max since last) (le_max_left ..) fun before after _ => none before after
    exact fun k after before => whole k after (before.trans (le_max_right ..))
  rcases stays counts steps start (max since reached) (le_max_left ..) with ⟨n, from_, -, left⟩ | ⟨phase, inside⟩
  · exact none n from_ left
  have bound := phase_small inside.2.choose_spec.1
  obtain ⟨n, later, ⟨impossible, -⟩ | ⟨-, ⟨top, -⟩ | left⟩⟩ :=
    turn counted steps fair (6 - phase) _ phase (by omega) (le_max_left ..) inside
  · omega
  · -- A turn that starts now reads a counter that is high enough.
    have fresh : d.In run g i (n + 1) (n + 1) 0 := ⟨top.1, top.2.choose, top.2.choose_spec.1, fun late =>
      absurd late (by decide)⟩
    have rest : ∀ last, d.Counted run done g (n + 1) last := fun last =>
      fun k after before => counted last k (by omega) before
    obtain ⟨n', later', ⟨impossible, -⟩ | ⟨-, ⟨-, seen, after, low⟩ | left⟩⟩ := turn rest steps fair 6 _ 0 rfl le_rfl fresh
    · omega
    · exact low (over seen (by omega))
    · obtain ⟨common, pc, vm, seen, after, before, value⟩ := left
      exact none (n' + 1) (by omega) ⟨common, pc, vm, seen, by omega, before, value⟩
  · exact none (n + 1) (by omega) left

end Run

end PollData

/-- One turn of a loop that reads a word, subtracts `limit` and compares. -/
def turnOf (space : Space) (test : SCmp) (edge : SSrc) (blank value addr s : Nat) (limit : SSrc) : List Instr :=
  [.atomic .add (some value) (wordAddress space addr) blank 0, waitAll, .readfirstlane s value,
    .sop2 .subU32 s (.reg s) limit, .scmp test (.reg s) edge]

/-- The wave has left the loop at step `n`, and the wait was over at a step from `from'` to `n`. -/
def LeftAt (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (from' n stop value s : Nat) (done : Nat → Prop) : Prop :=
  let w := (run n).wave g i
  from' ≤ n ∧ w.pc = stop ∧ w.status = .running ∧ w.outstanding = [] ∧
    Keeps ((run from').wave g i).regs w.regs [value] [s] ∧ ∃ seen, from' ≤ seen ∧ seen ≤ n ∧ done seen

/-- A wait in one lane, whose test goes back exactly while `done` does not hold. -/
theorem poll_general {program : Program} {top stop blank value addr s place : Nat} {space : Space} {test : SCmp} {edge : SSrc}
    {limit : SSrc} {lane : Fin 64} {run : Nat → Machine Group waves} {done : Nat → Prop} {g : Group} {i : Fin waves} {from' : Nat}
    (loop : ∃ branch offset size, PlacedAt program top (turnOf space test edge blank value addr s limit) branch ∧
      program branch = some (.cbranch .scc1 offset, size) ∧ ((branch + size : Nat) + offset).toNat = top ∧ branch + size = stop)
    (regs : PollRegs blank value addr s limit) (free : edge ≠ .reg s) (steps : Machine.Trace program run)
    (counts : ∀ n, from' ≤ n → (∀ before, from' ≤ before → before ≤ n → ¬LeftAt run g i from' before stop value s done) →
      ∀ k, from' ≤ k → k ≤ n → (test.eval ((((run k).memory g space).read place) - ((run from').wave g i).regs.ssrc limit)
        (((run from').wave g i).regs.ssrc edge) = true ↔ ¬done k))
    (settled : space = .global → ∀ k, from' ≤ k → ∀ byte, place ≤ byte → byte < place + 4 → (run k).Settled byte)
    (pc : ((run from').wave g i).pc = top) (running : ((run from').wave g i).status = .running)
    (idle : ((run from').wave g i).outstanding = [])
    (one : ∀ other : Fin 64, ((run from').wave g i).regs.exec[other] = decide (other = lane))
    (isZero : (((run from').wave g i).regs.vgpr blank)[lane] = 0)
    (isPlace : wordPlace space ((run from').wave g i).regs addr lane = place) :
    (∀ n, from' ≤ n → (∃ before, before ≤ n ∧ LeftAt run g i from' before stop value s done) ∨
      ((run n).wave g i).status = .running ∧ ∃ passed, passed <+: turnOf space test edge blank value addr s limit ∧
        PlacedAt program top passed ((run n).wave g i).pc) ∧
    (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → done n) → ∃ n, LeftAt run g i from' n stop value s done) := by
  obtain ⟨branch, offset, size, placed, fetch₅, back, rfl⟩ := loop
  obtain ⟨size₀, size₁, size₂, size₃, size₄, fetch₀, fetch₁, fetch₂, fetch₃, fetch₄, rfl⟩ :
      ∃ size₀ size₁ size₂ size₃ size₄,
        program top = some (.atomic .add (some value) (wordAddress space addr) blank 0, size₀) ∧
        program (top + size₀) = some (waitAll, size₁) ∧
        program (top + size₀ + size₁) = some (.readfirstlane s value, size₂) ∧
        program (top + size₀ + size₁ + size₂) = some (.sop2 .subU32 s (.reg s) limit, size₃) ∧
        program (top + size₀ + size₁ + size₂ + size₃) = some (.scmp test (.reg s) edge, size₄) ∧
        branch = top + size₀ + size₁ + size₂ + size₃ + size₄ := by
    unfold turnOf at placed
    cases placed with
    | cons a placed => cases placed with
      | cons b placed => cases placed with
        | cons c placed => cases placed with
          | cons e placed => cases placed with
            | cons f placed =>
              cases placed
              exact ⟨_, _, _, _, _, a, b, c, e, f, rfl⟩
  let d : PollData := { program, top, size₀, size₁, size₂, size₃, size₄, size, offset, blank, value, addr, s, space, place, test, edge
                        bound := limit, lane, first := ((run from').wave g i).regs
                        fetch₀, fetch₁, fetch₂, fetch₃, fetch₄, fetch₅, back, regs, free
                        one, isZero, isPlace }
  have empty := List.append_eq_nil_iff.mp idle
  have first := List.append_eq_nil_iff.mp empty.1
  have start : d.In run g i from' from' 0 :=
    ⟨⟨running, fun _ _ => rfl, fun _ _ => rfl⟩, 0, .start pc (d.queue_idle ⟨first.1, first.2, empty.2⟩), fun late => absurd late (by decide)⟩
  have finish : ∀ n, from' ≤ n → d.Left run done g i from' n → LeftAt run g i from' n (top + size₀ + size₁ + size₂ + size₃ + size₄ + size) value s done := by
    rintro n later ⟨common, at_, vm, seen⟩
    exact ⟨later, at_, common.running, by rw [Wave.outstanding, vm.idle.1, vm.idle.2.1, vm.idle.2.2]; rfl, common.keeps, seen⟩
  have back_ : ∀ n, LeftAt run g i from' n (top + size₀ + size₁ + size₂ + size₃ + size₄ + size) value s done → from' ≤ n ∧ d.Left run done g i from' n := by
    rintro n ⟨later, at_, running, idle, keeps, seen⟩
    have both := List.append_eq_nil_iff.mp idle
    have vector := List.append_eq_nil_iff.mp both.1
    exact ⟨later, ⟨running, keeps⟩, at_, d.queue_idle ⟨vector.1, vector.2, both.2⟩, seen⟩
  have counted : ∀ n, from' ≤ n → (∀ before, from' ≤ before → before ≤ n → ¬d.Left run done g i from' before) →
      d.Counted run done g from' n := fun n later none =>
    fun k after before => ⟨counts n later (fun before from_ early gone => none before from_ early (back_ before gone).2) k after before,
      fun global => settled global k after⟩
  refine ⟨fun n later => ?_, fun fair ⟨reached, high⟩ => ?_⟩
  · rcases PollData.stays (d := d) counted steps start n later with ⟨before, from_, early, gone⟩ |
      ⟨phase, common, word, at_, -⟩
    · exact .inl ⟨before, early, finish before from_ gone⟩
    · refine .inr ⟨common.running, ?_⟩
      have p₀ : PlacedAt program top [] top := .nil _
      have p₁ : PlacedAt program top ((turnOf space test edge blank value addr s limit).take 1) (top + size₀) := .cons fetch₀ (.nil _)
      have p₂ : PlacedAt program top ((turnOf space test edge blank value addr s limit).take 2) (top + size₀ + size₁) :=
        .cons fetch₀ (.cons fetch₁ (.nil _))
      have p₃ : PlacedAt program top ((turnOf space test edge blank value addr s limit).take 3) (top + size₀ + size₁ + size₂) :=
        .cons fetch₀ (.cons fetch₁ (.cons fetch₂ (.nil _)))
      have p₄ : PlacedAt program top ((turnOf space test edge blank value addr s limit).take 4)
          (top + size₀ + size₁ + size₂ + size₃) :=
        .cons fetch₀ (.cons fetch₁ (.cons fetch₂ (.cons fetch₃ (.nil _))))
      have p₅ : PlacedAt program top ((turnOf space test edge blank value addr s limit).take 5)
          (top + size₀ + size₁ + size₂ + size₃ + size₄) :=
        .cons fetch₀ (.cons fetch₁ (.cons fetch₂ (.cons fetch₃ (.cons fetch₄ (.nil _)))))
      cases at_ with
      | start pc => exact ⟨_, List.nil_prefix, pc ▸ p₀⟩
      | issued pc => exact ⟨_, List.take_prefix .., pc ▸ p₁⟩
      | loaded pc => exact ⟨_, List.take_prefix .., pc ▸ p₁⟩
      | waited pc => exact ⟨_, List.take_prefix .., pc ▸ p₂⟩
      | moved pc => exact ⟨_, List.take_prefix .., pc ▸ p₃⟩
      | subtracted pc => exact ⟨_, List.take_prefix .., pc ▸ p₄⟩
      | compared pc => exact ⟨_, List.take_prefix .., pc ▸ p₅⟩
  · obtain ⟨n, later, gone⟩ := PollData.leaves (d := d) counted steps fair high start
    exact ⟨n, finish n later gone⟩

theorem poll_expected : PollExpected Group waves := by
  intro program top stop blank value addr s place enough limit lane run arrivals g i from' left loop regs wanted steps
    counts pc ready
  refine poll_general (space := .global) (test := .ltI32) (edge := .lit 0) loop regs (by simp) steps ?_ (fun _ => counts.settled) pc ready.running ready.idle ready.one
    ready.blank ready.place
  intro n later none k after before
  have here := counts.counter k after
  obtain ⟨above, below⟩ := counts.near k after fun j early gone => none j gone.1 (early.trans before) gone
  unfold counter at here
  have limitBound := (((run from').wave g i).regs.ssrc limit).isLt
  change BitVec.slt (((run k).global.read place) - ((run from').wave g i).regs.ssrc limit) 0#32 = true ↔ _
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, BitVec.toNat_sub, here, wanted, decide_eq_true_eq]
  omega

/-! ### Rounds -/

/-- All members are in the same round, or some are one round ahead. -/
theorem arrivals_close {members : Nat} {rounds : Fin members → Nat} (arrivals : Arrivals rounds) :
    ∃ least, ∀ member, rounds member = least ∨ rounds member = least + 1 := by
  induction arrivals with
  | start => exact ⟨0, fun _ => .inl rfl⟩
  | @arrive rounds member _ enough close =>
    obtain ⟨least, close⟩ := close
    rcases close member with same | ahead
    · refine ⟨least, fun other => ?_⟩
      by_cases self : other = member
      · rw [self, Function.update_self, same]
        exact .inr rfl
      · rw [Function.update_of_ne self]
        exact close other
    · -- No member is behind, so a new round starts.
      have full : ∀ other, rounds other = least + 1 := by
        by_contra behind
        push Not at behind
        obtain ⟨other, late⟩ := behind
        have total : ∑ other, rounds other < ∑ _other : Fin members, (least + 1) :=
          Finset.sum_lt_sum (fun other _ => by rcases close other with same | same <;> omega)
            ⟨other, Finset.mem_univ _, by rcases close other with same | same <;> omega⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] at total
        rw [ahead] at enough
        omega
      refine ⟨least + 1, fun other => ?_⟩
      by_cases self : other = member
      · rw [self, Function.update_self, ahead]
        exact .inr rfl
      · rw [Function.update_of_ne self]
        exact .inl (full other)

theorem rounds_expected : RoundsExpected := by
  intro members rounds reached member enough arrivals
  obtain ⟨least, close⟩ := arrivals_close reached
  have constant : ∀ value : Nat, ∑ _other : Fin members, value = value * members := fun value => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  have low : least * members ≤ arrivals := by
    rw [← constant]
    exact Finset.sum_le_sum fun other _ => by rcases close other with same | same <;> omega
  have high : arrivals ≤ (least + 1) * members := by
    rw [← constant]
    exact Finset.sum_le_sum fun other _ => by rcases close other with same | same <;> omega
  have more : (least + 1) * members = least * members + members := Nat.succ_mul ..
  refine ⟨⟨fun all other => ?_, fun all => ?_⟩, ?_, ?_, fun other => ?_⟩
  · by_contra behind
    have ahead : rounds member = least + 1 := by rcases close other with same | same <;> rcases close member with own | own <;> omega
    have total : arrivals < ∑ _other : Fin members, rounds member :=
      Finset.sum_lt_sum (fun each _ => by rcases close each with same | same <;> omega)
        ⟨other, Finset.mem_univ _, by omega⟩
    rw [constant] at total
    omega
  · change rounds member * members ≤ _
    rw [← constant]
    exact Finset.sum_le_sum fun other _ => all other
  · rcases close member with own | own <;> simp only [enough, own] <;> omega
  · rcases close member with own | own <;> simp only [enough, own] <;> omega
  · rcases close other with same | same <;> rcases close member with own | own <;> omega

end AMDGPU.Lowering.Rows
