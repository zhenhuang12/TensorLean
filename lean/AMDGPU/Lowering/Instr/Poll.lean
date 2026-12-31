import AMDGPU.Lowering.Instr.Groups
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Lowering.Instr.PollSpec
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

theorem arrive_expected : ArriveExpected Group waves := by
  intro r one addr place next lane single value word
  obtain ⟨location, located, space, queue, address⟩ := located_place r addr place lane word
  obtain ⟨op, effect, lands⟩ := atom_row_expected (Group := Group) (waves := waves) r (.global addr 0) location .vm
    .add none one 0 next located queue
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  obtain ⟨order, perm, memory, other, groups, -, keeps⟩ := lands m g i rest result allowed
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

/-- What a step does to a running wave. -/
theorem wave_step {program : Program} {m m' : Machine Group waves} (step : m.Step program m') (g : Group)
    (i : Fin waves) (running : (m.wave g i).status = .running) (others : (m.wave g i).lgkm = [] ∧ (m.wave g i).flat = []) :
    m'.wave g i = m.wave g i ∨ Machine.Issue program (m.wave g i) (m'.wave g i) ∨
      ∃ op rest result, (m.wave g i).vm = op :: rest ∧ m.Allows g op result ∧
        m' = m.complete g i op { m.wave g i with vm := rest } result := by
  have other : ∀ (n : Machine Group waves) (h : Group) (j : Fin waves) (w : Wave), (h, j) ≠ (g, i) →
      (n.setWave h j w).wave g i = n.wave g i := by
    intro n h j w apart
    by_cases group : h = g
    · subst group
      have lanes : i ≠ j := fun same => apart (by rw [same])
      simp [Machine.setWave, lanes]
    · simp [Machine.setWave, Ne.symm group]
  cases step with
  | issue h j issue =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [setWave_wave]
      exact .inr (.inl issue)
    · exact .inl (other m h j _ same)
  | @completeVm h j op rest result head allowed =>
    by_cases same : (h, j) = (g, i)
    · cases same
      exact .inr (.inr ⟨op, rest, result, head, allowed, rfl⟩)
    · exact .inl (other _ h j _ same)
  | @completeLgkm h j before op after result member first allowed =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [others.1] at member
      cases before <;> cases member
    · exact .inl (other _ h j _ same)
  | @completeFlat h j before op after result member allowed =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [others.2] at member
      cases before <;> cases member
    · exact .inl (other _ h j _ same)
  | release h waiting arrived =>
    by_cases same : h = g
    · subst same
      exact absurd running (arrived i)
    · left
      simp [Machine.openBarrier, Ne.symm same]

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
  place : Nat
  enough : Nat
  bound : SSrc
  lane : Fin 64
  first : Regs
  fetch₀ : program top = some (.atomic .add (some value) (.global addr 0) blank 0, size₀)
  fetch₁ : program (top + size₀) = some (waitAll, size₁)
  fetch₂ : program (top + size₀ + size₁) = some (.readfirstlane s value, size₂)
  fetch₃ : program (top + size₀ + size₁ + size₂) = some (.sop2 .subU32 s (.reg s) bound, size₃)
  fetch₄ : program (top + size₀ + size₁ + size₂ + size₃) = some (.scmp .ltI32 (.reg s) (.lit 0), size₄)
  fetch₅ : program (top + size₀ + size₁ + size₂ + size₃ + size₄) = some (.cbranch .scc1 offset, size)
  back : ((top + size₀ + size₁ + size₂ + size₃ + size₄ + size : Nat) + offset).toNat = top
  regs : PollRegs blank value addr s bound
  one : ∀ other : Fin 64, first.exec[other] = decide (other = lane)
  isZero : (first.vgpr blank)[lane] = 0
  isPlace : ((first.vgpr (addr + 1))[lane] ++ (first.vgpr addr)[lane]).toNat = place

namespace PollData

variable (d : PollData)

/-- The number to wait for. -/
def limit : Word := d.first.ssrc d.bound

/-- The test of the loop for a counter that was read. -/
def low (word : Word) : Bool := (word - d.limit).slt 0

/-- A completion puts the counter in the register `value`. -/
def Reads (Group : Type) [DecidableEq Group] (waves : Nat) (op : Pending) : Prop :=
  ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
    (((m.complete g i op rest result).wave g i).regs.vgpr d.value)[d.lane] = m.global.read d.place ∧
      Keeps rest.regs ((m.complete g i op rest result).wave g i).regs [d.value] []

/-- The seven places of a turn. `word` is the counter that was read. -/
inductive Phase (Group : Type) [DecidableEq Group] (waves : Nat) (word : Word) (w : Wave) : Nat → Prop where
  | start (pc : w.pc = d.top) (vm : w.vm = []) : Phase Group waves word w 0
  | issued {op} (pc : w.pc = d.top + d.size₀) (vm : w.vm = [op]) (reads : d.Reads Group waves op) :
      Phase Group waves word w 1
  | loaded (pc : w.pc = d.top + d.size₀) (vm : w.vm = []) (value : (w.regs.vgpr d.value)[d.lane] = word) :
      Phase Group waves word w 2
  | waited (pc : w.pc = d.top + d.size₀ + d.size₁) (vm : w.vm = [])
      (value : (w.regs.vgpr d.value)[d.lane] = word) : Phase Group waves word w 3
  | moved (pc : w.pc = d.top + d.size₀ + d.size₁ + d.size₂) (vm : w.vm = []) (value : w.regs.sgpr d.s = word) :
      Phase Group waves word w 4
  | subtracted (pc : w.pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃) (vm : w.vm = [])
      (value : w.regs.sgpr d.s = word - d.limit) : Phase Group waves word w 5
  | compared (pc : w.pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃ + d.size₄) (vm : w.vm = [])
      (value : w.regs.scc = d.low word) : Phase Group waves word w 6

/-- What holds in every phase. -/
structure Common (w : Wave) : Prop where
  running : w.status = .running
  lgkm : w.lgkm = [] ∧ w.flat = []
  keeps : Keeps d.first w.regs [d.value] [d.s]

theorem Common.exec {d : PollData} {w : Wave} (common : d.Common w) : w.regs.exec = d.first.exec := by
  have := d.regs.2.2.2.1
  exact common.keeps.sameExec (by simpa using this)

theorem reads_of (w : Wave) (common : d.Common w) (next : Nat) : ∃ op,
    (Instr.atomic .add (some d.value) (.global d.addr 0) d.blank 0).effect w.regs next = .memory .vm op ∧
      d.Reads Group waves op := by
  obtain ⟨apart, apartAddr, apartHigh, -, -⟩ := d.regs
  have kept : ∀ index : Nat, d.value ≠ index → w.regs.vgpr index = d.first.vgpr index := fun index away =>
    common.keeps.1 index (by simpa using Ne.symm away)
  have word : ((w.regs.vgpr (d.addr + 1))[d.lane] ++ (w.regs.vgpr d.addr)[d.lane]).toNat = d.place := by
    rw [kept _ apartHigh, kept _ apartAddr]
    exact d.isPlace
  have single : ∀ other : Fin 64, w.regs.exec[other] = decide (other = d.lane) := fun other => by
    rw [common.exec]
    exact d.one other
  obtain ⟨location, located, space, queue, address⟩ := located_place w.regs d.addr d.place d.lane word
  obtain ⟨op, effect, lands⟩ := atom_row_expected (Group := Group) (waves := waves) w.regs (.global d.addr 0) location
    .vm .add (some d.value) d.blank 0 next located queue
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  obtain ⟨order, perm, -, -, -, values, keeps⟩ := lands m g i rest result allowed
  refine ⟨?_, keeps⟩
  have on : w.regs.exec[d.lane] = true := by rw [single, decide_eq_true rfl]
  rw [values d.value rfl d.lane, on, ite_eq_left rfl, address,
    one_turn w.regs d.lane _ d.place single address order perm, space]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true, List.takeWhile_cons_of_neg,
    List.foldl_nil]
  rfl

/-- An issue from each phase but the second leads to the next one, or out of the loop. -/
theorem issue_next {word : Word} {w w' : Wave} {phase : Nat} (common : d.Common w)
    (at_ : d.Phase Group waves word w phase) (issue : Machine.Issue d.program w w') :
    d.Common w' ∧ phase ≠ 1 ∧ ((phase < 6 ∧ d.Phase Group waves word w' (phase + 1)) ∨
      (phase = 6 ∧ if d.low word then d.Phase Group waves word w' 0
        else w'.pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃ + d.size₄ + d.size ∧ w'.vm = [])) := by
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
    obtain ⟨op, effect, reads⟩ := d.reads_of (Group := Group) (waves := waves) w common (w.pc + d.size₀)
    have := (fetched (pc ▸ d.fetch₀)).2.1 _ _ effect
    subst this
    have regs : ({ w.enqueue .vm op with pc := w.pc + d.size₀ } : Wave).regs = w.regs :=
      Wave.enqueue_regs (Instr.atomic_calm effect)
    exact ⟨⟨common.running, common.lgkm, regs ▸ common.keeps⟩, by decide, .inl ⟨by decide,
      .issued (op := op) (by simp only [pc]) (by simp [Wave.enqueue, vm]) reads⟩⟩
  | @issued op pc vm reads =>
    have waited := ((fetched (pc ▸ d.fetch₁)).2.2 _ _ rfl).1.1 0 rfl
    rw [vm] at waited
    simp at waited
  | loaded pc vm value =>
    have := ((fetched (pc ▸ d.fetch₁)).2.2 _ _ rfl).2
    subst this
    exact ⟨⟨common.running, common.lgkm, common.keeps⟩, by decide, .inl ⟨by decide,
      .waited (by simp only [pc]) vm value⟩⟩
  | waited pc vm value =>
    have := (fetched (pc ▸ d.fetch₂)).1 _ _ (read_only w.regs d.s d.value _ d.lane fun other => by
      rw [common.exec]
      exact d.one other)
    subst this
    refine ⟨⟨common.running, common.lgkm, ?_⟩, by decide, .inl ⟨by decide, .moved (by simp only [pc]) vm ?_⟩⟩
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
    refine ⟨⟨common.running, common.lgkm, common.keeps.1, fun index outside => ?_⟩, by decide,
      .inl ⟨by decide, .subtracted (by simp only [pc]) vm ?_⟩⟩
    · refine (wrote index).trans ?_
      rw [ite_eq_right (by simpa using outside)]
      exact common.keeps.2 index outside
    · refine (wrote d.s).trans ?_
      rw [ite_eq_left rfl, value, kept]
  | subtracted pc vm value =>
    have := (fetched (pc ▸ d.fetch₄)).1 _ _ rfl
    subst this
    refine ⟨⟨common.running, common.lgkm, common.keeps⟩, by decide, .inl ⟨by decide, .compared (by simp only [pc]) vm ?_⟩⟩
    change (w.regs.sgpr d.s).slt 0 = _
    rw [value]
    rfl
  | compared pc vm value =>
    have := (fetched (pc ▸ d.fetch₅)).1 _ _ rfl
    subst this
    refine ⟨⟨common.running, common.lgkm, common.keeps⟩, by decide, .inr ⟨rfl, ?_⟩⟩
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
    obtain ⟨op, effect, -⟩ := d.reads_of (Group := Group) (waves := waves) w common (w.pc + d.size₀)
    exact ⟨_, .memory common.running (pc ▸ d.fetch₀) effect⟩
  | issued => exact absurd rfl free
  | loaded pc vm =>
    refine ⟨_, .wait common.running (pc ▸ d.fetch₁) rfl ⟨?_, ?_, fun _ _ => common.lgkm.2⟩⟩
    · intro count same
      simp [vm]
    · intro count same
      simp [common.lgkm.1]
  | waited pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₂) (read_only w.regs d.s d.value _ d.lane fun other => by
      rw [common.exec]
      exact d.one other)⟩
  | moved pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₃) rfl⟩
  | subtracted pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₄) rfl⟩
  | compared pc => exact ⟨_, .regs common.running (pc ▸ d.fetch₅) rfl⟩

/-! ### The loop in a run of the machine -/

section Run

variable (run : Nat → Machine Group waves) (arrivals : Nat → Nat) (g : Group) (i : Fin waves)

/-- The wave is in a phase of the loop. A value it holds was the counter at a step from `since` on. -/
def In (since n phase : Nat) : Prop :=
  d.Common ((run n).wave g i) ∧ ∃ word, d.Phase Group waves word ((run n).wave g i) phase ∧
    (2 ≤ phase → ∃ seen, since ≤ seen ∧ seen ≤ n ∧ word = (run seen).global.read d.place)

def Left (since n : Nat) : Prop :=
  d.Common ((run n).wave g i) ∧
    ((run n).wave g i).pc = d.top + d.size₀ + d.size₁ + d.size₂ + d.size₃ + d.size₄ + d.size ∧
    ((run n).wave g i).vm = [] ∧
    ∃ seen, since ≤ seen ∧ seen ≤ n ∧ d.enough ≤ arrivals seen

/-- The phase after `phase`, reached at step `n + 1`. -/
def Next (since n phase : Nat) : Prop :=
  (phase < 6 ∧ d.In run g i since (n + 1) (phase + 1)) ∨
    phase = 6 ∧ ((d.In run g i since (n + 1) 0 ∧ ∃ seen, since ≤ seen ∧ arrivals seen < d.enough) ∨
      d.Left run arrivals g i since (n + 1))

/-- What `Counts` says about the steps from `since` to `last`. -/
def Counted (since last : Nat) : Prop :=
  d.limit.toNat = d.enough % 2 ^ 32 ∧ ∀ k, since ≤ k → k ≤ last → counter (run k) d.place = arrivals k % 2 ^ 32 ∧
    d.enough < arrivals k + 2 ^ 31 ∧ arrivals k < d.enough + 2 ^ 31

variable {run arrivals g i} {d}

omit [DecidableEq Group] in
theorem low_counter {since last seen : Nat} (counts : d.Counted run arrivals since last) (after : since ≤ seen)
    (before : seen ≤ last) : d.low ((run seen).global.read d.place) = decide (arrivals seen < d.enough) := by
  obtain ⟨wanted, counted⟩ := counts
  obtain ⟨here, above, below⟩ := counted seen after before
  unfold counter at here
  have limitBound := d.limit.isLt
  have sign : d.low ((run seen).global.read d.place) =
      decide (2 ^ 31 ≤ ((run seen).global.read d.place - d.limit).toNat) := by
    change BitVec.slt _ 0#32 = _
    rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]
  rw [sign, BitVec.toNat_sub, here, wanted]
  exact decide_eq_decide.mpr (by omega)

theorem after_issue {since n phase : Nat} (counts : d.Counted run arrivals since n)
    (inside : d.In run g i since n phase)
    (issue : Machine.Issue d.program ((run n).wave g i) ((run (n + 1)).wave g i)) :
    d.Next run arrivals g i since n phase := by
  obtain ⟨common, word, at_, seen⟩ := inside
  obtain ⟨common', free, forward | ⟨last, turn⟩⟩ := d.issue_next common at_ issue
  · refine .inl ⟨forward.1, common', word, forward.2, fun late => ?_⟩
    have : 2 ≤ phase := by omega
    obtain ⟨when_, after, before, same⟩ := seen this
    exact ⟨when_, after, by omega, same⟩
  · obtain ⟨when_, after, before, same⟩ := seen (by omega)
    refine .inr ⟨last, ?_⟩
    rw [same, low_counter counts after before] at turn
    by_cases low : arrivals when_ < d.enough
    · rw [decide_eq_true low, ite_eq_left rfl] at turn
      exact .inl ⟨⟨common', _, turn, fun late => absurd late (by decide)⟩, when_, after, low⟩
    · rw [decide_eq_false low, ite_eq_right (by decide)] at turn
      exact .inr ⟨common', turn.1, turn.2, when_, after, by omega, by omega⟩

theorem after_complete {since n phase : Nat} (after : since ≤ n) (inside : d.In run g i since n phase) {op rest result}
    (head : ((run n).wave g i).vm = op :: rest) (allowed : (run n).Allows g op result)
    (same : run (n + 1) = (run n).complete g i op { (run n).wave g i with vm := rest } result) :
    phase = 1 ∧ d.Next run arrivals g i since n phase := by
  obtain ⟨common, word, at_, -⟩ := inside
  cases at_ with
  | @issued op' pc vm reads =>
    rw [vm] at head
    obtain ⟨rfl, rfl⟩ := List.cons.inj head
    obtain ⟨value, keeps⟩ := reads (run n) g i { (run n).wave g i with vm := [] } result allowed
    have wave := complete_wave (run n) g i op' { (run n).wave g i with vm := [] } result
    rw [← same] at value keeps wave
    refine ⟨rfl, .inl ⟨by decide, ⟨?_, ?_, ?_⟩, _, .loaded ?_ ?_ value, fun _ => ⟨n, after, by omega, rfl⟩⟩⟩
    · rw [wave]; exact common.running
    · rw [wave]; exact common.lgkm
    · exact (common.keeps.append keeps).mono (by simp) (by simp)
    · rw [wave]; exact pc
    · rw [wave]
  | start pc vm | loaded pc vm | waited pc vm | moved pc vm | subtracted pc vm | compared pc vm =>
    rw [vm] at head
    cases head

theorem stay_or_next {since n phase : Nat} (counts : d.Counted run arrivals since n)
    (after : since ≤ n) (step : (run n).Step d.program (run (n + 1)))
    (inside : d.In run g i since n phase) : d.In run g i since (n + 1) phase ∨ d.Next run arrivals g i since n phase := by
  rcases wave_step step g i inside.1.running inside.1.lgkm with same | issue | ⟨op, rest, result, head, allowed, same⟩
  · left
    obtain ⟨common, word, at_, seen⟩ := inside
    rw [In, same]
    refine ⟨common, word, at_, fun late => ?_⟩
    obtain ⟨when_, from_, before, value⟩ := seen late
    exact ⟨when_, from_, by omega, value⟩
  · exact .inr (after_issue counts inside issue)
  · exact .inr (after_complete after inside head allowed same).2

/-- Until it has left the loop, the wave is in one of the phases. -/
theorem stays {since : Nat}
    (counts : ∀ n, since ≤ n → (∀ before, since ≤ before → before ≤ n → ¬d.Left run arrivals g i since before) →
      d.Counted run arrivals since n)
    (steps : ∀ k, (run k).Step d.program (run (k + 1))) (start : d.In run g i since since 0) :
    ∀ n, since ≤ n → (∃ before, since ≤ before ∧ before ≤ n ∧ d.Left run arrivals g i since before) ∨
      ∃ phase, d.In run g i since n phase := by
  intro n later
  induction n, later using Nat.le_induction with
  | base => exact .inr ⟨0, start⟩
  | succ n later step =>
    rcases step with ⟨before, from_, early, left⟩ | ⟨phase, inside⟩
    · exact .inl ⟨before, from_, by omega, left⟩
    by_cases gone : ∃ before, since ≤ before ∧ before ≤ n ∧ d.Left run arrivals g i since before
    · obtain ⟨before, from_, early, left⟩ := gone
      exact .inl ⟨before, from_, by omega, left⟩
    have now := counts n later fun before from_ early left => gone ⟨before, from_, early, left⟩
    rcases stay_or_next now later (steps n) inside with same | next
    · exact .inr ⟨phase, same⟩
    rcases next with forward | ⟨-, again | left⟩
    · exact .inr ⟨_, forward.2⟩
    · exact .inr ⟨0, again.1⟩
    · exact .inl ⟨n + 1, by omega, le_rfl, left⟩

/-- Fairness takes the wave to the next phase. -/
theorem advance {since k phase : Nat} (counts : ∀ last, d.Counted run arrivals since last)
    (steps : ∀ k, (run k).Step d.program (run (k + 1))) (fair : Machine.Fair d.program run)
    (after : since ≤ k) (inside : d.In run g i since k phase) : ∃ n, k ≤ n ∧ d.Next run arrivals g i since n phase := by
  have result : ∃ n, k < n ∧ ∃ before, n = before + 1 ∧ d.Next run arrivals g i since before phase := by
    by_cases issued : phase = 1
    · refine eventually fair (.vm g i) k (fun n => d.In run g i since n phase) _ inside
        (fun n later here => (stay_or_next (counts n) (after.trans later) (steps n) here).imp_right fun next =>
          ⟨n, rfl, next⟩) (fun n later here => ?_) fun n later here act => ?_
      · obtain ⟨-, word, at_, -⟩ := here
        subst issued
        cases at_ with
        | issued pc vm => exact ⟨_, _, _, _, vm, Machine.allows_coherent .., rfl⟩
      · obtain ⟨op, rest, result, head, allowed, same⟩ := act
        exact ⟨n, rfl, (after_complete (after.trans later) here head allowed same).2⟩
    · refine eventually fair (.issue g i) k (fun n => d.In run g i since n phase) _ inside
        (fun n later here => (stay_or_next (counts n) (after.trans later) (steps n) here).imp_right fun next =>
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
theorem turn {since : Nat} (counts : ∀ last, d.Counted run arrivals since last)
    (steps : ∀ k, (run k).Step d.program (run (k + 1))) (fair : Machine.Fair d.program run) :
    ∀ left k phase, phase + left = 6 → since ≤ k → d.In run g i since k phase →
      ∃ n, k ≤ n ∧ d.Next run arrivals g i since n 6 := by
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
    (counts : ∀ n, since ≤ n → (∀ before, since ≤ before → before ≤ n → ¬d.Left run arrivals g i since before) →
      d.Counted run arrivals since n)
    (steps : ∀ k, (run k).Step d.program (run (k + 1))) (fair : Machine.Fair d.program run)
    (enough : ∀ n, reached ≤ n → d.enough ≤ arrivals n) (start : d.In run g i since since 0) :
    ∃ n, since ≤ n ∧ d.Left run arrivals g i since n := by
  by_contra never
  have none : ∀ n, since ≤ n → ¬d.Left run arrivals g i since n := fun n after left => never ⟨n, after, left⟩
  have counted : ∀ last, d.Counted run arrivals since last := fun last => by
    have whole := counts (max since last) (le_max_left ..) fun before after _ => none before after
    exact ⟨whole.1, fun k after before => whole.2 k after (before.trans (le_max_right ..))⟩
  rcases stays counts steps start (max since reached) (le_max_left ..) with ⟨n, from_, -, left⟩ | ⟨phase, inside⟩
  · exact none n from_ left
  have bound := phase_small inside.2.choose_spec.1
  obtain ⟨n, later, ⟨impossible, -⟩ | ⟨-, ⟨top, -⟩ | left⟩⟩ :=
    turn counted steps fair (6 - phase) _ phase (by omega) (le_max_left ..) inside
  · omega
  · -- A turn that starts now reads a counter that is high enough.
    have fresh : d.In run g i (n + 1) (n + 1) 0 := ⟨top.1, top.2.choose, top.2.choose_spec.1, fun late =>
      absurd late (by decide)⟩
    have rest : ∀ last, d.Counted run arrivals (n + 1) last := fun last =>
      ⟨(counted last).1, fun k after before => (counted last).2 k (by omega) before⟩
    obtain ⟨n', later', ⟨impossible, -⟩ | ⟨-, ⟨-, seen, after, low⟩ | left⟩⟩ := turn rest steps fair 6 _ 0 rfl le_rfl fresh
    · omega
    · have := enough seen (by omega)
      omega
    · obtain ⟨common, pc, vm, seen, after, before, value⟩ := left
      exact none (n' + 1) (by omega) ⟨common, pc, vm, seen, by omega, before, value⟩
  · exact none (n + 1) (by omega) left

end Run

end PollData

theorem poll_expected : PollExpected Group waves := by
  intro program top stop blank value addr s place enough limit lane run arrivals g i from' left loop regs wanted steps
    counts pc ready
  obtain ⟨branch, offset, size, placed, fetch₅, back, rfl⟩ := loop
  obtain ⟨size₀, size₁, size₂, size₃, size₄, fetch₀, fetch₁, fetch₂, fetch₃, fetch₄, rfl⟩ :
      ∃ size₀ size₁ size₂ size₃ size₄,
        program top = some (.atomic .add (some value) (.global addr 0) blank 0, size₀) ∧
        program (top + size₀) = some (waitAll, size₁) ∧
        program (top + size₀ + size₁) = some (.readfirstlane s value, size₂) ∧
        program (top + size₀ + size₁ + size₂) = some (.sop2 .subU32 s (.reg s) limit, size₃) ∧
        program (top + size₀ + size₁ + size₂ + size₃) = some (.scmp .ltI32 (.reg s) (.lit 0), size₄) ∧
        branch = top + size₀ + size₁ + size₂ + size₃ + size₄ := by
    unfold pollTurn at placed
    cases placed with
    | cons a placed => cases placed with
      | cons b placed => cases placed with
        | cons c placed => cases placed with
          | cons e placed => cases placed with
            | cons f placed =>
              cases placed
              exact ⟨_, _, _, _, _, a, b, c, e, f, rfl⟩
  let d : PollData := { program, top, size₀, size₁, size₂, size₃, size₄, size, offset, blank, value, addr, s, place, enough
                        bound := limit, lane, first := ((run from').wave g i).regs
                        fetch₀, fetch₁, fetch₂, fetch₃, fetch₄, fetch₅, back, regs
                        one := ready.one, isZero := ready.blank, isPlace := ready.place }
  have empty := List.append_eq_nil_iff.mp ready.idle
  have first := List.append_eq_nil_iff.mp empty.1
  have start : d.In run g i from' from' 0 :=
    ⟨⟨ready.running, ⟨first.2, empty.2⟩, fun _ _ => rfl, fun _ _ => rfl⟩, 0, .start pc first.1, fun late => absurd late (by decide)⟩
  have finish : ∀ n, from' ≤ n → d.Left run arrivals g i from' n → left n := by
    rintro n later ⟨common, at_, vm, seen⟩
    exact ⟨later, at_, common.running, by rw [Wave.outstanding, vm, common.lgkm.1, common.lgkm.2]; rfl, common.keeps, seen⟩
  have back_ : ∀ n, left n → from' ≤ n ∧ d.Left run arrivals g i from' n := by
    rintro n ⟨later, at_, running, idle, keeps, seen⟩
    have both := List.append_eq_nil_iff.mp idle
    have vector := List.append_eq_nil_iff.mp both.1
    exact ⟨later, ⟨running, ⟨vector.2, both.2⟩, keeps⟩, at_, vector.1, seen⟩
  have counted : ∀ n, from' ≤ n → (∀ before, from' ≤ before → before ≤ n → ¬d.Left run arrivals g i from' before) →
      d.Counted run arrivals from' n := fun n later none =>
    ⟨wanted, fun k after before => ⟨counts.counter k after, counts.near k after fun j early gone =>
      none j (back_ j gone).1 (early.trans before) (back_ j gone).2⟩⟩
  refine ⟨fun n later => ?_, fun fair ⟨reached, high⟩ => ?_⟩
  · rcases PollData.stays (d := d) counted steps start n later with ⟨before, from_, early, gone⟩ |
      ⟨phase, common, word, at_, -⟩
    · exact .inl ⟨before, early, finish before from_ gone⟩
    · refine .inr ⟨common.running, ?_⟩
      have p₀ : PlacedAt program top [] top := .nil _
      have p₁ : PlacedAt program top ((pollTurn blank value addr s limit).take 1) (top + size₀) := .cons fetch₀ (.nil _)
      have p₂ : PlacedAt program top ((pollTurn blank value addr s limit).take 2) (top + size₀ + size₁) :=
        .cons fetch₀ (.cons fetch₁ (.nil _))
      have p₃ : PlacedAt program top ((pollTurn blank value addr s limit).take 3) (top + size₀ + size₁ + size₂) :=
        .cons fetch₀ (.cons fetch₁ (.cons fetch₂ (.nil _)))
      have p₄ : PlacedAt program top ((pollTurn blank value addr s limit).take 4)
          (top + size₀ + size₁ + size₂ + size₃) :=
        .cons fetch₀ (.cons fetch₁ (.cons fetch₂ (.cons fetch₃ (.nil _))))
      have p₅ : PlacedAt program top ((pollTurn blank value addr s limit).take 5)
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
