import AMDGPU.Lowering.Instr.ClusterSyncSpec
import AMDGPU.Lowering.Instr.Poll
import AMDGPU.Reconstruct.HandOff

/-! Proofs for the cluster barrier in a run of the machine. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves members : Nat}

/-! ### One step -/

theorem onWay_perm {place : Nat} {w w' : Wave} (perm : w.outstanding.Perm w'.outstanding) : onWay place w = onWay place w' :=
  (perm.filter _).length_eq

open Classical in
theorem onWay_cons {place : Nat} {w w' : Wave} {op : Pending} (perm : w.outstanding.Perm (op :: w'.outstanding)) :
    onWay place w = onWay place w' + if op = arrival place then 1 else 0 := by
  rw [onWay, (perm.filter _).length_eq, List.filter_cons]
  by_cases same : op = arrival place <;> simp [same, onWay]

theorem onWay_member {place : Nat} {w : Wave} {op : Pending} (member : op ∈ w.outstanding) (same : op = arrival place) :
    0 < onWay place w := by
  classical
  exact List.length_pos_iff_exists_mem.mpr ⟨op, List.mem_filter.mpr ⟨member, decide_eq_true same⟩⟩

theorem onWay_idle {place : Nat} {w : Wave} (idle : w.outstanding = []) : onWay place w = 0 := by
  rw [onWay, idle]
  rfl

/-- What a step does to the queues of the waves and to memory. -/
inductive Move (program : Program) (m m' : Machine Group waves) : Prop where
  | quiet (waves : ∀ h j, (m'.wave h j).vm = (m.wave h j).vm ∧ (m'.wave h j).outstanding = (m.wave h j).outstanding)
      (global : m'.global = m.global) (lds : m'.lds = m.lds)
  | issue (h : Group) (j : Fin waves) (op : Pending) (rest : List Pending) (issue : Machine.Issue program (m.wave h j) (m'.wave h j))
      (added : (m'.wave h j).outstanding.Perm (op :: (m.wave h j).outstanding)) (vm : (m'.wave h j).vm = (m.wave h j).vm ++ rest)
      (queued : (m.wave h j).outstanding = [] → rest = [] ∨ rest = [op])
      (others : ∀ h' j', (h', j') ≠ (h, j) → m'.wave h' j' = m.wave h' j') (global : m'.global = m.global) (lds : m'.lds = m.lds)
  | complete (h : Group) (j : Fin waves) (op : Pending) (rest : Wave) (result : Completion) (allowed : m.Allows h op result)
      (after : m' = m.complete h j op rest result) (taken : (m.wave h j).outstanding.Perm (op :: rest.outstanding))
      (vm : rest.vm = (m.wave h j).vm ∨ (m.wave h j).vm = op :: rest.vm)

theorem move_of {program : Program} {m m' : Machine Group waves} (step : m.Step program m') : Move program m m' := by
  cases step with
  | @issue h j w issue =>
    have here : (m.setWave h j w).wave h j = w := setWave_wave ..
    have others : ∀ h' j', (h', j') ≠ (h, j) → (m.setWave h j w).wave h' j' = m.wave h' j' := fun h' j' other =>
      Machine.setWave_other m w other
    have whole := issue
    have quiet (vm : w.vm = (m.wave h j).vm) (all : w.outstanding = (m.wave h j).outstanding) : Move program m (m.setWave h j w) := by
      refine .quiet (fun h' j' => ?_) rfl rfl
      by_cases same : (h', j') = (h, j)
      · cases same
        rw [here]
        exact ⟨vm, all⟩
      · rw [others h' j' same]
        exact ⟨rfl, rfl⟩
    cases issue with
    | regs | wait | barrier | exit => exact quiet rfl rfl
    | @memory instr size queue op running fetch effect =>
      cases queue with
      | vm =>
        refine .issue h j op [op] (here.symm ▸ whole) (here.symm ▸ ?_) (here.symm ▸ rfl) (fun _ => .inr rfl) others rfl rfl
        simp only [Wave.outstanding, Wave.enqueue, List.append_assoc]
        exact List.perm_middle
      | lgkm =>
        refine .issue h j op [] (here.symm ▸ whole) (here.symm ▸ ?_) (here.symm ▸ (List.append_nil _).symm) (fun _ => .inl rfl) others rfl rfl
        simp only [Wave.outstanding, Wave.enqueue]
        rw [← List.append_assoc, List.append_assoc]
        exact List.perm_middle
      | flat =>
        refine .issue h j op [] (here.symm ▸ whole) (here.symm ▸ ?_) (here.symm ▸ (List.append_nil _).symm) (fun _ => .inl rfl) others rfl rfl
        simp only [Wave.outstanding, Wave.enqueue]
        rw [← List.append_assoc]
        exact (List.perm_append_singleton ..)
  | @completeVm h j op rest result head allowed =>
    refine .complete h j op _ result allowed rfl ?_ (.inr head)
    simp only [Wave.outstanding, head, List.cons_append]
    exact .refl _
  | @completeLgkm h j before op rest result split first allowed =>
    refine .complete h j op _ result allowed rfl ?_ (.inl rfl)
    simp only [Wave.outstanding, split, List.append_assoc, List.cons_append]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  | @completeFlat h j before op rest result split allowed =>
    refine .complete h j op _ result allowed rfl ?_ (.inl rfl)
    simp only [Wave.outstanding, split]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  | release h =>
    refine .quiet (fun h' j' => ?_) rfl rfl
    by_cases same : h' = h
    · subst same
      rw [Machine.openBarrier_self]
      split <;> exact ⟨rfl, rfl⟩
    · rw [Machine.openBarrier_other m same]
      exact ⟨rfl, rfl⟩

theorem move_trace {program : Program} {run : Nat → Machine Group waves} (steps : Machine.Trace program run) (n : Nat) :
    Move program (run n) (run (n + 1)) :=
  (steps n).elim (fun same => .quiet (fun _ _ => by rw [same]; exact ⟨rfl, rfl⟩) (by rw [same]) (by rw [same])) move_of

theorem complete_queues (m : Machine Group waves) (g : Group) (i : Fin waves) (op rest result) :
    ((m.complete g i op rest result).wave g i).vm = rest.vm ∧ ((m.complete g i op rest result).wave g i).outstanding = rest.outstanding := by
  rw [Machine.complete_self]
  exact ⟨rfl, rfl⟩

theorem filterMap_chosen {α β : Type} (chosen : α → Bool) (value : β) (list : List α) :
    (list.filterMap fun entry => if chosen entry then some value else none) = (list.filter chosen).map fun _ => value := by
  induction list with
  | nil => rfl
  | cons entry list step => cases same : chosen entry <;> simp [List.filterMap_cons, List.filter_cons, same, step]

theorem arrival_expected : ArrivalExpected := by
  intro r one addr place next lane single value word
  obtain ⟨location, located, space, queue, address⟩ := located_place r addr place lane word
  have only : ((List.finRange 64).filterMap fun other => ((atomicOf r location .add none one 0).address? other).map (·, (r.vgpr one)[other])) =
      [(place, 1)] := by
    have each : (fun other : Fin 64 => ((atomicOf r location .add none one 0).address? other).map (·, (r.vgpr one)[other])) =
        fun other => if decide (other = lane) then some (place, (1 : Word)) else none := by
      funext other
      simp only [Atomic.address?, atomicOf, single]
      by_cases same : other = lane
      · rw [same, decide_eq_true rfl, ite_eq_left rfl, ite_eq_left rfl, address, value]
        rfl
      · rw [decide_eq_false same]
        rfl
    rw [each, filterMap_chosen fun other => decide (other = lane), only_lane]
    rfl
  simp only [arriveInstr, Instr.effect, located, Location.issue, queue, Effect.memory.injEq, true_and]
  rw [arrival, ← only]
  simp only [Atomic.pending, AtomicOp.rmw?, space]
  rfl

/-- An arrival adds 1 to the counter. -/
theorem arrival_lands {m : Machine Group waves} {g : Group} {i : Fin waves} {place : Nat} {rest : Wave} {result : Completion}
    (allowed : m.Allows g (arrival place) result) (settled : ∀ k < 4, m.Settled (place + k)) :
    counter (m.complete g i (arrival place) rest result) place = (counter m place + 1) % 2 ^ 32 := by
  have order : result.order .global = [(place, 1)] := List.perm_singleton.mp (allowed.order .global)
  have written : (m.complete g i (arrival place) rest result).global = m.global.write place (m.global.read place + 1) := by
    have found : m.found g (arrival place) result = m.memory g := allowed.found fun _ byte writes => by
      obtain ⟨entry, member, low, high⟩ := writes
      obtain rfl := List.mem_singleton.1 member
      have high : byte < place + 4 := high
      have low : place ≤ byte := low
      have := settled (byte - place) (by omega)
      rwa [Nat.add_sub_cancel' low] at this
    show (arrival place).land (m.found g (arrival place) result .global) (result.order .global) = _
    rw [found, order]
    rfl
  have back : (m.global.write place (m.global.read place + 1)).read place = m.global.read place + 1 :=
    read_bytes _ _ _ fun k small => by
      rw [Memory.write, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  rw [counter, written, back, BitVec.toNat_add]
  rfl

omit [DecidableEq Group] in
theorem counter_same {m m' : Machine Group waves} {place : Nat}
    (bytes : ∀ byte, place ≤ byte → byte < place + 4 → m'.global byte = m.global byte) : counter m' place = counter m place := by
  rw [counter, counter, Memory.read, Memory.read, bytes _ (by omega) (by omega), bytes _ (by omega) (by omega),
    bytes _ (by omega) (by omega), bytes _ le_rfl (by omega)]

/-! ### The numbers of arrivals -/

section Cluster

variable {program : Program} {run : Nat → Machine Group waves} {place : Nat} {site : Fin members → Group × Fin waves}

local notation "came" => landed run place site
local notation "sent" n:max member:max => onWay place (waveAt (run n) (site member))

omit [DecidableEq Group] in
theorem landed_succ (n : Nat) (member : Fin members) : came (n + 1) member = came n member + ((sent n member) - (sent (n + 1) member)) := rfl

omit [DecidableEq Group] in
theorem landed_mono (member : Fin members) : Monotone fun n => came n member :=
  monotone_nat_of_le_succ fun n => by rw [landed_succ]; omega

/-- What holds after each step: the counter, the order of the arrivals, and at most one of each member on its way. -/
structure Sound (program : Program) (run : Nat → Machine Group waves) (place : Nat) (site : Fin members → Group × Fin waves) (n : Nat) : Prop where
  arrivals : Arrivals (landed run place site n)
  counted : counter (run n) place = (∑ member, landed run place site n member) % 2 ^ 32
  one : ∀ member, onWay place (waveAt (run n) (site member)) ≤ 1
  head : ∀ member, 0 < onWay place (waveAt (run n) (site member)) → ∃ rest, (waveAt (run n) (site member)).vm = arrival place :: rest
  ready : ∀ member, 0 < onWay place (waveAt (run n) (site member)) →
    landed run place site n member * members ≤ ∑ other, landed run place site n other

theorem PlacedAt.unique {program : Program} {list : List Instr} {pc stop stop' : Nat} (first : PlacedAt program pc list stop)
    (second : PlacedAt program pc list stop') : stop = stop' := by
  induction first with
  | nil => cases second; rfl
  | cons fetch _ step =>
    cases second with
    | cons fetch' rest =>
      cases fetch.symm.trans fetch'
      exact step rest

/-- A wave in its loop does not arrive. -/
theorem loop_arrives {top blank value addr s : Nat} {limit : SSrc} {stop pc : Nat} {passed : List Instr}
    (loop : PollAt program top stop blank value addr s limit) (before : passed <+: pollTurn blank value addr s limit)
    (here : PlacedAt program top passed pc) {one other size : Nat} (fetch : program pc = some (arriveInstr one other, size)) : False := by
  obtain ⟨branch, offset, last, placed, closes, -, -⟩ := loop
  obtain ⟨rest, whole⟩ := before
  rw [← whole] at placed
  obtain ⟨middle, first, second⟩ := PlacedAt.split placed
  have : middle = pc := PlacedAt.unique first here
  subst this
  cases rest with
  | nil =>
    cases second
    rw [fetch] at closes
    cases closes
  | cons instr rest =>
    have member : instr ∈ pollTurn blank value addr s limit := whole ▸ List.mem_append_right _ List.mem_cons_self
    cases second with
    | cons fetched =>
      rw [fetch] at fetched
      cases fetched
      simp [pollTurn, arriveInstr, waitAll] at member

/-- The counter is always written back, as no plain store goes to it. -/
theorem counter_settled (C : ClusterRun program run place site) (n : Nat) : ∀ k < 4, (run n).Settled (place + k) := by
  induction n with
  | zero => exact C.settled
  | succ n step =>
    rcases C.steps n with same | next
    · rw [same]; exact step
    refine fun k small => (step k small).step next fun h j op member stores => ?_
    rcases C.own n h j op member with ⟨rfl, -⟩ | calm
    · obtain ⟨entry, stored, -⟩ := stores
      cases stored
    · exact (calm _ (by omega) (by omega)).1 rfl stores

theorem counter_bytes (C : ClusterRun program run place site) (n byte : Nat) (low : place ≤ byte) (high : byte < place + 4) :
    (run n).Settled byte := by
  have := counter_settled C n (byte - place) (by omega)
  rwa [Nat.add_sub_cancel' low] at this

/-- The wait of a member up to step `last`, while its last arrival is the one of the round. -/
theorem waits_until (C : ClusterRun program run place site) {last : Nat} (sound : ∀ k ≤ last, Sound program run place site k)
    {member : Fin members} {from' stop value s : Nat} (after : from' ≤ last) (same : came from' member = came last member)
    (waits : WaitsFor program (waveAt (run from') (site member)) place members (came from' member) stop value s) :
    (∃ before, before ≤ last ∧ ClusterLeft run place site member from' before stop value s) ∨
      (waveAt (run last) (site member)).status = .running ∧
        ∀ one addr size, program (waveAt (run last) (site member)).pc ≠ some (arriveInstr one addr, size) := by
  obtain ⟨top, blank, addr, limit, lane, loop, regs, bound, pc, ready⟩ := waits
  let enough := came from' member * members
  let arrivals := fun k => ∑ other, came k other
  -- After step `last` the loop may take any end.
  let low := fun k => SCmp.ltI32.eval (((run k).global.read place) - (waveAt (run from') (site member)).regs.ssrc limit)
    ((waveAt (run from') (site member)).regs.ssrc (.lit 0))
  let done := fun k => if k ≤ last then enough ≤ arrivals k else ¬low k = true
  have general := poll_general (space := .global) (test := .ltI32) (edge := .lit 0) (done := done) loop regs (by simp) C.steps
    (g := (site member).1) (i := (site member).2) (from' := from') ?_ (fun _ k _ => counter_bytes C k) pc ready.running ready.idle ready.one ready.blank ready.place
  · rcases general.1 last after with ⟨before, early, left⟩ | ⟨running, passed, prefix_, placed⟩
    · left
      obtain ⟨later, pc', running, idle, keeps, seen, late, upTo, over⟩ := left
      refine ⟨before, early, ⟨later, pc', running, idle, keeps, fun other => ?_⟩⟩
      have inside : seen ≤ last := upTo.trans early
      simp only [done, ite_eq_left inside] at over
      have held : came seen member = came from' member :=
        le_antisymm (same ▸ landed_mono member inside) (landed_mono member late)
      have all := (rounds_expected _ (sound seen inside).arrivals member).1.mp (held.symm ▸ over) other
      exact (held ▸ all).trans (landed_mono other upTo)
    · exact .inr ⟨running, fun one other size fetch => loop_arrives loop prefix_ placed fetch⟩
  · intro n later none k late upTo
    change low k = true ↔ ¬done k
    by_cases inside : k ≤ last
    · simp only [done, ite_eq_left inside]
      have here := (sound k inside).counted
      have held : came k member = came from' member :=
        le_antisymm (same ▸ landed_mono member inside) (landed_mono member late)
      obtain ⟨-, above, below, -⟩ := rounds_expected _ (sound k inside).arrivals member
      rw [held] at above below
      have few := C.few
      have limitBound := ((waveAt (run from') (site member)).regs.ssrc limit).isLt
      change BitVec.slt (((run k).global.read place) - (waveAt (run from') (site member)).regs.ssrc limit) 0#32 = true ↔ _
      unfold counter at here
      change enough ≤ arrivals k + members at above
      change arrivals k ≤ enough + members at below
      change _ = arrivals k % 2 ^ 32 at here
      change _ = enough % 2 ^ 32 at bound
      rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, BitVec.toNat_sub, here, bound, decide_eq_true_eq]
      omega
    · simp only [done, ite_eq_right inside, not_not]

theorem sound_start (C : ClusterRun program run place site) : Sound program run place site 0 where
  arrivals := .start
  counted := by
    rw [C.start.1]
    simp [landed]
  one member := by rw [C.start.2]; omega
  head member late := by rw [C.start.2] at late; omega
  ready member late := by rw [C.start.2] at late; omega

theorem sound_step (C : ClusterRun program run place site) {n : Nat} (sound : ∀ k ≤ n, Sound program run place site k) :
    Sound program run place site (n + 1) := by
  have now := sound n le_rfl
  rcases move_trace C.steps n with ⟨same, global, -⟩ | ⟨h, j, op, rest, issue, added, vm, queued, others, global, -⟩ |
    ⟨h, j, op, rest, result, allowed, after, taken, vm⟩
  · have way : ∀ member, (sent (n + 1) member) = sent n member := fun member => onWay_perm (.of_eq (same _ _).2)
    have all : came (n + 1) = came n := funext fun member => by rw [landed_succ, way, Nat.sub_self, Nat.add_zero]
    refine ⟨all ▸ now.arrivals, ?_, fun member => way member ▸ now.one member, fun member late => ?_, fun member late => ?_⟩
    · rw [all, ← now.counted, counter, counter, global]
    · exact (same _ _).1 ▸ now.head member (way member ▸ late)
    · exact all ▸ now.ready member (way member ▸ late)
  · have more : ∀ member, (sent n member) ≤ sent (n + 1) member := fun member => by
      by_cases here : site member = (h, j)
      · rw [waveAt, waveAt, here]
        dsimp only
        rw [onWay_cons added]
        omega
      · rw [waveAt, waveAt, others _ _ here]
    have all : came (n + 1) = came n := funext fun member => by
      rw [landed_succ, Nat.sub_eq_zero_of_le (more member), Nat.add_zero]
    have counted : counter (run (n + 1)) place = (∑ member, came (n + 1) member) % 2 ^ 32 := by
      rw [all, ← now.counted, counter, counter, global]
    have still : ∀ member, ¬(sent n member) < (sent (n + 1) member) → (sent (n + 1) member) = sent n member := fun member no =>
      le_antisymm (Nat.not_lt.mp no) (more member)
    refine ⟨all ▸ now.arrivals, counted, fun member => ?_, fun member late => ?_, fun member late => ?_⟩
    all_goals by_cases new : (sent n member) < sent (n + 1) member
    · have idle := (C.code n member new).2.1
      have here : site member = (h, j) := by
        by_contra away
        rw [waveAt, waveAt, others _ _ away] at new
        exact absurd new (lt_irrefl _)
      have zero : (sent n member) = 0 := onWay_idle idle
      rw [waveAt, here] at zero ⊢
      dsimp only at zero ⊢
      rw [onWay_cons added, zero]
      split <;> omega
    · exact still member new ▸ now.one member
    · have idle := (C.code n member new).2.1
      have here : site member = (h, j) := by
        by_contra away
        rw [waveAt, waveAt, others _ _ away] at new
        exact absurd new (lt_irrefl _)
      obtain ⟨one, addr, size, fetch⟩ := (C.code n member new).1
      rw [waveAt, here] at idle fetch ⊢
      dsimp only at idle fetch ⊢
      have isArrival : op = arrival place := by
        by_contra other
        rw [waveAt, waveAt, here] at new
        dsimp only at new
        rw [onWay_cons added, ite_eq_right other] at new
        omega
      -- The instruction of an arrival goes to the vector queue.
      have vector : (waveAt (run (n + 1)) (h, j)).vm = (waveAt (run n) (h, j)).vm ++ [op] := by
        rcases queued idle with empty | single
        · exfalso
          have both := List.append_eq_nil_iff.mp idle
          have noVm : ((run (n + 1)).wave h j).vm = [] := by
            rw [vm, (List.append_eq_nil_iff.mp both.1).1, empty]
            rfl
          generalize (run (n + 1)).wave h j = w' at issue noVm added
          have fetched : ∀ {instr size'}, program ((run n).wave h j).pc = some (instr, size') → instr = arriveInstr one addr := fun fetch' =>
            congrArg Prod.fst (Option.some.inj (fetch'.symm.trans fetch))
          cases issue with
          | regs _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect | exit _ fetch' effect =>
            have length := added.length_eq
            simp [Wave.outstanding] at length
          | @memory instr size' queue op' _ fetch' effect =>
            cases fetched fetch'
            obtain ⟨location, located, space, queue', -⟩ := located_place ((run n).wave h j).regs addr _ 0 rfl
            obtain ⟨op'', effect', -⟩ := atom_row_expected (Group := Group) (waves := waves) ((run n).wave h j).regs (.global addr 0) location .vm
              .add none one 0 (((run n).wave h j).pc + size') located queue'
            have := effect.symm.trans effect'
            cases this
            simp [Wave.enqueue] at noVm
        · rw [← single]
          exact vm
      refine ⟨[], vector.trans ?_⟩
      have both := List.append_eq_nil_iff.mp idle
      change ((run n).wave h j).vm ++ [op] = _
      rw [(List.append_eq_nil_iff.mp both.1).1, isArrival]
      rfl
    · obtain ⟨tail, before⟩ := now.head member (still member new ▸ late)
      by_cases here : site member = (h, j)
      · refine ⟨tail ++ rest, ?_⟩
        rw [waveAt, here] at before ⊢
        dsimp only at before ⊢
        rw [vm, before]
        rfl
      · refine ⟨tail, ?_⟩
        rw [waveAt, others _ _ here]
        exact before
    · obtain ⟨⟨one, addr, size, fetch⟩, idle, first | ⟨from', stop, value, s, upTo, same, waits⟩⟩ := C.code n member new
      · rw [all, first, Nat.zero_mul]
        exact Nat.zero_le _
      · rcases waits_until C sound upTo same waits with ⟨before, early, left⟩ | ⟨-, inside⟩
        · rw [all, ← same]
          calc came from' member * members = ∑ _other : Fin members, came from' member := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun other _ => (left.all other).trans (landed_mono other early)
        · exact absurd fetch (inside one addr size)
    · exact all ▸ now.ready member (still member new ▸ late)
  · have outside : ∀ h' j', (h', j') ≠ (h, j) → (run (n + 1)).wave h' j' = (run n).wave h' j' := fun h' j' other => by
      rw [after]
      exact Machine.complete_other _ _ _ _ other
    have queues := complete_queues (run n) h j op rest result
    rw [← after] at queues
    have present : op ∈ ((run n).wave h j).outstanding := taken.mem_iff.mpr List.mem_cons_self
    have less : onWay place ((run n).wave h j) = onWay place ((run (n + 1)).wave h j) + (by classical exact if op = arrival place then 1 else 0) := by
      have first := onWay_cons (place := place) taken
      rw [first, onWay_perm (w := rest) (w' := (run (n + 1)).wave h j) (.of_eq queues.2.symm)]
    rcases C.own n h j op present with ⟨isArrival, who, where_⟩ | calm
    · subst isArrival
      rw [ite_eq_left rfl] at less
      have mine : (sent n who) = (sent (n + 1) who) + 1 := by
        rw [waveAt, waveAt, where_]
        exact less
      have foreign : ∀ member, member ≠ who → (waveAt (run (n + 1)) (site member)) = waveAt (run n) (site member) := fun member other =>
        outside _ _ fun same => other (C.apart (same.trans where_.symm))
      have all : came (n + 1) = Function.update (came n) who (came n who + 1) := funext fun member => by
        by_cases same : member = who
        · rw [same, Function.update_self, landed_succ, mine]
          omega
        · rw [Function.update_of_ne same, landed_succ, foreign member same, Nat.sub_self, Nat.add_zero]
      have gone : (sent (n + 1) who) = 0 := by have := now.one who; omega
      have total : ∑ member, came (n + 1) member = ∑ member, came n member + 1 := by
        rw [all, Finset.sum_update_of_mem (Finset.mem_univ who), ← Finset.add_sum_erase _ _ (Finset.mem_univ who),
          Finset.sdiff_singleton_eq_erase]
        omega
      refine ⟨?_, ?_, fun member => ?_, fun member late => ?_, fun member late => ?_⟩
      · rw [all]
        exact .arrive who now.arrivals (now.ready who (by omega))
      · rw [total, after, arrival_lands allowed (counter_settled C n), now.counted, Nat.mod_add_mod]
      all_goals by_cases same : member = who
      · rw [same, gone]; omega
      · rw [foreign member same]; exact now.one member
      · rw [same, gone] at late; omega
      · rw [foreign member same] at late ⊢
        exact now.head member late
      · rw [same, gone] at late; omega
      · rw [foreign member same] at late
        rw [total, all, Function.update_of_ne same]
        exact (now.ready member late).trans (Nat.le_succ _)
    · have other : op ≠ arrival place := by
        rintro rfl
        have lands := arrival_lands (i := j) (rest := rest) allowed (counter_settled C n)
        rw [counter_same fun byte low high => (calm byte low high).2 (run n) h j rest result allowed fun _ => counter_bytes C n byte low high] at lands
        have := ((run n).global.read place).isLt
        unfold counter at lands
        omega
      rw [ite_eq_right other, Nat.add_zero] at less
      have way : ∀ member, (sent (n + 1) member) = sent n member := fun member => by
        by_cases here : site member = (h, j)
        · rw [waveAt, waveAt, here]
          exact less.symm
        · rw [waveAt, waveAt, outside _ _ here]
      have all : came (n + 1) = came n := funext fun member => by rw [landed_succ, way, Nat.sub_self, Nat.add_zero]
      refine ⟨all ▸ now.arrivals, ?_, fun member => way member ▸ now.one member, fun member late => ?_, fun member late => ?_⟩
      · rw [all, ← now.counted, after]
        exact counter_same fun byte low high => (calm byte low high).2 (run n) h j rest result allowed fun _ => counter_bytes C n byte low high
      · obtain ⟨tail, before⟩ := now.head member (way member ▸ late)
        by_cases here : site member = (h, j)
        · rw [waveAt, here] at before ⊢
          dsimp only at before ⊢
          rw [queues.1]
          rcases vm with same | head
          · exact ⟨tail, same.trans before⟩
          · exact absurd (List.cons.inj (head.symm.trans before)).1 other
        · refine ⟨tail, ?_⟩
          rw [waveAt, outside _ _ here]
          exact before
      · exact all ▸ now.ready member (way member ▸ late)

theorem sound_always (C : ClusterRun program run place site) (n : Nat) : Sound program run place site n := by
  induction n using Nat.strong_induction_on with
  | _ n before =>
    cases n with
    | zero => exact sound_start C
    | succ n => exact sound_step C fun k small => before k (by omega)

/-! ### Waits -/

/-- An arrival that has reached the counter was issued before, after the one before it. -/
theorem issued_before (C : ClusterRun program run place site) {member : Fin members} :
    ∀ {n : Nat}, 0 < (sent n member) → ∃ since < n, (sent since member) < (sent (since + 1) member) ∧ came since member = came n member
  | 0, late => absurd late (by rw [C.start.2]; omega)
  | n + 1, late => by
    by_cases new : (sent n member) < (sent (n + 1) member)
    · exact ⟨n, by omega, new, by rw [landed_succ]; omega⟩
    · have one := (sound_always C n).one member
      obtain ⟨since, early, issue, same⟩ := issued_before C (member := member) (n := n) (by omega)
      exact ⟨since, by omega, issue, by rw [same, landed_succ]; omega⟩

/-- While a member waits, it does not arrive again. -/
theorem waits_always (C : ClusterRun program run place site) {member : Fin members} {from' stop value s : Nat}
    (waits : WaitsFor program (waveAt (run from') (site member)) place members (came from' member) stop value s) {n : Nat} (after : from' ≤ n) :
    (∃ before, before ≤ n ∧ ClusterLeft run place site member from' before stop value s) ∨
      (waveAt (run n) (site member)).status = .running ∧ came n member = came from' member := by
  have idle : (sent from' member) = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ready⟩ := waits
    exact onWay_idle ready.idle
  by_contra neither
  push Not at neither
  obtain ⟨staying, changed⟩ := neither
  have none : ∀ k, from' ≤ k → k ≤ n → came k member = came from' member ∧ (sent k member) = 0 := by
    intro k later
    induction k, later using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, idle⟩
    | succ k later step =>
      intro early
      obtain ⟨same, zero⟩ := step (by omega)
      have still : came (k + 1) member = came from' member := by rw [landed_succ, zero, same, Nat.zero_sub, Nat.add_zero]
      refine ⟨still, ?_⟩
      by_contra more
      obtain ⟨⟨one, addr, size, fetch⟩, -⟩ := C.code k member (by omega)
      rcases waits_until C (fun k _ => sound_always C k) later same.symm waits with ⟨before, upTo, left⟩ | ⟨-, inside⟩
      · exact staying before (by omega) left
      · exact inside one addr size fetch
  have same := (none n after le_rfl).1
  rcases waits_until C (fun k _ => sound_always C k) after same.symm waits with ⟨before, upTo, left⟩ | ⟨running, -⟩
  · exact staying before upTo left
  · exact changed running same

/-- An arrival that was issued reaches the counter. -/
theorem lands_fair (C : ClusterRun program run place site) (fair : Machine.Fair program run) {member : Fin members} {n : Nat}
    (late : 0 < (sent n member)) : ∃ k, came n member + 1 ≤ came k member := by
  obtain ⟨k, -, over⟩ := eventually fair (.vm (site member).1 (site member).2) n
    (fun k => 0 < (sent k member) ∧ came n member ≤ came k member) (fun k => came n member + 1 ≤ came k member) ⟨late, le_rfl⟩
    (fun k _ ⟨on, least⟩ => by
      have := landed_succ (run := run) (place := place) (site := site) k member
      have one := (sound_always C k).one member
      by_cases off : (sent (k + 1) member) = 0
      · right; omega
      · left; omega)
    (fun k _ ⟨on, _⟩ => by
      obtain ⟨rest, head⟩ := (sound_always C k).head member on
      exact ⟨_, arrival place, rest, _, head, Machine.allows_coherent .., rfl⟩)
    (fun k _ ⟨on, least⟩ ⟨op, rest, result, head, allowed, after⟩ => by
      obtain ⟨tail, mine⟩ := (sound_always C k).head member on
      obtain ⟨rfl, rfl⟩ := List.cons.inj (head.symm.trans mine)
      have queues := complete_queues (run k) (site member).1 (site member).2 (arrival place) { (run k).wave (site member).1 (site member).2 with vm := rest } result
      rw [← after] at queues
      have less := onWay_cons (place := place) (w := (run k).wave (site member).1 (site member).2) (w' := (run (k + 1)).wave (site member).1 (site member).2)
        (op := arrival place) (by
          rw [queues.2]
          simp only [Wave.outstanding, head, List.cons_append]
          exact .refl _)
      rw [ite_eq_left rfl] at less
      have := landed_succ (run := run) (place := place) (site := site) k member
      unfold waveAt at this
      omega)
  exact ⟨k, over⟩

theorem leaves_fair (C : ClusterRun program run place site) (fair : Machine.Fair program run) {member : Fin members}
    {from' stop value s : Nat}
    (waits : WaitsFor program (waveAt (run from') (site member)) place members (came from' member) stop value s)
    (issued : ∃ n, ∀ other, came from' member ≤ came n other + (sent n other)) :
    ∃ n, ClusterLeft run place site member from' n stop value s := by
  by_contra never
  have inside : ∀ n, from' ≤ n → came n member = came from' member := fun n later =>
    (waits_always C waits later).elim (fun ⟨before, _, left⟩ => absurd ⟨before, left⟩ never) (·.2)
  obtain ⟨n, issued⟩ := issued
  have each : ∀ other, ∃ k, came from' member ≤ came k other := fun other => by
    have one := (sound_always C n).one other
    have := issued other
    by_cases on : 0 < (sent n other)
    · obtain ⟨k, over⟩ := lands_fair C fair on
      exact ⟨k, by omega⟩
    · exact ⟨n, by omega⟩
  choose when_ over using each
  obtain ⟨top, blank, addr, limit, lane, loop, regs, bound, pc, ready⟩ := waits
  let enough := came from' member * members
  have counts : Counts run place enough from' (fun k => ∑ other, came k other)
      (fun n => PollLeft run (site member).1 (site member).2 from' n stop value s (fun k => ∑ other, came k other) enough) :=
    ⟨fun k _ => (sound_always C k).counted, fun k _ => counter_bytes C k, fun k later _ => by
      obtain ⟨-, above, below, -⟩ := rounds_expected _ (sound_always C k).arrivals member
      rw [inside k later] at above below
      have few := C.few
      constructor <;> dsimp only [enough] <;> omega⟩
  obtain ⟨n, later, pc', running, idle, keeps, seen, late, upTo, enough'⟩ :=
    (poll_expected program top stop blank value addr s place enough limit lane run _ (site member).1 (site member).2 from' loop regs bound C.steps
      counts pc ready).2 fair ⟨Finset.univ.sup when_, fun n later => by
        calc enough = ∑ _other : Fin members, came from' member := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun other _ => (over other).trans
            (landed_mono other ((Finset.le_sup (Finset.mem_univ other)).trans later))⟩
  refine never ⟨n, later, pc', running, idle, keeps, fun other => ?_⟩
  have held := inside seen late
  have all := (rounds_expected _ (sound_always C seen).arrivals member).1.mp (held.symm ▸ enough') other
  exact (held ▸ all).trans (landed_mono other upTo)

/-! ### Memory -/

theorem untouched_same (steps : Machine.Trace program run) {since t byte : Nat} (later : since ≤ t)
    (settled : (run since).Settled byte) (untouched : Untouched run since t byte) (g : Group) :
    (run t).global byte = (run since).global byte ∧ (run t).Settled byte := by
  induction t, later using Nat.le_induction with
  | base => exact ⟨rfl, settled⟩
  | succ t later step =>
    obtain ⟨same, settled⟩ := step fun k after before => untouched k after (by omega)
    rcases steps t with still | next
    · rw [still]; exact ⟨same, settled⟩
    refine ⟨?_, settled.step next fun h j op member stores =>
      (untouched t later (by omega) h j op member stores.writes).1 rfl stores⟩
    rw [← same]
    by_contra changed
    obtain ⟨h, i, -, -, op, member, writes, wrong⟩ := Pipeline.changed_step next (g := g) (space := .global) changed
    exact wrong (fun _ => settled) (untouched t later (by omega) h i op member writes)

end Cluster

theorem cluster_sync_expected : ClusterSyncExpected Group waves := by
  intro members program run place site C arrived
  refine ⟨fun n => ⟨(sound_always C n).arrivals, (sound_always C n).counted⟩, fun member from' stop value s waits =>
    ⟨fun n later => (waits_always C waits later).imp_right (·.1), fun fair issued => leaves_fair C fair waits issued⟩, ?_⟩
  intro round n other positive reached
  -- The step at which the arrival reaches the counter.
  have exists_ : ∃ k, round ≤ arrived k other := ⟨n, reached⟩
  classical
  obtain ⟨k, here, first⟩ : ∃ k, round ≤ arrived (k + 1) other ∧ arrived k other < round ∧ k < n := by
    obtain ⟨k, same⟩ : ∃ k, Nat.find exists_ = k + 1 := Nat.exists_eq_succ_of_ne_zero fun zero => by
      have := Nat.find_spec exists_
      rw [zero] at this
      exact absurd this (by simp only [arrived, landed]; omega)
    refine ⟨k, same ▸ Nat.find_spec exists_, Nat.not_le.mp (Nat.find_min exists_ (by omega)), ?_⟩
    have := Nat.find_min' exists_ reached
    omega
  have step : arrived (k + 1) other = _ := landed_succ k other
  have one := (sound_always C k).one other
  change _ = arrived k other + _ at step
  obtain ⟨since, early, issue, same⟩ := issued_before C (member := other) (n := k) (by omega)
  have same : arrived since other = arrived k other := same
  obtain ⟨fetch, idle, -⟩ := C.code since other issue
  refine ⟨since, by omega, by omega, idle, fetch, fun t later => ⟨fun byte settled untouched =>
    untouched_same C.steps later settled untouched (site other).1, fun r dst blank addr offset next zeros => ?_⟩⟩
  obtain ⟨op, effect, -, reads⟩ := Pipeline.add_zero_expected Group waves r (.global addr offset) _ .vm dst blank next rfl rfl zeros
  refine ⟨op, _, rfl, effect, fun g i rest result allowed lane word on address untouched => ?_⟩
  have kept (k : Nat) (small : k < 4) := untouched_same C.steps later (untouched k small).1 (untouched k small).2 g
  rw [reads (run t) g i rest result allowed lane word on address fun _ k small => (kept k small).2.current g]
  have bytes : ∀ k < 4, (run t).global (word + k) = (run since).global (word + k) := fun k small => (kept k small).1
  change (run t).global.read word = _
  rw [Memory.read, Memory.read, bytes 3 (by omega), bytes 2 (by omega), bytes 1 (by omega)]
  exact congrArg _ (bytes 0 (by omega))

end AMDGPU.Lowering.Rows
