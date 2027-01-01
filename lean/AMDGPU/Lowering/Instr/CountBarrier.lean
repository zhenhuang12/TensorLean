import AMDGPU.Lowering.Instr.CountBarrierSpec
import AMDGPU.Lowering.Instr.SharedPoll
import AMDGPU.Lowering.Instr.Stages

/-! Proofs for the barrier with a thread count as one row. -/

namespace AMDGPU.Lowering.Rows

/-! ### The barrier of PTX -/

theorem withCount_append (first second : List (Nat × Nat)) (count : Nat) :
    withCount (first ++ second) count = withCount first count + withCount second count := by
  simp [withCount]

theorem withCount_cons (arrival : Nat × Nat) (rest : List (Nat × Nat)) (count : Nat) :
    withCount (arrival :: rest) count = (if arrival.2 = count then 1 else 0) + withCount rest count := by
  unfold withCount
  by_cases same : arrival.2 = count <;> simp [same, Nat.add_comm]

/-- The arrivals of the round that has begun, for one count. -/
def Rounds.begun (state : Rounds) (count : Nat) : Nat := if state.count = some count then state.warps.length else 0

structure Rounds.Good (state : Rounds) : Prop where
  none : state.warps = [] → state.count = none
  few : ∀ count, state.count = some count → state.warps ≠ [] ∧ 32 * state.warps.length < count

/-- One arrival: the round of its own count ends or gets one more, and the other counts have no round. -/
theorem Rounds.step {state next : Rounds} {arrival : Nat × Nat} (good : state.Good) (whole : 0 < arrival.2 ∧ arrival.2 % 32 = 0)
    (arrive : state.arrive arrival = some next) : next.Good ∧
      (∀ count, count ≠ arrival.2 → state.begun count = 0 ∧ next.begun count = 0) ∧
      (next.ended = state.ended + 1 ∧ state.begun arrival.2 + 1 = arrival.2 / 32 ∧ next.begun arrival.2 = 0 ∨
        next.ended = state.ended ∧ next.begun arrival.2 = state.begun arrival.2 + 1 ∧ next.begun arrival.2 < arrival.2 / 32) := by
  obtain ⟨warp, count⟩ := arrival
  obtain ⟨warps, held, ended⟩ := state
  obtain ⟨positive, multiple⟩ := whole
  simp only at positive multiple
  simp only [Rounds.arrive] at arrive
  split_ifs at arrive with mixed full
  · -- The round is complete.
    cases arrive
    have same : held = some count ∨ (warps = [] ∧ held = none) := by
      by_cases empty : warps = []
      · exact .inr ⟨empty, good.none empty⟩
      · exact .inl (by by_contra other; exact mixed ⟨empty, other⟩)
    refine ⟨⟨fun _ => rfl, fun _ found => by cases found⟩, fun other apart => ⟨?_, rfl⟩, .inl ⟨rfl, ?_, rfl⟩⟩
    · rcases same with rfl | ⟨-, rfl⟩ <;> simp [Rounds.begun, Ne.symm apart]
    · rw [List.length_append, List.length_singleton] at full
      rcases same with rfl | ⟨rfl, rfl⟩
      · have := (good.few count rfl).2
        simp only [Rounds.begun, ite_true] at this ⊢
        omega
      · simp only [Rounds.begun, List.length_nil] at full ⊢
        simp only [reduceCtorEq, ite_false]
        omega
  · cases arrive
    have same : held = some count ∨ (warps = [] ∧ held = none) := by
      by_cases empty : warps = []
      · exact .inr ⟨empty, good.none empty⟩
      · exact .inl (by by_contra other; exact mixed ⟨empty, other⟩)
    rw [List.length_append, List.length_singleton] at full
    refine ⟨⟨fun empty => by simp at empty, fun other found => ?_⟩, fun other apart => ⟨?_, ?_⟩, .inr ⟨rfl, ?_, ?_⟩⟩
    · cases found
      exact ⟨by simp, by simp only [List.length_append, List.length_singleton]; omega⟩
    · rcases same with rfl | ⟨-, rfl⟩ <;> simp [Rounds.begun, Ne.symm apart]
    · simp [Rounds.begun, Ne.symm apart]
    · rcases same with rfl | ⟨rfl, rfl⟩ <;> simp [Rounds.begun]
    · simp only [Rounds.begun, ite_true, List.length_append, List.length_singleton]
      omega

theorem Rounds.rises : ∀ (later : List (Nat × Nat)) (state next : Rounds), later.foldlM Rounds.arrive state = some next →
    state.ended ≤ next.ended
  | [], _, _, same => by cases same; exact le_rfl
  | arrival :: later, state, next, same => by
    rw [List.foldlM_cons] at same
    cases first : state.arrive arrival with
    | none => rw [first] at same; cases same
    | some middle =>
      rw [first] at same
      refine le_trans ?_ (Rounds.rises later middle next same)
      simp only [Rounds.arrive] at first
      split_ifs at first <;> cases first <;> simp

/-- The arrivals of one count fill its rounds: what they leave over is the round that has begun. -/
theorem Rounds.fills : ∀ (arrivals : List (Nat × Nat)) (state next : Rounds) (log : Nat → Nat), state.Good →
    (∀ arrival ∈ arrivals, 0 < arrival.2 ∧ arrival.2 % 32 = 0) → arrivals.foldlM Rounds.arrive state = some next →
    (∀ count, 0 < count → count % 32 = 0 → log count % (count / 32) = state.begun count) →
    next.Good ∧ ∀ count, 0 < count → count % 32 = 0 → (log count + withCount arrivals count) % (count / 32) = next.begun count
  | [], _, _, _, good, _, same, held => by cases same; exact ⟨good, held⟩
  | arrival :: later, state, next, log, good, whole, same, held => by
    rw [List.foldlM_cons] at same
    cases first : state.arrive arrival with
    | none => rw [first] at same; cases same
    | some middle =>
      rw [first] at same
      obtain ⟨good', others, own⟩ := Rounds.step good (whole arrival (.head _)) first
      have result := Rounds.fills later middle next (fun count => log count + if arrival.2 = count then 1 else 0) good'
        (fun other member => whole other (.tail _ member)) same fun count positive multiple => ?_
      · refine ⟨result.1, fun count positive multiple => ?_⟩
        rw [withCount_cons, ← Nat.add_assoc]
        exact result.2 count positive multiple
      by_cases mine : arrival.2 = count
      · subst mine
        have old := held arrival.2 positive multiple
        rw [ite_eq_left rfl, ← Nat.mod_add_mod, old]
        rcases own with ⟨-, last, zero⟩ | ⟨-, more, few⟩
        · rw [last, zero, Nat.mod_self]
        · rw [← more, Nat.mod_eq_of_lt few]
      · rw [ite_eq_right mine, Nat.add_zero, held count positive multiple, (others count (Ne.symm mine)).1, (others count (Ne.symm mine)).2]

/-- While a round with the count `count` is open, it ends with the arrival that fills it. -/
theorem Rounds.ends (count : Nat) (multiple : count % 32 = 0) : ∀ (later : List (Nat × Nat)) (state next : Rounds), state.Good → state.count = some count →
    (∀ arrival ∈ later, 0 < arrival.2 ∧ arrival.2 % 32 = 0) → later.foldlM Rounds.arrive state = some next →
    (state.ended < next.ended ↔ count / 32 ≤ state.warps.length + withCount later count)
  | [], state, _, good, open_, _, same => by
    cases same
    have := (good.few count open_).2
    simp only [lt_irrefl, withCount, List.filter_nil, List.length_nil, false_iff]
    omega
  | arrival :: later, state, next, good, open_, whole, same => by
    rw [List.foldlM_cons] at same
    cases first : state.arrive arrival with
    | none => rw [first] at same; cases same
    | some middle =>
      rw [first] at same
      have mine : arrival.2 = count := by
        simp only [Rounds.arrive, open_] at first
        split_ifs at first with mixed
        all_goals
          by_contra other
          exact mixed ⟨(good.few count open_).1, fun equal => other (Option.some.inj equal).symm⟩
      have begun : state.begun count = state.warps.length := by simp [Rounds.begun, open_]
      obtain ⟨good', -, own⟩ := Rounds.step good (whole arrival (.head _)) first
      rw [mine, begun] at own
      rw [withCount_cons, ite_eq_left mine]
      rcases own with ⟨more, last, -⟩ | ⟨still, more, few⟩
      · have := Rounds.rises later middle next same
        constructor <;> intro <;> omega
      · have open' : middle.count = some count := by
          by_contra other
          rw [Rounds.begun, ite_eq_right other] at more
          omega
        rw [← still, Rounds.ends count multiple later middle next good' open' (fun other member => whole other (.tail _ member)) same]
        rw [Rounds.begun, ite_eq_left open'] at more
        constructor <;> intro <;> omega

theorem history_expected : HistoryExpected := by
  intro before later warp count state state' whole first second
  have start : ({} : Rounds).Good := ⟨fun _ => rfl, fun _ found => by cases found⟩
  obtain ⟨positive, multiple⟩ := whole (warp, count) (by simp)
  simp only at positive multiple
  obtain ⟨good, left⟩ := Rounds.fills before {} state (fun _ => 0) start (fun other member => whole other (by simp [member])) first
    fun _ _ _ => by simp [Rounds.begun]
  have left := left count positive multiple
  rw [Nat.zero_add] at left
  rw [Rounds.after, List.foldlM_append] at second
  rw [Rounds.after] at first
  rw [first] at second
  change (later.foldlM Rounds.arrive =<< state.arrive (warp, count)) = some state' at second
  cases one : state.arrive (warp, count) with
  | none => rw [one] at second; cases second
  | some middle =>
    rw [one] at second
    change later.foldlM Rounds.arrive middle = some state' at second
    obtain ⟨good', -, own⟩ := Rounds.step good ⟨positive, multiple⟩ one
    simp only at own
    rw [withCount_append, withCount_cons, ite_eq_left rfl]
    have split := Nat.div_add_mod (withCount before count) (count / 32)
    rw [left] at split
    have next : (withCount before count / (count / 32) + 1) * (count / 32) =
        count / 32 * (withCount before count / (count / 32)) + count / 32 := by rw [Nat.succ_mul, Nat.mul_comm]
    rw [next]
    rcases own with ⟨more, last, -⟩ | ⟨still, more, few⟩
    · have := Rounds.rises later middle state' second
      constructor <;> intro <;> omega
    · have open' : middle.count = some count := by
        by_contra other
        rw [Rounds.begun, ite_eq_right other] at more
        omega
      rw [← still, Rounds.ends count multiple later middle state' good' open' (fun other member => whole other (by simp [member])) second]
      rw [Rounds.begun, ite_eq_left open'] at more
      constructor <;> intro <;> omega

/-! ### The start of the round -/

theorem scalar_step (op : SOp2) (dst : Nat) (a b : SSrc) (r : Regs) :
    ∃ r', Run [.sop2 op dst a b] r r' ∧ r'.sgpr dst = op.eval (r.ssrc a) (r.ssrc b) ∧ Keeps r r' [] [dst] := by
  refine ⟨_, run_single fun _ => rfl, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp
  · simp only [List.mem_singleton] at outside
    simp [outside]

theorem remainder_run {c : CountRegs} (apart : c.Apart) {expected : Nat} (positive : 0 < expected) : ∀ (m : Nat) (r : Regs),
    2 ^ m * expected ≤ 2 ^ 32 → (r.sgpr c.expected).toNat = expected → (r.sgpr c.s).toNat < 2 ^ m * expected →
    ∃ r', Run (c.remainder m) r r' ∧ (r'.sgpr c.s).toNat = (r.sgpr c.s).toNat % expected ∧ Keeps r r' [] [c.s, c.t]
  | 0, r, _, _, small => ⟨r, .nil r, by rw [Nat.mod_eq_of_lt (by omega)], fun _ _ => rfl, fun _ _ => rfl⟩
  | m + 1, r, fits, holds, small => by
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ := scalar_step .lshlB32 c.t (.reg c.expected) (.lit (BitVec.ofNat 32 m)) r
    obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_step .subU32 c.t (.reg c.s) (.reg c.t) r₁
    obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_step .minU32 c.s (.reg c.s) (.reg c.t) r₂
    have keeps := (keeps₁.append keeps₂).append keeps₃
    have double : 2 ^ (m + 1) * expected = 2 * (2 ^ m * expected) := by rw [pow_succ]; ring
    have less : m < 32 := by
      by_contra large
      have : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul this positive
      omega
    have shifted : (r₁.sgpr c.t).toNat = 2 ^ m * expected := by
      rw [value₁]
      change (r.sgpr c.expected <<< ((BitVec.ofNat 32 m).toNat % 32)).toNat = _
      rw [BitVec.toNat_shiftLeft, holds, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32), Nat.mod_eq_of_lt less,
        Nat.shiftLeft_eq, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have same₁ : r₁.sgpr c.s = r.sgpr c.s := keeps₁.2 _ (by simpa using apart.sT)
    have same₂ : r₂.sgpr c.s = r.sgpr c.s := (keeps₂.2 _ (by simpa using apart.sT)).trans same₁
    have difference : (r₂.sgpr c.t).toNat = (2 ^ 32 - 2 ^ m * expected + (r.sgpr c.s).toNat) % 2 ^ 32 := by
      rw [value₂]
      change (r₁.sgpr c.s - r₁.sgpr c.t).toNat = _
      rw [BitVec.toNat_sub, shifted, same₁]
    have bound := (r.sgpr c.s).isLt
    have least : (r₃.sgpr c.s).toNat = if 2 ^ m * expected ≤ (r.sgpr c.s).toNat then (r.sgpr c.s).toNat - 2 ^ m * expected
        else (r.sgpr c.s).toNat := by
      rw [value₃]
      change (if (r₂.sgpr c.s).ult (r₂.sgpr c.t) then r₂.sgpr c.s else r₂.sgpr c.t).toNat = _
      rw [same₂, BitVec.ult, difference]
      have some_ : 0 < 2 ^ m * expected := Nat.mul_pos (Nat.two_pow_pos m) positive
      split_ifs with first second second
      · have := of_decide_eq_true first
        omega
      · rfl
      · rw [difference]; omega
      · have : ¬ _ := fun less => first (decide_eq_true less)
        omega
    have held : (r₃.sgpr c.expected).toNat = expected := by
      rw [keeps.2 _ (by simp [apart.expectedS, apart.expectedT]), holds]
    obtain ⟨r', run, value, keeps'⟩ := remainder_run apart positive m r₃ (by omega) held (by rw [least]; split_ifs <;> omega)
    refine ⟨r', ((run₁.append run₂).append run₃).append run, ?_, (keeps.append keeps').mono (by simp) (by simp)⟩
    rw [value, least]
    split_ifs with large
    · rw [← Nat.sub_add_cancel large, Nat.mul_comm, Nat.add_sub_cancel, Nat.add_mul_mod_self_left]
    · rfl

theorem origin_run {c : CountRegs} (apart : c.Apart) {expected m : Nat} (positive : 0 < expected) (fits : 2 ^ m * expected ≤ 2 ^ 32)
    (r : Regs) (lane : Fin 64) (one : ∀ other : Fin 64, r.exec[other] = decide (other = lane))
    (holds : (r.sgpr c.expected).toNat = expected) (small : ((r.vgpr c.old)[lane]).toNat < 2 ^ m * expected) :
    ∃ r', Run (c.origin m) r r' ∧
      (r'.sgpr c.base).toNat = ((r.vgpr c.old)[lane]).toNat - ((r.vgpr c.old)[lane]).toNat % expected ∧
      Keeps r r' [] [c.s, c.t, c.base] := by
  let r₁ := r.setAll [.s c.s (r.vgpr c.old)[lane]]
  have run₁ : Run [.readfirstlane c.s c.old] r r₁ := run_single fun next => read_only r c.s c.old next lane one
  let r₂ := r₁.setAll [.s c.base (r₁.sgpr c.s)]
  have run₂ : Run [.smov c.base (.reg c.s)] r₁ r₂ := run_single fun _ => rfl
  have first : ∀ index : Nat, r₁.sgpr index = if index = c.s then (r.vgpr c.old)[lane] else r.sgpr index := fun index => by simp [r₁]
  have second : ∀ index : Nat, r₂.sgpr index = if index = c.base then r₁.sgpr c.s else r₁.sgpr index := fun index => by simp [r₂]
  have s₂ : r₂.sgpr c.s = (r.vgpr c.old)[lane] := by rw [second, ite_eq_right apart.sBase, first, ite_eq_left rfl]
  have keeps₂ : Keeps r r₂ [] [c.s, c.t, c.base] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    rw [second, ite_eq_right outside.2.2, first, ite_eq_right outside.1]⟩
  have held : (r₂.sgpr c.expected).toNat = expected := by
    rw [keeps₂.2 _ (by simp [apart.expectedS, apart.expectedT, apart.expectedBase]), holds]
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := remainder_run apart positive m r₂ fits held (by rw [s₂]; exact small)
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := scalar_step .subU32 c.base (.reg c.base) (.reg c.s) r₃
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, ?_, ((keeps₂.append keeps₃).append keeps₄).mono (by simp) (by simp)⟩
  have base : r₃.sgpr c.base = (r.vgpr c.old)[lane] := by
    rw [keeps₃.2 _ (by simp [Ne.symm apart.sBase, Ne.symm apart.tBase]), second, ite_eq_left rfl, first, ite_eq_left rfl]
  rw [value₄]
  change (r₃.sgpr c.base - r₃.sgpr c.s).toNat = _
  rw [BitVec.toNat_sub, base, value₃, s₂]
  have := Nat.mod_le ((r.vgpr c.old)[lane]).toNat expected
  have := ((r.vgpr c.old)[lane]).isLt
  omega

/-! ### The row -/

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem count_barrier_expected : CountBarrierExpected Group waves := by
  intro program g i run arrivals c sync m expected place from' pc stop lane r behind placed apart more positive fits steps running at_
    safe one blank limit addr holds history
  have period : 2 ≤ 2 ^ m * expected := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) more
    have := Nat.mul_le_mul this positive
    omega
  let keep (q : Regs) : Prop := q.exec = r.exec ∧ q.sgpr c.expected = r.sgpr c.expected ∧ q.vgpr c.blank = r.vgpr c.blank ∧
    q.vgpr c.limit = r.vgpr c.limit ∧ q.vgpr c.addr = r.vgpr c.addr
  -- The arrival, up to the `s_waitcnt` behind it.
  let Arrived (stop n : Nat) : Prop := Rests g i stop (run n) ∧ ∃ settled t, from' ≤ settled ∧ settled ≤ t ∧ t < n ∧
    Arrives run arrivals g i from' t ∧ ((run settled).wave g i).outstanding = [] ∧ keep ((run settled).wave g i).regs ∧
    Keeps ((run settled).wave g i).regs ((run n).wave g i).regs [c.old] [] ∧
    ((((run n).wave g i).regs.vgpr c.old)[lane]).toNat = arrivals t % (2 ^ m * expected)
  have arrival : ∀ {stop}, PlacedAt program pc (arriveCode (some c.old) c.limit c.addr) stop →
      Comes program g i run from' pc (arriveCode (some c.old) c.limit c.addr) (Arrived stop) := by
    intro stop placed
    cases placed with
    | @cons _ _ size _ _ fetch placed =>
    refine Comes.append (first := [waitAll]) (.cons fetch (.nil _)) (Comes.settle (keep := keep) steps fetch running at_
      ⟨rfl, rfl, rfl, rfl, rfl⟩ fun op member q views kept => ?_) fun k after there => ?_
    · obtain ⟨exec, scalar, vector⟩ := safe op member q views
      exact ⟨exec.trans kept.1, scalar.trans kept.2.1, (vector _ (by simp)).trans kept.2.2.1, (vector _ (by simp)).trans kept.2.2.2.1,
        (vector _ (by simp)).trans kept.2.2.2.2⟩
    obtain ⟨resting, kept⟩ := there
    obtain ⟨op, effect, lands⟩ := round_arrive_expected (Group := Group) (waves := waves) ((run k).wave g i).regs c.old c.limit c.addr
      place (2 ^ m * expected) 0 lane (by omega) fits (by rw [kept.1]; exact one) (by rw [kept.2.2.2.1]; exact limit)
      (by rw [kept.2.2.2.2]; exact addr)
    have effect' : ∀ next, (Instr.atomic .inc (some c.old) (.lds c.addr 0) c.limit 0).effect ((run k).wave g i).regs next =
        .memory .lgkm op := by
      intro next
      rw [← effect]
      simp only [Instr.effect]
    refine (Comes.memory (r := ((run k).wave g i).regs)
      (lands := fun a b => (∀ total, ((a.lds g).read place).toNat = total % (2 ^ m * expected) →
        ((b.lds g).read place).toNat = (total + 1) % (2 ^ m * expected) ∧
          (((b.wave g i).regs.vgpr c.old)[lane]).toNat = total % (2 ^ m * expected)) ∧
        Keeps ((run k).wave g i).regs (b.wave g i).regs [c.old] [])
      steps placed resting rfl effect' (Instr.atomic_calm (effect' 0)) fun t rest result _ allowed same => ?_).weaken
      fun n later goal => ?_
    · obtain ⟨counts, -, -, -, keeps⟩ := lands (run t) g i rest result allowed
      exact ⟨counts, same ▸ keeps⟩
    · obtain ⟨resting', t, early, before, pending, -, complete, ⟨counts, keeps⟩, regs⟩ := goal
      obtain ⟨word, old⟩ := counts _ (history t (by omega)).1
      refine ⟨resting', k, t, after, by omega, before, ⟨by omega, by rw [pending]; rfl, complete, ?_⟩, resting.idle, kept,
        by rw [regs]; exact keeps, by rw [regs]; exact old⟩
      rcases (history t (by omega)).2 with still | next
      · rw [(history (t + 1) (by omega)).1, still] at word
        have split := Nat.mod_add_mod (arrivals t) (2 ^ m * expected) 1
        have small := Nat.mod_lt (arrivals t) (show 0 < 2 ^ m * expected by omega)
        rw [← word] at split
        by_cases last : arrivals t % (2 ^ m * expected) + 1 = 2 ^ m * expected
        · rw [last, Nat.mod_self] at split
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at split
          omega
      · exact next
  have rises : ∀ a b, from' ≤ a → a ≤ b → arrivals a ≤ arrivals b := by
    intro a b after before
    induction b, before using Nat.le_induction with
    | base => exact le_rfl
    | succ b later step => rcases (history b (after.trans later)).2 with same | same <;> omega
  cases sync with
  | false =>
    have whole := arrival placed
    have finish : ∀ n, Arrived stop n → behind n := fun n ⟨resting, settled, t, a₁, a₂, a₃, arrives, idle, _, keeps, _⟩ =>
      ⟨resting, settled, t, a₁, a₂, a₃, arrives, idle, keeps.mono (by simp) (by simp), fun impossible => by cases impossible⟩
    refine ⟨fun n later => ?_, fun fair _ => ?_⟩
    · rcases whole.safe n later with ⟨k, -, before, holds⟩ | ⟨status, passed, inside, here⟩
      · exact .inl ⟨k, before, finish k holds⟩
      · exact .inr ⟨status, passed, inside.trans (List.prefix_append ..), here⟩
    · obtain ⟨k, -, holds⟩ := whole.fair fair
      exact ⟨k, finish k holds⟩
  | true =>
    obtain ⟨top, branch, offset, size, placed, loop⟩ := placed
    obtain ⟨middle, placed₁, placed₂⟩ := placed.split
    -- Then the start of the round.
    let Ready (n : Nat) : Prop := Rests g i top (run n) ∧ ∃ settled t, from' ≤ settled ∧ settled ≤ t ∧ t < n ∧
      Arrives run arrivals g i from' t ∧ ((run settled).wave g i).outstanding = [] ∧ keep ((run settled).wave g i).regs ∧
      Keeps ((run settled).wave g i).regs ((run n).wave g i).regs [c.old] [c.s, c.t, c.base] ∧
      (((run n).wave g i).regs.sgpr c.base).toNat = arrivals t / expected * expected % (2 ^ m * expected)
    have prepared : Comes program g i run from' pc (arriveCode (some c.old) c.limit c.addr ++ c.origin m) Ready := by
      refine Comes.append placed₁ (arrival placed₁) fun k after there => ?_
      obtain ⟨resting, settled, t, a₁, a₂, a₃, arrives, idle, kept, keeps, old⟩ := there
      have exec : ((run k).wave g i).regs.exec = r.exec := (keeps.sameExec (by simp)).trans kept.1
      have held : ((run k).wave g i).regs.sgpr c.expected = r.sgpr c.expected := (keeps.2 _ (by simp)).trans kept.2.1
      obtain ⟨r', line, base, keeps'⟩ := origin_run apart positive fits ((run k).wave g i).regs lane (by rw [exec]; exact one)
        (by rw [held]; exact holds) (by rw [old]; exact Nat.mod_lt _ (by omega))
      refine (Comes.line line steps placed₂ resting rfl).weaken fun n later goal => ?_
      refine ⟨goal.1, settled, t, a₁, a₂, by omega, arrives, idle, kept, by rw [goal.2]; exact (keeps.append keeps').mono (by simp) (by simp), ?_⟩
      rw [goal.2, base, old]
      have split := Nat.mod_mul_left_mod (arrivals t) (2 ^ m) expected
      rw [split]
      have whole := Nat.div_add_mod (arrivals t) expected
      have parts : arrivals t % (2 ^ m * expected) = arrivals t % expected + expected * (arrivals t / expected % 2 ^ m) := by
        rw [Nat.mul_comm (2 ^ m), Nat.mod_mul]
      rw [parts, Nat.add_sub_cancel_left, Nat.mul_mod_mul_right, Nat.mul_comm]
    -- Then the wait.
    have waits : ∀ k, from' ≤ k → Ready k →
        (∀ n, k ≤ n → (∃ before, before ≤ n ∧ behind before) ∨ Inside program top c.turn ((run n).wave g i)) ∧
        (Machine.Fair program run → (∀ t, Arrives run arrivals g i from' t → (∀ n, n ≤ t → ¬behind n) →
          ∃ n, t < n ∧ (arrivals t / expected + 1) * expected ≤ arrivals n ∧ ∀ k, n ≤ k → (∀ j, j ≤ k → ¬behind j) →
            arrivals k < arrivals t / expected * expected + 2 ^ m * expected) → ∃ n, behind n) := by
      rintro k after ⟨resting, settled, t, a₁, a₂, a₃, arrives, idle, kept, keeps, base⟩
      have exec : ((run k).wave g i).regs.exec = r.exec := (keeps.sameExec (by simp [apart.s, apart.t, apart.base])).trans kept.1
      have vector : ∀ index : Nat, c.old ≠ index → ((run k).wave g i).regs.vgpr index = ((run settled).wave g i).regs.vgpr index :=
        fun index away => keeps.1 index (by simpa using Ne.symm away)
      have held : ((run k).wave g i).regs.sgpr c.expected = r.sgpr c.expected :=
        (keeps.2 _ (by simp [apart.expectedS, apart.expectedT, apart.expectedBase])).trans kept.2.1
      -- The test of the wait for a word read at step `n`.
      let again (n : Nat) : Prop := SCmp.ltU32.eval ((((run n).memory g .lds).read place) - ((run k).wave g i).regs.ssrc (.reg c.base))
        (((run k).wave g i).regs.ssrc (.reg c.expected)) = true
      have tells : ∀ n, k ≤ n → arrivals n < arrivals t / expected * expected + 2 ^ m * expected →
          (again n ↔ arrivals n < (arrivals t / expected + 1) * expected) := by
        intro n later most
        have least : arrivals t / expected * expected ≤ arrivals n := (Nat.div_mul_le_self ..).trans (rises t n (by omega) (by omega))
        have reg : (((run k).wave g i).regs.ssrc (.reg c.expected)).toNat = expected := by
          change (((run k).wave g i).regs.sgpr c.expected).toNat = _
          rw [held]; exact holds
        have origin : (((run k).wave g i).regs.ssrc (.reg c.base)).toNat = arrivals t / expected * expected % (2 ^ m * expected) := base
        have word : (((run n).memory g .lds).read place).toNat = arrivals n % (2 ^ m * expected) := (history n (by omega)).1
        change BitVec.ult _ _ = true ↔ _
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, reg, origin, word]
        exact round_distance (Nat.dvd_mul_left ..) (by omega) fits least most
      have finish : ∀ n, LeftAt run g i k n stop c.old c.s (fun n => ¬again n) → ∃ before, before ≤ n ∧ behind before := by
        rintro n ⟨later, pc', status, idle', keeps', seen, from_, before, over⟩
        refine ⟨n, le_rfl, ⟨status, pc', idle'⟩, settled, t, a₁, a₂, by omega, arrives, idle,
          (keeps.append keeps').mono (by simp) (by simp), fun _ => ⟨seen, by omega, before, ?_⟩⟩
        by_contra early
        -- The round has not ended, so the wave is not a whole period behind.
        have room : (arrivals t / expected + 1) * expected ≤ arrivals t / expected * expected + 2 ^ m * expected := by
          rw [Nat.succ_mul]
          have := Nat.le_mul_of_pos_left expected (Nat.two_pow_pos m)
          omega
        exact over ((tells seen from_ (by omega)).mpr (not_le.mp early))
      obtain ⟨safety, progress⟩ := poll_general (done := fun n => ¬again n) (space := .lds) (test := .ltU32) (edge := .reg c.expected)
        (stop := stop) (place := place) (lane := lane) ⟨branch, offset, size, loop⟩
        ⟨apart.blank, apart.addr, apart.high, apart.s, by simpa using Ne.symm apart.sBase⟩
        (by simpa using apart.expectedS) steps (fun n later none k' after' before' => not_not.symm) nofun resting.pc resting.running resting.idle
        (by rw [exec]; exact one) (by rw [vector _ apart.blank, kept.2.2.1]; exact blank)
        (by change (((run k).wave g i).regs.vgpr c.addr)[lane].toNat = place; rw [vector _ apart.addr, kept.2.2.2.2]; exact addr)
      refine ⟨fun n later => ?_, fun fair ends => ?_⟩
      · rcases safety n later with ⟨before, early, left⟩ | inside
        · obtain ⟨b, early', holds⟩ := finish before left
          exact .inl ⟨b, early'.trans early, holds⟩
        · exact .inr inside
      · by_contra never
        have none : ∀ n, ¬behind n := fun n here => never ⟨n, here⟩
        obtain ⟨n, later, enough, near⟩ := ends t arrives fun n _ => none n
        obtain ⟨n', left⟩ := progress fair ⟨max n k, fun n' later' => by
          rw [tells n' (by omega) (near n' (by omega) fun j _ => none j), Nat.not_lt]
          exact enough.trans (rises n n' (by omega) (by omega))⟩
        obtain ⟨b, -, here⟩ := finish n' left
        exact none b here
    refine ⟨fun n later => ?_, fun fair ends => ?_⟩
    · rcases prepared.safe n later with ⟨k, after, before, ready⟩ | ⟨status, passed, inside, here⟩
      · rcases (waits k after ready).1 n before with gone | ⟨status, passed, inside, here⟩
        · exact .inl gone
        · refine .inr ⟨status, (arriveCode (some c.old) c.limit c.addr ++ c.origin m) ++ passed, ?_, placed.join here⟩
          change _ <+: arriveCode _ _ _ ++ (c.origin m ++ c.turn)
          rw [← List.append_assoc]
          exact (List.prefix_append_right_inj _).mpr inside
      · refine .inr ⟨status, passed, inside.trans ?_, here⟩
        change _ <+: arriveCode _ _ _ ++ (c.origin m ++ c.turn)
        rw [← List.append_assoc]
        exact List.prefix_append ..
    · obtain ⟨k, after, ready⟩ := prepared.fair fair
      exact (waits k after ready).2 fair (ends rfl)

end AMDGPU.Lowering.Rows
