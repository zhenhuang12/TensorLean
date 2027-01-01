import AMDGPU.Lowering.Instr.Among
import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.Divide
import AMDGPU.Lowering.Instr.Phase

/-! Proofs for the mbarrier instructions as whole rows. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

/-! ### Waiting for whatever is outstanding -/

/-- While the wave issues nothing, its operations complete. -/
theorem Among.settling {start m : Machine Group waves} {count : Nat} {keep : Regs → Prop}
    (run : Among program g i own start count m) (zero : count = 0) (running : (start.wave g i).status = .running)
    (kept : keep (start.wave g i).regs)
    (safe : ∀ op ∈ (start.wave g i).outstanding, ∀ (q : Regs) views, keep q → keep (q.setAll (op.loaded views))) :
    (m.wave g i).status = .running ∧ (m.wave g i).pc = (start.wave g i).pc ∧ keep (m.wave g i).regs ∧
      (m.wave g i).outstanding.Sublist (start.wave g i).outstanding := by
  induction run with
  | start => exact ⟨running, rfl, kept, .refl _⟩
  | issue => cases zero
  | other _ _ wave _ ih => rw [wave]; exact ih zero
  | release _ waiting _ ih =>
    rw [(ih zero).1] at waiting
    cases waiting
  | complete _ acts serves ih =>
    obtain ⟨status, pc, holds, fewer⟩ := ih zero
    obtain ⟨before, op, after, rest, result, member, left, regs, status', pc', -, rfl⟩ := serves_takes acts serves
    rw [complete_wave]
    rw [member] at fewer
    refine ⟨status'.trans status, pc'.trans pc, ?_, ?_⟩
    · refine safe op (fewer.subset (by simp)) _ _ ?_
      rw [regs]
      exact holds
    · change rest.outstanding.Sublist _
      rw [left]
      exact ((List.sublist_cons_self op after).append_left before).trans fewer

/-- An outstanding operation can complete. -/
theorem serve_some (m : Machine Group waves) (some_ : (m.wave g i).outstanding ≠ []) :
    ∃ m' agent, Machine.Agent.Acts program m m' agent ∧ agent.Serves g i := by
  cases vm : (m.wave g i).vm with
  | cons head rest => exact ⟨_, .vm g i, ⟨head, rest, _, vm, m.allows_coherent g head, rfl⟩, rfl⟩
  | nil =>
    cases lgkm : (m.wave g i).lgkm with
    | cons head rest =>
      exact ⟨_, .lgkm g i 0, ⟨[], head, rest, _, rfl, lgkm, .inr (by simp), m.allows_coherent g head, rfl⟩, rfl⟩
    | nil =>
      cases flat : (m.wave g i).flat with
      | cons head rest => exact ⟨_, .flat g i 0, ⟨[], head, rest, _, rfl, flat, m.allows_coherent g head, rfl⟩, rfl⟩
      | nil => simp [Wave.outstanding, vm, lgkm, flat] at some_

theorem Among.drained : ∀ (count : Nat) (m : Machine Group waves), (m.wave g i).outstanding.length = count →
    ∃ m', Among program g i own m 0 m' ∧ (m'.wave g i).outstanding = [] := by
  intro count
  induction count with
  | zero => exact fun m none => ⟨m, .start, List.eq_nil_of_length_eq_zero none⟩
  | succ count ih =>
    intro m length
    obtain ⟨m₁, agent, acts, serves⟩ := serve_some (program := program) (g := g) (i := i) m fun none => by simp [none] at length
    have shorter : (m₁.wave g i).outstanding.length = count := by
      obtain ⟨before, op, after, rest, result, member, left, -, -, -, -, rfl⟩ := serves_takes acts serves
      rw [complete_wave]
      change rest.outstanding.length = _
      rw [member] at length
      rw [left]
      simp only [List.length_append, List.length_cons] at length ⊢
      omega
    obtain ⟨m₂, run, idle⟩ := ih m₁ shorter
    exact ⟨m₂, (Among.complete .start acts serves).trans run, idle⟩

theorem settle_expected : SettleExpected Group waves := by
  intro program g i own start keep pc size fetch running here kept safe
  refine ⟨fun issued m run enough => ?_, fun issued m run few => ?_⟩
  · obtain ⟨mid, w, before, issue, rest⟩ := run.first enough
    obtain ⟨-, pc', holds, -⟩ := before.settling rfl running kept safe
    obtain ⟨idle, rfl⟩ := waitAll_issue (size := size) (by rw [pc', here]; exact fetch) issue
    refine ⟨_, before.issue issue, rest, ⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [setWave_wave]
    · exact issue.running
    · rw [pc', here]
    · exact idle
    · exact holds
  · cases Nat.lt_one_iff.mp few
    obtain ⟨m', drains, idle⟩ := Among.drained (program := program) (own := own) (g := g) (i := i) _ m rfl
    obtain ⟨status, pc', -, -⟩ := (run.trans drains).settling rfl running kept safe
    exact ⟨_, drains.issue (waitAll_passes status (by rw [pc', here]; exact fetch) idle)⟩

theorem Phase.announce_arrive (p : Phase) (valid : p.Valid) : p.announce.arrive 1 = p := by
  have := valid.open_
  rw [announce, arrive, close]
  simp only [Nat.add_sub_cancel]
  rw [ite_eq_right (by omega)]

theorem announced_arrival_expected : AnnouncedArrivalExpected Group waves := by
  intro program g i own start keep place pc stop placed running here kept safe
  obtain ⟨size, fetch, rfl⟩ : ∃ size, program pc = some (waitAll, size) ∧ stop = pc + size := by
    cases placed with
    | cons fetch rest =>
      cases rest
      exact ⟨_, fetch, rfl⟩
  refine ⟨fun issued m run enough => ?_, (settle_expected program g i own start keep pc size fetch running here kept safe).2⟩
  obtain ⟨mid, w, before, issue, rest⟩ := run.first enough
  obtain ⟨-, pc', holds, -⟩ := before.settling rfl running kept safe
  obtain ⟨idle, rfl⟩ := waitAll_issue (size := size) (by rw [pc', here]; exact fetch) issue
  refine ⟨_, before.issue issue, rest, ⟨?_, ?_, ?_⟩, ?_, mid, _, ⟨before.reachable, .issue g i issue, .start⟩, idle, rfl, rfl,
    fun p valid => ⟨p.announce_arrive valid, fun same => ?_⟩⟩
  · rw [setWave_wave]; exact issue.running
  · rw [setWave_wave, pc', here]
  · rw [setWave_wave]; exact idle
  · rw [setWave_wave]; exact holds
  · rw [p.announce_arrive valid]
    exact same

/-! ### The word of a phase -/

theorem Phase.arrivals_valid (count : Nat) : ∀ p : Phase, p.Valid → p.tx = 0 →
    (p.arrivals count).Valid ∧ (p.arrivals count).tx = 0 ∧ (p.arrivals count).expected = p.expected := by
  induction count with
  | zero => exact fun p valid none_ => ⟨valid, none_, rfl⟩
  | succ count step =>
    intro p valid none_
    obtain ⟨valid', none', size⟩ := p.arrive_valid valid none_
    obtain ⟨valid'', none'', size'⟩ := step _ valid' none'
    exact ⟨valid'', none'', size'.trans size⟩

theorem Phase.odd_word (p : Phase) (valid : p.Valid) : p.expected ≤ p.word ↔ p.number % 2 = 1 := by
  have := valid.open_
  have := valid.most
  rcases Nat.mod_two_eq_zero_or_one p.number with even | odd
  · rw [word, even]; omega
  · rw [word, odd]; omega

/-- The number of turns before an element finds it. -/
theorem turn_finds {Item : Type} [DecidableEq Item] (item : Item) : ∀ order : List Item, item ∈ order →
    order[(order.takeWhile (· ≠ item)).length]? = some item := by
  intro order
  induction order with
  | nil => exact fun member => absurd member List.not_mem_nil
  | cons first rest step =>
    intro member
    by_cases same : first = item
    · simp [same]
    · have inside : item ∈ rest := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      rw [List.takeWhile_cons_of_pos (by simpa using same), List.length_cons, List.getElem?_cons_succ]
      exact step inside

/-! ### The rows -/

theorem arrive_row_expected : ArriveRowExpected Group waves := by
  intro program g i own start dst limit addr place expected pc stop placed running here r safe operands
  let keep (q : Regs) := q.exec = r.exec ∧ q.vgpr limit = r.vgpr limit ∧ q.vgpr addr = r.vgpr addr
  cases placed with
  | cons fetch placed =>
  refine (settle_expected program g i own start keep pc _ fetch running here ⟨rfl, rfl, rfl⟩
    fun op member q views holds => ?_).append (second := 2) fun mid reached rests holds => ?_
  · obtain ⟨exec, same⟩ := safe op member q views
    exact ⟨exec.trans holds.1, (same limit (by simp)).trans holds.2.1, (same addr (by simp)).trans holds.2.2⟩
  obtain ⟨exec, sameLimit, sameAddr⟩ := holds
  obtain ⟨location, located, space, queue, address⟩ := lds_place (mid.wave g i).regs addr
  obtain ⟨op, effect, lands⟩ := atom_row_lds (Group := Group) (waves := waves) (mid.wave g i).regs (.lds addr 0) location
    .lgkm .inc dst limit 0 0 located queue space
  have effect' : ∀ next, (Instr.atomic .inc dst (.lds addr 0) limit 0).effect (mid.wave g i).regs next = .memory .lgkm op := by
    intro next
    rw [← effect]
    simp only [Instr.effect]
  refine (Reaches.memory rests placed effect' (Instr.atomic_calm (effect' 0))).weaken fun m _ _ done => ?_
  obtain ⟨at', rest, result, done⟩ := done
  obtain ⟨order, perm, memory, other, groups, values, -⟩ := lands at' g i rest result done.allowed
  have active := active_order _ _ (fun lane => by rw [address]; rfl) order perm
  rw [exec] at active
  rw [space] at memory values
  have lanes : ∀ lane ∈ order, (location.address 0)[lane] = some place ∧
      ((mid.wave g i).regs.vgpr limit)[lane] = phaseLimit expected := fun lane member => by
    have on : r.exec[lane] = true := (List.mem_filter.mp (active.mem_iff.mp member)).2
    obtain ⟨bound, at_⟩ := operands lane on
    exact ⟨by rw [address, sameAddr, at_], by rw [sameLimit]; exact bound⟩
  have count : order.length = activeCount r := active.length_eq
  refine ⟨at', _, ⟨reached.trans done.before, done.lands, done.after⟩, by rw [done.alone]; rfl,
    fun p valid none_ size same => ⟨?_, fun register target => ?_⟩, fun byte outside => ?_, groups, ?_⟩
  · have value := (turns_arrive _ _ limit place expected order lanes (at'.lds g) p valid none_ size same).1
    rw [← count]
    exact (congrArg (fun memory : Memory => (memory.read place).toNat) memory).trans value
  · refine ⟨fun lane => (order.takeWhile (· ≠ lane)).length, fun a b onA onB equal => ?_, fun lane on => ?_⟩
    · have inA := active.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange a, onA⟩)
      have inB := active.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange b, onB⟩)
      have first := turn_finds a order inA
      have second := turn_finds b order inB
      rw [show (order.takeWhile (· ≠ a)).length = (order.takeWhile (· ≠ b)).length from equal, second] at first
      exact (Option.some.inj first).symm
    · have member := active.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange lane, on⟩)
      obtain ⟨small, -⟩ := List.getElem?_eq_some_iff.mp (turn_finds lane order member)
      have value : ((m.wave g i).regs.vgpr register)[lane] =
          ((order.takeWhile (· ≠ lane)).foldl (atomTurn (mid.wave g i).regs .inc (location.address 0) limit 0)
            (at'.lds g)).read place := by
        rw [done.kept, values register target lane, exec, on, ite_eq_left rfl, (lanes lane member).1]
        rfl
      have word := (turns_arrive _ _ limit place expected (order.takeWhile (· ≠ lane))
        (fun other inside => lanes other ((List.takeWhile_sublist _).subset inside)) (at'.lds g) p valid none_ size same).1
      obtain ⟨valid', -, size'⟩ := p.arrivals_valid (order.takeWhile (· ≠ lane)).length valid none_
      have number : (((m.wave g i).regs.vgpr register)[lane]).toNat = (p.arrivals (order.takeWhile (· ≠ lane)).length).word := by
        rw [value]
        exact word
      refine ⟨by rw [← count]; exact small, number, ?_⟩
      rw [number, ← size, ← size']
      exact Phase.odd_word _ valid'
  · have untouched : ∀ (turns : List (Fin 64)), (∀ lane ∈ turns, lane ∈ order) → ∀ memory : Memory,
        turns.foldl (atomTurn (mid.wave g i).regs .inc (location.address 0) limit 0) memory byte = memory byte := by
      intro turns
      induction turns with
      | nil => exact fun _ _ => rfl
      | cons lane turns step =>
        intro inside memory
        rw [List.foldl_cons, step fun other member => inside other (.tail _ member)]
        simp only [atomTurn, (lanes lane (inside lane (.head _))).1]
        rw [Memory.write, ite_eq_right (by omega)]
    exact (congrFun memory byte).trans (untouched order (fun _ member => member) _)
  · exact other .global (by rw [space]; decide)

theorem init_row_expected : InitRowExpected Group waves := by
  intro program g i own start addr zero r place operands apart
  obtain ⟨location, located, space, queue, address⟩ := lds_place r addr
  obtain ⟨op, effect, lands⟩ := store_words_expected (Group := Group) (waves := waves) r (.lds addr 0) location .lgkm 1 zero 0
    located queue (by
      rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨onA, -⟩ ⟨onB, -⟩ differ
      obtain rfl := Subsingleton.elim a' b'
      have different := apart a b onA onB fun same => differ (by rw [same])
      have := (operands a onA).2.1
      have := (operands b onB).2.1
      simp only [Fin.val_eq_zero, Nat.mul_zero, address, Option.getD_some]
      simp only [place] at *
      omega)
  have effect' : ∀ next, (Instr.store 1 zero (.lds addr 0)).effect r next = .memory .lgkm op := by
    intro next
    rw [← effect]
    simp only [Instr.effect]
  refine (Performs.memory effect' (Instr.store_calm (effect' 0))).weaken fun m _ done => ?_
  obtain ⟨at', rest, result, done⟩ := done
  obtain ⟨⟨written, away⟩, other, groups, regs⟩ := lands at' g i rest result done.allowed
  rw [space] at written away other
  refine ⟨fun lane on expected => ?_, fun byte mine outside => ?_, fun byte mine => ?_, ?_⟩
  · obtain ⟨blank, -, owned⟩ := operands lane on
    have value : (m.lds g).read (place lane) = 0 := by
      refine read_bytes _ _ _ fun k small => ?_
      refine (done.same' .lds _ (owned k small)).trans ?_
      have byte := written (lane, 0) ⟨on, by simp [address]⟩ k small
      simp only [Fin.val_eq_zero, Nat.mul_zero, Nat.add_zero, address, Option.getD_some, blank] at byte
      exact byte
    rw [value]
    simp [Phase.word, Phase.init]
  · refine (done.same' .lds byte mine).trans ((away byte ?_).trans (done.same .lds byte mine))
    rintro ⟨lane, k⟩ ⟨on, -⟩
    simpa [address, place] using outside lane on
  · refine (done.same' .global byte mine).trans ((congrFun (other .global (by decide)) byte).trans (done.same .global byte mine))
  · have same : (m.wave g i).regs = r := by rw [done.kept, regs, done.regs]
    rw [same]
    exact .refl r

/-- The two comparisons say whether the parity of the phase differs from the operand. -/
theorem parity_differs (old : Bool) (count word parity : Word) :
    maskOp .or (maskOp .andn2 old true) (maskOp .xor (true && (VCmp.u32 .le).eval count word)
      (true && (VCmp.u32 .ne).eval (if true then 1 &&& parity else word) 0) && true) =
      ((decide (count.toNat ≤ word.toNat)).toNat != parity.toNat % 2) := by
  have odd : (1 &&& parity : Word).toNat = parity.toNat % 2 := by
    rw [BitVec.toNat_and, Nat.and_comm]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have ne : (VCmp.u32 .ne).eval (1 &&& parity) 0 = decide (parity.toNat % 2 ≠ 0) := by
    rw [← odd]
    generalize (1 &&& parity : Word) = bit
    change (bit != 0) = _
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, Ne, Ne, ← BitVec.toNat_inj]
    rfl
  have le : (VCmp.u32 .le).eval count word = decide (count.toNat ≤ word.toNat) := by
    simp [VCmp.eval, Ops.cmpU32, BitVec.ule_eq_decide]
  rw [ite_eq_left rfl, ne, le]
  rcases Nat.mod_two_eq_zero_or_one parity.toNat with even | even <;>
    by_cases reached : count.toNat ≤ word.toNat <;> simp [maskOp, even, reached]

theorem test_row_expected : TestRowExpected Group waves := by
  intro program g i own start blank addr value odd p s place expected parity high low apart differ sources r operands
  obtain ⟨op, effect, lands⟩ := phase_test_expected (Group := Group) (waves := waves) r blank addr value place 0 operands
  have effect' : ∀ next, (Instr.atomic .add (some value) (.lds addr 0) blank 0).effect r next = .memory .lgkm op := by
    intro next
    rw [← effect]
    simp only [Instr.effect]
  refine Performs.append (Performs.memory effect' (Instr.atomic_calm (effect' 0))) fun mid reached done => ?_
  obtain ⟨at', rest, result, done⟩ := done
  obtain ⟨loaded, lds, global, keeps⟩ := lands at' g i rest result done.allowed
  rw [← done.kept, done.regs] at keeps loaded
  let r₀ := (mid.wave g i).regs
  have exec₀ : r₀.exec = r.exec := keeps.sameExec (by simp)
  obtain ⟨r₁, run₁, le, keeps₁⟩ := compare_lanes (.u32 .le) r₀ s expected (.vgpr value)
  obtain ⟨r₂, run₂, low_, keeps₂⟩ := vector_step (instr := .vop2 .and odd (.scalar (.lit 1)) parity) (r := r₁) (dst := odd)
    (value := fun lane => 1 &&& r₁.vsrc lane parity) fun _ => rfl
  obtain ⟨r₃, run₃, ne, keeps₃⟩ := compare_lanes (.u32 .ne) r₂ (s + 2) (.vgpr odd) (.scalar (.lit 0))
  obtain ⟨r₄, run₄, xor, keeps₄⟩ := mask_step .xor r₃ (s + 4) s (s + 2)
  obtain ⟨r₅, run₅, both, keeps₅⟩ := and_pair r₄ (s + 6) (s + 4) execReg
  obtain ⟨r₆, run₆, clear, keeps₆⟩ := mask_step .andn2 r₅ p p execReg
  obtain ⟨r₇, run₇, join, keeps₇⟩ := mask_step .or r₆ p p (s + 6)
  have run := run₁.append (run₂.append (run₃.append (run₄.append (run₅.append (run₆.append run₇)))))
  have exec₁ : r₁.exec = r.exec := (keeps₁.sameExec (by simp; omega)).trans exec₀
  have exec₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans exec₁
  have exec₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp; omega)).trans exec₂
  have exec₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp; omega)).trans exec₃
  have exec₅ : r₅.exec = r.exec := (keeps₅.sameExec (by simp; omega)).trans exec₄
  have result : ∀ lane : Fin 64, r₇.mask p lane = if r.exec[lane] then
      (decide ((r.vsrc lane expected).toNat ≤ ((r₀.vgpr value)[lane]).toNat)).toNat != (r.vsrc lane parity).toNat % 2
      else r.mask p lane := by
    intro lane
    have old : r₅.mask p lane = r.mask p lane := by
      rw [keeps₅.sameMask p (by simp; omega) (by simp; omega), keeps₄.sameMask p (by simp; omega) (by simp; omega),
        keeps₃.sameMask p (by simp; omega) (by simp; omega), keeps₂.sameMask p (by simp) (by simp),
        keeps₁.sameMask p (by simp; omega) (by simp; omega), keeps.sameMask p (by simp) (by simp)]
    have expected₀ : r₀.vsrc lane expected = r.vsrc lane expected :=
      keeps.sameSource expected (fun index same member => by
        rw [List.mem_singleton] at member
        exact (sources expected (by simp)).1 (by rw [same, member])) (by simp) lane
    have parity₁ : r₁.vsrc lane parity = r.vsrc lane parity := by
      rw [keeps₁.sameSource parity (by simp) (fun index same member => by
        have := (sources parity (by simp)).2.2 index same
        simp at member
        omega) lane]
      exact keeps.sameSource parity (fun index same member => by
        rw [List.mem_singleton] at member
        exact (sources parity (by simp)).1 (by rw [same, member])) (by simp) lane
    have first₃ : r₃.mask s lane = r₁.mask s lane := by
      rw [keeps₃.sameMask s (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), keeps₂.sameMask s (by simp) (by simp)]
    have scratch₆ : r₆.mask (s + 6) lane = r₅.mask (s + 6) lane := keeps₆.sameMask (s + 6) (by simp; omega) (by simp; omega) lane
    have exec₄' : r₄.mask execReg lane = r.exec[lane] := by rw [← exec_mask, exec₄]
    have exec₅' : r₅.mask execReg lane = r.exec[lane] := by rw [← exec_mask, exec₅]
    rw [join, clear, scratch₆, both, xor, first₃, le, ne, old, exec₄', exec₅', exec₀, exec₂,
      show r₂.vsrc lane (.vgpr odd) = if r₁.exec[lane] then 1 &&& r₁.vsrc lane parity else (r₁.vgpr odd)[lane] from low_ lane, exec₁, expected₀, parity₁]
    cases on : r.exec[lane] with
    | false => simp [maskOp]
    | true => exact parity_differs _ _ _ _
  refine (Performs.run run).weaken fun m _ after => ⟨⟨at', _, ⟨done.before, done.lands, done.after.trans after.reached⟩, lds,
    global, fun phase valid none_ word lane on count => ?_⟩, fun lane off => ?_, ?_, ?_⟩
  · have number : ((r₀.vgpr value)[lane]).toNat = phase.word := by
      rw [show (r₀.vgpr value)[lane] = _ from loaded lane, on, ite_eq_left rfl]
      exact word
    rw [after.regs, result lane, on, ite_eq_left rfl, number, count, (phase_word_expected phase valid none_).2.2.2.2.2.2.2]
  · rw [after.regs, result lane, off, ite_eq_right Bool.false_ne_true]
  · intro space byte mine
    refine (after.same space byte mine).trans ((done.same' space byte mine).trans (Eq.trans ?_ (done.same space byte mine)))
    cases space
    · exact congrFun global byte
    · exact congrFun (congrFun lds g) byte
  · rw [after.regs]
    have all := keeps.append (keeps₁.append (keeps₂.append (keeps₃.append (keeps₄.append (keeps₅.append (keeps₆.append keeps₇))))))
    refine all.mono (fun index member => by simpa using member) fun index member => ?_
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    have within : ∀ k < 8, index = s + k → (index = p ∨ index = p + 1) ∨ ∃ a < 8, s + a = index :=
      fun k small same => .inr ⟨k, small, same.symm⟩
    rcases member with (h | h) | (h | h) | (h | h) | (h | h) | (h | h) | h | h
    · exact within 0 (by omega) h
    · exact within 1 (by omega) h
    · exact within 2 (by omega) h
    · exact within 3 (by omega) h
    · exact within 4 (by omega) h
    · exact within 5 (by omega) h
    · exact within 6 (by omega) h
    · exact within 7 (by omega) h
    all_goals simp [h]

end AMDGPU.Lowering.Rows
