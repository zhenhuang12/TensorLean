import AMDGPU.Lowering.Instr.SwapLoopSpec
import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Lowering.Instr.GuardLoop
import AMDGPU.Lowering.Instr.Poll
import AMDGPU.Lowering.Instr.WideAtom

/-! Proofs for the loop with `cmpswap`. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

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

theorem word_place_same (space : Space) {r r' : Regs} {addr : Nat} (first : r'.vgpr addr = r.vgpr addr)
    (second : r'.vgpr (addr + 1) = r.vgpr (addr + 1)) : wordPlace space r' addr = wordPlace space r addr := by
  funext lane
  cases space <;> simp only [wordPlace, first, second]

/-- The turns of one `cmpswap`. -/
theorem swap_turns (r : Regs) (addresses : Lanes (Option Nat)) (fresh seen : Nat) (place : Fin 64 → Nat)
    (change : Fin 64 → Word → Word → Prop) : ∀ (order : List (Fin 64)) (memory : Memory), order.Nodup →
    (∀ lane ∈ order, addresses[lane] = some (place lane) ∧ change lane (r.vgpr seen)[lane] (r.vgpr fresh)[lane]) →
    let turn := atomTurn r .cmpswap addresses fresh seen
    ∃ won, Applied change place won memory (order.foldl turn memory) ∧ (won.map Prod.fst).Sublist order ∧
      ∀ lane ∈ order, let found := ((order.takeWhile (· ≠ lane)).foldl turn memory).read (place lane)
        (∀ item ∈ won, item.1 = lane → item.2 = found) ∧ (lane ∈ won.map Prod.fst ↔ found = (r.vgpr seen)[lane]) := by
  intro order
  induction order with
  | nil => exact fun memory _ _ => ⟨[], .none _, .slnil, fun lane member => absurd member List.not_mem_nil⟩
  | cons first rest step =>
    intro memory distinct lanes turn
    obtain ⟨fresh_, distinct'⟩ := List.nodup_cons.mp distinct
    obtain ⟨address, new⟩ := lanes first List.mem_cons_self
    obtain ⟨won, applied, sub, each⟩ := step (turn memory first) distinct' fun lane member => lanes lane (.tail _ member)
    have value : turn memory first = if memory.read (place first) = (r.vgpr seen)[first] then
        memory.write (place first) (r.vgpr fresh)[first] else memory := by
      simp only [turn, atomTurn, address, AtomicOp.eval, ite_true]
      split_ifs
      · rfl
      · exact write_back _ _
    have later : ∀ lane ∈ rest, (((first :: rest).takeWhile (· ≠ lane)).foldl turn memory) =
        (rest.takeWhile (· ≠ lane)).foldl turn (turn memory first) := fun lane member => by
      have differ : first ≠ lane := fun same => fresh_ (same ▸ member)
      rw [List.takeWhile_cons_of_pos (by simpa using differ), List.foldl_cons]
    have outside : first ∉ won.map Prod.fst := fun member => fresh_ (sub.subset member)
    have now : ((first :: rest).takeWhile (· ≠ first)).foldl turn memory = memory := by simp
    by_cases same : memory.read (place first) = (r.vgpr seen)[first]
    · rw [ite_eq_left same] at value
      refine ⟨(first, memory.read (place first)) :: won, .turn (by rw [same]; exact new) (by rw [← value]; exact applied),
        sub.cons_cons first, fun lane member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · dsimp only
        rw [now]
        refine ⟨fun item inside equal => ?_, iff_of_true (by simp) same⟩
        rcases List.mem_cons.mp inside with rfl | inside
        · rfl
        · exact absurd (List.mem_map.mpr ⟨item, inside, equal⟩) outside
      · have differ : lane ≠ first := fun same => fresh_ (same ▸ member)
        obtain ⟨found, wins⟩ := each lane member
        dsimp only
        rw [later lane member]
        refine ⟨fun item inside equal => ?_, ?_⟩
        · rcases List.mem_cons.mp inside with rfl | inside
          · exact absurd equal.symm differ
          · exact found item inside equal
        · rw [← wins]
          simp [differ]
    · rw [ite_eq_right same] at value
      refine ⟨won, by rw [List.foldl_cons]; rw [value] at applied ⊢; exact applied, sub.cons first, fun lane member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · dsimp only
        rw [now]
        exact ⟨fun item inside equal => absurd (List.mem_map.mpr ⟨item, inside, equal⟩) outside, iff_of_false outside same⟩
      · dsimp only
        rw [later lane member]
        exact each lane member

/-- One try, from the state `done`. -/
theorem swap_try {c : SwapRegs} {compute : List Instr} {vregs sregs : List Nat} {valid : Regs → Prop}
    {change : Fin 64 → Word → Word → Prop} (computes : Computes c compute vregs sregs valid change)
    {start m : Machine Group waves} {done : List (Fin 64 × Word)} (ready : valid (start.wave g i).regs)
    (state : SwapState program g i c vregs sregs change start m done) :
    Performs program g i own (c.turn compute) m fun m' => ∃ done', SwapState program g i c vregs sregs change start m' done' ∧
      ((m'.wave g i).regs.scc = true ↔ ∃ lane : Fin 64, (m'.wave g i).regs.exec[lane] = true) := by
  obtain ⟨oldSeen, oldAddr, oldHigh, seenAddr, seenHigh, oldFree⟩ := computes.apart
  have free := computes.free
  let first := (start.wave g i).regs
  let r := (m.wave g i).regs
  obtain ⟨r₁, run₁, new, keeps₁⟩ := computes.run r (computes.same first r state.keeps ready)
  have exec₁ : r₁.exec = r.exec := keeps₁.sameExec computes.masks
  have seen₁ : r₁.vgpr c.seen = r.vgpr c.seen := keeps₁.1 _ (computes.words _ (by simp))
  have places : wordPlace c.space r₁ c.addr = wordPlace c.space first c.addr :=
    word_place_same c.space
      ((keeps₁.1 _ (computes.words _ (by simp))).trans (state.keeps.1 _ (by
        have := computes.words c.addr (by simp)
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm oldAddr, Ne.symm seenAddr, this⟩)))
      ((keeps₁.1 _ (computes.words _ (by simp))).trans (state.keeps.1 _ (by
        have := computes.words (c.addr + 1) (by simp)
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm oldHigh, Ne.symm seenHigh, this⟩)))
  refine (Performs.run run₁).append fun mid _ after => ?_
  obtain ⟨location, queue, located, space, queued, address⟩ := word_place c.space r₁ c.addr
  obtain ⟨op, effect, lands⟩ := atom_row_expected (Group := Group) (waves := waves) r₁ (wordAddress c.space c.addr) location queue
    .cmpswap (some c.old) c.fresh c.seen 0 located queued
  have effect' : ∀ next, (Instr.atomic .cmpswap (some c.old) (wordAddress c.space c.addr) c.fresh c.seen).effect
      (mid.wave g i).regs next = .memory queue op := by
    intro next
    rw [after.regs, ← effect]
    simp only [Instr.effect]
  refine (Performs.memory effect' (Instr.atomic_calm (effect' 0))).append fun last _ finished => ?_
  obtain ⟨at', rest, result, finished⟩ := finished
  obtain ⟨order, perm, memory, other, groups, values, keeps₂⟩ := lands at' g i rest result finished.allowed
  have active := active_order _ _ (fun lane => by rw [address]; rfl) order perm
  rw [space] at memory values other
  rw [← finished.kept, finished.regs, after.regs] at keeps₂ values
  let r₂ := (last.wave g i).regs
  have exec₂ : r₂.exec = r₁.exec := keeps₂.sameExec (by simp)
  have distinct : order.Nodup := active.nodup_iff.mpr ((List.nodup_finRange 64).filter _)
  have inside : ∀ lane, lane ∈ order ↔ r.exec[lane] = true := fun lane => by
    rw [active.mem_iff, List.mem_filter, exec₁]
    simp
  obtain ⟨won, applied, sub, each⟩ := swap_turns r₁ (location.address 0) c.fresh c.seen (wordPlace c.space first c.addr) change
    order (at'.memory g c.space) distinct fun lane member => ⟨by rw [address, places], by
      rw [seen₁]
      exact new lane ((inside lane).mp member)⟩
  have got : ∀ lane, r.exec[lane] = true → (r₂.vgpr c.old)[lane] =
      ((order.takeWhile (· ≠ lane)).foldl (atomTurn r₁ .cmpswap (location.address 0) c.fresh c.seen)
        (at'.memory g c.space)).read (wordPlace c.space first c.addr lane) := fun lane on => by
    rw [values c.old rfl lane, exec₁, on, ite_eq_left rfl, address, places]
  have seen₂ : r₂.vgpr c.seen = r.vgpr c.seen := (keeps₂.1 _ (by simpa using Ne.symm oldSeen)).trans seen₁
  obtain ⟨r₃, run₃, differs, keeps₃⟩ := compare_lanes (.u32 .ne) r₂ c.p (.vgpr c.old) (.vgpr c.seen)
  obtain ⟨r₄, run₄, moved, keeps₄⟩ := vector_step (instr := .vop1 .mov c.seen (.vgpr c.old)) (r := r₃) (dst := c.seen)
    (value := fun lane => (r₃.vgpr c.old)[lane]) fun _ => rfl
  obtain ⟨r₅, run₅, both, flag, keeps₅⟩ := and_lanes r₄ execReg execReg c.p
  have exec₃ : r₃.exec = r₂.exec := keeps₃.sameExec fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  have exec₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans (exec₃.trans (exec₂.trans exec₁))
  have old₃ : r₃.vgpr c.old = r₂.vgpr c.old := keeps₃.1 _ (by simp)
  have seen₅ : ∀ lane : Fin 64, (r₅.vgpr c.seen)[lane] = if r.exec[lane] then (r₂.vgpr c.old)[lane] else (r.vgpr c.seen)[lane] :=
    fun lane => by
    rw [keeps₅.1 _ (by simp), moved lane, exec₃, exec₂, exec₁, old₃, keeps₃.1 _ (by simp), seen₂]
  have wins : ∀ lane : Fin 64, r.exec[lane] = true →
      (lane ∈ won.map Prod.fst ↔ (r₂.vgpr c.old)[lane] = (r.vgpr c.seen)[lane]) := fun lane on => by
    rw [got lane on, ← seen₁]
    exact (each lane ((inside lane).mpr on)).2
  have exec₅ : ∀ lane : Fin 64, r₅.exec[lane] = (r.exec[lane] && !decide (lane ∈ won.map Prod.fst)) := fun lane => by
    rw [exec_mask, both, ← exec_mask, exec₄, keeps₄.sameMask c.p (by simp) (by simp), differs, exec₂, exec₁]
    cases on : r.exec[lane] with
    | false => rfl
    | true =>
      have test : (VCmp.u32 .ne).eval (r₂.vsrc lane (.vgpr c.old)) (r₂.vsrc lane (.vgpr c.seen)) =
          !decide (lane ∈ won.map Prod.fst) := by
        change ((r₂.vgpr c.old)[lane] != (r₂.vgpr c.seen)[lane]) = _
        rw [seen₂, bne, Bool.not_inj_iff, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, wins lane on]
      rw [test, Bool.true_and, Bool.true_and]
  have past : ∀ lane ∈ won.map Prod.fst, r.exec[lane] = true := fun lane member => (inside lane).mp (sub.subset member)
  refine (Performs.run (run₃.append (run₄.append run₅))).weaken fun m' _ ends => ⟨done ++ won, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine .later (.turn (.later state.history (after.reached.trans finished.before)) finished.lands ?_ other groups)
      (finished.after.trans ends.reached)
    rw [memory]
    exact applied
  · rw [List.map_append, List.nodup_append]
    refine ⟨state.once, sub.nodup distinct, ?_⟩
    rintro lane before _ now rfl
    have on := past lane now
    rw [state.active, decide_eq_true before] at on
    simp at on
  · rw [ends.regs]
    intro item member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨on, value⟩ := state.results item member
      have off : r.exec[item.1] = false := by
        rw [state.active, decide_eq_true (List.mem_map_of_mem member)]
        simp
      refine ⟨on, ?_⟩
      rw [seen₅, off]
      exact value
    · have won_ : item.1 ∈ won.map Prod.fst := List.mem_map_of_mem member
      have on := past item.1 won_
      refine ⟨?_, ?_⟩
      · have both := on
        rw [state.active, Bool.and_eq_true] at both
        exact both.1
      · rw [seen₅, on, ite_eq_left rfl, got item.1 on]
        exact ((each item.1 ((inside _).mpr on)).1 item member rfl).symm
  · intro lane
    rw [ends.regs, exec₅, state.active, List.map_append, Bool.and_assoc]
    congr 1
    simp only [List.mem_append, Bool.decide_or, Bool.not_or]
  · intro lane off
    have off' : r.exec[lane] = false := by rw [state.active, off]; rfl
    rw [ends.regs, seen₅, off']
    exact state.idle lane off
  · rw [ends.regs]
    refine (state.keeps.append (keeps₁.append (keeps₂.append (keeps₃.append (keeps₄.append keeps₅))))).mono ?_ ?_
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.toList_some, false_or] at member ⊢
      by_cases inner : index ∈ vregs <;> simp only [inner, or_true, or_false, false_or, true_or] at member ⊢
      omega
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member ⊢
      by_cases inner : index ∈ sregs <;> simp only [inner, or_true, or_false, false_or, true_or] at member ⊢
      omega
  · rw [ends.regs, flag]
    exact exists_congr fun lane => by rw [exec_mask, both]

theorem swap_loop_expected : SwapLoopExpected Group waves := by
  intro program g i own start c compute vregs sregs valid change top stop computes loop rests ready some_ tries
  obtain ⟨branch, offset, size, placed, fetch, back, rfl⟩ := loop.body
  have begin : SwapState program g i c vregs sregs change start start [] :=
    ⟨.start, List.nodup_nil, by simp, by simp, fun _ _ => rfl, (Keeps.refl _).mono (by simp) (by simp)⟩
  induction tries with
  | zero =>
    intro issued m run _
    exact ⟨0, start, [], le_rfl, by rw [Nat.zero_mul]; exact .start, by rw [Nat.zero_mul]; exact run, begin,
      .inr ⟨rfl, rests, some_⟩⟩
  | succ tries step =>
    intro issued m run enough
    rw [Nat.succ_mul] at enough
    obtain ⟨used, mid, done, few, before, after, state, out⟩ := step issued m run (by omega)
    rcases out with left | ⟨rfl, top_, -⟩
    · exact ⟨used, mid, done, by omega, before, after, state, .inl left⟩
    have turn := (swap_try (own := own) computes ready state _ _ placed top_).passes _ m after (by omega)
    obtain ⟨end_, first, second, rests', done', state', flag⟩ := turn
    have effect : (Instr.cbranch .scc1 offset).effect (end_.wave g i).regs (branch + size) =
        .regs [] (if (end_.wave g i).regs.scc then top else branch + size) := by
      simp only [Instr.effect, Cond.eval, back]
    obtain ⟨last, third, fourth, rests'', reached, regs, -⟩ := (Reaches.regs rests' fetch effect).passes _ m second (by omega)
    have regs : (last.wave g i).regs = (end_.wave g i).regs := regs
    refine ⟨used + 1, last, done', le_rfl, by rw [Nat.succ_mul]; exact before.trans (first.trans third), by
      rw [Nat.succ_mul, ← Nat.sub_sub, ← Nat.sub_sub]; exact fourth, ?_, ?_⟩
    · exact ⟨.later state'.history reached, state'.once, by rw [regs]; exact state'.results, by rw [regs]; exact state'.active,
        by rw [regs]; exact state'.idle, by rw [regs]; exact state'.keeps⟩
    · cases on : (end_.wave g i).regs.scc with
      | true =>
        rw [on] at rests''
        exact .inr ⟨rfl, rests'', by rw [regs]; exact flag.mp on⟩
      | false =>
        rw [on] at rests''
        refine .inl ⟨rests'', fun lane entered => ?_⟩
        by_contra missing
        have active := state'.active lane
        rw [entered, decide_eq_false missing] at active
        rw [flag.mpr ⟨lane, active⟩] at on
        cases on

theorem swap_sum_expected : SwapSumExpected := by
  intro target c data word a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ free
  refine ⟨fun r valid => ?_, fun r r' keeps valid lane => ?_, ?_, by simp, ⟨a₈, a₉, a₁₀, a₁₁, a₁₂, by simpa using Ne.symm a₄⟩, free⟩
  · obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r)
      (instr := .fop2 target .add c.fresh ⟨.vgpr c.seen, false⟩ ⟨.vgpr data, false⟩)
      (value := fun lane => FOp2.add.eval target (r.vgpr c.seen)[lane] (r.vgpr data)[lane]) fun _ => rfl
    refine ⟨r', run, fun lane on => ?_, keeps⟩
    rw [writes.active lane on, valid lane]
    exact (F32.decode_add target _ _).trans ((F32.decode_addValue _ _).trans (F64.exact_word_expected.1 _ _))
  · rw [keeps.1 data (by simp [Ne.symm a₅, Ne.symm a₆, Ne.symm a₇])]
    exact valid lane
  · simp [Ne.symm a₁, Ne.symm a₂, Ne.symm a₃]

end AMDGPU.Lowering.Rows
