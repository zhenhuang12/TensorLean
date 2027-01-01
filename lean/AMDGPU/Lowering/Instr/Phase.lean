import AMDGPU.Lowering.Instr.PhaseSpec
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Semantics.MemoryBytes

/-! Proofs for the mbarrier in LDS. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

namespace Phase

theorem arrive_one (p : Phase) (valid : p.Valid) (none_ : p.tx = 0) : p.arrive 1 =
    if p.pending = 1 then { p with number := p.number + 1, pending := p.expected } else { p with pending := p.pending - 1 } := by
  have := valid.open_
  simp only [arrive, close, none_, and_true]
  by_cases last : p.pending = 1
  · rw [ite_eq_left (by omega), ite_eq_left last]
  · rw [ite_eq_right (by omega), ite_eq_right last]

theorem arrive_valid (p : Phase) (valid : p.Valid) (none_ : p.tx = 0) :
    (p.arrive 1).Valid ∧ (p.arrive 1).tx = 0 ∧ (p.arrive 1).expected = p.expected := by
  have := valid.open_
  have := valid.most
  have := valid.small
  rw [arrive_one p valid none_]
  split_ifs
  · exact ⟨⟨by simp only; omega, le_rfl, valid.small⟩, none_, rfl⟩
  · exact ⟨⟨by simp only; omega, by simp only; omega, valid.small⟩, none_, rfl⟩

theorem word_lt (p : Phase) (valid : p.Valid) : p.word < 2 * p.expected := by
  have := valid.open_
  have := valid.most
  rcases Nat.mod_two_eq_zero_or_one p.number with even | odd
  · rw [word, even]; omega
  · rw [word, odd]; omega

theorem arrive_word (p : Phase) (valid : p.Valid) (none_ : p.tx = 0) (old : Word) (same : old.toNat = p.word) :
    (AtomicOp.inc.eval old (phaseLimit p.expected) 0).toNat = (p.arrive 1).word := by
  have positive := valid.open_
  have most := valid.most
  have small := valid.small
  have limit : (phaseLimit p.expected).toNat = 2 * p.expected - 1 := by
    rw [phaseLimit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bound := word_lt p valid
  have turn := atom_value_expected .inc false old (phaseLimit p.expected) 0
  rw [show Atom.inc.opcode false = AtomicOp.inc from rfl, ite_eq_right (by decide)] at turn
  have value : (AtomicOp.inc.eval old (phaseLimit p.expected) 0).toNat =
      if 2 * p.expected - 1 ≤ p.word then 0 else p.word + 1 := by
    rw [← limit, ← same]
    exact turn
  rw [value, arrive_one p valid none_]
  rcases Nat.mod_two_eq_zero_or_one p.number with even | odd
  · have next : (p.number + 1) % 2 = 1 := by omega
    split_ifs with last <;> simp only [word, even, next] at * <;> omega
  · have next : (p.number + 1) % 2 = 0 := by omega
    split_ifs with last <;> simp only [word, odd, next] at * <;> omega

/-- Several arrivals at once are the same as one after the other. -/
theorem arrive_count (count : Nat) : ∀ p : Phase, p.Valid → p.tx = 0 → count < p.pending →
    p.arrive (count + 1) = (Phase.arrive · 1)^[count + 1] p := by
  induction count with
  | zero => exact fun _ _ _ _ => rfl
  | succ count step =>
    intro p valid none_ inside
    have first : p.arrive 1 = { p with pending := p.pending - 1 } := by
      rw [arrive_one p valid none_, ite_eq_right (by omega)]
    obtain ⟨valid', none', -⟩ := arrive_valid p valid none_
    rw [Function.iterate_succ_apply, ← step _ valid' none' (by rw [first]; simp only; omega), first]
    simp only [arrive, Nat.sub_sub, Nat.add_comm 1]

end Phase

theorem phase_word_expected : PhaseWordExpected := by
  intro p valid none_
  obtain ⟨valid', none', same⟩ := p.arrive_valid valid none_
  have positive := valid.open_
  have most := valid.most
  refine ⟨⟨by simp only [Phase.init]; omega, le_rfl, valid.small⟩, by simp [Phase.word, Phase.init], valid', none', same,
    p.arrive_word valid none_, fun count some_ inside => ?_, fun parity => ?_⟩
  · obtain ⟨before, rfl⟩ : ∃ before, count = before + 1 := ⟨count - 1, by omega⟩
    exact p.arrive_count before valid none_ inside
  · rw [Phase.complete]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one p.number with even | odd
    · rw [even, decide_eq_false (by rw [Phase.word, even]; omega)]
      rfl
    · rw [odd, decide_eq_true (by rw [Phase.word, odd]; omega)]
      rfl

/-- The word after a write. -/
theorem read_written (memory : Memory) (place : Nat) (value : Word) : (memory.write place value).read place = value :=
  read_bytes _ _ _ fun k small => by
    rw [Memory.write, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem turns_arrive (r : Regs) (addresses : Lanes (Option Nat)) (limit place expected : Nat) (order : List (Fin 64))
    (lanes : ∀ lane ∈ order, addresses[lane] = some place ∧ (r.vgpr limit)[lane] = phaseLimit expected) :
    ∀ (memory : Memory) (p : Phase), p.Valid → p.tx = 0 → p.expected = expected → (memory.read place).toNat = p.word →
      ((order.foldl (atomTurn r .inc addresses limit 0) memory).read place).toNat =
          ((Phase.arrive · 1)^[order.length] p).word ∧
        ∀ byte, byte < place ∨ place + 4 ≤ byte → order.foldl (atomTurn r .inc addresses limit 0) memory byte = memory byte := by
  induction order with
  | nil => exact fun _ _ _ _ _ same => ⟨same, fun _ _ => rfl⟩
  | cons lane order step =>
    intro memory p valid none_ size same
    obtain ⟨address, bound⟩ := lanes lane List.mem_cons_self
    obtain ⟨valid', none', size'⟩ := p.arrive_valid valid none_
    have turn : atomTurn r .inc addresses limit 0 memory lane =
        memory.write place (AtomicOp.inc.eval (memory.read place) (phaseLimit p.expected) 0) := by
      simp only [atomTurn, address, bound, size]
      rfl
    obtain ⟨last, away⟩ := step (fun other member => lanes other (List.mem_cons_of_mem _ member))
      (atomTurn r .inc addresses limit 0 memory lane) (p.arrive 1) valid' none' (size'.trans size) (by
        rw [turn, read_written, p.arrive_word valid none_ _ same])
    rw [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    refine ⟨last, fun byte outside => (away byte outside).trans ?_⟩
    rw [turn, Memory.write, ite_eq_right (by omega)]

theorem lds_place (r : Regs) (addr : Nat) : ∃ location, r.locate (.lds addr 0) = some location ∧ location.space = .lds ∧
    location.queue = some .lgkm ∧ ∀ lane : Fin 64, (location.address 0)[lane] = some (r.vgpr addr)[lane].toNat := by
  obtain ⟨location, found, space, queue, -⟩ := (locate_expected r addr 0 0 0 0 0).1
  refine ⟨location, found, space, queue, fun lane => ?_⟩
  obtain ⟨other, found', -, -, value⟩ := (locate_expected r addr 0 0 0 0 lane).1
  rw [Option.some.inj (found.symm.trans found')]
  exact value

theorem active_order (r : Regs) (addresses : Lanes (Option Nat)) (some_ : ∀ lane : Fin 64, (addresses[lane]).isSome = true)
    (order : List (Fin 64))
    (perm : order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && (addresses[lane]).isSome)) :
    order.Perm ((List.finRange 64).filter fun lane => r.exec[lane]) := by
  have same : (fun lane : Fin 64 => r.exec[lane] && (addresses[lane]).isSome) = fun lane => r.exec[lane] :=
    funext fun lane => by rw [some_, Bool.and_true]
  rwa [same] at perm

theorem phase_arrive_expected : PhaseArriveExpected Group waves := by
  intro r limit addr place next p valid none_ operands
  obtain ⟨location, located, space, queue, address⟩ := lds_place r addr
  obtain ⟨op, effect, lands⟩ := atom_row_lds (Group := Group) (waves := waves) r (.lds addr 0) location .lgkm
    .inc none limit 0 next located queue space
  refine ⟨op, effect, fun m g i rest result allowed same => ?_⟩
  obtain ⟨order, perm, memory, other, groups, -, keeps⟩ := lands m g i rest result allowed
  have active := active_order r _ (fun lane => by rw [address]; rfl) order perm
  rw [space] at memory
  obtain ⟨value, away⟩ := turns_arrive r (location.address 0) limit place p.expected order (fun lane member => by
    have on : r.exec[lane] = true := (List.mem_filter.mp (active.mem_iff.mp member)).2
    obtain ⟨bound, at_⟩ := operands lane on
    exact ⟨by rw [address, at_], bound⟩) (m.lds g) p valid none_ rfl same
  have here : (m.complete g i op rest result).lds g =
      order.foldl (atomTurn r .inc (location.address 0) limit 0) (m.lds g) := memory
  refine ⟨?_, fun byte outside => ?_, groups, ?_, keeps⟩
  · rw [here, value, active.length_eq]
  · rw [here]
    exact away byte outside
  · exact other .global (by rw [space]; decide)

/-- Adding 0 changes nothing. -/
theorem write_back (memory : Memory) (place : Nat) : memory.write place (memory.read place) = memory := by
  funext byte
  rw [Memory.write]
  split_ifs with inside
  · obtain ⟨k, small, rfl⟩ : ∃ k, k < 4 ∧ byte = place + k := ⟨byte - place, by omega, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact Memory.wordByte_read memory place k small
  · rfl

theorem turns_blank (r : Regs) (addresses : Lanes (Option Nat)) (blank place : Nat) (memory : Memory)
    (order : List (Fin 64))
    (lanes : ∀ lane ∈ order, addresses[lane] = some place ∧ (r.vgpr blank)[lane] = 0) :
    order.foldl (atomTurn r .add addresses blank 0) memory = memory := by
  induction order with
  | nil => rfl
  | cons lane order step =>
    obtain ⟨address, zero⟩ := lanes lane List.mem_cons_self
    have turn : atomTurn r .add addresses blank 0 memory lane = memory := by
      simp only [atomTurn, address, zero]
      refine Eq.trans ?_ (write_back memory place)
      congr 1
      exact BitVec.add_zero _
    rw [List.foldl_cons, turn]
    exact step fun other member => lanes other (List.mem_cons_of_mem _ member)

theorem phase_test_expected : PhaseTestExpected Group waves := by
  intro r blank addr dst place next operands
  obtain ⟨location, located, space, queue, address⟩ := lds_place r addr
  obtain ⟨op, effect, lands⟩ := atom_row_lds (Group := Group) (waves := waves) r (.lds addr 0) location .lgkm
    .add (some dst) blank 0 next located queue space
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  obtain ⟨order, perm, memory, other, groups, values, keeps⟩ := lands m g i rest result allowed
  have active := active_order r _ (fun lane => by rw [address]; rfl) order perm
  have lanes : ∀ lane ∈ order, (location.address 0)[lane] = some place ∧ (r.vgpr blank)[lane] = 0 := fun lane member => by
    have on : r.exec[lane] = true := (List.mem_filter.mp (active.mem_iff.mp member)).2
    obtain ⟨zero, at_⟩ := operands lane on
    exact ⟨by rw [address, at_], zero⟩
  rw [space] at memory
  refine ⟨fun lane => ?_, funext fun h => ?_, other .global (by rw [space]; decide), keeps⟩
  · have value := values dst rfl lane
    rw [turns_blank r _ blank place _ _ fun other member => lanes other ((List.takeWhile_sublist _).subset member),
      space, address] at value
    refine value.trans ?_
    cases on : r.exec[lane] with
    | false => rfl
    | true =>
      simp only [ite_true, (operands lane on).2]
      rfl
  · by_cases same : h = g
    · rw [same]
      exact memory.trans (turns_blank r _ blank place _ _ lanes)
    · exact groups h same

theorem deferred_arrival_expected : DeferredArrivalExpected := by
  intro p q asked deferred
  have positive := deferred.valid.open_
  have most := deferred.valid.most
  have pending := deferred.pending
  obtain ⟨valid', none', size'⟩ := q.arrive_valid deferred.valid deferred.none
  have next := q.arrive_one deferred.valid deferred.none
  refine ⟨fun bytes some_ open_ => ?_, fun bytes member => ?_, fun open_ => ?_, fun parity => ?_⟩
  · have still : (p.expectTx bytes).arrive 1 = { p with tx := p.tx + bytes, pending := p.pending - 1 } := by
      have := deferred.tx
      have more : ¬(p.pending - 1 = 0 ∧ p.tx + (bytes : Int) = 0) := fun both => by omega
      simp only [Phase.arrive, Phase.close, Phase.expectTx, more, ite_false]
    rw [still]
    refine ⟨deferred.number, deferred.expected, ?_, ?_, deferred.none, fun size member => ?_, deferred.valid⟩
    · simp only [List.length_cons]; omega
    · simp only [List.sum_cons, deferred.tx]; push_cast; ring
    · rcases List.mem_cons.mp member with rfl | old
      · exact some_
      · exact deferred.sizes size old
  · have total : bytes + (asked.erase bytes).sum = asked.sum := List.sum_erase member
    have fewer : (asked.erase bytes).length + 1 = asked.length := by
      have := List.length_erase_of_mem member
      have := List.length_pos_of_mem member
      omega
    have sizes : ∀ size ∈ asked.erase bytes, 0 < size := fun size inside => deferred.sizes size (List.mem_of_mem_erase inside)
    have left : p.tx - bytes = ((asked.erase bytes).sum : Nat) := by
      rw [deferred.tx, ← total]; push_cast; ring
    have empty : (asked.erase bytes).sum = 0 ↔ (asked.erase bytes).length = 0 := by
      generalize asked.erase bytes = list at sizes ⊢
      cases list with
      | nil => simp
      | cons first list =>
        have := sizes first List.mem_cons_self
        simp only [List.sum_cons, List.length_cons]
        omega
    have done : p.completeTx bytes = if p.pending = 0 ∧ (asked.erase bytes).length = 0 then
        { p with tx := 0, number := p.number + 1, pending := p.expected } else { p with tx := p.tx - bytes } := by
      simp only [Phase.completeTx, Phase.close, left]
      by_cases last : p.pending = 0 ∧ (asked.erase bytes).length = 0
      · rw [ite_eq_left last, ite_eq_left ⟨last.1, by exact_mod_cast empty.mpr last.2⟩, empty.mpr last.2]
        rfl
      · rw [ite_eq_right last, ite_eq_right fun both => last ⟨both.1, empty.mp (by exact_mod_cast both.2)⟩]
    rw [done, next]
    have number := deferred.number
    have expected := deferred.expected
    by_cases last : p.pending = 0 ∧ (asked.erase bytes).length = 0
    · have one : q.pending = 1 := by omega
      rw [ite_eq_left last, ite_eq_left one]
      rw [next, ite_eq_left one] at valid'
      refine ⟨by simp only; omega, expected, by simp only; omega, ?_, deferred.none, sizes, valid'⟩
      simp only [empty.mpr last.2]
      rfl
    · have more : q.pending ≠ 1 := by omega
      rw [ite_eq_right last, ite_eq_right more]
      rw [next, ite_eq_right more] at valid'
      exact ⟨number, expected, by simp only; omega, left, deferred.none, sizes, valid'⟩
  · have number := deferred.number
    have expected := deferred.expected
    have empty : p.tx = 0 ↔ asked.length = 0 := by
      have sizes := deferred.sizes
      rw [deferred.tx]
      cases asked with
      | nil => simp
      | cons first list =>
        have := sizes first List.mem_cons_self
        simp only [List.sum_cons, List.length_cons]
        omega
    have step : p.arrive 1 = if p.pending = 1 ∧ asked.length = 0 then
        { p with number := p.number + 1, pending := p.expected } else { p with pending := p.pending - 1 } := by
      simp only [Phase.arrive, Phase.close]
      by_cases last : p.pending = 1 ∧ asked.length = 0
      · rw [ite_eq_left last, ite_eq_left ⟨by omega, empty.mpr last.2⟩]
      · rw [ite_eq_right last, ite_eq_right fun both => last ⟨by omega, empty.mp both.2⟩]
    rw [step, next]
    by_cases last : p.pending = 1 ∧ asked.length = 0
    · have one : q.pending = 1 := by omega
      rw [ite_eq_left last, ite_eq_left one]
      rw [next, ite_eq_left one] at valid'
      exact ⟨by simp only; omega, expected, by simp only; omega, deferred.tx, deferred.none, deferred.sizes, valid'⟩
    · have more : q.pending ≠ 1 := by omega
      rw [ite_eq_right last, ite_eq_right more]
      rw [next, ite_eq_right more] at valid'
      exact ⟨number, expected, by simp only; omega, deferred.tx, deferred.none, deferred.sizes, valid'⟩
  · rw [Phase.complete, Phase.complete, deferred.number]

end AMDGPU.Lowering.Rows
