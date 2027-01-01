import AMDGPU.Lowering.Instr.TensorRow
import AMDGPU.Lowering.Instr.WideAtom
import AMDGPU.Lowering.Instr.WideReduceSpec

/-! Proofs for reductions of 64-bit elements into global memory as whole rows. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

theorem read64_same {a b : Memory} {p q : Nat} (same : ∀ k < 8, a (p + k) = b (q + k)) : a.read64 p = b.read64 q := by
  have word : ∀ start, start + 4 ≤ 8 → a.read (p + start) = b.read (q + start) := fun start inside =>
    read_bytes _ _ _ fun k small => by
      rw [Memory.wordByte_read _ _ _ small, Nat.add_assoc, Nat.add_assoc]
      exact same _ (by omega)
  exact congrArg₂ (fun high low : Word => (high ++ low : BitVec 64)) (word 4 (by omega)) (word 0 (by omega))

/-- The bytes of two words. -/
theorem pair_byte (high low : Word) (k : Nat) (small : k < 8) :
    (high ++ low : BitVec 64).extractLsb' (8 * k) 8 = if k < 4 then wordByte low k else wordByte high (k - 4) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  split_ifs with below lower lower
  · simp [wordByte, inside]
  · omega
  · omega
  · simp only [wordByte, BitVec.getLsbD_extractLsb', inside, decide_true, Bool.true_and]
    congr 1
    omega

/-- One element of a reduction. -/
theorem Transfer.wide_step {c : Transfer} {r : Regs} (apart : c.Apart) (op : WideAtomicOp) (plain : op ≠ .cmpswap)
    (lane : Fin 64) (p : Piece) (member : p ∈ c.pieces) (m : Machine Group waves) (kept : c.Kept r (m.wave g i).regs) :
    let writes := r.exec[lane] = true ∧ p.inside r lane = true
    (writes → ∀ k < 8, own .global (c.outer r lane p + k)) →
    Performs program g i own (c.addresses lane p ++
      ([.load 2 (c.v + 6) c.innerAddress, waitAll] ++ [.wideAtomic op none c.outerAddress (c.v + 6) (c.v + 6), waitAll])) m fun m' =>
      c.Kept r (m'.wave g i).regs ∧
      (writes → ∃ word : BitVec 64, (∀ k < 8, Seen program g m m' .lds (c.inner r lane p + k) (word.extractLsb' (8 * k) 8)) ∧
        m'.global.read64 (c.outer r lane p) = op.eval (m.global.read64 (c.outer r lane p)) word 0) ∧
      ∀ space byte, own space byte →
        (writes → space = .global → byte < c.outer r lane p ∨ c.outer r lane p + 8 ≤ byte) →
        m'.memory g space byte = m.memory g space byte := by
  intro writes owned
  have free := apart.free
  obtain ⟨q, run, ready⟩ := c.ready r (m.wave g i).regs apart lane p member kept
  refine (Performs.run run).append fun m₁ reach₁ after₁ => ?_
  obtain ⟨to', found', queued', spaced', placed'⟩ := c.outer_place q
  obtain ⟨from', found, queued, spaced, placed⟩ := c.inner_place q
  obtain ⟨loads, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) q c.innerAddress from' .lgkm 2
    (c.v + 6) 0 found queued
  refine (Performs.memory (queue := .lgkm) (op := loads) (fun _ => by rw [after₁.regs]; exact effect)
    (Instr.load_calm effect)).append
    fun m₂ reach₂ loaded => ?_
  obtain ⟨at₁, rest₁, result₁, done₁⟩ := loaded
  obtain ⟨visible, keeps₂⟩ := load_visible (lands at₁ g i rest₁) done₁.allowed
  replace keeps₂ : Keeps rest₁.regs ((at₁.complete g i loads rest₁ result₁).wave g i).regs [c.v + 6, c.v + 7] [] := keeps₂
  rw [done₁.regs, after₁.regs, ← done₁.kept] at keeps₂
  rw [← done₁.kept] at visible
  have kept₂ := ready.kept.step free keeps₂ (by simp) (by simp)
  have located := locate_congr found' queued' (fun index member => keeps₂.1 index (by
    have : index = c.v ∨ index = c.v + 1 := by simpa [Transfer.outerAddress, Instr.addressRegs] using member
    rcases this with rfl | rfl <;> simp)) (fun index _ => keeps₂.2 index List.not_mem_nil) fun _ => keeps₂.sameExec (by simp)
  obtain ⟨atoms, effect', lands'⟩ := wide_atom_row_expected (Group := Group) (waves := waves) (m₂.wave g i).regs
    c.outerAddress to' .vm op none (c.v + 6) (c.v + 6) 0 located queued'
  have form : atoms = .lanewise (wideAtomicOf (m₂.wave g i).regs to' op none (c.v + 6) (c.v + 6)) := by
    rw [wideAtomic_effect located queued'] at effect'
    exact (Effect.memory.inj effect').2.symm
  have calm : atoms.spills = [] := by rw [form]; rfl
  have only : ∀ other : Fin 64, q.exec[other] = true → other = lane ∧ writes := fun other on => by
    rw [ready.exec] at on
    simp only [Bool.and_eq_true, decide_eq_true_eq] at on
    exact on
  have loads_only : ∀ space, (at₁.complete g i loads rest₁ result₁).memory g space = at₁.memory g space := by
    obtain ⟨-, -, global, lds⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
    intro space
    cases space <;> simp only [Machine.memory, global, lds]
  refine Performs.assume fun fresh => (Performs.memory (queue := .vm) (op := atoms) (fun _ => effect') calm).weaken
    fun m₄ reach₄ stored => ?_
  obtain ⟨at₂, rest₂, result₂, done₂⟩ := stored
  obtain ⟨found₂, order, -, current, perm, memory, others, -, -, keeps₄⟩ := lands' at₂ g i rest₂ result₂ done₂.allowed
  obtain rfl := current fun byte write => by
    rw [form] at write
    obtain ⟨-, other, place, found, low, high⟩ := lanewise_writes write
    simp only [Atomic.address?, wideAtomicOf] at found
    split_ifs at found with on_
    obtain ⟨rfl, yes⟩ := only other (by rw [← keeps₂.sameExec (by simp)]; exact on_)
    rw [placed', ready.outer yes.1] at found
    cases found
    rw [← Nat.add_sub_cancel' low]
    exact (fresh.keeps done₂.same).current (owned yes _ (by change byte < _ + 8 at high; omega))
  rw [keeps₂.sameExec (by simp)] at perm
  rw [spaced'] at memory others
  have same : ∀ space byte, own space byte → at₂.memory g space byte = m.memory g space byte := fun space byte mine => by
    rw [(done₂.same _ _ mine).1, (done₁.same' _ _ mine).1, loads_only, (done₁.same _ _ mine).1, (after₁.same _ _ mine).1]
  have kept₄ : c.Kept r (m₄.wave g i).regs := by
    rw [done₂.regs, ← done₂.kept] at keeps₄
    exact kept₂.step free keeps₄ (by simp) (by simp)
  have order_cases : ∀ other ∈ order, other = lane ∧ writes := fun other member => by
    have inside := (List.mem_filter.mp (perm.mem_iff.mp member)).2
    exact only other ((Bool.and_eq_true _ _).mp inside).1
  refine ⟨kept₄, fun on => ?_, fun space byte mine outside => ?_⟩
  · have here : q.exec[lane] = true := by rw [ready.exec, on.1, on.2]; simp
    have single : order = [lane] := by
      have member : lane ∈ order := perm.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange lane, by
        rw [here, placed']; rfl⟩)
      have unique : order.Nodup := perm.nodup_iff.mpr ((List.nodup_finRange 64).filter _)
      match order, member, unique, order_cases with
      | [one], member, _, _ => rw [List.mem_singleton.mp member]
      | first :: second :: rest, _, unique, cases_ =>
        have equal := (cases_ first (by simp)).1.trans (cases_ second (by simp)).1.symm
        exact absurd equal (List.nodup_cons.mp unique |>.1 <| by simp [·])
    let word := (m₂.wave g i).regs.pairAt (c.v + 6) lane
    refine ⟨word, fun k small => ?_, ?_⟩
    · have seen : ∀ part < 2, ∀ k < 4, Seen program g m m₄ .lds (c.inner r lane p + 4 * part + k)
          (wordByte ((m₂.wave g i).regs.vgpr (c.v + 6 + part))[lane] k) := fun part inside k small => by
        have value := visible part inside lane here (by rw [placed]; rfl) k small
        rw [placed, Option.getD_some, spaced, ready.inner on.1] at value
        exact ⟨at₁, after₁.reached.trans done₁.before,
          ((Machine.Reachable.start.step done₁.lands).trans done₁.after).trans reach₄, value⟩
      change Seen program g m m₄ .lds _ ((((m₂.wave g i).regs.vgpr (c.v + 6 + 1))[lane] ++
        ((m₂.wave g i).regs.vgpr (c.v + 6))[lane] : BitVec 64).extractLsb' (8 * k) 8)
      rw [pair_byte _ _ _ small]
      split_ifs with below
      · exact seen 0 (by omega) k below
      · have value := seen 1 (by omega) (k - 4) (by omega)
        rwa [show c.inner r lane p + 4 * 1 + (k - 4) = c.inner r lane p + k by omega] at value
    · have turned : (at₂.complete g i atoms rest₂ result₂).memory g .global =
          (at₂.memory g .global).write64 (c.outer r lane p)
            (op.eval ((at₂.memory g .global).read64 (c.outer r lane p)) word 0) := by
        rw [memory, single]
        simp only [List.foldl_cons, List.foldl_nil, wideAtomTurn, placed', ready.outer on.1, Nat.add_zero, ite_eq_right plain]
        rfl
      have old : (at₂.memory g .global).read64 (c.outer r lane p) = (m.memory g .global).read64 (c.outer r lane p) :=
        read64_same fun k small => same _ _ (owned on k small)
      have new : (m₄.memory g .global).read64 (c.outer r lane p) =
          ((at₂.complete g i atoms rest₂ result₂).memory g .global).read64 (c.outer r lane p) :=
        read64_same fun k small => (done₂.same' _ _ (owned on k small)).1
      change (m₄.memory g .global).read64 _ = op.eval ((m.memory g .global).read64 _) word 0
      rw [new, turned, Memory.write64, Machine.read64_write, old]
  · rw [(done₂.same' _ _ mine).1, ← same space byte mine]
    by_cases equal : space = .global
    · subst equal
      rw [memory]
      have still : ∀ (order : List (Fin 64)) (before : Memory), (∀ other ∈ order, other = lane ∧ writes) →
          order.foldl (wideAtomTurn (m₂.wave g i).regs op (to'.address 0) (c.v + 6) (c.v + 6)) before byte = before byte := by
        intro order
        induction order with
        | nil => exact fun _ _ => rfl
        | cons first order ih =>
          intro before inside
          obtain ⟨rfl, on⟩ := inside first List.mem_cons_self
          rw [List.foldl_cons, ih _ fun other member => inside other (List.mem_cons_of_mem _ member)]
          simp only [wideAtomTurn, placed', ready.outer on.1, Nat.add_zero, Memory.write64, Memory.write]
          have := outside on rfl
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact still order _ order_cases
    · rw [others space equal]

theorem wide_reduce_expected : WideReduceExpected Group waves := by
  intro program g i own start c op apart plain r writes owned
  obtain ⟨r₀, run₀, kept₀⟩ := Transfer.kept_start c r
  let chosen (item : Fin 64 × Piece) : Bool := r.exec[item.1] && item.2.inside r item.1
  let State (done : List (Fin 64 × Piece)) (m : Machine Group waves) : Prop :=
    (∃ value : List (Fin 64 × Piece × BitVec 64), value.map (fun item => (item.1, item.2.1)) = done.filter chosen ∧
      (∀ item ∈ value, ∀ k < 8, Seen program g start m .lds (c.inner r item.1 item.2.1 + k) (item.2.2.extractLsb' (8 * k) 8)) ∧
      ∀ place, place % 8 = 0 → (∀ k < 8, own .global (place + k)) →
        m.global.read64 place = (value.filter fun item => c.outer r item.1 item.2.1 = place).foldl
          (fun old item => op.eval old item.2.2 0) (start.global.read64 place)) ∧
    ∀ byte, own .lds byte → m.lds g byte = start.lds g byte
  have still : ∀ {done : List (Fin 64 × Piece)} {m m' : Machine Group waves}, State done m → m.Reachable program m' →
      (∀ space byte, own space byte → m'.memory g space byte = m.memory g space byte) → State done m' := by
    rintro done m m' ⟨⟨value, items, seen, words⟩, lds⟩ reached same
    refine ⟨⟨value, items, fun item member k small => (seen item member k small).later reached, fun place aligned mine => ?_⟩,
      fun byte mine => (same .lds byte mine).trans (lds byte mine)⟩
    rw [← words place aligned mine]
    exact read64_same fun k small => same .global _ (mine k small)
  refine (Performs.run run₀).append fun m₀ reach₀ after₀ => ?_
  refine (Performs.each c.items _ (fun done m => c.Kept r (m.wave g i).regs ∧ State done m) m₀ ?_ ?_).append
    fun m₁ reach₁ holds => ?_
  · refine ⟨after₀.regs ▸ kept₀, still (m := start) ⟨⟨[], rfl, fun _ member => absurd member List.not_mem_nil, fun _ _ _ => rfl⟩,
      fun _ _ => rfl⟩ reach₀ fun space byte mine => (after₀.same space byte mine).1⟩
  · rintro done ⟨lane, p⟩ rest split m reached ⟨kept, state⟩
    have member : (lane, p) ∈ c.items := by rw [split]; simp
    refine (Transfer.wide_step apart op plain lane p (Transfer.item_piece member) m kept
      (fun on => (owned _ member on).2)).weaken fun m' reached' after => ?_
    obtain ⟨kept', now, away⟩ := after
    refine ⟨kept', ?_⟩
    by_cases on : writes (lane, p)
    · obtain ⟨⟨value, items, seen, words⟩, lds⟩ := state
      obtain ⟨word, loaded, stored⟩ := now on
      have aligned := (owned _ member on).1
      refine ⟨⟨value ++ [(lane, p, word)], ?_, fun item inside k small => ?_, fun place aligned' mine => ?_⟩, fun byte mine =>
        (away .lds byte mine fun _ equal => by cases equal).trans (lds byte mine)⟩
      · have here : chosen (lane, p) = true := (Bool.and_eq_true _ _).mpr on
        rw [List.map_append, items, List.filter_append, List.filter_singleton, here]
        rfl
      · rcases List.mem_append.mp inside with old | new
        · exact (seen item old k small).later reached'
        · obtain rfl := List.mem_singleton.mp new
          exact (loaded k small).earlier (reach₀.trans reached)
      · rw [List.filter_append, List.foldl_append, ← words place aligned' mine]
        by_cases equal : c.outer r lane p = place
        · subst equal
          simpa using stored
        · have none : List.filter (fun item : Fin 64 × Piece × BitVec 64 => decide (c.outer r item.1 item.2.1 = place))
              [(lane, p, word)] = [] := by simp [equal]
          rw [none, List.foldl_nil]
          refine read64_same fun k small => ?_
          refine away .global _ (mine k small) fun _ _ => ?_
          change c.outer r lane p % 8 = 0 at aligned
          omega
    · have off : chosen (lane, p) = false := Bool.eq_false_iff.mpr fun yes => on ((Bool.and_eq_true _ _).mp yes)
      have same : (done ++ [(lane, p)]).filter chosen = done.filter chosen := by
        rw [List.filter_append, List.filter_singleton, off]
        exact List.append_nil _
      have next := still state reached' fun space byte mine => away space byte mine fun yes => absurd yes on
      simp only [State] at next ⊢
      rw [same]
      exact next
  · obtain ⟨kept, state⟩ := holds
    obtain ⟨r₂, run₂, exec, keeps⟩ := Transfer.kept_end kept
    refine (Performs.run run₂).weaken fun m₂ reach₂ after₂ => ?_
    obtain ⟨words, lds⟩ := still state reach₂ fun space byte mine => (after₂.same space byte mine).1
    exact ⟨words, lds, by rw [after₂.regs, exec], by rw [after₂.regs]; exact keeps⟩

end AMDGPU.Lowering.Rows
