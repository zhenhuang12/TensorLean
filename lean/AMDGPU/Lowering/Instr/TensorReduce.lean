import AMDGPU.Lowering.Instr.TensorRow
import AMDGPU.Lowering.Instr.Transfer
import AMDGPU.Lowering.Instr.Phase

/-! Proofs for reductions into global memory as whole rows, and for the indices of a transfer. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

/-- One word of a reduction. -/
theorem Transfer.reduce_step {c : Transfer} {r : Regs} (apart : c.Apart) (op : AtomicOp) (plain : op ≠ .cmpswap)
    (lane : Fin 64) (p : Piece) (member : p ∈ c.pieces) (m : Machine Group waves) (kept : c.Kept r (m.wave g i).regs) :
    let writes := r.exec[lane] = true ∧ p.inside r lane = true
    (writes → ∀ k < 4, own .global (c.outer r lane p + k)) →
    Performs program g i own (c.addresses lane p ++
      ([.load 1 (c.v + 5) c.innerAddress, waitAll] ++ [.atomic op none c.outerAddress (c.v + 5) 0, waitAll])) m fun m' =>
      c.Kept r (m'.wave g i).regs ∧
      (writes → ∃ word : Word, (∀ k < 4, Seen program g m m' .lds (c.inner r lane p + k) (wordByte word k)) ∧
        m'.global.read (c.outer r lane p) = op.eval (m.global.read (c.outer r lane p)) word 0) ∧
      ∀ space byte, own space byte →
        (writes → space = .global → byte < c.outer r lane p ∨ c.outer r lane p + 4 ≤ byte) →
        m'.memory g space byte = m.memory g space byte := by
  intro writes owned
  have free := apart.free
  obtain ⟨q, run, ready⟩ := c.ready r (m.wave g i).regs apart lane p member kept
  refine (Performs.run run).append fun m₁ reach₁ after₁ => ?_
  obtain ⟨to', found', queued', spaced', placed'⟩ := c.outer_place q
  obtain ⟨from', found, queued, spaced, placed⟩ := c.inner_place q
  obtain ⟨loads, effect, lands⟩ := reduce_word_expected (Group := Group) (waves := waves) q c.innerAddress c.outerAddress
    from' to' .lgkm .vm op (c.v + 5) 0 0 found queued found' queued'
    (fun index member => by
      simp only [Transfer.outerAddress, Instr.addressRegs, List.mem_cons, List.not_mem_nil, or_false] at member
      omega) (fun other _ => by rw [placed]; rfl)
  refine (Performs.memory (queue := .lgkm) (op := loads) (fun _ => by rw [after₁.regs]; exact effect)
    (Instr.load_calm effect)).append
    fun m₂ reach₂ loaded => ?_
  obtain ⟨at₁, rest₁, result₁, done₁⟩ := loaded
  obtain ⟨keeps₂, visible, atoms, effect', lands'⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
    (done₁.regs.trans after₁.regs)
  rw [← done₁.kept] at keeps₂ visible effect' lands'
  have kept₂ := ready.kept.step free keeps₂ (by simp) (by simp)
  have only : ∀ other : Fin 64, q.exec[other] = true → other = lane ∧ writes := fun other on => by
    rw [ready.exec] at on
    simp only [Bool.and_eq_true, decide_eq_true_eq] at on
    exact on
  have loads_only : ∀ space, (at₁.complete g i loads rest₁ result₁).memory g space = at₁.memory g space := by
    obtain ⟨op', effect'', lands''⟩ := load_words_expected (Group := Group) (waves := waves) q c.innerAddress from' .lgkm 1
      (c.v + 5) 0 found queued
    cases effect.symm.trans effect''
    obtain ⟨-, -, global, lds⟩ := lands'' at₁ g i rest₁ result₁ done₁.allowed
    intro space
    cases space <;> simp only [Machine.memory, global, lds]
  refine Performs.assume fun fresh => (Performs.memory (queue := .vm) (op := atoms) (fun _ => effect')
    (Instr.atomic_calm effect')).weaken fun m₄ reach₄ stored => ?_
  obtain ⟨at₂, rest₂, result₂, done₂⟩ := stored
  obtain ⟨⟨order, perm, memory⟩, others, -⟩ := lands' at₂ rest₂ result₂ done₂.allowed fun _ other on_ place found k small => by
    obtain ⟨rfl, yes⟩ := only other on_
    rw [placed', ready.outer yes.1] at found
    cases found
    exact (fresh.keeps done₂.same).current (owned yes k small)
  rw [spaced'] at memory others
  have same : ∀ space byte, own space byte → at₂.memory g space byte = m.memory g space byte := fun space byte mine => by
    rw [(done₂.same _ _ mine).1, (done₁.same' _ _ mine).1, loads_only, (done₁.same _ _ mine).1, (after₁.same _ _ mine).1]
  have kept₄ : c.Kept r (m₄.wave g i).regs := by
    have located := locate_congr found' queued' (fun index member => keeps₂.1 index (by
      have : index = c.v ∨ index = c.v + 1 := by simpa [Transfer.outerAddress, Instr.addressRegs] using member
      rcases this with rfl | rfl <;> simp)) (fun index _ => keeps₂.2 index List.not_mem_nil) fun _ => keeps₂.sameExec (by simp)
    obtain ⟨pending, effect'', lands''⟩ := atom_row_expected (Group := Group) (waves := waves) (m₂.wave g i).regs
      c.outerAddress to' .vm op none (c.v + 5) 0 0 located queued'
    cases effect'.symm.trans effect''
    obtain ⟨_, _, -, -, -, -, -, -, -, keeps₄⟩ := lands'' at₂ g i rest₂ result₂ done₂.allowed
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
    let word := ((m₂.wave g i).regs.vgpr (c.v + 5))[lane]
    refine ⟨word, fun k small => ?_, ?_⟩
    · have value := visible lane here k small
      rw [placed, Option.getD_some, spaced, ready.inner on.1, Nat.add_zero] at value
      exact ⟨at₁, after₁.reached.trans done₁.before,
        ((Machine.Reachable.start.step done₁.lands).trans done₁.after).trans reach₄, value⟩
    · have turned : (at₂.complete g i atoms rest₂ result₂).memory g .global =
          (at₂.memory g .global).write (c.outer r lane p)
            (op.eval ((at₂.memory g .global).read (c.outer r lane p)) word 0) := by
        rw [memory, single]
        simp only [List.foldl_cons, List.foldl_nil, atomTurn, placed', ready.outer on.1, Nat.add_zero, ite_eq_right plain]
        rfl
      have old : (at₂.memory g .global).read (c.outer r lane p) = (m.memory g .global).read (c.outer r lane p) :=
        read_bytes _ _ _ fun k small => by
          rw [same _ _ (owned on k small), Memory.wordByte_read _ _ _ small]
      have new : (m₄.memory g .global).read (c.outer r lane p) =
          ((at₂.complete g i atoms rest₂ result₂).memory g .global).read (c.outer r lane p) :=
        read_bytes _ _ _ fun k small => by
          rw [(done₂.same' _ _ (owned on k small)).1, Memory.wordByte_read _ _ _ small]
      change (m₄.memory g .global).read _ = op.eval ((m.memory g .global).read _) word 0
      rw [new, turned, read_written, old]
  · rw [(done₂.same' _ _ mine).1, ← same space byte mine]
    by_cases equal : space = .global
    · subst equal
      rw [memory]
      have still : ∀ (order : List (Fin 64)) (before : Memory), (∀ other ∈ order, other = lane ∧ writes) →
          order.foldl (atomTurn (m₂.wave g i).regs op (to'.address 0) (c.v + 5) 0) before byte = before byte := by
        intro order
        induction order with
        | nil => exact fun _ _ => rfl
        | cons first order ih =>
          intro before inside
          obtain ⟨rfl, on⟩ := inside first List.mem_cons_self
          rw [List.foldl_cons, ih _ fun other member => inside other (List.mem_cons_of_mem _ member)]
          simp only [atomTurn, placed', ready.outer on.1, Nat.add_zero, Memory.write]
          rw [ite_eq_right]
          have := outside on rfl
          omega
      exact still order _ order_cases
    · rw [others space equal]

theorem axis_inside_expected : AxisInsideExpected := by
  intro a r lane small size index
  have value : a.index r lane = (a.offset + (r.vsrc lane a.coord).toNat) % 2 ^ 32 := rfl
  have signed := BitVec.toInt_eq_toNat_cond (r.vsrc lane a.coord)
  have bound := (r.vsrc lane a.coord).isLt
  simp only [Axis.inside, decide_eq_true_eq]
  simp only [index]
  split_ifs at signed <;> omega

theorem tensor_reduce_expected : TensorReduceExpected Group waves := by
  intro program g i own start c op apart plain r writes owned
  obtain ⟨r₀, run₀, kept₀⟩ := Transfer.kept_start c r
  let chosen (item : Fin 64 × Piece) : Bool := r.exec[item.1] && item.2.inside r item.1
  let State (done : List (Fin 64 × Piece)) (m : Machine Group waves) : Prop :=
    (∃ value : List (Fin 64 × Piece × Word), value.map (fun item => (item.1, item.2.1)) = done.filter chosen ∧
      (∀ item ∈ value, ∀ k < 4, Seen program g start m .lds (c.inner r item.1 item.2.1 + k) (wordByte item.2.2 k)) ∧
      ∀ place, place % 4 = 0 → (∀ k < 4, own .global (place + k)) →
        m.global.read place = (value.filter fun item => c.outer r item.1 item.2.1 = place).foldl
          (fun old item => op.eval old item.2.2 0) (start.global.read place)) ∧
    ∀ byte, own .lds byte → m.lds g byte = start.lds g byte
  have still : ∀ {done : List (Fin 64 × Piece)} {m m' : Machine Group waves}, State done m → m.Reachable program m' →
      (∀ space byte, own space byte → m'.memory g space byte = m.memory g space byte) → State done m' := by
    rintro done m m' ⟨⟨value, items, seen, words⟩, lds⟩ reached same
    refine ⟨⟨value, items, fun item member k small => (seen item member k small).later reached, fun place aligned mine => ?_⟩,
      fun byte mine => (same .lds byte mine).trans (lds byte mine)⟩
    rw [← words place aligned mine]
    exact read_bytes _ _ _ fun k small => by
      rw [Memory.wordByte_read _ _ _ small]
      exact same .global _ (mine k small)
  refine (Performs.run run₀).append fun m₀ reach₀ after₀ => ?_
  refine (Performs.each c.items _ (fun done m => c.Kept r (m.wave g i).regs ∧ State done m) m₀ ?_ ?_).append
    fun m₁ reach₁ holds => ?_
  · refine ⟨after₀.regs ▸ kept₀, still (m := start) ⟨⟨[], rfl, fun _ member => absurd member List.not_mem_nil, fun _ _ _ => rfl⟩,
      fun _ _ => rfl⟩ reach₀ fun space byte mine => (after₀.same space byte mine).1⟩
  · rintro done ⟨lane, p⟩ rest split m reached ⟨kept, state⟩
    have member : (lane, p) ∈ c.items := by rw [split]; simp
    refine (Transfer.reduce_step apart op plain lane p (Transfer.item_piece member) m kept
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
        · have none : List.filter (fun item : Fin 64 × Piece × Word => decide (c.outer r item.1 item.2.1 = place))
              [(lane, p, word)] = [] := by simp [equal]
          rw [none, List.foldl_nil]
          refine read_bytes _ _ _ fun k small => ?_
          rw [Memory.wordByte_read _ _ _ small]
          refine away .global _ (mine k small) fun _ _ => ?_
          change c.outer r lane p % 4 = 0 at aligned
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
